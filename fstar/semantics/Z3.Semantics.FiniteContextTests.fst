module Z3.Semantics.FiniteContextTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module C = Z3.Semantics.Core
module F = Z3.Semantics.FiniteContext
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module I = Z3.Arith.Integer.Semantics
module R = Z3.Proof.Clause
module A = Z3.Proof.Distinct
module L = FStar.List.Tot

let int_sort = SortApp IntSymbol []
let point_sort = BaseSort "finite-context-test"
let schema : S.checked_schema = { S.sorts = []; S.cases = [] }

let point (n:int) : func_decl = {
  decl_name = "model.value"; domain = []; range = point_sort;
  interp = Some F.model_value_tag; int_params = [n];
}

let zero = point 0
let one = point 1
let context = [zero; one]
let eq = R.mk_eq_expr (App zero []) (App one [])
let neq = A.mk_distinct_expr point_sort [App zero []; App one []]

let test_guards () : Lemma True =
  assert_norm (F.check context eq R.false_expr);
  assert_norm (F.check context R.false_expr eq);
  assert_norm (F.check context neq R.true_expr);
  assert_norm (not (F.check [] eq R.false_expr));
  assert_norm (not (F.check [zero] eq R.false_expr));
  assert_norm (not (F.check context eq R.true_expr));
  assert_norm (not (F.check context neq R.false_expr));
  assert_norm (F.collect eq (Some []) = Some [one; zero]);
  assert_norm (F.collect (App zero []) (Some context) = Some context);
  assert_norm (F.collect (App { zero with interp = None } []) (Some []) = Some []);
  assert_norm (F.collect (App { zero with domain = [point_sort] } [App one []])
    (Some []) = None);
  assert_norm (F.collect (App zero [App one []]) (Some []) = None);
  assert_norm (F.collect (App { zero with int_params = [-1] } []) (Some []) = None);
  assert_norm (not (F.pair context zero zero));
  assert_norm (not (F.pair [zero; { one with range = BaseSort "other" }]
    zero { one with range = BaseSort "other" }));
  assert_norm (not (F.valid [{ zero with interp = None }]));
  assert_norm (not (F.valid [{ zero with decl_name = "U!val!0" }]));
  assert_norm (not (F.valid [{ zero with range = int_sort }]));
  assert_norm (not (F.valid [{ zero with domain = [point_sort] }]));
  assert_norm (not (F.valid [point (-1)]));
  assert_norm (not (F.valid [point 4294967296]));
  assert_norm (F.valid [point 4294967295]);
  assert_norm (not (F.valid
    [zero; zero; zero; zero; zero; zero; zero; zero; zero;
     zero; zero; zero; zero; zero; zero; zero; zero]))

(* All uninterpreted carriers here are bool, not an infinite ordinal carrier. *)
let base (s:sort) : Type0 = if s = int_sort then int else bool

let default (s:sort) : base s = if s = int_sort then 0 else false

let booleans : S.boolean_carrier base = {
  S.encode_bool = (fun (b:bool) -> (b <: base bool_sort));
  S.decode_bool = (fun (b:base bool_sort) -> (b <: bool));
  S.boolean_isomorphism = ();
}

let reflection : C.scalar_equality base = {
  C.equal_scalar = (fun (s:sort) (x y:base s) ->
    if s = int_sort then x = y else x = y);
  C.scalar_equality_correct = ();
}

let integers : I.carrier base = {
  I.encode = (fun (n:int) -> (n <: base int_sort));
  I.decode = (fun (n:base int_sort) -> (n <: int));
  I.integer_isomorphism = ();
  I.sequence_length = (fun (_:V.tree base) -> 0);
}

let scalars : C.scalar_model base = {
  C.reflection = reflection;
  C.integers = integers;
}

let model : V.interpretation base (S.signature schema) = {
  V.application = (fun f _ ->
    if f.range = point_sort then V.Scalar point_sort (f.int_params = [1])
    else V.Scalar f.range (default f.range));
  V.quantification = (fun k bound result _ ->
    V.Scalar (quant_sort k bound result) (default (quant_sort k bound result)));
}

let lemma_point (f:func_decl{f = zero \/ f = one \/ f = point 2})
  : Lemma (F.point_value schema booleans scalars model f ==
            Some (V.Scalar point_sort (f = one))) =
  assert (F.model_value_declaration f);
  assert (Z3.Ast.Scope.scoped [] (App f []));
  assert (C.classify f == C.Other);
  assert (I.classify f == I.Other);
  C.lemma_evaluate_nonconstructor_at schema booleans scalars model []
    (C.empty_environment (S.signature schema)) f [];
  assert (C.evaluate_arguments schema booleans scalars model [] [] == []);
  assert (C.application schema booleans scalars model f [] ==
    V.Scalar point_sort (f = one))

let lemma_registered (f:func_decl)
  : Lemma (requires L.mem f context) (ensures f = zero \/ f = one) =
  assert (L.mem f [one] ==> f = one);
  assert (L.mem f [zero; one] ==> f = zero \/ L.mem f [one])

let lemma_separated (f g:func_decl)
  : Lemma (L.mem f context /\ L.mem g context /\ f <> g ==>
            ~(F.point_value schema booleans scalars model f ==
              F.point_value schema booleans scalars model g)) =
  if L.mem f context && L.mem g context && f <> g then (
    lemma_registered f;
    lemma_registered g;
    lemma_point f;
    lemma_point g)

let test_finite_model () : Lemma (
    base point_sort == bool /\
    F.admissible schema booleans scalars model context /\
    C.truth schema booleans scalars model eq == false /\
    C.truth schema booleans scalars model neq == true) =
  FStar.Classical.forall_intro_2 lemma_separated;
  assert (F.admissible schema booleans scalars model context);
  assert_norm (F.result context eq = Some false);
  assert_norm (F.result context neq = Some true);
  F.lemma_result schema booleans scalars model context eq false;
  F.lemma_result schema booleans scalars model context neq true

let test_empty_context () : Lemma (F.admissible schema booleans scalars model []) =
  F.lemma_empty schema booleans scalars model

let test_no_hidden_infinite_carrier () : Lemma (
    ~(F.admissible schema booleans scalars model [zero; one; point 2])) =
  assert_norm (F.pair [zero; one; point 2] zero (point 2));
  lemma_point zero;
  lemma_point (point 2)
