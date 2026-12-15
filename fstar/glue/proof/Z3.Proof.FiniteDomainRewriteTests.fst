module Z3.Proof.FiniteDomainRewriteTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module F = Z3.Proof.FiniteDomainRewrite
module C = Z3.Semantics.Core
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module I = Z3.Arith.Integer.Semantics
module L = FStar.List.Tot

let domain = SortApp (ExtensionSymbol 910 4) [BaseSort "finite-domain.test"]
let other_domain = SortApp (ExtensionSymbol 910 4) [BaseSort "finite-domain.other"]
let number (n:int) : expr = App (F.numeral_decl domain n) []
let x = App { decl_name = "fd.x"; domain = []; range = domain;
              interp = None; int_params = [] } []
let less (a b:expr) : expr = App (F.lt_decl (get_sort a)) [a; b]
let cases : list (expr & expr) = [
  (less (number 1) (number 2), R.true_expr);
  (less (number 2) (number 1), R.false_expr);
  (less x x, R.false_expr);
  (less x (number 0), R.false_expr);
  (less (number 0) x, R.mk_not_expr (R.mk_eq_expr (number 0) x));
  (R.mk_not_expr (R.mk_eq_expr (number 0) x), less (number 0) x);
  (R.mk_eq_expr (number 1) (number 2), R.false_expr);
  (R.mk_eq_expr (number 3) (number 3), R.true_expr);
  (less (number 1) (number 2), R.false_expr);
  (less (number (-1)) (number 2), R.true_expr);
  (less (number 1) (number 4), R.true_expr);
  (App { F.lt_decl domain with int_params = [1] } [number 1; number 2], R.true_expr);
  (App { F.lt_decl domain with interp = None } [number 1; number 2], R.true_expr);
  (App { F.lt_decl domain with decl_name = "fd.lt.lookalike" }
    [number 1; number 2], R.true_expr);
  (less x (App (F.numeral_decl other_domain 0) []), R.false_expr);
  (less (App (F.numeral_decl (BaseSort "finite-domain.test") 1) [])
        (App (F.numeral_decl (BaseSort "finite-domain.test") 2) []), R.true_expr)
]
let expected : list bool = [
  true; true; true; true; true; true; true; true;
  false; false; false; false; false; false; false; false
]
let rec checks (pairs:list (expr & expr)) (results:list bool)
  : Tot bool (decreases pairs) =
  match pairs, results with
  | [], [] -> true
  | (a, b) :: rest, v :: tail -> F.check a b = v && checks rest tail
  | _, _ -> false
let lemma_cases () : Lemma True = assert_norm (checks cases expected)
let cases_length () : Lemma (L.length cases == 16) = assert_norm (L.length cases == 16)

let schema : S.checked_schema = { S.sorts = []; S.cases = [] }
let int_sort = SortApp IntSymbol []
type bounded (size:pos) = n:int{0 <= n /\ n < size}

let base (s:sort) : Type0 =
  if s = int_sort then int else if s = bool_sort then bool
  else match F.cardinality s with
    | Some size -> bounded size
    | None -> unit

let default (s:sort) : base s =
  if s = int_sort then 0 else if s = bool_sort then false
  else match F.cardinality s with Some _ -> 0 | None -> ()

let booleans : S.boolean_carrier base = {
  S.encode_bool = (fun (b:bool) -> (b <: base bool_sort));
  S.decode_bool = (fun (b:base bool_sort) -> (b <: bool));
  S.boolean_isomorphism = ();
}
let reflection : C.scalar_equality base = {
  C.equal_scalar = (fun (s:sort) (a b:base s) ->
    if s = int_sort then a = b else if s = bool_sort then a = b
    else match F.cardinality s with Some _ -> a = b | None -> a = b);
  C.scalar_equality_correct = ();
}
let integers : I.carrier base = {
  I.encode = (fun (n:int) -> (n <: base int_sort));
  I.decode = (fun (n:base int_sort) -> (n <: int));
  I.integer_isomorphism = ();
  I.sequence_length = (fun (_:V.tree base) -> 0);
}
let scalars : C.scalar_model base = { C.reflection = reflection; C.integers = integers }

let lemma_carrier (s:sort) (size:pos)
  : Lemma (requires F.cardinality s == Some size)
    (ensures base s == bounded size) =
  match s with
  | SortApp (ExtensionSymbol family n) [BaseSort _] ->
    assert (family == 910 /\ n == size);
    assert ((s = int_sort) == false);
    assert ((s = bool_sort) == false)
  | _ -> ()

let decode (s:sort) (v:V.value base [] s) : GTot int =
  match F.cardinality s with
  | Some size ->
    lemma_carrier s size;
    (match v with V.Scalar _ n -> (n <: int) | _ -> FStar.Pervasives.false_elim ())
  | None -> 0

let lemma_decode (s:sort) (size:pos) (v:V.value base [] s)
  : Lemma (requires F.cardinality s == Some size)
    (ensures 0 <= decode s v /\ decode s v < size /\
      v == V.Scalar s (decode s v <: base s)) =
  lemma_carrier s size;
  match v with V.Scalar _ _ -> () | _ -> ()

let lemma_numeral_shape (f:func_decl) (n:nat)
  : Lemma (requires F.numeral (App f []) == Some n)
    (ensures Some? (F.cardinality f.range) /\ f == F.numeral_decl f.range n /\
      n < Some?.v (F.cardinality f.range) /\ D.scoped [] (App f [])) =
  match F.cardinality f.range, f.int_params with
  | Some _, [_] -> ()
  | _, _ -> ()

let application (f:func_decl) (args:V.arguments base [] f.domain)
  : GTot (V.value base [] f.range) =
  match F.numeral (App f []) with
  | Some n ->
    lemma_numeral_shape f n;
    lemma_carrier f.range (Some?.v (F.cardinality f.range));
    V.Scalar f.range (n <: base f.range)
  | None ->
    (match f.domain, args with
     | [a; b], [x; y] ->
       if Some? (F.cardinality a) && a = b && f = F.lt_decl a then
         C.boolean schema booleans (decode a x < decode b y)
       else V.Scalar f.range (default f.range)
     | _, _ -> V.Scalar f.range (default f.range))

let interpretation : V.interpretation base [] = {
  V.application = application;
  V.quantification = (fun k bound result _ ->
    V.Scalar (quant_sort k bound result) (default (quant_sort k bound result)));
}

let rank (e:expr) : GTot int =
  if D.scoped [] e then
    decode (get_sort e) (C.evaluate schema booleans scalars interpretation e)
  else 0

let lemma_bounds (e:expr) (size:pos)
  : Lemma (D.scoped [] e /\ F.cardinality (get_sort e) == Some size ==>
    0 <= rank e /\ rank e < size) =
  if D.scoped [] e && F.cardinality (get_sort e) = Some size then
    lemma_decode (get_sort e) size (C.evaluate schema booleans scalars interpretation e)

let lemma_literal (e:expr) (n:nat)
  : Lemma (F.numeral e == Some n ==> rank e == n) =
  if F.numeral e = Some n then
    match e with
    | App f [] ->
      lemma_numeral_shape f n;
      lemma_carrier f.range (Some?.v (F.cardinality f.range));
      assert (C.classify f == C.Other /\ I.classify f == I.Other);
      C.lemma_evaluate_nonconstructor_at schema booleans scalars interpretation []
        (C.empty_environment []) f [];
      assert (C.evaluate_arguments schema booleans scalars interpretation [] [] == []);
      assert (C.evaluate schema booleans scalars interpretation e ==
        V.Scalar f.range (n <: base f.range))
    | _ -> ()

let lemma_equality (a b:expr)
  : Lemma (D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
    Some? (F.cardinality (get_sort a)) ==>
    C.truth schema booleans scalars interpretation (R.mk_eq_expr a b) ==
      (rank a = rank b)) =
  if D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
     Some? (F.cardinality (get_sort a)) then (
    let size = Some?.v (F.cardinality (get_sort a)) in
    lemma_carrier (get_sort a) size;
    lemma_decode (get_sort a) size (C.evaluate schema booleans scalars interpretation a);
    lemma_decode (get_sort b) size (C.evaluate schema booleans scalars interpretation b);
    C.lemma_equality schema booleans scalars interpretation a b;
    C.lemma_boolean_iff (C.truth schema booleans scalars interpretation (R.mk_eq_expr a b))
      (rank a = rank b))

let lemma_less (e a b:expr)
  : Lemma (F.less e == Some (a, b) /\ D.scoped [] e ==>
    C.truth schema booleans scalars interpretation e == (rank a < rank b)) =
  if F.less e = Some (a, b) && D.scoped [] e then
    match e with
    | App f [_; _] ->
      assert (C.classify f == C.Other /\ I.classify f == I.Other);
      C.lemma_evaluate_nonconstructor_at schema booleans scalars interpretation []
        (C.empty_environment []) f [a; b];
      assert (C.evaluate_arguments schema booleans scalars interpretation [b] [get_sort b] ==
        [C.evaluate schema booleans scalars interpretation b]);
      assert (C.evaluate_arguments schema booleans scalars interpretation [a; b] f.domain ==
        [C.evaluate schema booleans scalars interpretation a;
         C.evaluate schema booleans scalars interpretation b]);
      C.lemma_truth_boolean schema booleans (rank a < rank b)
    | _ -> ()

let lemma_model_inhabited ()
  : Lemma (F.model rank (C.truth schema booleans scalars interpretation)) =
  FStar.Classical.forall_intro_2 lemma_bounds;
  FStar.Classical.forall_intro_2 lemma_literal;
  FStar.Classical.forall_intro_2 lemma_equality;
  FStar.Classical.forall_intro_3 lemma_less
