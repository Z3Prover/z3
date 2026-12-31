module Z3.Arith.Real.RewriteFloorPredicate

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module F = Z3.Arith.Real.RewriteFloor
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_bounds (x:real) (n k:int)
  : Lemma (requires F.floor_interval x n)
          (ensures (n <= k <==> x <. of_int (k + 1)) /\
                   (k <= n <==> of_int k <=. x) /\
                   (n == k <==> F.floor_interval x k)) =
  if n <= k then assert (of_int (n + 1) <=. of_int (k + 1))
  else assert (of_int (k + 1) <=. of_int n);
  if k <= n then assert (of_int k <=. of_int n)
  else assert (of_int (n + 1) <=. of_int k)

let lemma_number (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (reals:RL.carrier base) (scope:list sort)
                 (rho:V.environment base (S.signature s) scope) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_number n e)
          (ensures RL.numeric_at s bc model other reals scope rho e == of_int n) =
  match e with
  | App f [] ->
    LIN.lemma_real_numeral f n 1;
    RL.lemma_real_numeral_at s bc model other reals scope rho f n 1
  | _ -> ()

let lemma_lower (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (x:expr) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ lower x n e)
          (ensures get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    of_int n <=. RL.numeric_at s bc model other reals scope rho x)) =
  match A.comparison e with
  | Some (r, a, b) ->
    LIN.lemma_comparison s bc model other reals scope rho e a b r;
    (match r with
     | A.Ge -> lemma_number s bc model other reals scope rho n b
     | A.Le -> lemma_number s bc model other reals scope rho n a
     | _ -> ())
  | _ -> ()

let lemma_upper (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (x:expr) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ upper x n e)
          (ensures get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    RL.numeric_at s bc model other reals scope rho x <. of_int n)) =
  match A.comparison e with
  | Some (r, a, b) ->
    LIN.lemma_comparison s bc model other reals scope rho e a b r;
    (match r with
     | A.Lt -> lemma_number s bc model other reals scope rho n b
     | A.Gt -> lemma_number s bc model other reals scope rho n a
     | _ -> ())
  | _ -> ()

let lemma_interval_declaration (f:func_decl) (lo hi x:expr) (n:int)
  : Lemma (requires interval x n (App f [lo; hi]))
          (ensures T.classify f == T.Nary B.And) =
  assert (T.boolean_sorts []);
  assert (T.boolean_sorts [bool_sort]);
  assert (T.boolean_sorts [bool_sort; bool_sort])

let lemma_interval (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (reals:RL.carrier base) (scope:list sort)
                   (rho:V.environment base (S.signature s) scope) (x:expr) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ interval x n e)
          (ensures get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    F.floor_interval (RL.numeric_at s bc model other reals scope rho x) n)) =
  match e with
  | App f [lo; hi] ->
    lemma_interval_declaration f lo hi x n;
    assert (D.scoped_args scope [lo; hi]);
    assert (D.scoped_args scope [hi]);
    assert (D.scoped scope hi);
    lemma_lower s bc model other reals scope rho x n lo;
    lemma_upper s bc model other reals scope rho x (n + 1) hi;
    T.lemma_evaluate_core_at s bc model other scope rho f [lo; hi];
    T.lemma_boolean_arguments_at s bc model other scope rho [lo; hi] f.domain B.And;
    let truth = T.truth_at s bc model other scope rho in
    assert (B.geval_args truth B.And [] == true);
    assert (B.geval_args truth B.And [B.Atom hi] == truth hi);
    assert (L.map B.Atom ([] <: list expr) == []);
    assert (L.map B.Atom [hi] == [B.Atom hi]);
    assert (L.map B.Atom [lo; hi] == [B.Atom lo; B.Atom hi]);
    assert (B.geval_args truth B.And [B.Atom lo; B.Atom hi] == (truth lo && truth hi));
    T.lemma_truth_boolean s bc (truth lo && truth hi)
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  match A.comparison a with
  | Some (r, App f [x], c) ->
    let floor_x = App f [x] in
    LIN.lemma_comparison s bc model other reals scope rho a floor_x c r;
    RL.lemma_to_int_at s bc model other reals scope rho f x;
    (match A.numeral c with
     | Some (n, 1) ->
       AR.lemma_int_numeral s bc model other scope rho n c;
       let value = RL.real_at s bc model other reals scope rho x in
       let floor_value = AR.integer s bc model other scope rho floor_x in
       lemma_bounds value floor_value n;
       (match r with
        | A.Le -> lemma_upper s bc model other reals scope rho x (n + 1) b
        | A.Lt ->
          lemma_bounds value floor_value (n - 1);
          lemma_upper s bc model other reals scope rho x n b
        | A.Ge -> lemma_lower s bc model other reals scope rho x n b
        | A.Gt ->
          lemma_bounds value floor_value (n + 1);
          lemma_lower s bc model other reals scope rho x (n + 1) b
        | A.Eq -> lemma_interval s bc model other reals scope rho x n b);
       T.lemma_boolean_equality_at s bc model other scope rho a b;
       T.lemma_equality_at s bc model other scope rho a b
     | _ -> ())
  | _ -> ()
