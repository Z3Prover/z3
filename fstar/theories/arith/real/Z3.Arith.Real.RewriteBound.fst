module Z3.Arith.Real.RewriteBound

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module SG = Z3.Arith.RewriteSign
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_difference (scope:list sort) (v:expr -> real) (a b:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope a /\ D.scoped scope b /\
                    A.numeric_sort (get_sort a) /\ get_sort a == get_sort b)
          (ensures D.scoped scope (difference a b) /\
                   A.numeric_sort (get_sort (difference a b)) /\
                   v (difference a b) == v a -. v b) =
  match difference a b with
  | App f args ->
    assert (args == [a; b]);
    assert (f.range == get_sort a);
    assert (sort_eq (get_sort a) (get_sort a));
    assert (sorts_match [b] [get_sort a]);
    assert (sorts_match [a; b] f.domain);
    assert (D.scoped_args scope [b]);
    assert (D.scoped_args scope [a; b]);
    assert (D.scoped scope (difference a b));
    assert (A.same_sort f.range []);
    assert (A.same_sort f.range [b]);
    assert (A.same_sort f.range args);
    assert (FStar.List.Tot.map get_sort [] == []);
    assert (FStar.List.Tot.map get_sort [b] == [get_sort a]);
    assert (FStar.List.Tot.map get_sort args == f.domain);
    assert (A.application f args f.range "-" Z3.Ast.Tags.op_arith_sub);
    assert (A.operation_of f args == Some A.Sub);
    assert (A.numeral (difference a b) == None);
    assert (PW.primitive (difference a b) v);
    assert (FStar.List.Tot.map v [] == []);
    assert (FStar.List.Tot.map v [b] == [v b]);
    assert (FStar.List.Tot.map v args == [v a; v b]);
    assert (v (difference a b) == PW.calculate A.Sub [v a; v b]);
    assert (E.numeric_sum [v b] == v b);
    assert (PW.calculate A.Sub [v a; v b] == v a -. v b)
  | _ -> ()

let lemma_sign (scope:list sort) (v:expr -> real) (a b:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope a /\ D.scoped scope b /\
                    A.numeric_sort (get_sort a) /\ get_sort a == get_sort b)
          (ensures (let above, strict = sign a b in
                    (above ==> v b <=. v a) /\ (strict ==> v b <. v a))) =
  lemma_difference scope v a b;
  match PW.normalize 64 (difference a b) with
  | Some p ->
    PW.lemma_normalize scope v 64 (difference a b) p;
    if SG.nonnegative p then SG.lemma_nonnegative p v;
    if SG.positive p then SG.lemma_positive p v
  | None -> ()

let lemma_verdict (scope:list sort) (v:expr -> real) (r:A.relation) (a b:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope a /\ D.scoped scope b /\
                    A.numeric_sort (get_sort a) /\ get_sort a == get_sort b /\
                    Some? (verdict r a b))
          (ensures E.numeric_relation r (v a) (v b) <==> Some?.v (verdict r a b)) =
  lemma_sign scope v a b;
  lemma_sign scope v b a;
  match r with A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> ()

let lemma_boolean_constant (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope) (b:bool)
  : Lemma (T.truth_at s bc model other scope rho (if b then R.true_expr else R.false_expr) == b) =
  match (if b then R.true_expr else R.false_expr) with
  | App f [] ->
    T.lemma_evaluate_core_at s bc model other scope rho f [];
    T.lemma_truth_boolean s bc b
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  match A.comparison a with
  | Some (r, x, y) ->
    LIN.lemma_comparison s bc model other reals scope rho a x y r;
    lemma_verdict scope v r x y;
    lemma_boolean_constant s bc model other scope rho (Some?.v (verdict r x y));
    T.lemma_boolean_equality_at s bc model other scope rho a b;
    T.lemma_equality_at s bc model other scope rho a b
  | None -> ()
