module Z3.Proof.HypothesesSoundness

open Z3.Ast.Syntax
module H = Z3.Proof.Hypotheses
module C = Z3.Proof.ClausalSemantics
module R = Z3.Proof.Clause
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module B = Z3.Bool.TruthTable
module L = FStar.List.Tot
module P = Z3.Proof.Semantics
module Ops = Z3.Ast.Operators

let valid (scope:list sort) (e:expr) : bool =
  D.scoped scope e && get_sort e = bool_sort

val lemma_or_atoms (rho:C.valuation) (es:list expr)
  : Lemma (B.geval_args rho B.Or (L.map B.Atom es) == C.clause_holds rho es)


val lemma_boolean_sorts (ss:list sort)
  : Lemma (Ops.boolean_sorts ss == T.boolean_sorts ss)

val lemma_valid_args (scope:list sort) (es:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope es /\ sorts_match es ss /\ T.boolean_sorts ss)
          (ensures H.valid_list (valid scope) es)


val lemma_valid_clause (scope:list sort) (e:expr)
  : Lemma (requires valid scope e)
          (ensures H.valid_list (valid scope) (R.formula_clause e))

val lemma_complement (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (a b:expr)
  : Lemma (requires valid scope a /\ valid scope b /\ C.complementary a b)
          (ensures T.truth_at s bc eq other scope rho a ==
                   not (T.truth_at s bc eq other scope rho b))

val lemma_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires valid scope e)
          (ensures T.truth_at s bc eq other scope rho e ==
                   C.clause_holds (T.truth_at s bc eq other scope rho) (R.formula_clause e))

val lemma_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : Lemma (H.complements_from_false (T.truth_at s bc eq other scope rho) (valid scope) /\
           H.clause_from_formula (T.truth_at s bc eq other scope rho) (valid scope))
