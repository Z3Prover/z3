module Z3.Quantifier.InstantiationRootTests

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module R = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module Tests = Z3.Quantifier.InstantiationSoundnessTests
module L = FStar.List.Tot

let lemma_elimination_case (u:R.uninterpreted) (s:S.checked_schema) (i:R.interp u s)
                           (bound:list sort) (body:Q.ghost_body (R.carrier u) s bound)
                           (vs:V.arguments (R.carrier u) (S.signature s) (L.rev bound))
  : Lemma (requires R.root_model u s i)
          (ensures Q.elimination_case s (R.booleans u) i bound body vs) =
  assert (R.forall_case u s i bound body);
  SR.lemma_truth_value s (i.V.quantification Forall_k bound bool_sort body);
  SR.lemma_truth_value s (body vs)

let lemma_elimination_model (u:R.uninterpreted) (s:S.checked_schema) (i:R.interp u s)
  : Lemma (requires R.root_model u s i)
          (ensures Q.forall_elimination_model s (R.booleans u) i) =
  let at (bound:list sort) (body:Q.ghost_body (R.carrier u) s bound)
         (vs:V.arguments (R.carrier u) (S.signature s) (L.rev bound))
    : Lemma (Q.elimination_case s (R.booleans u) i bound body vs) =
    lemma_elimination_case u s i bound body vs in
  FStar.Classical.forall_intro_3 at

let nested_instance_in_root (u:R.uninterpreted) (s:S.checked_schema) (i:R.interp u s)
  : Lemma (requires R.root_model u s i)
          (ensures T.truth s (R.booleans u) (SR.root_scalars u) i Tests.formula) =
  lemma_elimination_model u s i;
  Tests.nested_instance s (R.booleans u) (SR.root_scalars u) i
