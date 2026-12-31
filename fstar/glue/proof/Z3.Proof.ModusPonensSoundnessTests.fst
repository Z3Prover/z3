module Z3.Proof.ModusPonensSoundnessTests

open Z3.Ast.Syntax
module U = Z3.Proof.Syntax
module R = Z3.Proof.Clause
module Node = Z3.Proof.Node
module Sorted = Z3.Proof.ModusPonensSoundness
module SC = Z3.Proof.RelationalSoundness
module Cases = Z3.Proof.RelationalSoundnessTests
module SyntaxCases = Z3.Proof.ModusPonensTests
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core

let premise : U.checked_fact = { U.conclusion = U.Holds Cases.p; U.hypotheses = [Cases.z] }
let implication : U.checked_fact = {
  U.conclusion = U.Holds SyntaxCases.implication; U.hypotheses = [Cases.z]
}
let equation : U.checked_fact = { U.conclusion = U.Equal Cases.p Cases.q; U.hypotheses = [Cases.z] }
let observation : U.checked_fact = { U.conclusion = U.Observational Cases.p Cases.q; U.hypotheses = [Cases.z] }
let result : U.checked_fact = { U.conclusion = U.Holds Cases.q; U.hypotheses = [Cases.z] }

let imp_node : U.proof_node = { U.kind = U.ModusPonens; U.conclusion = result.U.conclusion;
                               U.premises = [premise; implication] }
let eq_node : U.proof_node = { U.kind = U.ModusPonens; U.conclusion = result.U.conclusion;
                              U.premises = [premise; equation] }
let obs_node : U.proof_node = { U.kind = U.ObservationalMP; U.conclusion = result.U.conclusion;
                               U.premises = [premise; observation] }

let mp_check (kind:U.rule) (concl:U.judgment) (premises:list U.judgment) : bool =
  Z3.Proof.ModusPonens.step kind concl premises

let conditional_steps (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                      (other:V.interpretation base (S.signature s))
                      (rho:V.environment base (S.signature s) Cases.scope)
  : Lemma (requires SC.facts_hold s bc eq other Cases.scope rho imp_node.U.premises /\
                    SC.facts_hold s bc eq other Cases.scope rho eq_node.U.premises /\
                    SC.facts_hold s bc eq other Cases.scope rho obs_node.U.premises)
          (ensures SC.fact_holds s bc eq other Cases.scope rho result) =
  assert_norm (Sorted.valid_premises Cases.scope (U.premise_judgments imp_node.premises) /\
               Sorted.valid_premises Cases.scope (U.premise_judgments eq_node.premises) /\
               Sorted.valid_premises Cases.scope (U.premise_judgments obs_node.premises));
  assert_norm (Node.check_node_with_membership mp_check Cases.rejected_theory Cases.rejected_binder
                 [] false [] (fun _ -> false) imp_node == Some (result, 0) /\
               Node.check_node_with_membership mp_check Cases.rejected_theory Cases.rejected_binder
                 [] false [] (fun _ -> false) eq_node == Some (result, 0) /\
               Node.check_node_with_membership mp_check Cases.rejected_theory Cases.rejected_binder
                 [] false [] (fun _ -> false) obs_node == Some (result, 0));
  Sorted.lemma_checked_fact s bc eq other Cases.scope rho mp_check Cases.rejected_theory
    Cases.rejected_binder [] false [] (fun _ -> false) imp_node result Cases.q;
  Sorted.lemma_checked_fact s bc eq other Cases.scope rho mp_check Cases.rejected_theory
    Cases.rejected_binder [] false [] (fun _ -> false) eq_node result Cases.q;
  Sorted.lemma_checked_fact s bc eq other Cases.scope rho mp_check Cases.rejected_theory
    Cases.rejected_binder [] false [] (fun _ -> false) obs_node result Cases.q
