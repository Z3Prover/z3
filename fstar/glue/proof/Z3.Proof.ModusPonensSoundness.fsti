module Z3.Proof.ModusPonensSoundness

open Z3.Ast.Syntax
module U = Z3.Proof.Syntax
module MP = Z3.Proof.ModusPonens
module R = Z3.Proof.Clause
module Ops = Z3.Ast.Operators
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module SC = Z3.Proof.RelationalSoundness
module SH = Z3.Proof.HypothesesSoundness
module D = Z3.Ast.Scope
module H = Z3.Proof.Hypotheses
module CS = Z3.Proof.ClausalSemantics
module Node = Z3.Proof.Node
module SK = Z3.Quantifier.Skolem

let valid_judgment (scope:list sort) (j:U.judgment) : bool =
  match j with
  | U.Observational a b -> D.scoped scope a && D.scoped scope b
  | _ -> (match U.proposition j with Some e -> SH.valid scope e | None -> false)

let rec valid_premises (scope:list sort) (js:list U.judgment) : Tot bool (decreases js) =
  match js with
  | [] -> true
  | j :: rest -> valid_judgment scope j && valid_premises scope rest

val lemma_proposition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (j:U.judgment) (e:expr)
  : Lemma (requires U.well_formed j /\ U.proposition j == Some e /\ SH.valid scope e)
          (ensures SC.judgment_holds s bc eq other scope rho j <==>
                   T.truth_at s bc eq other scope rho e)

val lemma_checked (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope)
                  (kind:U.rule) (concl:U.judgment) (js:list U.judgment) (target:expr)
  : Lemma (requires U.well_formed concl /\ U.judgments_wf js /\
                    U.proposition concl == Some target /\ SH.valid scope target /\
                    valid_premises scope js /\ SC.judgments_hold s bc eq other scope rho js /\
                    MP.step kind concl js)
          (ensures SC.judgment_holds s bc eq other scope rho concl)

val lemma_checked_fact (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (check_step:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                       (check_theory:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                       (check_binder:list SK.definition -> list U.judgment -> U.binder_certificate ->
                                     U.judgment -> Tot bool)
                       (skolems:list SK.definition) (strict:bool)
                       (assertions:list U.judgment) (contains:U.judgment -> bool)
                       (node:U.proof_node) (fact:U.checked_fact) (target:expr)
  : Lemma (requires (node.U.kind == U.ModusPonens \/ node.U.kind == U.ObservationalMP) /\
                    U.proposition node.U.conclusion == Some target /\ SH.valid scope target /\
                    valid_premises scope (U.premise_judgments node.U.premises) /\
                    SC.facts_hold s bc eq other scope rho node.U.premises /\
                    (check_step node.U.kind node.U.conclusion (U.premise_judgments node.U.premises) ==>
                     MP.step node.U.kind node.U.conclusion (U.premise_judgments node.U.premises)) /\
                    Node.check_node_with_membership check_step check_theory check_binder
                      skolems strict assertions contains node == Some (fact, 0))
          (ensures fact.U.conclusion == node.U.conclusion /\
                   fact.U.hypotheses == U.premise_hypotheses node.U.premises /\
                   SC.fact_holds s bc eq other scope rho fact)
