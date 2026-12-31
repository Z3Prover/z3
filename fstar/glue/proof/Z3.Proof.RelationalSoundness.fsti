module Z3.Proof.RelationalSoundness

open Z3.Ast.Syntax
module U = Z3.Proof.Syntax
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Reach = Z3.Util.RelationalReachability
module Cong = Z3.Proof.CongruenceSyntax
module Rule = Z3.Proof.RelationalRule
module L = FStar.List.Tot
module Node = Z3.Proof.Node
module SK = Z3.Quantifier.Skolem
module H = Z3.Proof.Hypotheses
module CS = Z3.Proof.ClausalSemantics

let related (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
            (scope:list sort) (rho:V.environment base (S.signature s) scope)
            (a b:expr) : prop =
  a == b \/
  (D.scoped scope a /\ D.scoped scope b /\
   T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b)

let judgment_holds (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (j:U.judgment) : prop =
  match j with
  | U.Holds e -> T.truth_at s bc eq other scope rho e
  | U.Equal a b ->
    if D.scoped scope a && D.scoped scope b then
      T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b
    else False
  | U.Observational a b ->
    if D.scoped scope a && D.scoped scope b then
      T.observations_agree_at s bc eq other scope rho a b
    else False

let judgments_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (js:list U.judgment) : Tot prop =
  H.judgments_hold (judgment_holds s bc eq other scope rho) js

let fact_holds (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (scope:list sort) (rho:V.environment base (S.signature s) scope)
               (p:U.checked_fact) : prop =
  H.fact_holds (T.truth_at s bc eq other scope rho)
               (judgment_holds s bc eq other scope rho) p

let facts_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                (ps:list U.checked_fact) : Tot prop =
  H.facts_hold (T.truth_at s bc eq other scope rho)
               (judgment_holds s bc eq other scope rho) ps

val lemma_edge (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (scope:list sort) (rho:V.environment base (S.signature s) scope)
               (r:U.relation) (j:U.judgment) (a b:expr)
  : Lemma (requires judgment_holds s bc eq other scope rho j /\ U.edge r j == Some (a, b))
          (ensures related s bc eq other scope rho a b)

val lemma_edges (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (r:U.relation) (js:list U.judgment)
  : Lemma (requires judgments_hold s bc eq other scope rho js)
          (ensures Reach.edges_hold (related s bc eq other scope rho) r js)


val lemma_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\
                    Reach.arguments_related (related s bc eq other scope rho) xs ys)
          (ensures T.evaluate_arguments_at s bc eq other scope rho xs ss ==
                   T.evaluate_arguments_at s bc eq other scope rho ys ss)


val lemma_congruence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (r:U.relation) (f:func_decl) (xs ys:list expr) (js:list U.judgment)
  : Lemma (requires D.scoped scope (App f xs) /\ D.scoped scope (App f ys) /\
                    judgments_hold s bc eq other scope rho js /\
                    U.fast_arguments_match r xs ys js)
          (ensures T.evaluate_at s bc eq other scope rho (App f xs) ==
                   T.evaluate_at s bc eq other scope rho (App f ys))

val lemma_checked_congruence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (r:U.relation) (a b:expr) (js:list U.judgment)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    judgments_hold s bc eq other scope rho js /\ Cong.step r a b js)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)

val lemma_relation_laws (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : Lemma (Reach.symmetric (related s bc eq other scope rho) /\
           Reach.transitive (related s bc eq other scope rho))

val lemma_relational_judgment (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (r:U.relation) (j:U.judgment) (a b:expr)
  : Lemma (requires judgment_holds s bc eq other scope rho j /\ U.relational j == Some (r, a, b))
          (ensures related s bc eq other scope rho a b)

val lemma_checked_step (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (kind:U.rule) (r:U.relation) (a b:expr) (js:list U.judgment)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    judgments_hold s bc eq other scope rho js /\ Rule.step kind r a b js)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)

val lemma_checked_judgment (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (kind:U.rule) (concl:U.judgment) (js:list U.judgment)
  : Lemma (requires U.well_formed concl /\ judgments_hold s bc eq other scope rho js /\
                    (match U.relational concl with
                     | Some (r, a, b) ->
                       D.scoped scope a /\ D.scoped scope b /\ Rule.step kind r a b js
                     | None -> False))
          (ensures judgment_holds s bc eq other scope rho concl)

val lemma_checked_node (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (check_step:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                       (check_theory:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                       (check_binder:list SK.definition -> list U.judgment -> U.binder_certificate ->
                                     U.judgment -> Tot bool)
                       (skolems:list SK.definition) (strict:bool)
                       (assertions:list U.judgment) (contains:U.judgment -> bool) (node:U.proof_node)
  : Lemma (requires Rule.core_rule node.U.kind /\
                    judgments_hold s bc eq other scope rho (U.premise_judgments node.U.premises) /\
                    (match U.relational node.U.conclusion with
                     | Some (r, a, b) ->
                       D.scoped scope a /\ D.scoped scope b /\
                       (check_step node.U.kind node.U.conclusion (U.premise_judgments node.U.premises) ==>
                        Rule.step node.U.kind r a b (U.premise_judgments node.U.premises))
                     | None -> False) /\
                    Some? (Node.check_node_with_membership check_step check_theory check_binder
                             skolems strict assertions contains node))
          (ensures judgment_holds s bc eq other scope rho node.U.conclusion)

val lemma_checked_fact_node (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (scope:list sort) (rho:V.environment base (S.signature s) scope)
                            (check_step:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                            (check_theory:U.rule -> U.judgment -> list U.judgment -> Tot bool)
                            (check_binder:list SK.definition -> list U.judgment -> U.binder_certificate ->
                                          U.judgment -> Tot bool)
                            (skolems:list SK.definition) (strict:bool)
                            (assertions:list U.judgment) (contains:U.judgment -> bool)
                            (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires Rule.core_rule node.U.kind /\
                    facts_hold s bc eq other scope rho node.U.premises /\
                    (match U.relational node.U.conclusion with
                     | Some (r, a, b) ->
                       D.scoped scope a /\ D.scoped scope b /\
                       (check_step node.U.kind node.U.conclusion (U.premise_judgments node.U.premises) ==>
                        Rule.step node.U.kind r a b (U.premise_judgments node.U.premises))
                     | None -> False) /\
                    Node.check_node_with_membership check_step check_theory check_binder
                      skolems strict assertions contains node == Some (fact, 0))
          (ensures fact.U.conclusion == node.U.conclusion /\
                   fact.U.hypotheses == U.premise_hypotheses node.U.premises /\
                   fact_holds s bc eq other scope rho fact)
