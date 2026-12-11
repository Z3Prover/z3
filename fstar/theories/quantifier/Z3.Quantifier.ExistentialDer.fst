module Z3.Quantifier.ExistentialDer

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module N = Z3.Quantifier.NnfReplay
module C = Z3.Ast.Operators

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (q e:expr)
  : Lemma (requires E.exists_model s bc other /\ D.scoped [] q /\ D.scoped [] e /\ check q e)
          (ensures T.evaluate s bc eq other q == T.evaluate s bc eq other e) =
  match q with
  | Quantifier Exists_k [t] _ (App _ [a; b]) ->
    let term = Some?.v (witness t a b) in
    let sigma = S.signature s in
    let rho = T.empty_environment sigma in
    let value = T.evaluate s bc eq other term in
    let vs : V.arguments base sigma [t] = [value] in
    let extended = V.extend sigma [] [t] vs rho in
    Q.lemma_closed_values sigma (T.interpretation s bc eq other) rho [term];
    N.lemma_exists_truth s bc eq other [] rho [t] (R.mk_eq_expr a b);
    T.lemma_equality_at s bc eq other [t] extended a b;
    T.lemma_evaluate_core_at s bc eq other [] rho C.true_decl [];
    N.lemma_same_truth s bc eq other [] rho q e;
    N.lemma_same_at s bc eq other [] rho q e
  | _ -> ()
