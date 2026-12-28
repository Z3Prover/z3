module Z3.Quantifier.NativeRewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module N = Z3.Quantifier.NnfReplay
module Boolean = Z3.Quantifier.BooleanRewrite
module Der = Z3.Quantifier.DerRewrite
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness

let lemma_directed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped [] a /\ D.scoped [] b /\ directed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  if N.unused_eliminated a b then (
    N.lemma_unused_eliminated_at s bc model other [] rho a b;
    N.lemma_same_at s bc model other [] rho a b
  ) else if N.pull_ok a b then (
    N.lemma_pull_ok_at s bc model other [] rho a b;
    N.lemma_same_at s bc model other [] rho a b
  ) else if Boolean.directed a b then Boolean.lemma_directed s bc model other a b
  else Der.lemma_directed s bc model other a b

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if directed a b then lemma_directed s bc model other a b
  else lemma_directed s bc model other b a
