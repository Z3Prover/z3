module Z3.Proof.BinderReplay

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module U = Z3.Proof.Syntax
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module RL = Z3.Arith.Real.Semantics
module NR = Z3.Quantifier.NnfReplay
module BS = Z3.Proof.BinderScopeSoundness

val replay (real:bool) (assertions:list expr) (c:U.binder_certificate)
           (concl:U.judgment) : NR.verdict

val lemma_replay (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
  (real:bool) (assertions:list expr) (c:U.binder_certificate) (concl:U.judgment)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\ replay real assertions c concl == NR.Replayed)
          (ensures BS.binder_judgment_scoped [] concl /\
                   NR.holds_at s bc eq other [] (T.empty_environment (S.signature s)) concl)
