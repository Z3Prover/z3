module Z3.Arith.Real.DivisionClause

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module DT = Z3.Datatype.Soundness
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value
module RL = Z3.Arith.Real.Semantics

let guarded (guard body:expr) : bool =
  match guard, body with
  | App eg [App z []; d], App eb [x; App mul [d'; App div [x'; d'']]] ->
    eg = R.eq_decl A.real_s && eb = R.eq_decl A.real_s &&
    RL.classify z = RL.Numeral 0 1 &&
    RL.classify mul = RL.Calculate A.Mul && RL.classify div = RL.Divide &&
    d = d' && d = d'' && x = x'
  | _, _ -> false

let check (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [guard; body] -> guarded guard body || guarded body guard
  | _ -> false

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
  (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
  (reals:RL.carrier base) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    Z3.Ast.Scope.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    check conclusion)
          (ensures T.truth s bc model other conclusion)
