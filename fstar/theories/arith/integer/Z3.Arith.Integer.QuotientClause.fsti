module Z3.Arith.Integer.QuotientClause

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let guarded (high low result:expr) : bool =
  match high, low, result with
  | App _ [x; d], App n [App g [x'; z]], App eq [z'; App div [x''; d']] ->
    A.comparison high = Some (A.Ge, x, d) && get_sort x = A.int_s &&
    T.classify n = T.Negation &&
    A.comparison (App g [x'; z]) = Some (A.Ge, x', z) &&
    AR.int_numeral 0 z && AR.int_numeral 0 z' &&
    eq = R.eq_decl A.int_s && DV.classify div = DV.Quotient &&
    x = x' && x = x'' && d = d'
  | _, _, _ -> false

let check (conclusion:expr) : bool =
  match conclusion with
  | App f [high; low; result] ->
    T.classify f = T.Nary B.Or && guarded high low result
  | _ -> false

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (conclusion:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    check conclusion)
          (ensures T.truth s bc model other conclusion)
