module Z3.Quantifier.ExistentialDer

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module E = Z3.Quantifier.SkolemSoundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause

let witness (t:sort) (a b:expr) : option expr =
  match a, b with
  | Var n s, term ->
    if n = 0 && s = t && get_sort term = t && D.scoped [] term then Some term else None
  | term, Var n s ->
    if n = 0 && s = t && get_sort term = t && D.scoped [] term then Some term else None
  | _, _ -> None

let check (q e:expr) : bool =
  e = R.true_expr &&
  (match q with
   | Quantifier Exists_k [t] s (App f [a; b]) ->
     s = bool_sort && f = R.eq_decl t && Some? (witness t a b)
   | _ -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (q e:expr)
  : Lemma (requires E.exists_model s bc other /\ D.scoped [] q /\ D.scoped [] e /\ check q e)
          (ensures T.evaluate s bc eq other q == T.evaluate s bc eq other e)
