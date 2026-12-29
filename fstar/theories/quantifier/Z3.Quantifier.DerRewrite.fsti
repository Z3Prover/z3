module Z3.Quantifier.DerRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module SB = Z3.Ast.Substitution
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness

let single_body (kind:quantifier_kind) (t:sort) (term p:expr) =
  let equality = R.mk_eq_expr (Var 0 t) term in
  if kind = Exists_k then App (R.and_decl [equality; p]) [equality; p]
  else
    let inequality = R.mk_not_expr equality in
    App (R.or_decl [inequality; p]) [inequality; p]

let single (kind:quantifier_kind) (t:sort) (term p:expr) =
  Quantifier kind [t] bool_sort (single_body kind t term p)

let single_parts (a:expr) : option (quantifier_kind & sort & expr & expr) =
  match a with
  | Quantifier kind [t] s (App _ [definition; p]) ->
    if s <> bool_sort || (kind <> Exists_k && kind <> Forall_k) then None
    else
      let equality =
        if kind = Exists_k then Some definition
        else match definition with App n [e] -> if n = R.not_decl then Some e else None | _ -> None in
      (match equality with
       | Some (App f [Var n u; term]) ->
         if n = 0 && u = t && f = R.eq_decl t && D.scoped [] term &&
            get_sort term = t && get_sort p = bool_sort && a = single kind t term p
         then Some (kind, t, term, p) else None
       | _ -> None)
  | _ -> None

let single_check (a b:expr) =
  match single_parts a with
  | Some (_, _, term, p) -> SB.substitute [term] p = Some b
  | None -> false

let dependent_body (t u:sort) (f:func_decl) (term p:expr) =
  let first = R.mk_eq_expr (Var 1 u) (App f [Var 0 t]) in
  let second = R.mk_eq_expr (Var 0 t) term in
  App (R.and_decl [first; second; p]) [first; second; p]

let dependent (t u:sort) (f:func_decl) (term p:expr) =
  Quantifier Exists_k [u; t] bool_sort (dependent_body t u f term p)

let dependent_parts (a:expr) : option (sort & sort & func_decl & expr & expr) =
  match a with
  | Quantifier Exists_k [u; t] s (App _ [App _ [Var n v; App f [Var m w]]; App _ [Var k z; term]; p]) ->
    if s = bool_sort && n = 1 && v = u && m = 0 && w = t && k = 0 && z = t &&
       f.domain = [t] && f.range = u && get_sort term = t && get_sort p = bool_sort &&
       D.scoped [] term && a = dependent t u f term p
    then Some (t, u, f, term, p) else None
  | _ -> None

let dependent_check (a b:expr) =
  match dependent_parts a with
  | Some (_, _, f, term, p) -> SB.substitute [term; App f [term]] p = Some b
  | None -> false

let directed (a b:expr) = single_check a b || dependent_check a b

let check (a b:expr) =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && (directed a b || directed b a)

val lemma_directed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped [] a /\ D.scoped [] b /\ directed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
