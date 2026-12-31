module Z3.Quantifier.BooleanRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness

let negated (negative:bool) (x:expr) =
  if negative then R.mk_not_expr x else x

let combined (negative:bool) (x y:expr) =
  if negative then R.mk_not_expr (App (R.or_decl [x; y]) [x; y])
  else App (R.and_decl [x; y]) [x; y]

let distributed (negative:bool) (bs:list sort) (x y:expr) =
  let left = Quantifier Forall_k bs bool_sort (negated negative x) in
  let right = Quantifier Forall_k bs bool_sort (negated negative y) in
  App (R.and_decl [left; right]) [left; right]

let parts (negative:bool) (a:expr) : option (list sort & expr & expr) =
  match a with
  | Quantifier Forall_k bs s body ->
    if s <> bool_sort then None
    else if negative then
      (match body with
       | App n [App f [x; y]] ->
         if n = R.not_decl && f = R.or_decl [x; y] then Some (bs, x, y) else None
       | _ -> None)
    else
      (match body with
       | App f [x; y] -> if f = R.and_decl [x; y] then Some (bs, x, y) else None
       | _ -> None)
  | _ -> None

let distribution (negative:bool) (a b:expr) =
  match parts negative a with
  | Some (bs, x, y) ->
    bs <> [] && FStar.List.Tot.length bs <= 8 &&
    get_sort x = bool_sort && get_sort y = bool_sort &&
    b = distributed negative bs x y
  | None -> false

let false_forall (a b:expr) =
  match a with
  | Quantifier Forall_k [t] s (App f [Var n u; p]) ->
    t = bool_sort && s = bool_sort && n = 0 && u = bool_sort &&
    f = R.and_decl [Var n u; p] && D.scoped [] p &&
    b = R.false_expr
  | _ -> false

let directed (a b:expr) =
  distribution false a b || distribution true a b || false_forall a b

let check (a b:expr) =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && (directed a b || directed b a)

val lemma_not_shape (scope:list sort) (x:expr)
  : Lemma (requires D.scoped scope x /\ get_sort x == bool_sort)
          (ensures D.scoped scope (R.mk_not_expr x) /\
                   get_sort (R.mk_not_expr x) == bool_sort /\
                   T.classify R.not_decl == T.Negation)

val lemma_binary_shape (scope:list sort) (x y:expr)
  : Lemma (requires D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures D.scoped_args scope [x; y] /\ sorts_match [x; y] [bool_sort; bool_sort] /\
                   D.scoped scope (App (R.and_decl [x; y]) [x; y]) /\
                   D.scoped scope (App (R.or_decl [x; y]) [x; y]) /\
                   T.classify (R.and_decl [x; y]) == T.Nary Z3.Bool.TruthTable.And /\
                   T.classify (R.or_decl [x; y]) == T.Nary Z3.Bool.TruthTable.Or)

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
