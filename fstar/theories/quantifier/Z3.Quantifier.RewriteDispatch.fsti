module Z3.Quantifier.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module B = Z3.Bool.TruthTable
module BR = Z3.Bool.Rewrite
module R = Z3.Proof.Clause
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module N = Z3.Quantifier.NnfReplay
module LS = Z3.Lambda.Syntax
module K = Z3.Semantics.Lambda
module A = Z3.Arith.Linear.Syntax

let scalar_sort (s:sort) : bool =
  s = bool_sort || s = A.int_s || (match s with BaseSort _ -> true | _ -> false)

let supported_beta (bound:list sort) (element:sort) : bool =
  bound = [A.int_s] && element = bool_sort

let allowed_sort (s:sort) : bool =
  scalar_sort s || s = ArraySort [A.int_s] bool_sort

let rec allowed_sorts (ss:list sort) : Tot bool (decreases ss) =
  match ss with [] -> true | s :: rest -> allowed_sort s && allowed_sorts rest

let rec spend (fuel:nat) (e:expr) : Tot (option nat) (decreases e) =
  if fuel = 0 then None
  else match e with
  | Var _ s -> if allowed_sort s then Some (fuel - 1) else None
  | App f xs ->
    if N.length_within 16 f.domain && N.length_within 16 f.int_params &&
       allowed_sort f.range && allowed_sorts f.domain
    then spend_args (fuel - 1) xs else None
  | Quantifier _ bs s body ->
    if N.length_within 16 bs && allowed_sorts bs && allowed_sort s
    then spend (fuel - 1) body else None

and spend_args (fuel:nat) (xs:list expr) : Tot (option nat) (decreases xs) =
  match xs with
  | [] -> Some fuel
  | x :: rest ->
    (match spend fuel x with Some remaining -> spend_args remaining rest | None -> None)

let within (fuel:nat) (e:expr) : bool = Some? (spend fuel e)

let and_of (xs:list expr) : expr =
  match xs with
  | [] -> R.true_expr
  | [x] -> x
  | _ -> App (BR.connective_decl BR.Conjunction xs) xs

let join (k:quantifier_kind) (xs:list expr) : expr =
  if k = Exists_k then and_of xs else N.or_of xs

let defining (k:quantifier_kind) (n:nat) (lit:expr) : option (nat & expr) =
  N.diseq_def n (if k = Exists_k then R.mk_not_expr lit else lit)

let rec first_definition (k:quantifier_kind) (n:nat) (xs:list expr) (offset:nat)
  : Tot (option (nat & nat & expr)) (decreases xs) =
  match xs with
  | [] -> None
  | x :: rest ->
    (match defining k n x with
     | Some (j, t) -> Some (offset, j, t)
     | None -> first_definition k n rest (offset + 1))

let der (e:expr) : option expr =
  match e with
  | Quantifier k bs s (App f xs) ->
    if s = bool_sort &&
       ((k = Exists_k && T.classify f = T.Nary B.And) ||
        (k = Forall_k && T.classify f = T.Nary B.Or)) then
      (match (if k = Forall_k then N.first_def (L.length bs) xs 0
              else first_definition k (L.length bs) xs 0) with
       | Some (i, j, t) ->
         (match N.subst_var j t 0 (join k (N.remove_at i xs)) with
          | Some body ->
            let result = Quantifier k bs bool_sort body in
            if k = Forall_k && not (N.der_step e result) then None else Some result
          | None -> None)
       | None -> None)
    else None
  | _ -> None

let binary (op:B.nary_op) (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] -> if T.classify f = T.Nary op then Some (a, b) else None
  | _ -> None

let distributed_body (k:quantifier_kind) (body:expr) : option (expr & expr) =
  let op = if k = Forall_k then B.And else B.Or in
  match binary op body with
  | Some pair -> Some pair
  | None ->
    (match body with
     | App f [inner] ->
       if T.classify f = T.Negation then
         (match binary (if k = Forall_k then B.Or else B.And) inner with
          | Some (a, b) -> Some (R.mk_not_expr a, R.mk_not_expr b)
          | None -> None)
       else None
     | _ -> None)

let distribute (e:expr) : option expr =
  match e with
  | Quantifier k bs s body ->
    if (k = Forall_k || k = Exists_k) && s = bool_sort then
      (match distributed_body k body with
       | Some (a, b) ->
         let left = Quantifier k bs bool_sort a in
         let right = Quantifier k bs bool_sort b in
         Some (if k = Forall_k then and_of [left; right] else N.or_of [left; right])
       | None -> None)
    else None
  | _ -> None

let boolean_literal (e:expr) : option bool =
  if e = Var 0 bool_sort then Some true
  else if e = R.mk_not_expr (Var 0 bool_sort) then Some false
  else None

let absorbing (e:expr) : option (bool & bool) =
  match e with
  | Quantifier k [s] t body ->
    if s = bool_sort && t = bool_sort && (k = Forall_k || k = Exists_k) then
      (match binary (if k = Forall_k then B.And else B.Or) body with
       | Some (a, b) ->
         let result = k = Exists_k in
         (match boolean_literal a with
          | Some positive -> Some (result, (if positive then result else not result))
          | None ->
            (match boolean_literal b with
             | Some positive -> Some (result, (if positive then result else not result))
             | None -> None))
       | None -> None)
    else None
  | _ -> None

let beta (e:expr) : option expr =
  match e with
  | App _ (Quantifier Lambda_k bs _ body :: _) ->
    if supported_beta bs (get_sort body) then LS.beta e else None
  | _ -> None

let flatten (e:expr) : option expr =
  match e with
  | Quantifier Forall_k bs t (Quantifier Forall_k cs u body) ->
    if t = bool_sort && u = bool_sort && get_sort body = bool_sort
    then Some (Quantifier Forall_k (bs @ cs) bool_sort body)
    else None
  | _ -> None

let candidate (e:expr) : option expr =
  match N.eliminated e with
  | Some r -> Some r
  | None ->
    (match beta e with
     | Some r -> Some r
     | None ->
       (match flatten e with
        | Some r -> Some r
        | None ->
          (match absorbing e with
           | Some (b, _) -> Some (if b then R.true_expr else R.false_expr)
           | None ->
             (match der e with Some r -> Some r | None -> distribute e))))

let step (e:expr) : option expr =
  match candidate e with
  | Some r -> if within 512 r && D.scoped [] r && get_sort r = bool_sort then Some r else None
  | None -> None

let rec normalize (fuel:nat) (e:expr) : Tot expr (decreases fuel) =
  if fuel = 0 then e
  else match step e with Some r -> normalize (fuel - 1) r | None -> e

let check (a b:expr) : bool =
  match spend 256 a with
  | Some remaining ->
    if within remaining b && D.scoped [] a && D.scoped [] b &&
       get_sort a = bool_sort && get_sort b = bool_sort
    then normalize 8 a = normalize 8 b
    else false
  | None -> false

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                (other:V.interpretation base (S.signature s))
                (rho:V.environment base (S.signature s) [])
                (a b:expr)
  : Lemma (requires
      Q.forall_model s bc other /\ E.exists_model s bc other /\
      K.select_model (S.signature s) supported_beta (T.interpretation s bc eq other) /\
      check a b)
    (ensures T.evaluate_at s bc eq other [] rho a == T.evaluate_at s bc eq other [] rho b)
