module Z3.Proof.BasicRewrite

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module Distinct = Z3.Proof.Distinct
module Values = Z3.Bool.Semantics
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core

(* None is unknown, not an assertion that the sort is infinite. *)
let finite_domain_size (s:sort) : option nat =
  if s = bool_sort then Some 2
  else match s with
  | SortApp (BvSymbol w) [] -> if w > 0 && w <= 4096 then Some (pow2 w) else None
  | _ -> None

let rec distinct_arguments (s:sort) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> true
  | x :: rest -> sort_eq (get_sort x) s && distinct_arguments s rest

let distinct_parts (e:expr) : option (sort & list expr) =
  match e with
  | App f args ->
    let s = match args with [] -> bool_sort | x :: _ -> get_sort x in
    if f = Distinct.distinct_decl s (L.length args) && distinct_arguments s args
    then Some (s, args) else None
  | _ -> None

let distinct_rewrite (e:expr) : option expr =
  match distinct_parts e with
  | Some (s, args) ->
    (match finite_domain_size s with
     | Some size ->
       if L.length args <= 1 then Some R.true_expr
       else if L.length args > size then Some R.false_expr else None
     | None -> None)
  | None -> None

let equality_rewrite (e:expr) : option expr =
  match e with
  | App f [a; b] ->
    if a = b && f = R.eq_decl (get_sort a) then Some R.true_expr else None
  | _ -> None

let ite_rewrite (e:expr) : option expr =
  match e with
  | App f [c; a; b] ->
    if f = T.ite_decl (get_sort a) && get_sort c = bool_sort && get_sort a = get_sort b
    then if c = R.true_expr then Some a else if c = R.false_expr then Some b
         else if a = b then Some a else None
    else None
  | _ -> None

let rewrite (e:expr) : option expr =
  match distinct_rewrite e with
  | Some result -> Some result
  | None -> (match equality_rewrite e with Some result -> Some result | None -> ite_rewrite e)

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b)) then false
  else D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
       (rewrite a = Some b || rewrite b = Some a)

let rec domain_values (rank:expr -> GTot int) (args:list expr)
  : GTot (list int) (decreases args) =
  match args with [] -> [] | e :: rest -> rank e :: domain_values rank rest

(* Ranks encode finite-sort values; DISTINCT retains recursive pairwise
   semantics. New cardinalities require a sound encoding, not a rewrite axiom. *)
let finite_domain_model (rank:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  truth R.true_expr /\ not (truth R.false_expr) /\
  (forall (e:expr) (size:nat).
    D.scoped [] e /\ finite_domain_size (get_sort e) == Some size ==>
    0 <= rank e /\ rank e < size) /\
  (forall (e:expr) (s:sort) (args:list expr) (size:nat).
    D.scoped [] e /\ distinct_parts e == Some (s, args) /\
    finite_domain_size s == Some size ==>
    truth e == Values.all_distinct (domain_values rank args))

val lemma_distinct_rewrite (rank:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires finite_domain_model rank truth /\ D.scoped [] e /\
                    distinct_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (rank:expr -> GTot int) (e result:expr)
  : Lemma (requires D.scoped [] e /\ rewrite e == Some result /\
                    finite_domain_model rank (T.truth s bc eq other))
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   T.evaluate s bc eq other e == T.evaluate s bc eq other result)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (rank:expr -> GTot int) (a b:expr)
  : Lemma (requires check a b /\ finite_domain_model rank (T.truth s bc eq other))
          (ensures T.evaluate s bc eq other a == T.evaluate s bc eq other b)
