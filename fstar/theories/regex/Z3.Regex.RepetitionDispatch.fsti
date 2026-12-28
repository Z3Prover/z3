module Z3.Regex.RepetitionDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module L = Z3.Regex.LoopDispatch
module P = Z3.Regex.RepetitionLaws
module R = Z3.Regex.Semantics
module C = Z3.Seq.ScalarDispatch
module M = Z3.Regex.MembershipDispatch
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let fits (n:nat) = n <= 4294967295
type repetition = { body:expr; lower:nat; upper:option nat; looped:bool }
let piece (e:expr) : option repetition =
  match L.view e with
  | L.Bounded x lo hi ->
    if lo <= hi && fits hi then Some { body=x; lower=lo; upper=Some hi; looped=true }
    else None
  | L.Unbounded x lo ->
    if fits lo then Some { body=x; lower=lo; upper=None; looped=true } else None
  | _ ->
    (match S.view e with
     | S.Star x -> Some { body=x; lower=0; upper=None; looped=false }
     | _ -> Some { body=e; lower=1; upper=Some 1; looped=false })
let build (x:expr) (lo:nat) (hi:option nat) =
  match hi with Some n -> L.bounded x lo n | None -> L.unbounded x lo
let upper_fits (hi:option nat) = match hi with Some n -> fits n | None -> true
let plus_base (e:expr) : option expr =
  match S.view e with
  | S.Plus x -> Some x
  | S.Concat x y -> if S.view y = S.Star x then Some x else None
  | _ -> None
let rewrite_regex (e:expr) : option expr =
  match S.view e with
  | S.Concat x y ->
    (match piece x, piece y with
     | Some a, Some b ->
       let hi = P.upper_sum a.upper b.upper in
       if a.body = b.body && (a.looped || b.looped) &&
          fits (a.lower + b.lower) && upper_fits hi then
         Some (build a.body (a.lower + b.lower) hi) else None
     | _, _ -> None)
  | _ ->
    (match L.view e with
     | L.Bounded x lo hi ->
       if lo > 0 && lo <= hi && fits hi then
         (match plus_base x with Some b -> Some (L.unbounded b lo) | _ -> None)
       else None
     | L.Unbounded x outer ->
       (match L.view x with
        | L.Unbounded b inner ->
          if outer > 0 && fits outer && fits inner && fits (inner * outer) then
            Some (L.unbounded b (inner * outer)) else None
        | _ -> None)
     | _ -> None)
let equality_view (e:expr) =
  match e with
  | App _ [x; y] ->
    if S.regex_sort (get_sort x) && get_sort x = get_sort y &&
       e = C.equal x y then Some (x, y) else None
  | _ -> None
let is_empty (x:expr) = C.equal x (S.empty_expr (get_sort x))
let rewrite_empty (e:expr) : option expr =
  match L.view e with
  | L.Bounded x lo hi ->
    if lo <= hi && fits hi then
      Some (if lo = 0 then C.truth false else is_empty x) else None
  | L.Unbounded x lo ->
    if fits lo then Some (if lo = 0 then C.truth false else is_empty x) else None
  | _ -> None
let rewrite_boolean (e:expr) : option expr =
  match equality_view e with
  | Some (x, y) ->
    if S.view y = S.Empty then rewrite_empty x
    else if S.view x = S.Empty then rewrite_empty y else None
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if get_sort x = bool_sort then
     rewrite_boolean x = Some y || rewrite_boolean y = Some x
   else S.regex_sort (get_sort x) &&
     (rewrite_regex x = Some y || rewrite_regex y = Some x))
let boolean_meaning (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e:expr) : GTot prop =
  match equality_view e with
  | Some (x, y) -> R.equiv (language x) (language y)
  | _ -> (match M.view e with M.Constant b -> b | _ -> boolean e)
let model (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) : GTot prop =
  L.model language /\
  (forall e. boolean e == true <==> boolean_meaning language boolean e)

val lemma_rewrite_regex (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model language boolean /\ S.regex_sort (get_sort e) /\
      rewrite_regex e == Some out)
    (ensures R.equiv (language e) (language out))
val lemma_rewrite_boolean (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model language boolean /\ rewrite_boolean e == Some out)
    (ensures boolean e == boolean out)
val lemma_check_values (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model language boolean /\ check x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (S.regex_sort (get_sort x) ==> R.equiv (language x) (language y)))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (regex_project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\ model language boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall e. D.scoped [] e /\ S.regex_sort (get_sort e) ==>
        R.equiv (language e) (S.typed_language sigma i rho regex_project e)) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (regex_project s u) (regex_project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
