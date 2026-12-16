module Z3.Regex.GroundDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let character (e:expr) : option int =
  match e with
  | App d [] ->
    (match d.int_params with
     | [n] -> if G.valid_character n && e = G.character n then Some n else None
     | _ -> None)
  | _ -> None
let rec characters (es:list expr) : Tot (option (list int)) =
  match es with
  | [] -> Some []
  | e::rest ->
    (match character e, characters rest with
     | Some n, Some ns -> Some (n::ns)
     | _, _ -> None)
let ground (e:expr) =
  if get_sort e <> G.string_sort then None else
  match G.evaluate 16 e with
  | Some es -> if L.length es <= 32 then characters es else None
  | _ -> None
let range_view (e:expr) : option (expr & expr) =
  match e with
  | App _ [lo; hi] ->
    if get_sort lo = G.string_sort && get_sort hi = G.string_sort &&
       e = H.range_expr lo hi then Some (lo, hi) else None
  | _ -> None
let range_test (lo hi:list int) (c:int) =
  match lo, hi with [l], [h] -> l <= c && c <= h | _, _ -> false
let range_match (lo hi w:list int) =
  match w with [c] -> range_test lo hi c | _ -> false
let disjoin (x y:option bool) =
  if x = Some true || y = Some true then Some true
  else if x = Some false && y = Some false then Some false else None
let conjoin (x y:option bool) =
  if x = Some false || y = Some false then Some false
  else if x = Some true && y = Some true then Some true else None
let negate (x:option bool) =
  match x with Some b -> Some (not b) | _ -> None

let rec decide (fuel:nat) (r:expr) (w:list int)
  : Tot (option bool) (decreases %[fuel; 0; 0]) =
  if fuel = 0 then None else
  match S.view r with
  | S.Empty -> Some false
  | S.Full -> Some true
  | S.Epsilon -> Some (w = [])
  | S.Union x y -> disjoin (decide (fuel-1) x w) (decide (fuel-1) y w)
  | S.Inter x y -> conjoin (decide (fuel-1) x w) (decide (fuel-1) y w)
  | S.Diff x y -> conjoin (decide (fuel-1) x w) (negate (decide (fuel-1) y w))
  | S.Complement x -> negate (decide (fuel-1) x w)
  | S.Concat x y -> if split (fuel-1) x y [] w then Some true else None
  | S.Star x ->
    if w = [] then Some true
    else if split (fuel-1) x r [] w then Some true else None
  | _ ->
    (match M.singleton r with
     | Some e -> (match ground e with Some xs -> Some (w = xs) | _ -> None)
     | _ ->
       match H.view r with
       | H.AllChar -> Some (L.length w = 1)
       | _ ->
         (match range_view r with
          | Some (lo, hi) ->
            (match ground lo, ground hi with
             | Some ls, Some hs -> Some (range_match ls hs w)
             | _, _ -> None)
          | _ ->
            (match K.view r with
             | K.Bounded x lo hi ->
               if lo > hi || hi > 8 then None
               else if Some? (loop (fuel-1) x lo (hi-lo) w) then Some true else None
             | _ -> None)))
and split (fuel:nat) (x y:expr) (prefix suffix:list int)
  : Tot bool (decreases %[fuel; 2; L.length suffix]) =
  let found = if decide fuel x prefix = Some true then decide fuel y suffix = Some true else false in
  if found then true
  else match suffix with
    | [] -> false
    | h::rest -> split fuel x y (Q.concat prefix [h]) rest
and power (fuel:nat) (x:expr) (n:nat) (w:list int)
  : Tot bool (decreases %[fuel; 1; 0]) =
  if n = 0 then w = []
  else if fuel = 0 then false
  else split_power (fuel-1) x (n-1) [] w
and split_power (fuel:nat) (x:expr) (n:nat) (prefix suffix:list int)
  : Tot bool (decreases %[fuel; 2; L.length suffix]) =
  let found = if decide fuel x prefix = Some true then power fuel x n suffix else false in
  if found then true
  else match suffix with
    | [] -> false
    | h::rest -> split_power fuel x n (Q.concat prefix [h]) rest
and loop (fuel:nat) (x:expr) (lo remaining:nat) (w:list int)
  : Tot (option nat) (decreases %[fuel; 3; remaining]) =
  if power fuel x lo w then Some lo
  else if remaining > 0 then loop fuel x (lo+1) (remaining-1) w else None

let rewrite_range (e:expr) =
  match range_view e with
  | Some (lo, hi) ->
    (match ground lo, ground hi with
     | Some [l], Some [h] ->
       if l > h then Some (S.empty_expr (get_sort e))
       else if l = h then Some (M.to_re lo) else None
     | Some _, Some _ -> Some (S.empty_expr (get_sort e))
     | _, _ -> None)
  | _ -> None
let rec flat (fuel:nat) (r:expr) : Tot bool (decreases fuel) =
  if fuel = 0 then false else
  match S.view r with
  | S.Concat _ _ | S.Star _ -> false
  | S.Union x y | S.Inter x y | S.Diff x y -> flat (fuel-1) x && flat (fuel-1) y
  | S.Complement x -> flat (fuel-1) x
  | _ -> not (K.Bounded? (K.view r))
let opaque_atom (r:expr) =
  match r with App d [] -> d.interp = None && d.domain = [] && d.int_params = [] | _ -> false
let atomic_width (r:expr) =
  match M.singleton r with
  | Some e ->
    (match ground e with Some w -> if w = [] then None else Some (L.length w) | _ -> None)
  | _ -> if H.view r = H.AllChar || Some? (range_view r) then Some 1 else None
let repetition_width (r:expr) =
  match S.view r with
  | S.Union x y ->
    if opaque_atom x then atomic_width y
    else if opaque_atom y then atomic_width x else None
  | _ -> atomic_width r
(* Avoid nested split searches and ambiguous repetition lengths. *)
let safe (r:expr) (w:list int) =
  match S.view r with
  | S.Concat x y -> flat 8 x && flat 8 y
  | S.Star x -> w = [] || Some? (repetition_width x)
  | _ ->
    (match K.view r with
     | K.Bounded x lo hi -> (lo = 0 && hi = 0) || Some? (repetition_width x)
     | _ -> flat 8 r)
let membership (e:expr) =
  match M.view e with
  | M.Member x r ->
    (match ground x with Some w -> if safe r w then decide 16 r w else None | _ -> None)
  | _ -> None
let directed (x y:expr) =
  if get_sort x = bool_sort then
    (match membership x with Some b -> y = C.truth b | _ -> false)
  else get_sort x = H.string_regex_sort && rewrite_range x = Some y
let check (x y:expr) =
  if not (Some? (expression_budget 512 x)) || not (Some? (expression_budget 512 y)) then false
  else if not (D.scoped [] x) || not (D.scoped [] y) || get_sort x <> get_sort y then false
  else directed x y || directed y x

(* Range predicates, character values and existing primitive meanings only. *)
let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  H.model language boolean predicate /\ K.model language /\
  M.model word language boolean /\ G.model word element integer boolean /\
  (forall n. G.valid_character n ==> element (G.character n) == n) /\
  (forall e lo hi. range_view e == Some (lo, hi) ==>
    R.equiv (language e) (R.re_range (range_test (word lo) (word hi))))
let decided (language:expr -> GTot (R.lang int)) (r:expr) (w:list int) (b:bool) =
  (b == true <==> R.mem w (language r))

val lemma_ground (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (e:expr) (w:list int)
  : Lemma (requires model word language element integer boolean predicate /\ ground e == Some w)
          (ensures word e == w)
val lemma_decide (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (fuel:nat) (r:expr) (w:list int) (b:bool)
  : Lemma (requires model word language element integer boolean predicate /\ decide fuel r w == Some b)
          (ensures decided language r w b)
val lemma_range (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (e out:expr)
  : Lemma (requires model word language element integer boolean predicate /\ rewrite_range e == Some out)
          (ensures R.equiv (language e) (language out))
val lemma_check_values (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate /\ check x y)
          (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
            (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y)))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean predicate /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == H.string_regex_sort /\ R.equiv (project s u) (project s v) ==> u == v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
