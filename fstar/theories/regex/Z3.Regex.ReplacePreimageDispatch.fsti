module Z3.Regex.ReplacePreimageDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module N = Z3.Regex.ReplacePreimageLaws
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Regex.GroundDispatch
module A = Z3.Seq.ReplaceAllDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let range (lo hi:int) : option N.regex =
  if lo>hi then Some (N.Chars [])
  else if hi-lo<32 then Some (N.Chars (N.interval lo (hi-lo+1))) else None
let decode_range (a b:expr) : option N.regex =
  match G.ground a,G.ground b with
  | Some [lo],Some [hi] -> range lo hi
  | _,_ -> None
let rec decode (fuel:nat) (r:expr) : Tot (option N.regex) (decreases fuel) =
  if fuel=0 || get_sort r<>H.string_regex_sort then None else
  match S.view r with
  | S.Empty -> Some N.Zero
  | S.Epsilon -> Some N.Epsilon
  | S.Union x y | S.Concat x y ->
    (match decode (fuel-1) x,decode (fuel-1) y with
     | Some a,Some b -> Some (if S.view r=S.Union x y then N.join a b else N.Cat a b)
     | _,_ -> None)
  | S.Star x ->
    (match decode (fuel-1) x with Some a -> Some (N.Star a) | _ -> None)
  | _ ->
    (match M.singleton r with
     | Some x -> (match G.ground x with Some xs -> Some (N.literal xs) | _ -> None)
     | _ ->
       if H.view r=H.AllChar then Some N.Any else
       match G.range_view r with
       | Some (a,b) -> decode_range a b
       | _ ->
         match K.view r with
         | K.Bounded x lo hi ->
           (match decode (fuel-1) x with Some a -> Some (N.Loop a lo hi) | _ -> None)
         | _ -> None)

let subject (x:expr) (r:N.regex) =
  match A.view x with
  | Some (s,p,q) ->
    (match G.ground p,G.ground q with
     | Some [a],Some [b] -> if a<>b then s,N.inverse a b r else x,r
     | _,_ -> x,r)
  | _ -> x,r
let membership (e:expr) : option (expr & N.regex) =
  match M.view e with
  | M.Member x r ->
    (match decode 16 r with Some a -> Some (subject x a) | _ -> None)
  | M.Equal x y ->
    if get_sort x<>Z3.Seq.GroundDispatch.string_sort then None else
    (match G.ground y with Some ys -> Some (subject x (N.literal ys)) | _ -> None)
  | _ -> None
let predicates (x y:expr) =
  match membership x,membership y with
  | Some (a,r),Some (b,s) -> a=b && N.equivalent r s
  | Some (_,r),None -> y=C.truth false && N.equivalent r N.Zero
  | None,Some (_,r) -> x=C.truth false && N.equivalent r N.Zero
  | _,_ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=get_sort y &&
  (if get_sort x=bool_sort then predicates x y
   else if get_sort x=H.string_regex_sort then
     (match decode 16 x,decode 16 y with
      | Some a,Some b -> N.equivalent a b
      | _,_ -> false)
   else false)

let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  G.model word language element integer boolean predicate /\
  (forall e x p q. A.view e==Some (x,p,q) /\
    get_sort x==Z3.Seq.GroundDispatch.string_sort ==>
    word e==A.replace_all (word x) (word p) (word q))

val lemma_decode (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (fuel:nat) (r:expr) (out:N.regex)
  : Lemma (requires model word language element integer boolean predicate /\
                    decode fuel r==Some out)
          (ensures R.equiv (language r) (N.language out))
val lemma_check_values (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate /\ check x y)
          (ensures (get_sort x==bool_sort ==> boolean x==boolean y) /\
            (get_sort x==H.string_regex_sort ==> R.equiv (language x) (language y)))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean predicate /\
      (forall e. D.scoped [] e /\ get_sort e==bool_sort ==>
        boolean e==C.typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==H.string_regex_sort /\ R.equiv (project s u) (project s v) ==> u==v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u==boolean_project bool_sort v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)
