module Z3.Regex.DerivativeDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Regex.GroundDispatch
module Q = Z3.Seq.GroundDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let regex_sort = SortApp ReSymbol [Q.string_sort]
let derivative (c r:expr) =
  App (S.decl 449 "re.derivative" [Q.char_sort; regex_sort] regex_sort) [c; r]
let view (e:expr) =
  match e with
  | App _ [c; r] ->
    if get_sort c = Q.char_sort && get_sort r = regex_sort &&
       e = derivative c r then Some (c, r) else None
  | _ -> None
let compute (e:expr) : option (option (list int)) =
  match view e with
  | Some (c, r) ->
    (match G.character c, M.singleton r with
     | Some n, Some s ->
       (match G.ground s with
        | Some [] -> Some None
        | Some (h::rest) -> Some (if h = n then Some rest else None)
        | _ -> None)
     | _, _ -> None)
  | _ -> None
let target (e:expr) (value:option (list int)) =
  match value with
  | None -> S.view e = S.Empty
  | Some w ->
    (match M.singleton e with Some s -> G.ground s = Some w | _ -> false)
let directed (x y:expr) =
  match compute x with Some value -> target y value | _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  get_sort x = regex_sort && get_sort y = regex_sort &&
  (directed x y || directed y x)

(* Primitive left-quotient membership, as in Lean derivative_correct. *)
let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  G.model word language element integer boolean predicate /\
  (forall c r. get_sort c = Q.char_sort /\ get_sort r = regex_sort ==>
    R.equiv (language (derivative c r))
      (fun w -> R.mem (element c::w) (language r)))

val lemma_directed (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort x == regex_sort /\ get_sort y == regex_sort /\ directed x y)
    (ensures R.equiv (language x) (language y))
val lemma_check_language (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate /\ check x y)
    (ensures R.equiv (language x) (language y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean predicate /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
