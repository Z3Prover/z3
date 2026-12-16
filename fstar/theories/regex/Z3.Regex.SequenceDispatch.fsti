module Z3.Regex.SequenceDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.RewriteDispatch
module E = Z3.Seq.ElementDispatch
module B = Z3.Seq.BoundaryDispatch
module R = Z3.Regex.Semantics
module T = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let surrounded (p:expr) =
  let full = S.full_expr H.string_regex_sort in
  H.binary op_re_concat "re.++" full (H.binary op_re_concat "re.++" (M.to_re p) full)
let containment (e:expr) =
  match C.boolean_view e with
  | C.Contains x p ->
    if get_sort x = G.string_sort then Some (M.connective false [M.member x (surrounded p)])
    else None
  | _ -> None
let unit (e:expr) = App (Q.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort) [e]
let guard (x i:expr) =
  E.conjunction (E.compare true i (C.numeral 0)) (B.relation B.Lt i (C.length x))
let at_result (x i:expr) =
  H.choose (guard x i) (M.to_re (unit (E.nth E.Interpreted x i)))
    (M.to_re (Q.empty_expr G.string_sort))
let at_rewrite (e:expr) =
  match M.singleton e with
  | Some s ->
    (match Q.view s with
     | Q.At x i -> if get_sort x = G.string_sort then Some (at_result x i) else None
     | _ -> None)
  | _ -> None
let directed (x y:expr) =
  if get_sort x = bool_sort then containment x = Some y else at_rewrite x = Some y
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = bool_sort || get_sort x = H.string_regex_sort) &&
  (directed x y || directed y x)

let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool)
    (internal_unknown external_unknown:sort -> list int -> int -> GTot int) : GTot prop =
  N.model word language element integer boolean predicate /\
  E.model word element integer boolean internal_unknown external_unknown /\
  (forall e. boolean e == B.boolean_meaning integer boolean e)

val lemma_check_values (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool)
    (internal_unknown external_unknown:sort -> list int -> int -> GTot int) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      check x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y)))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool)
    (internal_unknown external_unknown:sort -> list int -> int -> GTot int) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean predicate
        internal_unknown external_unknown /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == H.string_regex_sort /\ R.equiv (project s u) (project s v) ==> u == v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
