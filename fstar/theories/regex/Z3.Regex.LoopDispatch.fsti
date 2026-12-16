module Z3.Regex.LoopDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module H = Z3.Regex.ReverseDispatch

let int_sort = SortApp IntSymbol []
let numeral (n:int) = App { (S.decl op_num_rational "Int" [] int_sort) with int_params = [n; 1] } []
let bounded (x:expr) (lo hi:nat) =
  App { (S.decl 440 "re.loop" [get_sort x] (get_sort x)) with int_params = [lo; hi] } [x]
let unbounded (x:expr) (lo:nat) =
  App { (S.decl 440 "re.loop" [get_sort x] (get_sort x)) with int_params = [lo] } [x]
let power (x:expr) (n:nat) =
  App { (S.decl 441 "re.^" [get_sort x] (get_sort x)) with int_params = [n] } [x]
let expression_bounds (x lo hi:expr) =
  App (S.decl 440 "re.loop" [get_sort x; int_sort; int_sort] (get_sort x)) [x; lo; hi]
let expression_lower (x lo:expr) =
  App (S.decl 440 "re.loop" [get_sort x; int_sort] (get_sort x)) [x; lo]
let natural (e:expr) : option nat =
  match e with
  | App d [] ->
    (match d.int_params with [n; 1] -> if n >= 0 && e = numeral n then Some n else None | _ -> None)
  | _ -> None
let negative (e:expr) : bool =
  match e with
  | App d [] ->
    (match d.int_params with [n; 1] -> n < 0 && e = numeral n | _ -> false)
  | _ -> false

type shape =
  | Bounded : expr -> nat -> nat -> shape
  | Unbounded : expr -> nat -> shape
  | Power : expr -> nat -> shape
  | ExpressionBounds : expr -> nat -> nat -> shape
  | ExpressionLower : expr -> nat -> shape
  | NegativeLower : expr -> shape
  | Reverse : expr -> shape
  | Other
let view (e:expr) =
  match e with
  | App d [x] ->
    if not (S.regex_sort (get_sort x)) then Other else
    (match d.int_params with
     | [lo; hi] ->
       if lo >= 0 && hi >= 0 && e = bounded x lo hi then Bounded x lo hi else Other
     | [lo] ->
       if lo < 0 then Other
       else if e = unbounded x lo then Unbounded x lo
       else if e = power x lo then Power x lo else Other
     | [] -> if e = H.reverse_expr x then Reverse x else Other
     | _ -> Other)
  | App _ [x; lo] ->
    (match natural lo with
     | Some n -> if S.regex_sort (get_sort x) && e = expression_lower x lo then ExpressionLower x n else Other
     | _ ->
       if negative lo && S.regex_sort (get_sort x) && e = expression_lower x lo
       then NegativeLower x else Other)
  | App _ [x; lo; hi] ->
    (match natural lo, natural hi with
     | Some n, Some m ->
       if S.regex_sort (get_sort x) && e = expression_bounds x lo hi then ExpressionBounds x n m else Other
     | _ -> Other)
  | _ -> Other
let rewrite (e:expr) : option expr =
  match view e with
  | Bounded x lo hi ->
    if lo > hi then Some (S.empty_expr (get_sort x))
    else if lo = 0 && hi = 0 then Some (S.epsilon_expr (get_sort x))
    else if lo = 1 && hi = 1 then Some x
    else if S.view x = S.Empty then
      Some (if lo = 0 then S.epsilon_expr (get_sort x) else S.empty_expr (get_sort x))
    else
      (match view x with
       | Bounded y m n -> if lo = hi && m = n then Some (bounded y (m * lo) (m * lo)) else None
       | _ -> None)
  | Unbounded x 0 -> Some (H.star x)
  | ExpressionBounds x lo hi -> Some (bounded x lo hi)
  | ExpressionLower x lo -> Some (unbounded x lo)
  | NegativeLower x -> Some (S.empty_expr (get_sort x))
  | Power x n -> Some (bounded x n n)
  | Reverse x ->
    (match view x with
     | Bounded y lo hi -> Some (bounded (H.reverse_expr y) lo hi)
     | Unbounded y lo -> Some (unbounded (H.reverse_expr y) lo)
     | _ ->
       (match S.view x with
        | S.Concat a b ->
          if S.view b = S.Star a then
            Some (H.binary op_re_concat "re.++" (H.reverse_expr a) (H.star (H.reverse_expr a)))
          else None
        | _ -> None))
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) && (rewrite x = Some y || rewrite y = Some x)

let meaning (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr) : GTot (R.lang a) =
  match view e with
  | Bounded x lo hi | ExpressionBounds x lo hi -> R.re_loop (v x) lo hi
  | Unbounded x lo | ExpressionLower x lo -> R.re_loop_lo (v x) lo
  | NegativeLower _ -> R.re_empty
  | Power x n -> R.re_pow (v x) n
  | Reverse x -> R.re_reverse (v x)
  | Other -> v e
let model (#a:eqtype) (v:expr -> GTot (R.lang a)) : GTot prop =
  S.model v /\ (forall e. v e == meaning v e)

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\ R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr)
  : Lemma (requires model v /\ check x y) (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (x y:expr)
  : Lemma (requires check x y /\ model (S.typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
