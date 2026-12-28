module Z3.Regex.ClosureDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let full_star (e:expr) = H.view e = H.AllChar || S.view e = S.Full
let union (x y:expr) = H.binary op_re_union "re.union" x y
let rewrite (e:expr) : option expr =
  match S.view e with
  | S.Star x ->
    if H.view x = H.AllChar then Some (S.full_expr (get_sort e))
    else (match H.view x with
    | H.Conditional c a b ->
      if full_star a && full_star b then Some (S.full_expr (get_sort e))
      else Some (H.choose c (H.star a) (H.star b))
    | _ ->
      (match S.view x with
       | S.Plus a ->
         Some (if H.view a = H.AllChar then S.full_expr (get_sort e) else H.star a)
       | S.Union a b ->
         (match S.view a with
          | S.Epsilon -> Some (H.star b)
          | S.Star body | S.Plus body -> Some (H.star (union body b))
          | S.Union u v ->
            (match S.view u,S.view b with
             | S.Star first,S.Plus last -> Some (H.star (union (union first v) last))
             | _,_ -> None)
          | _ -> None)
       | S.Concat a b ->
         if S.view a = S.Full then Some (union (S.epsilon_expr (get_sort e)) x)
         else (match S.view a, S.view b with
               | S.Star first, S.Star last -> Some (H.star (union first last))
               | _, _ -> None)
       | _ -> None))
  | S.Plus x -> (match S.view x with S.Plus _ -> Some x | _ -> None)
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) && (rewrite x = Some y || rewrite y = Some x)

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr)
  : Lemma (requires H.model v boolean predicate /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\ R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires H.model v boolean predicate /\ check x y)
          (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (boolean:expr -> GTot bool) (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires check x y /\ H.model (S.typed_language sigma i rho project) boolean predicate /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
