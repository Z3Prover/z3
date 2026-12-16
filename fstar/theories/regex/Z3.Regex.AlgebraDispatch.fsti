module Z3.Regex.AlgebraDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let allchar (e:expr) =
  S.regex_sort (get_sort e) &&
  e = App (S.decl 439 "re.allchar" [] (get_sort e)) []
let concat (x y:expr) = S.binary_expr (get_sort x) op_re_concat "re.++" x y
let plus (x:expr) = S.unary_expr (get_sort x) op_re_plus "re.+" x
let union (x y:expr) = S.binary_expr (get_sort x) op_re_union "re.union" x y

let rewrite (e:expr) : option expr =
  match S.view e with
  | S.Concat x y ->
    if S.view x = S.Full && S.view y = S.Full then Some (S.full_expr (get_sort e))
    else if allchar x && S.view y = S.Full then Some (plus x)
    else (match S.view x, S.view y with
      | S.Full, S.Concat a b ->
        if S.view a = S.Full then Some (concat x b) else None
      | S.Concat a b, _ ->
        if S.view b = S.Full && S.view y = S.Full then Some x
        else Some (concat a (concat b y))
      | S.Star a, _ ->
        if x = y then Some x
        else if y = a then Some (concat a x)
        else (match S.view y with
          | S.Concat b c -> if b = x then Some (concat x c) else None
          | _ -> None)
      | _, _ -> None)
  | S.Star x -> if allchar x then Some (S.full_expr (get_sort e)) else None
  | S.Plus x -> (match S.view x with S.Plus _ -> Some x | _ -> None)
  | S.Union x y ->
    (match S.view x, S.view y with
     | S.Union a b, S.Union c d ->
       if b = c then Some (union a (union b d)) else Some (union y x)
     | _, _ -> Some (union y x))
  | _ -> None

let check (a b:expr) =
  S.regex_sort (get_sort a) && get_sort a = get_sort b &&
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  (rewrite a = Some b || rewrite b = Some a)

(* Only the primitive all-character meaning extends the existing model. *)
let model (#a:eqtype) (v:expr -> GTot (R.lang a)) : GTot prop =
  S.model v /\ (forall e. allchar e ==> v e == R.re_allchar)

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (x y:expr)
  : Lemma (requires check x y /\ model (S.typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
