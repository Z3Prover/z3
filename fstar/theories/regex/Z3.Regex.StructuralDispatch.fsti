module Z3.Regex.StructuralDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let nary_name (tag:int) =
  if tag = op_re_concat then "re.++"
  else if tag = op_re_union then "re.union"
  else if tag = op_re_inter then "re.inter"
  else if tag = op_re_diff then "re.diff" else "re.xor"
let nary (tag:int) (s:sort) (xs:list expr) =
  App (S.decl tag (nary_name tag) (L.map (fun _ -> s) xs) s) xs
let nary_view (e:expr) : option (int & list expr) =
  match e with
  | App f xs ->
    (match f.interp with
     | Some tag ->
       if (tag = op_re_concat || tag = op_re_union || tag = op_re_inter ||
           tag = op_re_diff || tag = op_re_xor) &&
          S.regex_sort f.range && Q.same_sorts f.range xs &&
          (tag <> op_re_diff || xs <> []) && e = nary tag f.range xs
       then Some (tag, xs) else None
     | _ -> None)
  | _ -> None
let nullable (e:expr) =
  match S.view e with S.Star _ | S.Option _ -> true | _ -> false
let epsilon_inter (epsilon other:expr) : option expr =
  if nullable other then Some epsilon
  else match S.view other with
  | S.Concat x _ ->
    if H.view x = H.AllChar then Some (S.empty_expr (get_sort epsilon)) else None
  | _ ->
    (match M.singleton other with
     | Some word ->
       Some (H.choose (C.equal (Q.empty_expr (get_sort word)) word)
         epsilon (S.empty_expr (get_sort epsilon)))
     | _ -> None)
let rewrite (e:expr) : option expr =
  match nary_view e with
  | Some (_, [x]) -> Some x
  | _ ->
    (match S.view e with
     | S.Concat x y ->
       if S.view x = S.Full && nullable y then Some x
       else if S.view y = S.Full && nullable x then Some y
       else (match H.view x, H.view y with
         | H.Conditional c a b, _ ->
           Some (H.choose c (H.binary op_re_concat "re.++" a y)
                            (H.binary op_re_concat "re.++" b y))
         | _, H.Conditional c a b ->
           Some (H.choose c (H.binary op_re_concat "re.++" x a)
                            (H.binary op_re_concat "re.++" x b))
         | _, _ -> None)
     | S.Inter x y ->
       if S.view x = S.Epsilon then epsilon_inter x y
       else if S.view y = S.Epsilon then epsilon_inter y x else None
     | S.Complement x ->
       if S.view x = S.Epsilon
       then Some (S.unary_expr (get_sort e) op_re_plus "re.+" (H.allchar_expr (get_sort e)))
       else (match H.view x with
         | H.Conditional c a b ->
           Some (H.choose c (S.complement_expr (get_sort e) a)
                            (S.complement_expr (get_sort e) b))
         | _ -> None)
     | _ -> None)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) && (rewrite x = Some y || rewrite y = Some x)

let rec fold (#a:eqtype) (tag:int) (v:expr -> GTot (R.lang a)) (xs:list expr)
  : GTot (R.lang a) (decreases xs) =
  match xs with
  | [] -> if tag = op_re_concat then R.re_to_re []
          else if tag = op_re_inter then R.re_full else R.re_empty
  | x::rest ->
    let tail = fold tag v rest in
    if tag = op_re_concat then R.re_concat (v x) tail
    else if tag = op_re_union then R.re_union (v x) tail
    else if tag = op_re_inter then R.re_inter (v x) tail
    else R.re_xor (v x) tail
let rec difference (#a:eqtype) (v:expr -> GTot (R.lang a))
    (head:R.lang a) (rest:list expr) : GTot (R.lang a) (decreases rest) =
  match rest with [] -> head | x::xs -> difference v (R.re_diff head (v x)) xs
let primitive (#a:eqtype) (tag:int) (v:expr -> GTot (R.lang a)) (xs:list expr)
  : GTot (R.lang a) =
  if tag = op_re_diff then
    (match xs with [] -> R.re_empty | x::rest -> difference v (v x) rest)
  else fold tag v xs

(* Variadic folds and existing primitive meanings, not accepted rewrite equations. *)
let model (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (predicate:expr -> a -> bool) : GTot prop =
  H.model v boolean predicate /\ M.model word v boolean /\
  (forall e. match nary_view e with
    | Some (tag, xs) -> R.equiv (v e) (primitive tag v xs)
    | _ -> True)

val lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr)
  : Lemma (requires model word v boolean predicate /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires model word v boolean predicate /\ check x y)
          (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) boolean predicate /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
