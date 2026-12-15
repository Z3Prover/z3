module Z3.Regex.ReverseDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let string_sort = SortApp SeqSymbol [SortApp CharSymbol []]
let string_regex_sort = SortApp ReSymbol [string_sort]
let reverse_expr (x:expr) = S.unary_expr (get_sort x) 437 "re.reverse" x
let range_expr (x y:expr) =
  App (S.decl 438 "re.range" [string_sort; string_sort] string_regex_sort) [x; y]
let allchar_expr (s:sort) = App (S.decl 439 "re.allchar" [] s) []
let choose (c x y:expr) =
  let s = get_sort x in App (S.decl op_ite "if" [bool_sort; s; s] s) [c; x; y]
let star (x:expr) = S.unary_expr (get_sort x) op_re_star "re.*" x
let binary (tag:int) (name:string) (x y:expr) =
  S.binary_expr (get_sort x) tag name x y

type shape =
  | Reverse : expr -> shape
  | Conditional : expr -> expr -> expr -> shape
  | CharacterClass
  | AllChar
  | Other
let view (e:expr) =
  match e with
  | App _ [x] ->
    if S.regex_sort (get_sort x) && e = reverse_expr x then Reverse x else Other
  | App _ [c; x; y] ->
    if get_sort c = bool_sort && S.regex_sort (get_sort x) &&
       get_sort x = get_sort y && e = choose c x y
    then Conditional c x y else Other
  | App _ [x; y] ->
    if get_sort x = string_sort && get_sort y = string_sort && e = range_expr x y
    then CharacterClass else Other
  | App _ [] ->
    if S.regex_sort (get_sort e) && e = allchar_expr (get_sort e) then AllChar else Other
  | _ -> Other

let rec atomic (e:expr) : Tot expr (decreases e) =
  match view e with
  | CharacterClass | AllChar -> e
  | _ ->
    (match S.view e with
     | S.Empty | S.Full | S.Epsilon -> e
     | _ ->
       (match e with
        | App _ [x] ->
          if view e = Reverse x then x
          else if S.view e = S.Complement x then S.complement_expr (get_sort e) (atomic x)
          else reverse_expr e
        | _ -> reverse_expr e))

let rewrite (e:expr) : option expr =
  match view e with
  | Reverse x ->
    (match S.view x with
     | S.Concat a b -> Some (binary op_re_concat "re.++" (atomic b) (atomic a))
     | S.Star a -> Some (star (reverse_expr a))
     | S.Plus a -> Some (S.unary_expr (get_sort e) op_re_plus "re.+" (reverse_expr a))
     | S.Option a -> Some (S.unary_expr (get_sort e) op_re_option "re.opt" (reverse_expr a))
     | S.Union a b -> Some (binary op_re_union "re.union" (atomic a) (atomic b))
     | S.Inter a b -> Some (binary op_re_inter "re.inter" (atomic a) (atomic b))
     | S.Diff a b -> Some (binary op_re_diff "re.diff" (atomic a) (atomic b))
     | S.Xor a b -> Some (binary op_re_xor "re.xor" (atomic a) (atomic b))
     | _ ->
       (match view x with
        | Conditional c a b -> Some (choose c (atomic a) (atomic b))
        | _ -> Some (atomic x)))
  | _ ->
    (match S.view e with
     | S.Plus x -> Some (binary op_re_concat "re.++" x (star x))
     | S.Option x -> Some (binary op_re_union "re.union" (S.epsilon_expr (get_sort e)) x)
     | _ -> None)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) && (rewrite x = Some y || rewrite y = Some x)

let meaning (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr) : GTot (R.lang a) =
  match view e with
  | Reverse x -> R.re_reverse (v x)
  | Conditional c x y -> if boolean c then v x else v y
  | CharacterClass -> R.re_of_pred (predicate e)
  | AllChar -> R.re_allchar
  | Other -> v e
let model (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) : GTot prop =
  S.model v /\ (forall e. v e == meaning v boolean predicate e)

val lemma_atomic (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires model v boolean predicate /\ S.regex_sort (get_sort e))
          (ensures get_sort (atomic e) == get_sort e /\
            R.equiv (v (atomic e)) (R.re_reverse (v e)))
val lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr)
  : Lemma (requires model v boolean predicate /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\ R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires model v boolean predicate /\ check x y)
          (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (boolean:expr -> GTot bool) (predicate:expr -> a -> bool) (x y:expr)
  : Lemma (requires check x y /\ model (S.typed_language sigma i rho project) boolean predicate /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
