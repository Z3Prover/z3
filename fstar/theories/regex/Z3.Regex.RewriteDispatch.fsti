module Z3.Regex.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module D = Z3.Ast.Scope
module R = Z3.Regex.Semantics
module V = Z3.Datatype.Value

let regex_sort (s:sort) =
  valid_sort s && (match s with SortApp ReSymbol [_] -> true | _ -> false)
let sequence_sort (s:sort) =
  match s with SortApp ReSymbol [q] -> q | _ -> bool_sort
let decl (tag:int) (name:string) (ss:list sort) (s:sort) : func_decl =
  { decl_name = name; domain = ss; range = s; interp = Some tag; int_params = [] }
let to_re_name (s:sort) =
  if s = SortApp SeqSymbol [SortApp CharSymbol []] then "str.to_re" else "seq.to.re"
let empty_expr (s:sort) = App (decl op_re_empty "re.none" [] s) []
let epsilon_expr (s:sort) =
  let q = sequence_sort s in
  App (decl op_seq_to_re (to_re_name q) [q] s) [App (decl op_seq_empty "seq.empty" [] q) []]
let epsilon (e:expr) =
  match e with
  | App f [App g []] ->
    regex_sort f.range &&
    f = decl op_seq_to_re (to_re_name (sequence_sort f.range)) [sequence_sort f.range] f.range &&
    g = decl op_seq_empty "seq.empty" [] (sequence_sort f.range)
  | _ -> false

type shape =
  | Empty
  | Full
  | Epsilon
  | Star : expr -> shape
  | Plus : expr -> shape
  | Option : expr -> shape
  | Concat : expr -> expr -> shape
  | Complement : expr -> shape
  | Union : expr -> expr -> shape
  | Inter : expr -> expr -> shape
  | Diff : expr -> expr -> shape
  | Xor : expr -> expr -> shape
  | Opaque : expr -> shape

let view (e:expr) : shape =
  match e with
  | App f xs ->
    if not (regex_sort f.range) then Opaque e
    else if epsilon e then Epsilon
    else (match xs with
    | [] ->
      if f = decl op_re_empty "re.none" [] f.range then Empty
      else if f = decl op_re_full "re.all" [] f.range then Full else Opaque e
    | [x] ->
      if get_sort x <> f.range then Opaque e
      else if f = decl op_re_star "re.*" [f.range] f.range then Star x
      else if f = decl op_re_plus "re.+" [f.range] f.range then Plus x
      else if f = decl op_re_option "re.opt" [f.range] f.range then Option x
      else if f = decl op_re_complement "re.comp" [f.range] f.range then Complement x else Opaque e
    | [x; y] ->
      if get_sort x <> f.range || get_sort y <> f.range then Opaque e
      else if f = decl op_re_concat "re.++" [f.range; f.range] f.range then Concat x y
      else if f = decl op_re_union "re.union" [f.range; f.range] f.range then Union x y
      else if f = decl op_re_inter "re.inter" [f.range; f.range] f.range then Inter x y
      else if f = decl op_re_diff "re.diff" [f.range; f.range] f.range then Diff x y
      else if f = decl op_re_xor "re.xor" [f.range; f.range] f.range then Xor x y
      else Opaque e
    | _ -> Opaque e)
  | _ -> Opaque e

let unary_expr (s:sort) (tag:int) (name:string) (x:expr) =
  App (decl tag name [s] s) [x]
let binary_expr (s:sort) (tag:int) (name:string) (x y:expr) =
  App (decl tag name [s; s] s) [x; y]
let complement_expr (s:sort) (x:expr) = unary_expr s op_re_complement "re.comp" x
let full_expr (s:sort) = App (decl op_re_full "re.all" [] s) []
let complementary (x y:expr) = view x = Complement y || view y = Complement x

let rewrite (e:expr) : option expr =
  match view e with
  | Concat x y ->
    if view x = Empty || view y = Empty then Some (empty_expr (get_sort e))
    else if view x = Epsilon then Some y
    else if view y = Epsilon then Some x else None
  | Star x ->
    (match view x with
     | Empty -> Some (epsilon_expr (get_sort e))
     | Full | Epsilon | Star _ -> Some x
     | _ -> None)
  | Plus x ->
    (match view x with Empty | Full | Epsilon | Star _ -> Some x | _ -> None)
  | Option x ->
    (match view x with
     | Empty -> Some (epsilon_expr (get_sort e))
     | Full | Epsilon | Star _ -> Some x
     | _ -> None)
  | Complement x ->
    (match view x with
     | Complement y -> Some y
     | Empty -> Some (full_expr (get_sort e))
     | Full -> Some (empty_expr (get_sort e))
     | Union a b -> Some (binary_expr (get_sort e) op_re_inter "re.inter"
                           (complement_expr (get_sort e) a) (complement_expr (get_sort e) b))
     | Inter a b -> Some (binary_expr (get_sort e) op_re_union "re.union"
                           (complement_expr (get_sort e) a) (complement_expr (get_sort e) b))
     | _ -> None)
  | Union x y ->
    if complementary x y || view x = Full || view y = Full then Some (full_expr (get_sort e))
    else if view x = Empty || x = y then Some y
    else if view y = Empty then Some x else None
  | Inter x y ->
    if complementary x y || view x = Empty || view y = Empty then Some (empty_expr (get_sort e))
    else if view x = Full || x = y then Some y
    else if view y = Full then Some x else None
  | Diff x y ->
    if x = y || view x = Empty || view y = Full then Some (empty_expr (get_sort e))
    else if view y = Empty then Some x
    else Some (binary_expr (get_sort e) op_re_inter "re.inter" x (complement_expr (get_sort e) y))
  | Xor x y ->
    if x = y then Some (empty_expr (get_sort e))
    else if view x = Empty then Some y
    else if view y = Empty then Some x
    else if view x = Full then Some (complement_expr (get_sort e) y)
    else if view y = Full then Some (complement_expr (get_sort e) x)
    else (match view x, view y with
      | Complement a, Complement b -> Some (binary_expr (get_sort e) op_re_xor "re.xor" a b)
      | _, _ -> Some (binary_expr (get_sort e) op_re_xor "re.xor" y x))
  | _ -> None

let check (a b:expr) =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  (rewrite a = Some b || rewrite b = Some a)

let meaning (#a:eqtype) (s:shape) (v:expr -> GTot (R.lang a)) : GTot (R.lang a) =
  match s with
  | Empty -> R.re_empty
  | Full -> R.re_full
  | Epsilon -> R.re_to_re []
  | Star x -> R.re_star (v x)
  | Plus x -> R.re_plus (v x)
  | Option x -> R.re_opt (v x)
  | Concat x y -> R.re_concat (v x) (v y)
  | Complement x -> R.re_compl (v x)
  | Union x y -> R.re_union (v x) (v y)
  | Inter x y -> R.re_inter (v x) (v y)
  | Diff x y -> R.re_diff (v x) (v y)
  | Xor x y -> R.re_xor (v x) (v y)
  | Opaque e -> v e

(* Primitive constructor meanings, not equations justified by the checker. *)
let model (#a:eqtype) (v:expr -> GTot (R.lang a)) : GTot prop =
  forall e. v e == meaning (view e) v

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures R.equiv (v x) (v y))

let typed_language (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (e:expr)
  : GTot (R.lang a) =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else R.re_empty

val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (x y:expr)
  : Lemma (requires check x y /\ model (typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
