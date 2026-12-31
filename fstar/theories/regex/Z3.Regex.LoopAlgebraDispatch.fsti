module Z3.Regex.LoopAlgebraDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module K = Z3.Regex.LoopDispatch
module A = Z3.Regex.AlgebraDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let upper_sum (a b:option nat) : option nat =
  match a, b with Some x, Some y -> Some (x+y) | _, _ -> None
let repeat_expr (r:expr) (lo:nat) (hi:option nat) =
  match hi with Some n -> K.bounded r lo n | _ -> K.unbounded r lo
let repetition (r e:expr) : option (nat & option nat) =
  if e = r then Some (1, Some 1) else
  match K.view e with
  | K.Bounded x lo hi -> if x = r && lo <= hi then Some (lo, Some hi) else None
  | K.Unbounded x lo -> if x = r then Some (lo, None) else None
  | _ -> if S.view e = S.Star r then Some (0, None) else None
let loop_base (e:expr) : option expr =
  match K.view e with
  | K.Bounded r lo hi -> if lo <= hi then Some r else None
  | K.Unbounded r _ -> Some r
  | _ -> None
let nonempty_word (e:expr) =
  match M.singleton e with
  | Some x ->
    (match G.evaluate 16 x with
     | Some xs -> xs <> [] && L.length xs <= 32
     | _ -> false)
  | _ -> false
let nonempty_language (e:expr) =
  match S.view e with S.Plus x -> A.allchar x | _ -> false

type reduction =
  | Combine : expr -> expr -> expr -> nat -> option nat -> nat -> option nat -> reduction
  | PrefixUnion : expr -> expr -> expr -> reduction
  | SuffixInter : expr -> expr -> expr -> expr -> reduction
  | UnionWord : expr -> expr -> reduction
  | InterWord : expr -> expr -> reduction
  | Other

let view (e:expr) : reduction =
  match S.view e with
  | S.Concat x y ->
    (match S.view x, S.view y with
     | S.Full, S.Union u b ->
       (match S.view u with
        | S.Concat f r -> if S.view f = S.Full then PrefixUnion u r b else Other
        | _ -> Other)
     | S.Inter u v, S.Full ->
       (match S.view u, S.view v with
        | S.Concat r f, S.Concat q g ->
          if S.view f = S.Full && S.view g = S.Full then SuffixInter u v r q else Other
        | _, _ -> Other)
     | _, _ ->
       (match loop_base x with
        | Some r ->
          (match repetition r x, repetition r y with
           | Some (lo, hi), Some (m, n) -> Combine x y r lo hi m n
           | _, _ -> Other)
        | _ -> Other))
  | S.Union x y -> if nonempty_language x && nonempty_word y then UnionWord x y else Other
  | S.Inter x y -> if nonempty_language x && nonempty_word y then InterWord x y else Other
  | _ -> Other
let rewrite (e:expr) : option expr =
  match view e with
  | Combine _ _ r lo hi m n -> Some (repeat_expr r (lo+m) (upper_sum hi n))
  | PrefixUnion u _ b ->
    Some (S.binary_expr (get_sort e) op_re_union "re.union" u
      (S.binary_expr (get_sort e) op_re_concat "re.++" (S.full_expr (get_sort e)) b))
  | SuffixInter u v _ _ -> Some (S.binary_expr (get_sort e) op_re_inter "re.inter" u v)
  | UnionWord x _ -> Some x
  | InterWord _ y -> Some y
  | Other -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) && (rewrite x = Some y || rewrite y = Some x)

(* Only primitive loop, character, singleton and sequence constructor meanings. *)
let model (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
  : GTot prop =
  A.model v /\ K.model v /\ M.model word v boolean /\ G.model word element integer boolean

val lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model word v element integer boolean /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out))
val lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word v element integer boolean /\ check x y)
          (ensures R.equiv (v x) (v y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
