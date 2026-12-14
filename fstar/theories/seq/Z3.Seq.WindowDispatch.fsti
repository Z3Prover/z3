module Z3.Seq.WindowDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let scaled_length (x i:expr) =
  match C.integer_view i with
  | C.Product a b ->
    (S.positive a && S.length_of b x) || (S.length_of a x && S.positive b)
  | _ -> false

let compose (x i n:expr) : option expr =
  match S.view x with
  | S.Extract a p m ->
    (match S.number p, S.number m, S.number i, S.number n with
     | Some p0, Some m0, Some i0, Some n0 ->
       if p0 >= 0 && m0 > 0 && i0 >= 0 && i0 <= m0 && n0 > 0
       then Some (T.extract a (C.numeral (p0 + i0))
                    (C.numeral (if m0 - i0 < n0 then m0 - i0 else n0)))
       else None
     | _ -> None)
  | _ -> None

let prefix_at (x i:expr) : option expr =
  match S.view x, S.number i with
  | S.Extract a p m, Some k ->
    (match S.number m with
     | Some n -> if S.zero p && k >= 0 && k < n
                 then Some (S.at_expr (get_sort x) a i) else None
     | _ -> None)
  | _ -> None

let shared_skip (x i n:expr) : option expr =
  match T.pair x with
  | Some (a, b) ->
    if S.Unit? (S.view a) && i = n
    then Some (T.extract b (C.subtract i (C.numeral 1)) n) else None
  | _ -> None

let join (x y:expr) =
  if S.view y = S.Empty then x else S.concat_expr (get_sort x) [x; y]
let rec prefix_window (fuel:nat) (x:expr) (i n:nat) : Tot (option expr) =
  if n = 0 then Some (S.empty_expr (get_sort x))
  else if fuel = 0 then None
  else match S.view x with
  | S.Empty -> Some (S.empty_expr (get_sort x))
  | S.Unit _ -> Some (if i = 0 then x else S.empty_expr (get_sort x))
  | S.Concat [a; b] ->
    if S.Unit? (S.view a) then
      if i > 0 then prefix_window (fuel - 1) b (i - 1) n
      else (match prefix_window (fuel - 1) b 0 (n - 1) with
        | Some out -> Some (join a out)
        | None -> None)
    else None
  | _ -> None
let constant_window (x i n:expr) : option expr =
  match S.number i, S.number n with
  | Some k, Some m -> if k >= 0 && m >= 0 then prefix_window 16 x k m else None
  | _ -> None

let remainder (x n:expr) : option expr =
  match C.integer_view n with
  | C.Sum [a; b] ->
    if S.length_of a x && T.nonnegative b then Some b
    else if S.length_of b x && T.nonnegative a then Some a else None
  | _ -> None
let extend_prefix (x i n:expr) : option expr =
  if S.zero i then
    match T.pair x with
    | Some (a, b) ->
      (match remainder a n with
       | Some k -> Some (S.concat_expr (get_sort x) [a; T.extract b (C.numeral 0) k])
       | _ -> None)
    | _ -> None
  else None

let nonpositive_length (e:expr) =
  match C.integer_view e with
  | C.Product a b ->
    (S.nonpositive a && C.Length? (C.integer_view b)) ||
    (C.Length? (C.integer_view a) && S.nonpositive b)
  | C.Negate a -> C.Length? (C.integer_view a)
  | _ -> false
let nonpositive_count (e:expr) =
  nonpositive_length e ||
  (match C.integer_view e with
   | C.Sum [a; b] ->
     (S.nonpositive a && nonpositive_length b) ||
     (nonpositive_length a && S.nonpositive b)
   | _ -> false)

let rewrite_window (e:expr) : option expr =
  match S.view e with
  | S.Extract x i n ->
    if scaled_length x i || nonpositive_count n then Some (S.empty_expr (get_sort e))
    else (match compose x i n with
      | Some out -> Some out
      | None -> (match constant_window x i n with
        | Some out -> Some out
        | None -> (match extend_prefix x i n with
          | Some out -> Some out
          | None -> shared_skip x i n)))
  | S.At x i -> prefix_at x i
  | _ -> None

let rewrite (e:expr) =
  match rewrite_window e with Some out -> Some out | None -> T.rewrite e
let rec normalize (fuel:nat) (e:expr) : Tot expr =
  if fuel = 0 then e
  else match rewrite e with Some out -> normalize (fuel - 1) out | None -> e
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.sequence_sort (get_sort x) &&
  (Some? (rewrite x) || Some? (rewrite y)) && normalize 16 x = normalize 16 y

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires C.model v element integer boolean /\ rewrite e == Some out)
          (ensures v e == v out)
val lemma_check_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires C.model v element integer boolean /\ check x y)
          (ensures v x == v y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires check x y /\
      C.model (S.typed_sequence sigma i rho project) element integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
