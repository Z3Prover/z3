module Z3.Seq.TraversalDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let extract (x i n:expr) =
  let s = get_sort x in
  App (S.decl S.op_seq_extract (S.seq_name s "str.substr" "seq.extract")
    [s; S.int_sort; S.int_sort] s) [x; i; n]
let pair (x:expr) =
  match S.view x with S.Concat [a; b] -> Some (a, b) | _ -> None
let piece_length (x n:expr) =
  S.length_of n x || (S.Unit? (S.view x) && S.number n = Some 1) ||
  (S.view x = S.Empty && S.zero n)
let exact_length (x n:expr) =
  piece_length x n ||
  (match pair x, C.integer_view n with
   | Some (a, b), C.Sum [i; j] -> piece_length a i && piece_length b j
   | _ -> false)
let nonnegative (i:expr) =
  (match S.number i with Some n -> n >= 0 | _ -> false) ||
  C.Length? (C.integer_view i)
let offset_after (x i:expr) : option expr =
  if exact_length x i then Some (C.numeral 0)
  else match C.integer_view i with
  | C.Sum [a; b] ->
    (match S.view x, S.number a with
     | S.Unit _, Some n ->
       if n >= 1 && nonnegative b then Some (C.sum [C.numeral (n - 1); b])
       else None
     | _ -> if exact_length x a && nonnegative b then Some b else None)
  | _ ->
    (match S.view x, S.number i with
     | S.Unit _, Some n -> if n >= 1 then Some (C.numeral (n - 1)) else None
     | _ -> None)
let rewrite_traversal (e:expr) : option expr =
  match S.view e with
  | S.Extract x i n ->
    if S.zero i && exact_length x n then Some x
    else if S.zero i && (match S.view x with
      | S.Extract a _ m -> n = m || S.length_of n a
      | _ -> false) then Some x
    else if exact_length x i then Some (S.empty_expr (get_sort e))
    else (match pair x with
      | Some (a, b) ->
        (match offset_after a i with Some j -> Some (extract b j n) | _ -> None)
      | _ -> None)
  | S.At x i ->
    if exact_length x i then Some (S.empty_expr (get_sort e))
    else (match pair x with
      | Some (a, b) ->
        if S.zero i && S.Unit? (S.view a) then Some a
        else (match offset_after a i with
          | Some j -> Some (S.at_expr (get_sort e) b j) | _ -> None)
      | _ -> None)
  | _ -> None
let rewrite (e:expr) =
  match rewrite_traversal e with Some out -> Some out | None -> S.rewrite e
let rec normalize (fuel:nat) (e:expr) : Tot expr =
  if fuel = 0 then e else
  match rewrite e with Some out -> normalize (fuel - 1) out | None -> e
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.sequence_sort (get_sort x) &&
  (Some? (rewrite x) || Some? (rewrite y)) && normalize 16 x = normalize 16 y

val lemma_pair (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e x y:expr)
  : Lemma (requires C.model v element integer boolean /\ pair e == Some (x, y))
          (ensures v e == Q.concat (v x) (v y) /\
            get_sort x == get_sort e /\ get_sort y == get_sort e /\
            S.sequence_sort (get_sort e))
val lemma_piece_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x n:expr)
  : Lemma (requires C.model v element integer boolean /\ piece_length x n)
          (ensures integer n == Q.len (v x))
val lemma_nonnegative (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (i:expr)
  : Lemma (requires C.model v element integer boolean /\ nonnegative i)
          (ensures integer i >= 0)
val lemma_extract_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort /\ get_sort n == S.int_sort)
    (ensures v (extract x i n) == Q.extract (v x) (integer i) (integer n))
val lemma_at_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s:sort) (x i:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort s /\ get_sort x == s /\ get_sort i == S.int_sort)
    (ensures v (S.at_expr s x i) == Q.at (v x) (integer i))
val lemma_source_shape (e:expr)
  : Lemma (ensures
      (match S.view e with
       | S.Extract x i n ->
         S.sequence_sort (get_sort e) /\ get_sort x == get_sort e /\
         get_sort i == S.int_sort /\ get_sort n == S.int_sort
       | S.At x i ->
         S.sequence_sort (get_sort e) /\ get_sort x == get_sort e /\
         get_sort i == S.int_sort
       | _ -> True))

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
