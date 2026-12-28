module Z3.Seq.TraversalDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module T = Z3.Seq.TraversalLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let lemma_pair_shape (e x y:expr)
  : Lemma (requires pair e == Some (x, y))
          (ensures S.view e == S.Concat [x; y] /\
            S.sequence_sort (get_sort e) /\
            get_sort x == get_sort e /\ get_sort y == get_sort e) =
  match e with
  | App _ _ -> (match S.view e with S.Concat [a; b] -> () | _ -> ())
  | _ -> ()

let lemma_pair (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e x y:expr)
  : Lemma (requires C.model v element integer boolean /\ pair e == Some (x, y))
          (ensures v e == Q.concat (v x) (v y) /\
            get_sort x == get_sort e /\ get_sort y == get_sort e /\
            S.sequence_sort (get_sort e)) =
  lemma_pair_shape e x y;
  assert (v e == S.meaning (S.view e) v element integer);
  W.lemma_concat_empty_r (v y)

let lemma_piece_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x n:expr)
  : Lemma (requires C.model v element integer boolean /\ piece_length x n)
          (ensures integer n == Q.len (v x)) =
  assert (integer n == C.integer_meaning v integer n);
  assert (v x == S.meaning (S.view x) v element integer);
  if S.length_of n x then (match n with App _ [_] -> () | _ -> ())
  else ()

let lemma_exact_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x n:expr)
  : Lemma (requires C.model v element integer boolean /\ exact_length x n)
          (ensures integer n == Q.len (v x)) =
  if piece_length x n then lemma_piece_length v element integer boolean x n
  else match pair x, C.integer_view n with
  | Some (a, b), C.Sum [i; j] ->
    lemma_pair v element integer boolean x a b;
    lemma_piece_length v element integer boolean a i;
    lemma_piece_length v element integer boolean b j;
    assert (integer n == C.integer_meaning v integer n);
    W.lemma_len_concat (v a) (v b)
  | _ -> ()

let lemma_nonnegative (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (i:expr)
  : Lemma (requires C.model v element integer boolean /\ nonnegative i)
          (ensures integer i >= 0) =
  assert (integer i == C.integer_meaning v integer i);
  match S.number i, C.integer_view i with
  | Some _, _ -> ()
  | _, C.Length _ -> ()
  | _ -> ()

let lemma_offset (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i j:expr)
  : Lemma (requires C.model v element integer boolean /\ offset_after x i == Some j)
          (ensures integer j >= 0 /\ integer i == Q.len (v x) + integer j /\
            get_sort j == S.int_sort) =
  assert (integer i == C.integer_meaning v integer i);
  assert (integer j == C.integer_meaning v integer j);
  if exact_length x i then lemma_exact_length v element integer boolean x i
  else match C.integer_view i with
  | C.Sum [a; b] ->
    assert (integer a == C.integer_meaning v integer a);
    lemma_nonnegative v element integer boolean b;
    (match S.view x, S.number a with
     | S.Unit _, Some n ->
       assert (v x == S.meaning (S.view x) v element integer)
     | _ -> lemma_exact_length v element integer boolean x a)
  | _ ->
    assert (v x == S.meaning (S.view x) v element integer);
    (match S.view x, S.number i with S.Unit _, Some _ -> () | _ -> ())

let lemma_extract_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort /\ get_sort n == S.int_sort)
    (ensures v (extract x i n) == Q.extract (v x) (integer i) (integer n)) =
  assert (v (extract x i n) == S.meaning (S.view (extract x i n)) v element integer)

let lemma_at_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s:sort) (x i:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort s /\ get_sort x == s /\ get_sort i == S.int_sort)
    (ensures v (S.at_expr s x i) == Q.at (v x) (integer i)) =
  assert (v (S.at_expr s x i) == S.meaning (S.view (S.at_expr s x i)) v element integer)

let lemma_source_shape (e:expr)
  : Lemma (ensures
      (match S.view e with
       | S.Extract x i n ->
         S.sequence_sort (get_sort e) /\ get_sort x == get_sort e /\
         get_sort i == S.int_sort /\ get_sort n == S.int_sort
       | S.At x i ->
         S.sequence_sort (get_sort e) /\ get_sort x == get_sort e /\
         get_sort i == S.int_sort
       | _ -> True)) =
  match e with App _ _ -> () | _ -> ()

let lemma_rewrite_traversal (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires C.model v element integer boolean /\ rewrite_traversal e == Some out)
          (ensures v e == v out) =
  lemma_source_shape e;
  assert (v e == S.meaning (S.view e) v element integer);
  assert (v out == S.meaning (S.view out) v element integer);
  match S.view e with
  | S.Extract x i n ->
    assert (integer i == C.integer_meaning v integer i);
    if S.zero i && exact_length x n then (
      lemma_exact_length v element integer boolean x n;
      T.lemma_extract_cover (v x) (integer n))
    else if S.zero i && (match S.view x with
      | S.Extract a _ m -> n = m || S.length_of n a
      | _ -> false) then (
      assert (v x == S.meaning (S.view x) v element integer);
      match S.view x with
      | S.Extract a j m ->
        if S.length_of n a then lemma_piece_length v element integer boolean a n;
        T.lemma_extract_outer (v a) (integer j) (integer m) (integer n)
      | _ -> ())
    else if exact_length x i then (
      lemma_exact_length v element integer boolean x i;
      W.lemma_extract_pos_ge_len (v x) (integer i) (integer n))
    else (match pair x with
      | Some (a, b) ->
        lemma_pair v element integer boolean x a b;
        (match offset_after a i with
         | Some j ->
           lemma_offset v element integer boolean a i j;
           lemma_extract_value v element integer boolean b j n;
           T.lemma_extract_skip (v a) (v b) (integer j) (integer n)
         | _ -> ())
      | _ -> ())
  | S.At x i ->
    if exact_length x i then (
      lemma_exact_length v element integer boolean x i;
      W.lemma_at_oob (v x) (integer i))
    else (match pair x with
      | Some (a, b) ->
        lemma_pair v element integer boolean x a b;
        if S.zero i && S.Unit? (S.view a) then (
          assert (integer i == C.integer_meaning v integer i);
          assert (v a == S.meaning (S.view a) v element integer);
          match S.view a with S.Unit h -> T.lemma_at_head (element h) (v b) | _ -> ())
        else (match offset_after a i with
          | Some j ->
            lemma_offset v element integer boolean a i j;
            lemma_at_value v element integer boolean (get_sort e) b j;
            T.lemma_at_skip (v a) (v b) (integer j)
          | _ -> ())
      | _ -> ())
  | _ -> ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires C.model v element integer boolean /\ rewrite e == Some out)
          (ensures v e == v out) =
  match rewrite_traversal e with
  | Some _ -> lemma_rewrite_traversal v element integer boolean e out
  | None -> S.lemma_rewrite v element integer e out

let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr)
  : Lemma (requires C.model v element integer boolean)
          (ensures v e == v (normalize fuel e)) =
  if fuel > 0 then (
    match rewrite e with
    | Some out ->
      lemma_rewrite v element integer boolean e out;
      lemma_normalize v element integer boolean (fuel - 1) out
    | _ -> ())

let lemma_check_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires C.model v element integer boolean /\ check x y)
          (ensures v x == v y) =
  lemma_normalize v element integer boolean 16 x;
  lemma_normalize v element integer boolean 16 y

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires check x y /\
      C.model (S.typed_sequence sigma i rho project) element integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_sequence (S.typed_sequence sigma i rho project) element integer boolean x y
