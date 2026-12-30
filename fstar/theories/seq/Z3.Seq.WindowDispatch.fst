module Z3.Seq.WindowDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module P = Z3.Seq.ExtractLengthProduct
module B = Z3.Seq.TraversalLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let lemma_numeral (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (n:int)
  : Lemma (requires C.model v element integer boolean)
          (ensures integer (C.numeral n) == n) =
  assert (integer (C.numeral n) == C.integer_meaning v integer (C.numeral n))

let lemma_numeric_extract (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x:expr) (i n:int)
  : Lemma (requires C.model v element integer boolean /\ S.sequence_sort (get_sort x))
          (ensures v (T.extract x (C.numeral i) (C.numeral n)) == Q.extract (v x) i n) =
  lemma_numeral v element integer boolean i;
  lemma_numeral v element integer boolean n;
  T.lemma_extract_value v element integer boolean x (C.numeral i) (C.numeral n)

let lemma_difference (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires C.model v element integer boolean /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
          (ensures integer (C.subtract x y) == integer x - integer y) =
  assert (integer (C.subtract x y) == C.integer_meaning v integer (C.subtract x y))

let lemma_scaled (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i:expr)
  : Lemma (requires C.model v element integer boolean /\ scaled_length x i)
          (ensures integer i >= Q.len (v x)) =
  assert (integer i == C.integer_meaning v integer i);
  match C.integer_view i with
  | C.Product a b ->
    assert (integer a == C.integer_meaning v integer a);
    assert (integer b == C.integer_meaning v integer b);
    if S.positive a && S.length_of b x then (
      T.lemma_piece_length v element integer boolean x b;
      P.lemma_scale_ge_self (integer a) (Q.len (v x)))
    else (
      T.lemma_piece_length v element integer boolean x a;
      P.lemma_scale_ge_self (integer b) (Q.len (v x)))
  | _ -> ()

let lemma_compose (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires C.model v element integer boolean /\ compose x i n == Some out /\
      S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort /\ get_sort n == S.int_sort)
          (ensures Q.extract (v x) (integer i) (integer n) == v out) =
  assert (v x == S.meaning (S.view x) v element integer);
  assert (integer i == C.integer_meaning v integer i);
  assert (integer n == C.integer_meaning v integer n);
  match S.view x with
  | S.Extract a p m ->
    T.lemma_source_shape x;
    assert (integer p == C.integer_meaning v integer p);
    assert (integer m == C.integer_meaning v integer m);
    (match S.number p, S.number m, S.number i, S.number n with
     | Some p0, Some m0, Some i0, Some n0 ->
       W.lemma_extract_compose (v a) p0 m0 i0 n0;
       lemma_numeric_extract v element integer boolean a (p0 + i0)
         (if m0 - i0 < n0 then m0 - i0 else n0)
     | _ -> ())
  | _ -> ()

let lemma_at_extract_one (#a:eqtype) (s:Q.seq a) (i:int)
  : Lemma (Q.at s i == Q.extract s i 1) =
  if i >= 0 && i < Q.len s then W.lemma_extract_len1_is_at s i
  else (
    W.lemma_at_oob s i;
    if i < 0 then W.lemma_extract_neg_or_nonpos_len s i 1
    else W.lemma_extract_pos_ge_len s i 1)

let lemma_prefix_at (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i out:expr)
  : Lemma (requires C.model v element integer boolean /\ prefix_at x i == Some out)
          (ensures Q.at (v x) (integer i) == v out) =
  assert (v x == S.meaning (S.view x) v element integer);
  assert (integer i == C.integer_meaning v integer i);
  match S.view x, S.number i with
  | S.Extract a p m, Some k ->
    T.lemma_source_shape x;
    assert (integer p == C.integer_meaning v integer p);
    assert (integer m == C.integer_meaning v integer m);
    (match S.number m with
     | Some n ->
       lemma_at_extract_one (v x) k;
       lemma_at_extract_one (v a) k;
       W.lemma_extract_compose (v a) 0 n k 1;
       T.lemma_at_value v element integer boolean (get_sort x) a i
     | _ -> ())
  | _ -> ()

let lemma_shared (#a:eqtype) (h:a) (s:Q.seq a) (k:int)
  : Lemma (Q.extract (h :: s) k k == Q.extract s (k - 1) k) =
  if k > 0 then B.lemma_extract_skip [h] s (k - 1) k

let lemma_shared_skip (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires C.model v element integer boolean /\ shared_skip x i n == Some out /\
      S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort /\ get_sort n == S.int_sort)
          (ensures Q.extract (v x) (integer i) (integer n) == v out) =
  match T.pair x with
  | Some (a, b) ->
    T.lemma_pair v element integer boolean x a b;
    assert (v a == S.meaning (S.view a) v element integer);
    lemma_numeral v element integer boolean 1;
    lemma_difference v element integer boolean i (C.numeral 1);
    T.lemma_extract_value v element integer boolean b (C.subtract i (C.numeral 1)) n;
    (match S.view a with S.Unit h -> lemma_shared (element h) (v b) (integer i) | _ -> ())
  | _ -> ()

let lemma_join (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort x) /\ get_sort y == get_sort x)
          (ensures v (join x y) == Q.concat (v x) (v y) /\
                   get_sort (join x y) == get_sort x) =
  assert (v y == S.meaning (S.view y) v element integer);
  if S.view y <> S.Empty then
    S.lemma_concat v element integer (get_sort x) [x; y];
  W.lemma_concat_empty_r (v y);
  W.lemma_concat_empty_r (v x)

let lemma_extract_cons (#a:eqtype) (h:a) (s:Q.seq a) (i:nat) (n:pos)
  : Lemma (Q.extract (h :: s) i n ==
      (if i = 0 then h :: Q.extract s 0 (n - 1) else Q.extract s (i - 1) n)) = ()

let rec lemma_prefix_window (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (x:expr) (i n:nat) (out:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort x) /\ prefix_window fuel x i n == Some out)
          (ensures v out == Q.extract (v x) i n /\ get_sort out == get_sort x)
          (decreases fuel) =
  assert (v x == S.meaning (S.view x) v element integer);
  if n = 0 then (
    assert (v out == S.meaning (S.view out) v element integer))
  else if fuel = 0 then ()
  else match S.view x with
  | S.Empty -> assert (v out == S.meaning (S.view out) v element integer)
  | S.Unit h ->
    lemma_extract_cons (element h) [] i n;
    assert (v out == S.meaning (S.view out) v element integer)
  | S.Concat [a; b] ->
    T.lemma_pair v element integer boolean x a b;
    assert (v a == S.meaning (S.view a) v element integer);
    (match S.view a with
     | S.Unit h ->
       lemma_extract_cons (element h) (v b) i n;
       if i > 0 then lemma_prefix_window v element integer boolean (fuel - 1) b (i - 1) n out
       else (match prefix_window (fuel - 1) b 0 (n - 1) with
         | Some rest ->
           lemma_prefix_window v element integer boolean (fuel - 1) b 0 (n - 1) rest;
           lemma_join v element integer boolean a rest
         | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_constant_window (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort x) /\ constant_window x i n == Some out)
          (ensures v out == Q.extract (v x) (integer i) (integer n)) =
  assert (integer i == C.integer_meaning v integer i);
  assert (integer n == C.integer_meaning v integer n);
  match S.number i, S.number n with
  | Some k, Some m -> lemma_prefix_window v element integer boolean 16 x k m out
  | _ -> ()

let lemma_remainder (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x n k:expr)
  : Lemma (requires C.model v element integer boolean /\ remainder x n == Some k)
          (ensures integer n == Q.len (v x) + integer k /\ integer k >= 0 /\
                   get_sort k == S.int_sort) =
  assert (integer n == C.integer_meaning v integer n);
  match C.integer_view n with
  | C.Sum [a; b] ->
    if S.length_of a x then (
      T.lemma_piece_length v element integer boolean x a;
      T.lemma_nonnegative v element integer boolean b)
    else (
      T.lemma_piece_length v element integer boolean x b;
      T.lemma_nonnegative v element integer boolean a)
  | _ -> ()

let rec lemma_extract_prefix (#a:eqtype) (s t:Q.seq a) (n:nat)
  : Lemma (Q.extract (Q.concat s t) 0 (Q.len s + n) ==
           Q.concat s (Q.extract t 0 n)) =
  match s with [] -> () | _ :: rest -> lemma_extract_prefix rest t n

let lemma_extend_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires C.model v element integer boolean /\ extend_prefix x i n == Some out)
          (ensures Q.extract (v x) (integer i) (integer n) == v out) =
  assert (integer i == C.integer_meaning v integer i);
  match T.pair x with
  | Some (a, b) ->
    T.lemma_pair v element integer boolean x a b;
    (match remainder a n with
     | Some k ->
       lemma_remainder v element integer boolean a n k;
       T.lemma_extract_value v element integer boolean b (C.numeral 0) k;
       lemma_numeral v element integer boolean 0;
       S.lemma_concat v element integer (get_sort x) [a; T.extract b (C.numeral 0) k];
       W.lemma_concat_empty_r (v (T.extract b (C.numeral 0) k));
       lemma_extract_prefix (v a) (v b) (integer k)
     | _ -> ())
  | _ -> ()

let lemma_nonpositive_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires C.model v element integer boolean /\ nonpositive_length e)
          (ensures integer e <= 0) =
  assert (integer e == C.integer_meaning v integer e);
  match C.integer_view e with
  | C.Product a b ->
    assert (integer a == C.integer_meaning v integer a);
    assert (integer b == C.integer_meaning v integer b);
    if S.nonpositive a && C.Length? (C.integer_view b)
    then T.lemma_nonnegative v element integer boolean b
    else T.lemma_nonnegative v element integer boolean a
  | C.Negate a -> T.lemma_nonnegative v element integer boolean a
  | _ -> ()

let lemma_nonpositive_count (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires C.model v element integer boolean /\ nonpositive_count e)
          (ensures integer e <= 0) =
  if nonpositive_length e then lemma_nonpositive_length v element integer boolean e
  else (
    assert (integer e == C.integer_meaning v integer e);
    match C.integer_view e with
    | C.Sum [a; b] ->
      if S.nonpositive a && nonpositive_length b then (
        assert (integer a == C.integer_meaning v integer a);
        lemma_nonpositive_length v element integer boolean b)
      else (
        assert (integer b == C.integer_meaning v integer b);
        lemma_nonpositive_length v element integer boolean a)
    | _ -> ())

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires C.model v element integer boolean /\ rewrite e == Some out)
          (ensures v e == v out) =
  match rewrite_window e with
  | None -> T.lemma_rewrite v element integer boolean e out
  | Some _ ->
    T.lemma_source_shape e;
    assert (v e == S.meaning (S.view e) v element integer);
    match S.view e with
    | S.Extract x i n ->
      if scaled_length x i || nonpositive_count n then (
        if scaled_length x i then (
          lemma_scaled v element integer boolean x i;
          W.lemma_extract_pos_ge_len (v x) (integer i) (integer n))
        else (
          lemma_nonpositive_count v element integer boolean n;
          W.lemma_extract_neg_or_nonpos_len (v x) (integer i) (integer n));
        assert (v out == S.meaning (S.view out) v element integer))
      else (match compose x i n with
        | Some _ -> lemma_compose v element integer boolean x i n out
        | None -> (match constant_window x i n with
          | Some _ -> lemma_constant_window v element integer boolean x i n out
          | None -> (match extend_prefix x i n with
            | Some _ -> lemma_extend_prefix v element integer boolean x i n out
            | None -> lemma_shared_skip v element integer boolean x i n out)))
    | S.At x i -> lemma_prefix_at v element integer boolean x i out
    | _ -> ()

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
