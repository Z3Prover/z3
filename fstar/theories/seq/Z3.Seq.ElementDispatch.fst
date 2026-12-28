module Z3.Seq.ElementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.ConditionalDispatch
module T = Z3.Seq.TraversalDispatch
module W = Z3.Seq.Rewrites
module Q = Z3.Seq.Semantics
module V = Z3.Datatype.Value

let lemma_models (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown)
          (ensures H.model v element integer boolean /\ G.model v element integer boolean /\
                   C.model v element integer boolean /\ S.model v element integer) =
  assert (H.model v element integer boolean);
  assert (G.model v element integer boolean);
  assert (C.model v element integer boolean);
  assert (S.model v element integer)

let lemma_choose_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (condition x y:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     get_sort condition == bool_sort /\ get_sort x == get_sort y)
          (ensures element (H.choose condition x y) ==
                     (if boolean condition then element x else element y)) =
  assert (H.conditional (H.choose condition x y) == Some (condition, x, y));
  assert (element (H.choose condition x y) ==
    element_meaning v element integer boolean internal_unknown external_unknown (H.choose condition x y))

let lemma_access_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (kind:accessor) (x i:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort)
          (ensures element (nth kind x i) ==
            access_value internal_unknown external_unknown kind (get_sort x) (v x) (integer i)) =
  assert (H.conditional (nth kind x i) == None);
  assert (element (nth kind x i) ==
    element_meaning v element integer boolean internal_unknown external_unknown (nth kind x i));
  match kind with
  | Public -> assert (view (nth Public x i) == Some (Public, x, i))
  | Interpreted -> assert (view (nth Interpreted x i) == Some (Interpreted, x, i))
  | Uninterpreted -> assert (view (nth Uninterpreted x i) == Some (Uninterpreted, x, i))

let lemma_lookup_cons (#a:Type) (x:a) (xs:Q.seq a) (index:nat)
  : Lemma (lookup (x :: xs) (index + 1) == lookup xs index) =
  ()

let rec lemma_lookup_concat (#a:Type) (xs ys:Q.seq a) (index:nat)
  : Lemma (lookup (Q.concat xs ys) index ==
             (if index < Q.len xs then lookup xs index else lookup ys (index - Q.len xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    if index > 0 then (
      lemma_lookup_cons x (Q.concat rest ys) (index - 1);
      lemma_lookup_cons x rest (index - 1);
      lemma_lookup_concat rest ys (index - 1)
    )

let rec lemma_lookup_denote (#a:Type) (element:expr -> GTot a) (xs:list expr) (index:nat)
  : Lemma (requires index < Q.len xs)
          (ensures lookup (G.denote element xs) index == Some (element (Q.nth xs index)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    if index > 0 then (
      lemma_lookup_denote element rest (index - 1);
      lemma_lookup_cons (element x) (G.denote element rest) (index - 1)
    )

let rec lemma_select (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (fuel:nat) (x:expr) (index:nat) (out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     select fuel x index == Some out)
          (ensures lookup (v x) index == Some (element out) /\
                   get_sort out == S.element_sort (get_sort x))
          (decreases %[fuel; 0]) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (fuel > 0 /\ S.sequence_sort (get_sort x));
  match G.evaluate 16 x with
  | Some xs ->
    G.lemma_evaluate v element integer boolean 16 x xs;
    lemma_lookup_denote element xs index
  | None ->
    (match H.conditional x with
     | Some (condition, a, b) ->
       H.lemma_conditional v element integer boolean x condition a b;
       (match select (fuel - 1) a index, select (fuel - 1) b index with
        | Some y, Some z ->
          lemma_select v element integer boolean internal_unknown external_unknown (fuel - 1) a index y;
          lemma_select v element integer boolean internal_unknown external_unknown (fuel - 1) b index z;
          lemma_choose_value v element integer boolean internal_unknown external_unknown condition y z
        | _ -> ())
     | _ ->
       assert (v x == S.meaning (S.view x) v element integer);
       (match S.view x with
        | S.Concat xs ->
          lemma_select_many v element integer boolean internal_unknown external_unknown (fuel - 1) xs index out
        | _ -> ()))
and lemma_select_many (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (fuel:nat) (xs:list expr) (index:nat) (out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     select_many fuel xs index == Some out)
          (ensures lookup (S.concat_values v xs) index == Some (element out))
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    (match select fuel x index with
     | Some selected ->
       lemma_select v element integer boolean internal_unknown external_unknown fuel x index selected;
       lemma_lookup_concat (v x) (S.concat_values v rest) index
     | None ->
       (match H.exact_length 16 x with
        | Some n ->
          H.lemma_exact_length v element integer boolean 16 x n;
          lemma_select_many v element integer boolean internal_unknown external_unknown
            fuel rest (index - n) out;
          lemma_lookup_concat (v x) (S.concat_values v rest) index
        | _ -> ()))

let lemma_guard (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (x i:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort)
          (ensures boolean (guard x i) == (integer i >= 0 && integer i < Q.len (v x))) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (integer (C.numeral 0) == C.integer_meaning v integer (C.numeral 0));
  assert (integer (C.length x) == C.integer_meaning v integer (C.length x));
  assert (boolean (compare true i (C.numeral 0)) ==
    boolean_meaning integer boolean (compare true i (C.numeral 0)));
  assert (boolean (compare false (C.length x) i) ==
    boolean_meaning integer boolean (compare false (C.length x) i));
  assert (boolean (negation (compare false (C.length x) i)) ==
    boolean_meaning integer boolean (negation (compare false (C.length x) i)));
  assert (boolean (guard x i) == boolean_meaning integer boolean (guard x i))

let lemma_inside_at_zero (#a:Type) (unknown:sort -> Q.seq a -> int -> GTot a)
    (s:sort) (xs:Q.seq a)
  : Lemma (inside unknown s (Q.at xs 0) 0 == inside unknown s xs 0) =
  match xs with [] -> () | _ :: _ -> ()

#push-options "--z3rlimit 10"
let lemma_suffix_scalars (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s p i:expr) (k:nat)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort s) /\ get_sort p == S.int_sort /\
      get_sort i == S.int_sort /\ S.number p == Some k)
    (ensures integer p == k /\ integer (C.numeral 0) == 0 /\
      integer (C.length s) == Q.len (v s) /\
      integer (C.sum [p; i]) == k + integer i /\
      integer (C.sum [i; p]) == integer i + k) =
  assert (integer p == C.integer_meaning v integer p);
  assert (integer (C.numeral 0) == C.integer_meaning v integer (C.numeral 0));
  assert (integer (C.length s) == C.integer_meaning v integer (C.length s));
  assert (integer (C.sum [p; i]) == C.integer_meaning v integer (C.sum [p; i]));
  assert (integer (C.sum [i; p]) == C.integer_meaning v integer (C.sum [i; p]))

let lemma_suffix_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s p n:expr) (k:nat)
  : Lemma (requires C.model v element integer boolean /\
      S.sequence_sort (get_sort s) /\ get_sort p == S.int_sort /\
      S.number p == Some k /\ suffix_length s p n k)
    (ensures integer n == Q.len (v s) - k) =
  assert (integer p == C.integer_meaning v integer p);
  assert (integer (C.length s) == C.integer_meaning v integer (C.length s));
  assert (integer (C.numeral (-k)) == C.integer_meaning v integer (C.numeral (-k)));
  assert (integer n == C.integer_meaning v integer n);
  if n = C.subtract (C.length s) p then
    assert (C.integer_view n == C.Difference (C.length s) p)
  else if n = C.sum [C.numeral (-k); C.length s] then
    assert (C.integer_view n == C.Sum [C.numeral (-k); C.length s])
  else
    assert (C.integer_view n == C.Sum [C.length s; C.numeral (-k)])

let lemma_relations (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (x y:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures boolean (less x y) == (integer x < integer y) /\
      boolean (compare true x y) == (integer x >= integer y)) =
  assert (boolean_view (less x y) == Lt x y);
  assert (boolean_view (compare true x y) == Ge x y);
  assert (boolean (less x y) == boolean_meaning integer boolean (less x y));
  assert (boolean (compare true x y) == boolean_meaning integer boolean (compare true x y))

let lemma_suffix_value (#a:eqtype)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (s:sort) (xs:Q.seq a) (p:nat) (i:int)
  : Lemma (
      access_value internal_unknown external_unknown Public s
        (Q.extract xs p (Q.len xs - p)) i ==
      (if i < 0 then external_unknown s (Q.extract xs p (Q.len xs - p)) i
       else if p >= Q.len xs then external_unknown s [] i
       else if p + i < Q.len xs then
         inside internal_unknown s xs (i + p)
       else external_unknown s (Q.extract xs p (Q.len xs - p)) i)) =
  if p >= Q.len xs then
    W.lemma_extract_pos_ge_len xs p (Q.len xs - p)
  else (
    W.lemma_len_extract_nat xs p (Q.len xs - p);
    if i >= 0 && p + i < Q.len xs then
      W.lemma_nth_extract_nat xs p (Q.len xs - p) i)

let lemma_suffix_access (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (x i out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
      S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort /\
      suffix_access x i == Some out)
    (ensures element (nth Public x i) == element out /\ get_sort out == S.element_sort (get_sort x)) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  T.lemma_source_shape x;
  match S.view x with
  | S.Extract a p n ->
    let k = match S.number p with Some k -> k | _ -> 0 in
    assert (k > 0 /\ S.number p == Some k /\ suffix_length a p n k);
    assert (v x == S.meaning (S.view x) v element integer);
    lemma_suffix_length v element integer boolean a p n k;
    lemma_suffix_scalars v element integer boolean a p i k;
    assert (integer n == Q.len (v a) - integer p);
    let low = less i (C.numeral 0) in
    let empty = S.empty_expr (get_sort x) in
    let exhausted = compare true p (C.length a) in
    let high = less (C.sum [p; i]) (C.length a) in
    let unknown = nth Uninterpreted x i in
    let empty_unknown = nth Uninterpreted empty i in
    let selected = nth Interpreted a (C.sum [i; p]) in
    assert (out == H.choose low unknown
      (H.choose exhausted empty_unknown (H.choose high selected unknown)));
    assert (v empty == S.meaning (S.view empty) v element integer);
    lemma_relations v element integer boolean internal_unknown external_unknown i (C.numeral 0);
    lemma_relations v element integer boolean internal_unknown external_unknown p (C.length a);
    lemma_relations v element integer boolean internal_unknown external_unknown (C.sum [p; i]) (C.length a);
    assert (boolean low == (integer i < 0));
    assert (boolean exhausted == (k >= Q.len (v a)));
    assert (boolean high == (k + integer i < Q.len (v a)));
    assert (get_sort x == get_sort a /\ v empty == []);
    assert (integer (C.sum [i; p]) == integer i + k);
    lemma_access_value v element integer boolean internal_unknown external_unknown Public x i;
    lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted x i;
    lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted empty i;
    lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted a (C.sum [i; p]);
    assert (element selected == inside internal_unknown (get_sort x) (v a) (integer i + k));
    assert (element unknown == external_unknown (get_sort x) (v x) (integer i));
    assert (element empty_unknown == external_unknown (get_sort x) [] (integer i));
    lemma_choose_value v element integer boolean internal_unknown external_unknown high selected unknown;
    lemma_choose_value v element integer boolean internal_unknown external_unknown exhausted empty_unknown
      (H.choose high selected unknown);
    lemma_choose_value v element integer boolean internal_unknown external_unknown low unknown
      (H.choose exhausted empty_unknown (H.choose high selected unknown));
    assert (element out ==
      (if integer i < 0 then external_unknown (get_sort x) (v x) (integer i)
       else if k >= Q.len (v a) then external_unknown (get_sort x) [] (integer i)
       else if k + integer i < Q.len (v a) then
         inside internal_unknown (get_sort x) (v a) (integer i + k)
       else external_unknown (get_sort x) (v x) (integer i)));
    lemma_suffix_value internal_unknown external_unknown (get_sort x) (v a) k (integer i)
  | _ -> ()
#pop-options

let lemma_step (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (e out:expr) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (element e == element_meaning v element integer boolean internal_unknown external_unknown e);
  match view e with
  | Some (kind, x, i) ->
    if kind <> Uninterpreted then (
      if kind = Public && H.exhausted 16 x i then (
        H.lemma_exhausted v element integer boolean 16 x i;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted x i
      ) else (
        let selected =
          match S.number i with Some n -> if n >= 0 then select 16 x n else None | _ -> None in
        match selected with
        | Some chosen ->
          assert (integer i == C.integer_meaning v integer i);
          (match S.number i with
           | Some n ->
             lemma_select v element integer boolean internal_unknown external_unknown 16 x n chosen
           | _ -> ())
        | None ->
          if kind = Public then (
            match suffix_access x i with
            | Some chosen ->
              lemma_suffix_access v element integer boolean internal_unknown external_unknown x i chosen
            | _ ->
              lemma_guard v element integer boolean internal_unknown external_unknown x i;
              lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted x i;
              lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted x i;
              lemma_choose_value v element integer boolean internal_unknown external_unknown
                (guard x i) (nth Interpreted x i) (nth Uninterpreted x i)
          ) else (
            match S.view x with
            | S.At y j ->
              assert (integer i == C.integer_meaning v integer i);
              assert (integer j == C.integer_meaning v integer j);
              assert (v x == S.meaning (S.view x) v element integer);
              lemma_inside_at_zero internal_unknown (get_sort x) (v y);
              lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted y i
            | _ ->
              (match H.conditional x with
               | Some (condition, a, b) ->
                 H.lemma_conditional v element integer boolean x condition a b;
                 lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted a i;
                 lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted b i;
                 lemma_choose_value v element integer boolean internal_unknown external_unknown
                   condition (nth Interpreted a i) (nth Interpreted b i)
               | _ -> ())
          )
      )
    ) else (
      match H.conditional x with
      | Some (condition, a, b) ->
        H.lemma_conditional v element integer boolean x condition a b;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted a i;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted b i;
        lemma_choose_value v element integer boolean internal_unknown external_unknown
          condition (nth Uninterpreted a i) (nth Uninterpreted b i)
      | _ -> ()
    )
  | _ -> ()

let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown)
          (ensures element e == element (normalize fuel e) /\
                   get_sort (normalize fuel e) == get_sort e)
          (decreases fuel) =
  if fuel > 0 then (
    match H.conditional e with
    | Some (condition, x, y) ->
      lemma_choose_value v element integer boolean internal_unknown external_unknown condition x y;
      lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) x;
      lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) y;
      lemma_choose_value v element integer boolean internal_unknown external_unknown
        condition (normalize (fuel - 1) x) (normalize (fuel - 1) y)
    | _ ->
      (match step e with
       | Some out ->
         lemma_step v element integer boolean internal_unknown external_unknown e out;
         lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) out
       | _ -> ())
  )

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (element_project:(s:sort -> V.value base sigma s -> GTot a))
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (x y:expr) =
  lemma_normalize sequence element integer boolean internal_unknown external_unknown 16 x;
  lemma_normalize sequence element integer boolean internal_unknown external_unknown 16 y
