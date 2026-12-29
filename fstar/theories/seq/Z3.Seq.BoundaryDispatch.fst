module Z3.Seq.BoundaryDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module B = Z3.Seq.BoundaryLaws
module V = Z3.Datatype.Value

let lemma_models (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires model v element integer boolean)
    (ensures C.model v element integer boolean /\
      v e == S.meaning (S.view e) v element integer /\
      v e == H.sequence_meaning v boolean e /\
      integer e == C.integer_meaning v integer e /\
      integer e == integer_meaning integer boolean e /\
      boolean e == C.boolean_meaning v boolean e /\
      boolean e == boolean_meaning integer boolean e) = ()

let lemma_number (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires model v element integer boolean)
    (ensures (match S.number e with
      | Some n -> integer e == n /\ get_sort e == S.int_sort
      | _ -> True)) =
  lemma_models v element integer boolean e

let lemma_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x:expr)
  : Lemma (requires model v element integer boolean /\ S.sequence_sort (get_sort x))
    (ensures integer (C.length x) == Q.len (v x)) =
  lemma_models v element integer boolean (C.length x)

let lemma_arithmetic (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures integer (C.sum [x; y]) == integer x + integer y /\
      integer (C.subtract x y) == integer x - integer y) =
  lemma_models v element integer boolean (C.sum [x; y]);
  lemma_models v element integer boolean (C.subtract x y)

let lemma_relation (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (kind:comparison) (x y:expr)
  : Lemma (requires model v element integer boolean /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures get_sort (relation kind x y) == bool_sort /\
      boolean (relation kind x y) ==
      (match kind with Le -> integer x <= integer y
        | Lt -> integer x < integer y | Ge -> integer x >= integer y)) =
  lemma_models v element integer boolean (relation kind x y);
  match kind with Le -> () | Lt -> () | Ge -> ()

let lemma_junction (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (all:bool) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ S.same_sorts bool_sort xs)
    (ensures get_sort (junction all xs) == bool_sort /\
      boolean (junction all xs) ==
      (if all then all_values boolean xs else any_values boolean xs)) =
  lemma_models v element integer boolean (junction all xs)

let lemma_equal (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ get_sort x == get_sort y)
    (ensures get_sort (C.equal x y) == bool_sort /\
      (S.sequence_sort (get_sort x) ==>
        boolean (C.equal x y) == (v x = v y)) /\
      (get_sort x == S.int_sort ==>
        boolean (C.equal x y) == (integer x = integer y))) =
  lemma_models v element integer boolean (C.equal x y)

let lemma_or_four (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y z t:expr)
  : Lemma (requires model v element integer boolean /\
      get_sort x == bool_sort /\ get_sort y == bool_sort /\
      get_sort z == bool_sort /\ get_sort t == bool_sort)
    (ensures boolean (junction false [x; y; z; t]) ==
      (boolean x || boolean y || boolean z || boolean t)) =
  assert (S.same_sorts bool_sort [t]);
  assert (S.same_sorts bool_sort [z; t]);
  assert (S.same_sorts bool_sort [y; z; t]);
  assert (S.same_sorts bool_sort [x; y; z; t]);
  lemma_junction v element integer boolean false [x; y; z; t];
  assert (any_values boolean [t] == boolean t);
  assert (any_values boolean [z; t] == (boolean z || boolean t));
  assert (any_values boolean [y; z; t] == (boolean y || boolean z || boolean t))

let lemma_choose (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (condition x y:expr)
  : Lemma (requires model v element integer boolean /\
      get_sort condition == bool_sort /\ get_sort x == get_sort y)
    (ensures (S.sequence_sort (get_sort x) ==>
        v (H.choose condition x y) == (if boolean condition then v x else v y)) /\
      (get_sort x == S.int_sort ==>
        integer (H.choose condition x y) ==
          (if boolean condition then integer x else integer y))) =
  lemma_models v element integer boolean (H.choose condition x y);
  assert (H.conditional (H.choose condition x y) == Some (condition, x, y))

let lemma_trim (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x n:expr) (j:nat)
  : Lemma (requires model v element integer boolean /\ trim x n == Some j)
    (ensures integer n == Q.len (v x) - j /\ get_sort n == S.int_sort /\
      S.sequence_sort (get_sort x)) =
  lemma_models v element integer boolean n;
  match C.integer_view n with
  | C.Difference len k ->
    lemma_number v element integer boolean k;
    T.lemma_piece_length v element integer boolean x len
  | C.Sum [a; b] ->
    lemma_number v element integer boolean a;
    lemma_number v element integer boolean b;
    if S.length_of a x then T.lemma_piece_length v element integer boolean x a
    else T.lemma_piece_length v element integer boolean x b
  | _ -> ()

let lemma_nested (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires model v element integer boolean /\ nested x i n == Some out /\
      get_sort i == S.int_sort /\ get_sort n == S.int_sort)
    (ensures Q.extract (v x) (integer i) (integer n) == v out /\
      get_sort out == get_sort x) =
  lemma_models v element integer boolean x;
  lemma_number v element integer boolean i;
  match S.view x with
  | S.Extract a p m ->
    T.lemma_source_shape x;
    lemma_number v element integer boolean p;
    lemma_number v element integer boolean m;
    lemma_length v element integer boolean a;
    lemma_length v element integer boolean x;
    if S.zero i then (
      match trim a m, trim x n with
      | Some k, Some j ->
        lemma_trim v element integer boolean a m k;
        lemma_trim v element integer boolean x n j;
        if S.zero p then (
          B.lemma_prefix_prefix (v a) k j;
          lemma_arithmetic v element integer boolean (C.length x) n;
          lemma_arithmetic v element integer boolean m (C.subtract (C.length x) n);
          T.lemma_extract_value v element integer boolean a i
            (C.subtract m (C.subtract (C.length x) n)))
        else (
          B.lemma_prefix_suffix (v a) k j;
          lemma_arithmetic v element integer boolean (C.length a) p;
          lemma_arithmetic v element integer boolean n (C.length x);
          lemma_arithmetic v element integer boolean (C.subtract (C.length a) p)
            (C.subtract n (C.length x));
          T.lemma_extract_value v element integer boolean a p
            (C.sum [C.subtract (C.length a) p; C.subtract n (C.length x)]))
      | _ -> ())
    else (
      match S.number p, S.number i, trim x n with
      | Some p0, Some i0, Some j ->
        lemma_trim v element integer boolean x n j;
        lemma_arithmetic v element integer boolean m i;
        if trim a m = Some p0 then (
          lemma_trim v element integer boolean a m p0;
          B.lemma_suffix_suffix (v a) p0 i0;
          lemma_arithmetic v element integer boolean p i;
          T.lemma_extract_value v element integer boolean a (C.sum [p; i])
            (C.subtract m i))
        else (
          match S.number m with
          | Some m0 ->
            B.lemma_suffix_window (v a) p0 m0 i0;
            lemma_arithmetic v element integer boolean i p;
            T.lemma_extract_value v element integer boolean a (C.sum [i; p])
              (C.subtract m i)
          | _ -> ())
      | _ -> ())
  | _ -> ()

let lemma_two_units (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i n out:expr)
  : Lemma (requires model v element integer boolean /\ two_units x i n == Some out /\
      get_sort n == S.int_sort)
    (ensures Q.extract (v x) (integer i) (integer n) == v out /\
      get_sort out == get_sort x) =
  lemma_number v element integer boolean i;
  lemma_number v element integer boolean (C.numeral 1);
  lemma_number v element integer boolean (C.numeral 2);
  match S.view x with
  | S.Concat [a; b] ->
    T.lemma_pair v element integer boolean x a b;
    lemma_models v element integer boolean a;
    lemma_models v element integer boolean b;
    let empty = S.empty_expr (get_sort x) in
    lemma_models v element integer boolean empty;
    lemma_relation v element integer boolean Ge n (C.numeral 1);
    lemma_relation v element integer boolean Ge n (C.numeral 2);
    lemma_choose v element integer boolean (relation Ge n (C.numeral 1)) a empty;
    lemma_choose v element integer boolean (relation Ge n (C.numeral 2)) x
      (H.choose (relation Ge n (C.numeral 1)) a empty);
    (match S.view a, S.view b with
     | S.Unit h, S.Unit k -> B.lemma_prefix_two (element h) (element k) (integer n)
     | _ -> ())
  | _ -> ()

let lemma_rewrite_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_sequence e == Some out)
    (ensures v e == v out /\ get_sort e == get_sort out) =
  lemma_models v element integer boolean e;
  T.lemma_source_shape e;
  match S.view e with
  | S.Extract x i n ->
    (match nested x i n with
     | Some result -> lemma_nested v element integer boolean x i n result
     | _ -> lemma_two_units v element integer boolean x i n out)
  | _ -> ()

let lemma_rewrite_integer (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_integer e == Some out)
    (ensures integer e == integer out /\ get_sort e == get_sort out) =
  lemma_models v element integer boolean e;
  match C.integer_view e with
  | C.Length x ->
    lemma_models v element integer boolean x;
    T.lemma_source_shape x;
    (match S.view x with
     | S.Extract a i n ->
       lemma_number v element integer boolean i;
       lemma_number v element integer boolean n;
       (match S.number n with
        | Some k ->
          lemma_length v element integer boolean a;
          lemma_relation v element integer boolean Le (C.length a) n;
          lemma_choose v element integer boolean (relation Le (C.length a) n) (C.length a) n;
          W.lemma_len_extract_from_zero (v a) k
        | _ -> ())
     | _ -> ())
  | _ -> ()

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
let lemma_boolean_pair (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (all_values boolean [x; y] == (boolean x && boolean y) /\
           any_values boolean [x; y] == (boolean x || boolean y) /\
           (get_sort x == bool_sort /\ get_sort y == bool_sort ==>
             S.same_sorts bool_sort [x; y])) =
  assert (all_values boolean [y] == boolean y);
  assert (any_values boolean [y] == boolean y);
  if get_sort x = bool_sort && get_sort y = bool_sort then
    assert (S.same_sorts bool_sort [y])

let lemma_boolean_triple (boolean:expr -> GTot bool) (x y z:expr)
  : Lemma (all_values boolean [x; y; z] == (boolean x && boolean y && boolean z) /\
           any_values boolean [x; y; z] == (boolean x || boolean y || boolean z) /\
           (get_sort x == bool_sort /\ get_sort y == bool_sort /\
            get_sort z == bool_sort ==> S.same_sorts bool_sort [x; y; z])) =
  lemma_boolean_pair boolean y z
#pop-options

#push-options "--fuel 1 --ifuel 0"
let lemma_empty_equality (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x empty out:expr)
  : Lemma (requires model v element integer boolean /\ empty_equality x empty == Some out /\
      S.view empty == S.Empty /\ get_sort x == get_sort empty)
    (ensures (v x = v empty) == boolean out /\ get_sort out == bool_sort) =
  lemma_models v element integer boolean x;
  lemma_models v element integer boolean empty;
  T.lemma_source_shape x;
  let zero = C.numeral 0 in
  lemma_number v element integer boolean zero;
  match S.view x with
  | S.Extract a i n ->
    lemma_length v element integer boolean a;
    lemma_relation v element integer boolean Lt i zero;
    lemma_equal v element integer boolean a empty;
    lemma_relation v element integer boolean Le n zero;
    lemma_relation v element integer boolean Le (C.length a) i;
    lemma_or_four v element integer boolean (relation Lt i zero) (C.equal a empty)
      (relation Le n zero) (relation Le (C.length a) i);
    assert_spinoff (v x == Q.extract (v a) (integer i) (integer n));
    assert_spinoff (v empty == []);
    assert_spinoff (boolean out ==
      (integer i < 0 || v a = [] || integer n <= 0 || Q.len (v a) <= integer i));
    assert_spinoff (get_sort out == bool_sort);
    B.lemma_extract_empty (v a) (integer i) (integer n)
  | S.At a i ->
    lemma_length v element integer boolean a;
    lemma_relation v element integer boolean Le (C.length a) i;
    lemma_relation v element integer boolean Lt i zero;
    lemma_boolean_pair boolean (relation Le (C.length a) i) (relation Lt i zero);
    lemma_junction v element integer boolean false
      [relation Le (C.length a) i; relation Lt i zero];
    assert_spinoff (v x == Q.at (v a) (integer i));
    assert_spinoff (v empty == []);
    assert_spinoff (boolean out == (Q.len (v a) <= integer i || integer i < 0));
    assert_spinoff (get_sort out == bool_sort);
    B.lemma_at_empty (v a) (integer i)
  | S.Power a n ->
    lemma_relation v element integer boolean Le n zero;
    lemma_equal v element integer boolean a empty;
    lemma_boolean_pair boolean (relation Le n zero) (C.equal a empty);
    lemma_junction v element integer boolean false [relation Le n zero; C.equal a empty];
    B.lemma_power_empty (v a) (integer n)
  | _ -> ()

let lemma_power_equality (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y base n m:expr)
  : Lemma (requires model v element integer boolean /\
      S.view x == S.Power base n /\ S.view y == S.Power base m)
    (ensures (v x = v y) ==
      boolean (junction false [C.equal base (S.empty_expr (get_sort base));
        junction true [relation Le n (C.numeral 0); relation Le m (C.numeral 0)];
        junction true [relation Lt (C.numeral 0) n; relation Lt (C.numeral 0) m;
          C.equal n m]])) =
  lemma_models v element integer boolean x;
  lemma_models v element integer boolean y;
  T.lemma_source_shape x;
  T.lemma_source_shape y;
  let empty = S.empty_expr (get_sort base) in
  let zero = C.numeral 0 in
  lemma_models v element integer boolean empty;
  lemma_number v element integer boolean zero;
  lemma_equal v element integer boolean base empty;
  lemma_equal v element integer boolean n m;
  lemma_relation v element integer boolean Le n zero;
  lemma_relation v element integer boolean Le m zero;
  lemma_relation v element integer boolean Lt zero n;
  lemma_relation v element integer boolean Lt zero m;
  lemma_boolean_pair boolean (relation Le n zero) (relation Le m zero);
  lemma_junction v element integer boolean true [relation Le n zero; relation Le m zero];
  assert_spinoff (boolean (junction true [relation Le n zero; relation Le m zero]) ==
    (integer n <= 0 && integer m <= 0));
  lemma_boolean_triple boolean (relation Lt zero n) (relation Lt zero m) (C.equal n m);
  lemma_junction v element integer boolean true
    [relation Lt zero n; relation Lt zero m; C.equal n m];
  assert_spinoff (boolean (junction true
    [relation Lt zero n; relation Lt zero m; C.equal n m]) ==
    (integer n > 0 && integer m > 0 && integer n = integer m));
  lemma_boolean_triple boolean (C.equal base empty)
    (junction true [relation Le n zero; relation Le m zero])
    (junction true [relation Lt zero n; relation Lt zero m; C.equal n m]);
  lemma_junction v element integer boolean false [C.equal base empty;
    junction true [relation Le n zero; relation Le m zero];
    junction true [relation Lt zero n; relation Lt zero m; C.equal n m]];
  assert_spinoff (v x == Q.power (v base) (integer n));
  assert_spinoff (v y == Q.power (v base) (integer m));
  assert_spinoff (v empty == []);
  assert_spinoff (boolean (junction false [C.equal base empty;
    junction true [relation Le n zero; relation Le m zero];
    junction true [relation Lt zero n; relation Lt zero m; C.equal n m]]) ==
    (v base = [] || (integer n <= 0 && integer m <= 0) ||
      (integer n > 0 && integer m > 0 && integer n = integer m)));
  B.lemma_power_equal (v base) (integer n) (integer m)
#pop-options

let lemma_rewrite_boolean (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_boolean e == Some out)
    (ensures boolean e == boolean out /\ get_sort e == get_sort out) =
  lemma_models v element integer boolean e;
  match C.boolean_view e with
  | C.Equal x y ->
    if S.view y = S.Empty then lemma_empty_equality v element integer boolean x y out
    else (match S.view x, S.view y with
      | S.Power a n, S.Power b m -> lemma_power_equality v element integer boolean x y a n m
      | _ -> ())
  | _ -> ()

let lemma_rewrite_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr) =
  if S.sequence_sort (get_sort e) then lemma_rewrite_sequence v element integer boolean e out
  else if get_sort e = S.int_sort then lemma_rewrite_integer v element integer boolean e out
  else lemma_rewrite_boolean v element integer boolean e out

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if rewrite x = Some y then lemma_rewrite_values v element integer boolean x y
  else if rewrite y = Some x then lemma_rewrite_values v element integer boolean y x
  else match rewrite x with
    | Some out ->
      lemma_rewrite_values v element integer boolean x out;
      lemma_rewrite_values v element integer boolean y out
    | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (element:expr -> GTot a) (x y:expr) =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) element
    (C.typed_integer sigma i rho integer_project)
    (C.typed_boolean sigma i rho boolean_project) x y
