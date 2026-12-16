module Z3.Regex.LanguageDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.RewriteDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module P = Z3.Regex.LoopLaws
module T = Z3.Seq.Semantics
module Classical = FStar.Classical

let vacant (l:R.lang int) = R.equiv l R.re_empty

let lemma_vacant_congr (l k:R.lang int)
  : Lemma (requires R.equiv l k) (ensures vacant l <==> vacant k) = ()

let lemma_vacant_union (l k:R.lang int)
  : Lemma (vacant (R.re_union l k) <==> (vacant l /\ vacant k)) = ()

let lemma_concat_witness (l k:R.lang int) (a b:list int)
  : Lemma (requires vacant (R.re_concat l k) /\ R.mem a l /\ R.mem b k)
          (ensures False) =
  R.intro_concat l k (T.concat a b) a b

let lemma_concat_right (l k:R.lang int) (a:list int)
  : Lemma (requires vacant (R.re_concat l k) /\ R.mem a l) (ensures vacant k) =
  let proof (b:list int) : Lemma (R.mem b k <==> R.mem b R.re_empty) =
    Classical.move_requires (lemma_concat_witness l k a) b
  in Classical.forall_intro proof

let lemma_concat_forward (l k:R.lang int)
  : Lemma (requires vacant (R.re_concat l k) /\ ~(vacant k)) (ensures vacant l) =
  let proof (a:list int) : Lemma (R.mem a l <==> R.mem a R.re_empty) =
    Classical.move_requires (lemma_concat_right l k) a
  in Classical.forall_intro proof

let lemma_vacant_concat (l k:R.lang int)
  : Lemma (vacant (R.re_concat l k) <==> (vacant l \/ vacant k)) =
  let forward () : Lemma (requires vacant (R.re_concat l k) /\ ~(vacant k))
                        (ensures vacant l) = lemma_concat_forward l k in
  Classical.move_requires forward ();
  let left () : Lemma (requires vacant l) (ensures vacant (R.re_concat l k)) =
    W.lemma_concat_congr l k R.re_empty k;
    W.lemma_concat_empty_lang_l k
  in
  let right () : Lemma (requires vacant k) (ensures vacant (R.re_concat l k)) =
    W.lemma_concat_congr l k l R.re_empty;
    W.lemma_concat_empty_lang_r l
  in Classical.move_requires left (); Classical.move_requires right ()

let rec lemma_power_word (l:R.lang int) (w:list int) (n:nat)
  : Lemma (requires R.mem w l) (ensures R.mem (T.power w n) (R.re_pow l n))
          (decreases n) =
  if n > 0 then (
    lemma_power_word l w (n-1);
    R.intro_concat l (R.re_pow l (n-1)) (T.power w n) w (T.power w (n-1)))

let lemma_loop_witness (l:R.lang int) (lo hi:nat) (w:list int)
  : Lemma (requires lo <= hi /\ R.mem w l)
          (ensures R.mem (T.power w lo) (R.re_loop l lo hi)) =
  lemma_power_word l w lo;
  Classical.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) ->
    R.mem (T.power w lo) (R.re_pow l n)) lo

let lemma_loop_forward (l:R.lang int) (lo hi:nat)
  : Lemma (requires lo <= hi /\ vacant (R.re_loop l lo hi)) (ensures vacant l) =
  let proof (w:list int) : Lemma (R.mem w l <==> R.mem w R.re_empty) =
    Classical.move_requires (lemma_loop_witness l lo hi) w
  in Classical.forall_intro proof

let lemma_loop_backward (l:R.lang int) (lo hi:nat)
  : Lemma (requires 0 < lo /\ lo <= hi /\ vacant l)
          (ensures vacant (R.re_loop l lo hi)) =
  let forward (w:list int)
    : Lemma (requires R.mem w (R.re_loop l lo hi)) (ensures False) =
    let impossible (n:nat{lo <= n /\ n <= hi})
      : Lemma (requires R.mem w (R.re_pow l n)) (ensures False) =
      P.lemma_power_congr l R.re_empty n;
      P.lemma_power_empty n w
    in Classical.exists_elim False #(n:nat{lo <= n /\ n <= hi})
         #(fun n -> R.mem w (R.re_pow l n)) () impossible
  in
  let proof (w:list int)
    : Lemma (R.mem w (R.re_loop l lo hi) <==> R.mem w R.re_empty) =
    Classical.move_requires forward w
  in Classical.forall_intro proof

let lemma_vacant_loop (l:R.lang int) (lo hi:nat)
  : Lemma (requires 0 < lo /\ lo <= hi)
          (ensures vacant (R.re_loop l lo hi) <==> vacant l) =
  let forward () : Lemma (requires vacant (R.re_loop l lo hi)) (ensures vacant l) =
    lemma_loop_forward l lo hi in
  let backward () : Lemma (requires vacant l) (ensures vacant (R.re_loop l lo hi)) =
    lemma_loop_backward l lo hi in
  Classical.move_requires forward ();
  Classical.move_requires backward ()

let lemma_loop_zero (l:R.lang int) (hi:nat)
  : Lemma (~(vacant (R.re_loop l 0 hi))) =
  Classical.exists_intro (fun (n:nat{0 <= n /\ n <= hi}) -> R.mem [] (R.re_pow l n)) 0

let lemma_distribute (a b c:R.lang int)
  : Lemma (R.equiv (R.re_inter (R.re_union a b) c)
                  (R.re_union (R.re_inter a c) (R.re_inter b c))) = ()

let lemma_singleton_reverse (w:list int)
  : Lemma (R.equiv (R.re_reverse (R.re_to_re w)) (R.re_to_re (T.reverse w))) =
  let proof (s:list int)
    : Lemma (R.mem s (R.re_reverse (R.re_to_re w)) <==>
             R.mem s (R.re_to_re (T.reverse w))) =
    R.lemma_reverse_reverse s; R.lemma_reverse_reverse w
  in Classical.forall_intro proof

let lemma_models word language element integer boolean predicate e
  : Lemma (requires model word language element integer boolean predicate)
    (ensures language e == S.meaning (S.view e) language /\
      language e == H.meaning language boolean predicate e /\
      language e == K.meaning language e /\
      word e == Q.meaning (Q.view e) word element integer /\
      (boolean e == true <==> M.meaning word language boolean e)) = ()

let lemma_empty_shape ()
  : Lemma (S.view (S.empty_expr H.string_regex_sort) == S.Empty /\
      get_sort (S.empty_expr H.string_regex_sort) == H.string_regex_sort) =
  assert_norm (S.view (S.empty_expr H.string_regex_sort) == S.Empty);
  assert_norm (get_sort (S.empty_expr H.string_regex_sort) == H.string_regex_sort)

let lemma_equality word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort x == H.string_regex_sort /\ get_sort y == H.string_regex_sort)
    (ensures boolean (C.equal x y) == true <==> R.equiv (language x) (language y)) = ()

let lemma_empty word language element integer boolean predicate r
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort r == H.string_regex_sort)
    (ensures boolean (empty r) == true <==> vacant (language r)) =
  lemma_empty_shape ();
  lemma_models word language element integer boolean predicate (S.empty_expr H.string_regex_sort);
  assert (language (S.empty_expr H.string_regex_sort) == R.re_empty);
  lemma_equality word language element integer boolean predicate r (S.empty_expr H.string_regex_sort)

let lemma_boolean_shape (both:bool) (a b:expr)
  : Lemma (get_sort (empty a) == bool_sort /\ get_sort (empty b) == bool_sort /\
      M.view (M.connective both [empty a; empty b]) ==
        M.Connective both [empty a; empty b]) =
  match both with true -> () | false -> ()

let lemma_boolean_values word language element integer boolean predicate both a b
  : Lemma (requires model word language element integer boolean predicate)
    (ensures boolean (M.connective both [empty a; empty b]) == true <==>
      (if both then boolean (empty a) /\ boolean (empty b)
       else boolean (empty a) \/ boolean (empty b))) =
  lemma_boolean_shape both a b;
  lemma_models word language element integer boolean predicate
    (M.connective both [empty a; empty b])

let lemma_binary_sorts (r a b:expr)
  : Lemma (requires S.view r == S.Union a b \/ S.view r == S.Concat a b \/
      S.view r == S.Inter a b)
    (ensures get_sort a == get_sort r /\ get_sort b == get_sort r) =
  match r with App _ [_; _] -> () | _ -> ()

let lemma_inter_shape (a b:expr)
  : Lemma (requires get_sort a == H.string_regex_sort /\ get_sort b == H.string_regex_sort)
    (ensures get_sort (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a b) == H.string_regex_sort /\
      S.view (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a b) == S.Inter a b) =
  assert_norm (S.regex_sort H.string_regex_sort);
  assert (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a b ==
    App (S.decl Z3.Ast.Tags.op_re_inter "re.inter"
      [H.string_regex_sort; H.string_regex_sort] H.string_regex_sort) [a; b])

let lemma_union_shape (a b:expr)
  : Lemma (requires get_sort a == H.string_regex_sort /\ get_sort b == H.string_regex_sort)
    (ensures get_sort (H.binary Z3.Ast.Tags.op_re_union "re.union" a b) == H.string_regex_sort /\
      S.view (H.binary Z3.Ast.Tags.op_re_union "re.union" a b) == S.Union a b) =
  assert_norm (S.regex_sort H.string_regex_sort);
  assert (H.binary Z3.Ast.Tags.op_re_union "re.union" a b ==
    App (S.decl Z3.Ast.Tags.op_re_union "re.union"
      [H.string_regex_sort; H.string_regex_sort] H.string_regex_sort) [a; b])

let lemma_distribute_shape (a b c:expr)
  : Lemma (requires get_sort a == H.string_regex_sort /\ get_sort b == H.string_regex_sort /\
      get_sort c == H.string_regex_sort)
    (ensures get_sort (distribute a b c) == H.string_regex_sort /\
      S.view (distribute a b c) == S.Union
        (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a c)
        (H.binary Z3.Ast.Tags.op_re_inter "re.inter" b c) /\
      S.view (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a c) == S.Inter a c /\
      S.view (H.binary Z3.Ast.Tags.op_re_inter "re.inter" b c) == S.Inter b c) =
  lemma_inter_shape a c;
  lemma_inter_shape b c;
  lemma_union_shape (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a c)
    (H.binary Z3.Ast.Tags.op_re_inter "re.inter" b c)

let lemma_distribute_values word language element integer boolean predicate a b c
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort a == H.string_regex_sort /\ get_sort b == H.string_regex_sort /\
      get_sort c == H.string_regex_sort)
    (ensures language (distribute a b c) ==
      R.re_union (R.re_inter (language a) (language c)) (R.re_inter (language b) (language c))) =
  lemma_distribute_shape a b c;
  lemma_models word language element integer boolean predicate (distribute a b c);
  lemma_models word language element integer boolean predicate
    (H.binary Z3.Ast.Tags.op_re_inter "re.inter" a c);
  lemma_models word language element integer boolean predicate
    (H.binary Z3.Ast.Tags.op_re_inter "re.inter" b c)

let lemma_range_values word language element integer boolean predicate r lo hi
  : Lemma (requires model word language element integer boolean predicate /\
      N.range_view r == Some (lo, hi))
    (ensures R.equiv (language r) (R.re_range (N.range_test (word lo) (word hi)))) = ()

let lemma_nonvacant (l:R.lang int) (w:list int)
  : Lemma (requires R.mem w l) (ensures ~(vacant l)) = ()

let lemma_truth word language element integer boolean predicate b
  : Lemma (requires model word language element integer boolean predicate)
    (ensures boolean (C.truth b) == b) =
  lemma_models word language element integer boolean predicate (C.truth b)

let lemma_emptiness word language element integer boolean predicate r out
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort r == H.string_regex_sort /\ emptiness r == Some out)
    (ensures boolean out == true <==> vacant (language r)) =
  lemma_models word language element integer boolean predicate r;
  lemma_models word language element integer boolean predicate out;
  match S.view r with
  | S.Union a b ->
    assert (out == M.connective true [empty a; empty b]);
    lemma_binary_sorts r a b;
    lemma_empty word language element integer boolean predicate a;
    lemma_empty word language element integer boolean predicate b;
    lemma_boolean_values word language element integer boolean predicate true a b;
    lemma_vacant_union (language a) (language b)
  | S.Concat a b ->
    assert (out == M.connective false [empty a; empty b]);
    lemma_binary_sorts r a b;
    lemma_empty word language element integer boolean predicate a;
    lemma_empty word language element integer boolean predicate b;
    lemma_boolean_values word language element integer boolean predicate false a b;
    lemma_vacant_concat (language a) (language b)
  | S.Star a ->
    lemma_truth word language element integer boolean predicate false;
    R.lemma_star_nil (language a)
  | S.Inter a b ->
    (match S.view a with
     | S.Union u v ->
       lemma_binary_sorts r a b;
       lemma_binary_sorts a u v;
       lemma_distribute_shape u v b;
       lemma_distribute_values word language element integer boolean predicate u v b;
       lemma_models word language element integer boolean predicate a;
       lemma_empty word language element integer boolean predicate (distribute u v b);
       lemma_distribute (language u) (language v) (language b);
       lemma_vacant_congr (language r) (language (distribute u v b))
     | _ -> ())
  | _ ->
    (match K.view r with
     | K.Bounded a lo hi ->
       if lo = 0 then (
         lemma_truth word language element integer boolean predicate false;
         lemma_loop_zero (language a) hi)
       else (
         lemma_empty word language element integer boolean predicate a;
         lemma_vacant_loop (language a) lo hi)
     | _ ->
       (match N.range_view r with
        | Some (lo, hi) ->
          (match N.ground lo, N.ground hi with
           | Some [l], Some [h] ->
             N.lemma_ground word language element integer boolean predicate lo [l];
             N.lemma_ground word language element integer boolean predicate hi [h];
             lemma_range_values word language element integer boolean predicate r lo hi;
             assert (R.mem [l] (R.re_range (N.range_test (word lo) (word hi))));
             assert (R.mem [l] (language r));
             lemma_nonvacant (language r) [l];
             lemma_truth word language element integer boolean predicate false
           | _, _ -> ())
        | _ -> ()))

let lemma_empty_view (e:expr)
  : Lemma (requires S.view e == S.Empty) (ensures e == S.empty_expr (get_sort e)) =
  match e with App _ [] -> () | _ -> ()

let lemma_empty_argument_shape (e r:expr)
  : Lemma (requires empty_argument e == Some r)
    (ensures get_sort r == H.string_regex_sort /\ get_sort e == bool_sort /\
      (e == empty r \/ e == C.equal (S.empty_expr H.string_regex_sort) r)) =
  match e with
  | App _ [x; y] ->
    if S.view y = S.Empty then lemma_empty_view y else lemma_empty_view x
  | _ -> ()

let lemma_empty_argument_values word language element integer boolean predicate e r
  : Lemma (requires model word language element integer boolean predicate /\
      empty_argument e == Some r)
    (ensures boolean e == true <==> vacant (language r)) =
  lemma_empty_argument_shape e r;
  lemma_empty word language element integer boolean predicate r;
  if e <> empty r then (
    lemma_empty_shape ();
    lemma_models word language element integer boolean predicate (S.empty_expr H.string_regex_sort);
    assert (language (S.empty_expr H.string_regex_sort) == R.re_empty);
    lemma_equality word language element integer boolean predicate (S.empty_expr H.string_regex_sort) r)

let lemma_epsilon word language element integer boolean predicate r
  : Lemma (requires model word language element integer boolean predicate /\ epsilon r)
    (ensures language r == R.re_to_re []) =
  lemma_models word language element integer boolean predicate r;
  if S.view r <> S.Epsilon then
    match M.singleton r with
    | Some s ->
      N.lemma_ground word language element integer boolean predicate s [];
      assert (language r == R.re_to_re (word s))
    | _ -> ()

let lemma_star_pair word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ star_pair x y)
    (ensures R.equiv (language x) (language y)) =
  lemma_models word language element integer boolean predicate x;
  lemma_models word language element integer boolean predicate y;
  match S.view x,S.view y with
  | S.Star r,S.Union z t ->
    lemma_epsilon word language element integer boolean predicate z;
    lemma_models word language element integer boolean predicate t;
    R.lemma_star_unfold (language r)
  | _,_ -> ()

let lemma_star_equality word language element integer boolean predicate e out
  : Lemma (requires model word language element integer boolean predicate /\
      star_equality e /\ out = C.truth true)
    (ensures boolean e == boolean out) =
  lemma_models word language element integer boolean predicate out;
  match e with
  | App _ [x;y] ->
    if star_pair x y then lemma_star_pair word language element integer boolean predicate x y
    else lemma_star_pair word language element integer boolean predicate y x;
    lemma_equality word language element integer boolean predicate x y
  | _ -> ()

let lemma_rewrite word language element integer boolean predicate e out
  : Lemma (requires model word language element integer boolean predicate /\ rewrite e == Some out)
    (ensures boolean e == boolean out) =
  if star_equality e then lemma_star_equality word language element integer boolean predicate e out
  else match empty_argument e with
  | Some r ->
    lemma_empty_argument_shape e r;
    lemma_emptiness word language element integer boolean predicate r out;
    lemma_empty_argument_values word language element integer boolean predicate e r
  | _ -> ()

let lemma_singleton_values word language element integer boolean predicate r s
  : Lemma (requires model word language element integer boolean predicate /\ M.singleton r == Some s)
    (ensures language r == R.re_to_re (word s)) = ()

let lemma_singleton_shape (s:expr)
  : Lemma (requires get_sort s == G.string_sort)
    (ensures M.singleton (M.to_re s) == Some s /\ get_sort (M.to_re s) == H.string_regex_sort) =
  assert_norm (Q.sequence_sort G.string_sort);
  assert (M.to_re s == App (S.decl Z3.Ast.Tags.op_seq_to_re "str.to_re"
    [G.string_sort] H.string_regex_sort) [s])

let lemma_to_re_values word language element integer boolean predicate s
  : Lemma (requires model word language element integer boolean predicate /\ get_sort s == G.string_sort)
    (ensures language (M.to_re s) == R.re_to_re (word s) /\
      get_sort (M.to_re s) == H.string_regex_sort) =
  lemma_singleton_shape s;
  lemma_singleton_values word language element integer boolean predicate (M.to_re s) s

let lemma_reverse_shape (r:expr)
  : Lemma (requires get_sort r == H.string_regex_sort)
    (ensures H.view (H.reverse_expr r) == H.Reverse r /\
      get_sort (H.reverse_expr r) == H.string_regex_sort) =
  assert_norm (S.regex_sort H.string_regex_sort);
  assert (H.reverse_expr r == App (S.decl 437 "re.reverse"
    [H.string_regex_sort] H.string_regex_sort) [r])

let lemma_reverse_values word language element integer boolean predicate r
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort r == H.string_regex_sort)
    (ensures language (H.reverse_expr r) == R.re_reverse (language r) /\
      get_sort (H.reverse_expr r) == H.string_regex_sort) =
  lemma_reverse_shape r;
  lemma_models word language element integer boolean predicate (H.reverse_expr r)

let lemma_sequence_concat word language element integer boolean predicate s a b
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort s == G.string_sort /\ Q.view s == Q.Concat [a; b])
    (ensures word s == T.concat (word a) (word b) /\
      get_sort a == G.string_sort /\ get_sort b == G.string_sort) =
  lemma_models word language element integer boolean predicate s;
  R.lemma_concat_empty_r (word b);
  match s with App _ [_; _] -> () | _ -> ()

let lemma_concat_shape (a b:expr)
  : Lemma (requires get_sort a == H.string_regex_sort /\ get_sort b == H.string_regex_sort)
    (ensures S.view (H.binary Z3.Ast.Tags.op_re_concat "re.++" a b) == S.Concat a b) =
  assert_norm (S.regex_sort H.string_regex_sort);
  assert (H.binary Z3.Ast.Tags.op_re_concat "re.++" a b ==
    App (S.decl Z3.Ast.Tags.op_re_concat "re.++"
      [H.string_regex_sort; H.string_regex_sort] H.string_regex_sort) [a; b])

let lemma_reverse_concat_values word language element integer boolean predicate a b
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort a == G.string_sort /\ get_sort b == G.string_sort)
    (ensures language (reverse_concat a b) ==
      R.re_concat (R.re_reverse (R.re_to_re (word b))) (R.re_reverse (R.re_to_re (word a)))) =
  lemma_to_re_values word language element integer boolean predicate a;
  lemma_to_re_values word language element integer boolean predicate b;
  lemma_reverse_values word language element integer boolean predicate (M.to_re a);
  lemma_reverse_values word language element integer boolean predicate (M.to_re b);
  lemma_concat_shape (H.reverse_expr (M.to_re b)) (H.reverse_expr (M.to_re a));
  lemma_models word language element integer boolean predicate (reverse_concat a b)

let lemma_reverse_concat_words (a b:list int)
  : Lemma (R.equiv (R.re_reverse (R.re_to_re (T.concat a b)))
      (R.re_concat (R.re_reverse (R.re_to_re b)) (R.re_reverse (R.re_to_re a)))) =
  lemma_singleton_reverse (T.concat a b);
  lemma_singleton_reverse a;
  lemma_singleton_reverse b;
  W.lemma_concat_congr (R.re_reverse (R.re_to_re b)) (R.re_reverse (R.re_to_re a))
    (R.re_to_re (T.reverse b)) (R.re_to_re (T.reverse a));
  W.lemma_concat_to_re (T.reverse b) (T.reverse a);
  R.lemma_reverse_concat a b

let lemma_reverse word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ singleton_reverse x y)
    (ensures get_sort x == H.string_regex_sort /\ R.equiv (language x) (language y)) =
  lemma_models word language element integer boolean predicate x;
  lemma_models word language element integer boolean predicate y;
  match H.view x with
  | H.Reverse r ->
    (match M.singleton r with
     | Some s ->
       lemma_singleton_values word language element integer boolean predicate r s;
       lemma_models word language element integer boolean predicate s;
       (match Q.view s with
        | Q.Unit _ ->
          lemma_to_re_values word language element integer boolean predicate s;
          lemma_singleton_reverse (word s)
        | Q.Concat [a; b] ->
          lemma_sequence_concat word language element integer boolean predicate s a b;
          lemma_reverse_concat_values word language element integer boolean predicate a b;
          lemma_reverse_concat_words (word a) (word b)
        | _ ->
          (match N.ground s, M.singleton y with
           | Some w, Some t ->
             N.lemma_ground word language element integer boolean predicate s w;
             N.lemma_ground word language element integer boolean predicate t (T.reverse w);
             lemma_singleton_values word language element integer boolean predicate y t;
             lemma_singleton_reverse w
           | _, _ -> ()))
     | _ -> ())
  | _ -> ()

let lemma_directed word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ directed x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y))) =
  if get_sort x = bool_sort then lemma_rewrite word language element integer boolean predicate x y
  else lemma_reverse word language element integer boolean predicate x y

let lemma_check_values word language element integer boolean predicate x y =
  if directed x y then lemma_directed word language element integer boolean predicate x y
  else lemma_directed word language element integer boolean predicate y x

let lemma_reverse_sort (x y:expr)
  : Lemma (requires singleton_reverse x y)
    (ensures get_sort x == H.string_regex_sort) =
  match x with
  | App _ [r] -> (match r with App _ [_] -> () | _ -> ())
  | _ -> ()

let lemma_directed_sort (x y:expr)
  : Lemma (requires directed x y)
    (ensures get_sort x == bool_sort \/ get_sort x == H.string_regex_sort) =
  if get_sort x <> bool_sort then lemma_reverse_sort x y

let lemma_check_shape (x y:expr)
  : Lemma (requires check x y)
    (ensures Z3.Ast.Scope.scoped [] x /\ Z3.Ast.Scope.scoped [] y /\
      get_sort x == get_sort y /\
      (get_sort x == bool_sort \/ get_sort x == H.string_regex_sort)) =
  if directed x y then lemma_directed_sort x y else lemma_directed_sort y x

let lemma_check (#base:sort -> Type0) sigma i rho project boolean_project
    word element integer boolean predicate x y =
  lemma_check_shape x y;
  lemma_check_values word (S.typed_language sigma i rho project) element integer boolean predicate x y;
  if get_sort x = bool_sort then (
    assert (boolean x == C.typed_boolean sigma i rho boolean_project x);
    assert (boolean y == C.typed_boolean sigma i rho boolean_project y))
