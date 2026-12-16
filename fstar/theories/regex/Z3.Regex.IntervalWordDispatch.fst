module Z3.Regex.IntervalWordDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module J = Z3.Seq.ConditionalDispatch
module K = Z3.Seq.CharacterDispatch
module B = Z3.Seq.BoundaryDispatch
module Character = Z3.Seq.Character
module R = Z3.Regex.Semantics
module T = Z3.Seq.Semantics
module W = Z3.Regex.Rewrites
module Classical = FStar.Classical

private let lemma_one_length (xs:list int)
  : Lemma ((T.len xs=1)==(match xs with [_] -> true | _ -> false)) =
  match xs with [] -> () | [_] -> () | _::_::_ -> ()

private let lemma_range_word (lo hi w:list int)
  : Lemma ((R.mem w (R.re_range (N.range_test lo hi))) <==>
      (T.len lo=1 && T.len hi=1 && T.len w=1 &&
       Character.less_equal lo w && Character.less_equal w hi)) =
  lemma_one_length lo;
  lemma_one_length hi;
  lemma_one_length w;
  match lo,hi,w with [l],[h],[c] -> () | _,_,_ -> ()

private let lemma_length_one_shape (x:expr)
  : Lemma (requires get_sort x=G.string_sort)
    (ensures Q.number (C.length x)=None /\ C.integer_view (C.length x)=C.Length x /\
      Q.number (C.numeral 1)=Some 1 /\
      B.boolean_view (length_one x)=B.IntegerEqual (C.length x) (C.numeral 1)) = ()

private let lemma_length_one word element integer boolean x
  : Lemma (requires B.model word element integer boolean /\ get_sort x=G.string_sort)
    (ensures boolean (length_one x)==(T.len (word x)=1)) =
  lemma_length_one_shape x;
  assert (integer (C.length x)==C.integer_meaning word integer (C.length x));
  assert (integer (C.numeral 1)==C.integer_meaning word integer (C.numeral 1));
  assert (boolean (length_one x)==B.boolean_meaning integer boolean (length_one x))

private let lemma_five_booleans (a b c d e:expr)
  : Lemma (requires get_sort a=bool_sort /\ get_sort b=bool_sort /\ get_sort c=bool_sort /\
      get_sort d=bool_sort /\ get_sort e=bool_sort)
    (ensures Q.same_sorts bool_sort [a;b;c;d;e]) =
  assert (Q.same_sorts bool_sort [e]);
  assert (Q.same_sorts bool_sort [d;e]);
  assert (Q.same_sorts bool_sort [c;d;e]);
  assert (Q.same_sorts bool_sort [b;c;d;e])

private let lemma_range_result_shape (x lo hi:expr)
  : Lemma (requires get_sort x=G.string_sort /\ get_sort lo=G.string_sort /\ get_sort hi=G.string_sort)
    (ensures K.view (K.less_equal lo x)=K.LessEqual lo x /\
      K.view (K.less_equal x hi)=K.LessEqual x hi /\
      B.boolean_view (range_result x lo hi)=B.Junction true
        [length_one lo;length_one hi;length_one x;K.less_equal lo x;K.less_equal x hi]) =
  lemma_five_booleans (length_one lo) (length_one hi) (length_one x)
    (K.less_equal lo x) (K.less_equal x hi)

private let lemma_five_values (boolean:expr -> GTot bool) (a b c d e:expr)
  : Lemma (B.all_values boolean [a;b;c;d;e]==
      (boolean a && boolean b && boolean c && boolean d && boolean e)) =
  assert (B.all_values boolean [e]==boolean e);
  assert (B.all_values boolean [d;e]==(boolean d && boolean e));
  assert (B.all_values boolean [c;d;e]==(boolean c && boolean d && boolean e));
  assert (B.all_values boolean [b;c;d;e]==(boolean b && boolean c && boolean d && boolean e))

private let lemma_range_result word element integer boolean x lo hi
  : Lemma (requires K.model word element integer boolean /\ B.model word element integer boolean /\
      get_sort x=G.string_sort /\ get_sort lo=G.string_sort /\ get_sort hi=G.string_sort)
    (ensures boolean (range_result x lo hi)==
      (T.len (word lo)=1 && T.len (word hi)=1 && T.len (word x)=1 &&
       Character.less_equal (word lo) (word x) && Character.less_equal (word x) (word hi))) =
  lemma_range_result_shape x lo hi;
  lemma_length_one word element integer boolean lo;
  lemma_length_one word element integer boolean hi;
  lemma_length_one word element integer boolean x;
  let low=K.less_equal lo x in
  let high=K.less_equal x hi in
  assert (boolean low==K.boolean_meaning word boolean low);
  assert (boolean high==K.boolean_meaning word boolean high);
  assert (boolean (range_result x lo hi)==B.boolean_meaning integer boolean (range_result x lo hi));
  lemma_five_values boolean (length_one lo) (length_one hi) (length_one x) low high

private let lemma_member_sort (e x r:expr)
  : Lemma (requires M.view e=M.Member x r)
    (ensures get_sort r=SortApp ReSymbol [get_sort x]) =
  match e with App _ [_;_] -> () | _ -> ()

private let lemma_range_sort (r lo hi:expr)
  : Lemma (requires N.range_view r=Some (lo,hi))
    (ensures get_sort r=H.string_regex_sort /\ get_sort lo=G.string_sort /\ get_sort hi=G.string_sort) =
  match r with App _ [_;_] -> () | _ -> ()

private let lemma_range_membership word language element integer boolean predicate e out
  : Lemma (requires range_model word language element integer boolean predicate /\
      range_membership e=Some out)
    (ensures boolean e==boolean out) =
  match M.view e with
  | M.Member x r ->
    (match N.range_view r with
     | Some (lo,hi) ->
       lemma_member_sort e x r;
       lemma_range_sort r lo hi;
       assert (get_sort x=G.string_sort);
       assert (boolean e==true <==> R.mem (word x) (language r));
       assert (R.equiv (language r) (R.re_range (N.range_test (word lo) (word hi))));
       lemma_range_word (word lo) (word hi) (word x);
       lemma_range_result word element integer boolean x lo hi
     | _ -> ())
  | _ -> ()

let lemma_check_range_values word language element integer boolean predicate x y =
  if range_membership x=Some y then
    lemma_range_membership word language element integer boolean predicate x y
  else lemma_range_membership word language element integer boolean predicate y x

let interval_language (lo hi:int) = R.re_range (N.range_test [lo] [hi])
let combined_language (kind:int) (a b:R.lang int) =
  if kind = op_re_union then R.re_union a b
  else if kind = op_re_inter then R.re_inter a b else R.re_diff a b

let lemma_interval_word (kind l1 h1 l2 h2 lo hi:int) (w:list int)
  : Lemma (requires l1 <= h1 /\ l2 <= h2 /\ combine kind l1 h1 l2 h2 == Some (lo,hi))
    (ensures R.mem w (combined_language kind (interval_language l1 h1) (interval_language l2 h2))
      <==> R.mem w (interval_language lo hi)) =
  match w with [] -> () | [_] -> () | _::_::_ -> ()

let lemma_interval_law (kind l1 h1 l2 h2 lo hi:int)
  : Lemma (requires l1 <= h1 /\ l2 <= h2 /\ combine kind l1 h1 l2 h2 == Some (lo,hi))
    (ensures R.equiv
      (combined_language kind (interval_language l1 h1) (interval_language l2 h2))
      (interval_language lo hi)) =
  Classical.forall_intro (lemma_interval_word kind l1 h1 l2 h2 lo hi)

let lemma_combined_congr (kind:int) (a b out a' b' out':R.lang int)
  : Lemma (requires R.equiv a a' /\ R.equiv b b' /\ R.equiv out out' /\
      R.equiv (combined_language kind a' b') out')
    (ensures R.equiv (combined_language kind a b) out) =
  let proof (w:list int)
    : Lemma (R.mem w (combined_language kind a b) <==> R.mem w out) = ()
  in Classical.forall_intro proof

let lemma_concat_empty (u v:list int)
  : Lemma (requires T.concat u v == []) (ensures u == [] /\ v == []) =
  match u with [] -> () | _::_ -> ()

let lemma_concat_nil (a b:R.lang int)
  : Lemma (R.mem [] (R.re_concat a b) <==> (R.mem [] a /\ R.mem [] b)) =
  let forward () : Lemma (requires R.mem [] (R.re_concat a b))
    (ensures R.mem [] a /\ R.mem [] b) =
    let split (u v:list int)
      : Lemma (requires [] == T.concat u v /\ R.mem u a /\ R.mem v b)
              (ensures R.mem [] a /\ R.mem [] b) = lemma_concat_empty u v
    in R.elim_concat a b [] (R.mem [] a /\ R.mem [] b) split
  in
  let backward () : Lemma (requires R.mem [] a /\ R.mem [] b)
    (ensures R.mem [] (R.re_concat a b)) = R.intro_concat a b [] [] []
  in Classical.move_requires forward (); Classical.move_requires backward ()

let lemma_length_zero (w:list int)
  : Lemma (T.len w == 0 <==> w == []) =
  match w with [] -> () | _::_ -> ()

let lemma_models word language element integer boolean predicate e
  : Lemma (requires model word language element integer boolean predicate)
    (ensures language e == S.meaning (S.view e) language /\
      language e == H.meaning language boolean predicate e /\
      (boolean e == true <==> M.meaning word language boolean e) /\
      Q.model word element integer /\ C.model word element integer boolean) = ()

let lemma_language language e
  : Lemma (requires S.model language)
    (ensures language e == S.meaning (S.view e) language) = ()

let lemma_interval word language element integer boolean predicate e lo hi
  : Lemma (requires model word language element integer boolean predicate /\ interval e == Some (lo,hi))
    (ensures get_sort e == H.string_regex_sort /\ lo <= hi /\
      R.equiv (language e) (interval_language lo hi)) =
  match N.range_view e with
  | Some (a,b) ->
    (match N.ground a, N.ground b with
     | Some [l], Some [h] ->
       N.lemma_ground word language element integer boolean predicate a [l];
       N.lemma_ground word language element integer boolean predicate b [h]
     | _,_ -> ())
  | _ -> ()

let lemma_range_values word language element integer boolean predicate kind a b out
  : Lemma (requires model word language element integer boolean predicate /\ range_check kind a b out)
    (ensures R.equiv (combined_language kind (language a) (language b)) (language out)) =
  match interval a, interval b, interval out with
  | Some (l1,h1), Some (l2,h2), Some (lo,hi) ->
    lemma_interval word language element integer boolean predicate a l1 h1;
    lemma_interval word language element integer boolean predicate b l2 h2;
    lemma_interval word language element integer boolean predicate out lo hi;
    lemma_interval_law kind l1 h1 l2 h2 lo hi;
    lemma_combined_congr kind (language a) (language b) (language out)
      (interval_language l1 h1) (interval_language l2 h2) (interval_language lo hi)
  | _,_,_ -> ()

let lemma_singleton word language boolean r u
  : Lemma (requires M.model word language boolean /\ M.singleton r == Some u)
    (ensures language r == R.re_to_re (word u) /\
      get_sort r == SortApp ReSymbol [get_sort u]) =
  match r with App _ [_] -> () | _ -> ()

let lemma_to_re_shape (u:expr)
  : Lemma (requires get_sort u == G.string_sort)
    (ensures M.singleton (M.to_re u) == Some u /\
      get_sort (M.to_re u) == H.string_regex_sort) =
  assert_norm (Q.sequence_sort G.string_sort);
  assert (M.to_re u == App (S.decl op_seq_to_re "str.to_re"
    [G.string_sort] H.string_regex_sort) [u])

let lemma_word_concat word language element integer boolean predicate u v
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort u == G.string_sort /\ get_sort v == G.string_sort)
    (ensures language (M.to_re (Q.concat_expr G.string_sort [u;v])) ==
      R.re_to_re (T.concat (word u) (word v))) =
  lemma_models word language element integer boolean predicate u;
  assert (get_sort (Q.concat_expr G.string_sort [u;v]) == G.string_sort);
  lemma_to_re_shape (Q.concat_expr G.string_sort [u;v]);
  lemma_singleton word language boolean
    (M.to_re (Q.concat_expr G.string_sort [u;v])) (Q.concat_expr G.string_sort [u;v]);
  Q.lemma_concat word element integer G.string_sort [u;v];
  R.lemma_concat_empty_r (word v)

let lemma_regex word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ regex_check x y)
    (ensures R.equiv (language x) (language y)) =
  lemma_language language x;
  match S.view x with
  | S.Union a b -> lemma_range_values word language element integer boolean predicate op_re_union a b y
  | S.Inter a b -> lemma_range_values word language element integer boolean predicate op_re_inter a b y
  | S.Diff a b -> lemma_range_values word language element integer boolean predicate op_re_diff a b y
  | S.Concat a b ->
    (match M.singleton a, M.singleton b with
     | Some u, Some v ->
       lemma_singleton word language boolean a u;
       lemma_singleton word language boolean b v;
       lemma_word_concat word language element integer boolean predicate u v;
       W.lemma_concat_to_re (word u) (word v)
     | _,_ -> ())
  | _ -> ()

let lemma_member_shape (s r:expr)
  : Lemma (requires get_sort s == G.string_sort /\ get_sort r == H.string_regex_sort)
    (ensures M.view (M.member s r) == M.Member s r /\ get_sort (M.member s r) == bool_sort) =
  assert_norm (Q.sequence_sort G.string_sort)

let lemma_equal_shape (s u:expr)
  : Lemma (requires get_sort s == G.string_sort /\ get_sort u == G.string_sort)
    (ensures M.view (C.equal s u) == M.Equal s u /\ get_sort (C.equal s u) == bool_sort) =
  assert_norm (Q.sequence_sort G.string_sort)

let lemma_member word language boolean s r
  : Lemma (requires M.model word language boolean /\
      get_sort s == G.string_sort /\ get_sort r == H.string_regex_sort)
    (ensures boolean (M.member s r) == true <==> R.mem (word s) (language r)) =
  lemma_member_shape s r

let lemma_member_source word language boolean e s r
  : Lemma (requires M.model word language boolean /\ M.view e == M.Member s r)
    (ensures get_sort r == SortApp ReSymbol [get_sort s] /\
      (boolean e == true <==> R.mem (word s) (language r))) =
  match e with App _ [_;_] -> () | _ -> ()

let lemma_word_equal word language boolean s u
  : Lemma (requires M.model word language boolean /\
      get_sort s == G.string_sort /\ get_sort u == G.string_sort)
    (ensures boolean (C.equal s u) == true <==> word s == word u) =
  lemma_equal_shape s u

let lemma_truth word language boolean b
  : Lemma (requires M.model word language boolean)
    (ensures boolean (C.truth b) == b) =
  match b with true -> () | false -> ()

let lemma_both word language boolean a b
  : Lemma (requires M.model word language boolean /\
      get_sort a == bool_sort /\ get_sort b == bool_sort)
    (ensures boolean (M.connective true [a;b]) == true <==> (boolean a /\ boolean b)) =
  assert (M.view (M.connective true [a;b]) == M.Connective true [a;b])

let lemma_boolean_choose (boolean:expr -> GTot bool) (c a b:expr)
  : Lemma (requires
      (forall c x y. get_sort c == bool_sort /\ get_sort x == bool_sort /\ get_sort y == bool_sort ==>
        boolean (H.choose c x y) == (if boolean c then boolean x else boolean y)) /\
      get_sort c == bool_sort /\ get_sort a == bool_sort /\ get_sort b == bool_sort)
    (ensures boolean (H.choose c a b) == (if boolean c then boolean a else boolean b)) = ()

let lemma_binary_sorts (r a b:expr)
  : Lemma (requires S.view r == S.Concat a b \/ S.view r == S.Union a b)
    (ensures get_sort a == get_sort r /\ get_sort b == get_sort r) =
  match r with App _ [_;_] -> () | _ -> ()

let lemma_empty_concat word language element integer boolean predicate s r a b out
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort s == G.string_sort /\ get_sort r == H.string_regex_sort /\
      S.view r == S.Concat a b /\ empty_concat s a b == Some out)
    (ensures boolean out == true <==> R.mem (word s) (language r)) =
  lemma_language language r;
  lemma_binary_sorts r a b;
  N.lemma_ground word language element integer boolean predicate s [];
  lemma_concat_nil (language a) (language b);
  match M.singleton b with
  | Some v ->
    lemma_singleton word language boolean b v;
    lemma_member_shape s a;
    lemma_equal_shape s v;
    lemma_word_equal word language boolean s v;
    lemma_member word language boolean s a;
    lemma_both word language boolean (M.member s a) (C.equal s v)
  | _ ->
    (match M.singleton a with
     | Some u ->
       lemma_singleton word language boolean a u;
       lemma_member_shape s b;
       lemma_equal_shape s u;
       lemma_word_equal word language boolean s u;
       lemma_member word language boolean s b;
       lemma_both word language boolean (C.equal s u) (M.member s b)
     | _ -> ())

let lemma_length_shape (s:expr)
  : Lemma (requires get_sort s == G.string_sort)
    (ensures C.integer_view (C.length s) == C.Length s /\
      Q.number (C.numeral 0) == Some 0 /\
      get_sort (C.length s) == Q.int_sort /\ get_sort (C.numeral 0) == Q.int_sort /\
      get_sort (C.equal (C.length s) (C.numeral 0)) == bool_sort) =
  assert_norm (Q.sequence_sort G.string_sort);
  assert_norm (Q.number (C.numeral 0) == Some 0)

let lemma_empty_test word language element integer boolean predicate s
  : Lemma (requires model word language element integer boolean predicate /\ get_sort s == G.string_sort)
    (ensures boolean (C.equal (C.length s) (C.numeral 0)) == true <==> word s == []) =
  lemma_length_shape s;
  lemma_models word language element integer boolean predicate s;
  assert (integer (C.length s) == C.integer_meaning word integer (C.length s));
  assert (integer (C.numeral 0) == C.integer_meaning word integer (C.numeral 0));
  lemma_length_zero (word s)

let lemma_optional_word (w:list int) (l:R.lang int) (c b:bool)
  : Lemma (requires (c == true <==> w == []) /\ (b == true <==> R.mem w l))
    (ensures (if c then true else b) == true <==> R.mem w (R.re_union (R.re_to_re []) l)) = ()

let lemma_epsilon_union word language element integer boolean predicate s r a b out
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort s == G.string_sort /\ get_sort r == H.string_regex_sort /\
      S.view r == S.Union a b /\ epsilon_union s a b == Some out)
    (ensures boolean out == true <==> R.mem (word s) (language r)) =
  lemma_language language r;
  lemma_binary_sorts r a b;
  match M.singleton a with
  | Some u ->
    lemma_singleton word language boolean a u;
    N.lemma_ground word language element integer boolean predicate u [];
    lemma_empty_test word language element integer boolean predicate s;
    lemma_member_shape s b;
    lemma_member word language boolean s b;
    lemma_truth word language boolean true;
    assert (get_sort (C.truth true) == bool_sort);
    lemma_length_shape s;
    lemma_boolean_choose boolean (C.equal (C.length s) (C.numeral 0)) (C.truth true) (M.member s b);
    lemma_optional_word (word s) (language b)
      (boolean (C.equal (C.length s) (C.numeral 0))) (boolean (M.member s b))
  | _ -> ()

let lemma_choose_shape (c u v:expr)
  : Lemma (requires get_sort c == bool_sort /\
      get_sort u == G.string_sort /\ get_sort v == G.string_sort)
    (ensures get_sort (H.choose c u v) == G.string_sort /\
      J.conditional (H.choose c u v) == Some (c,u,v)) =
  assert_norm (Q.sequence_sort G.string_sort)

let lemma_regex_choose language boolean predicate r c a b
  : Lemma (requires H.model language boolean predicate /\ H.view r == H.Conditional c a b)
    (ensures get_sort c == bool_sort /\
      language r == (if boolean c then language a else language b)) =
  match r with App _ [_;_;_] -> () | _ -> ()

let lemma_conditional word language element integer boolean predicate s r out
  : Lemma (requires model word language element integer boolean predicate /\
      get_sort s == G.string_sort /\ conditional_singletons s r == Some out)
    (ensures boolean out == true <==> R.mem (word s) (language r)) =
  match H.view r with
  | H.Conditional c a b ->
    lemma_regex_choose language boolean predicate r c a b;
    (match M.singleton a, M.singleton b with
     | Some u, Some v ->
       lemma_singleton word language boolean a u;
       lemma_singleton word language boolean b v;
       lemma_choose_shape c u v;
       J.lemma_conditional word element integer boolean (H.choose c u v) c u v;
       lemma_word_equal word language boolean s (H.choose c u v)
     | _,_ -> ())
  | _ -> ()

let lemma_boolean word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ boolean_rewrite x == Some y)
    (ensures boolean x == boolean y) =
  match M.view x with
  | M.Member s r ->
    lemma_member_source word language boolean x s r;
    (match S.view r with
     | S.Concat a b -> lemma_empty_concat word language element integer boolean predicate s r a b y
     | S.Union a b -> lemma_epsilon_union word language element integer boolean predicate s r a b y
     | _ -> lemma_conditional word language element integer boolean predicate s r y)
  | _ -> ()

let lemma_directed word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ directed x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y))) =
  if get_sort x = bool_sort then lemma_boolean word language element integer boolean predicate x y
  else lemma_regex word language element integer boolean predicate x y

let lemma_check_values word language element integer boolean predicate x y =
  if directed x y then lemma_directed word language element integer boolean predicate x y
  else lemma_directed word language element integer boolean predicate y x

let lemma_check_shape (x y:expr)
  : Lemma (requires check x y)
    (ensures Z3.Ast.Scope.scoped [] x /\ Z3.Ast.Scope.scoped [] y /\
      get_sort x == get_sort y /\
      (get_sort x == bool_sort \/ get_sort x == H.string_regex_sort)) = ()

let lemma_check (#base:sort -> Type0) sigma i rho project boolean_project
    word element integer boolean predicate x y =
  lemma_check_shape x y;
  lemma_check_values word (S.typed_language sigma i rho project) element integer boolean predicate x y;
  if get_sort x = bool_sort then (
    assert (boolean x == C.typed_boolean sigma i rho boolean_project x);
    assert (boolean y == C.typed_boolean sigma i rho boolean_project y))
