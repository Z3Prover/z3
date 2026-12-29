module Z3.Regex.RangeEmptinessDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module K = Z3.Seq.CharacterDispatch
module R = Z3.Regex.Semantics
module W = Z3.Seq.Semantics
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let lemma_native_shapes ()
  : Lemma (S.regex_sort regex_sort /\
      S.view (S.empty_expr regex_sort) == S.Empty /\
      get_sort (S.empty_expr regex_sort) == regex_sort) =
  assert_norm (S.regex_sort regex_sort);
  assert_norm (S.view (S.empty_expr regex_sort) == S.Empty);
  assert_norm (get_sort (S.empty_expr regex_sort) == regex_sort)

let lemma_models word element integer language boolean (e:expr)
  : Lemma (requires model word element integer language boolean)
    (ensures language e == S.meaning (S.view e) language /\
      (boolean e == true <==> boolean_meaning boolean e)) = ()

let lemma_concat_empty (#a:eqtype) (left right:R.lang a)
  : Lemma (empty_language (R.re_concat left right) <==>
      empty_language left \/ empty_language right) =
  if empty_language (R.re_concat left right) &&
     not (empty_language left) && not (empty_language right) then (
    assert (exists (x:list a). R.mem x left);
    assert (exists (y:list a). R.mem y right);
    FStar.Classical.exists_elim False #(list a) #(fun x -> R.mem x left) ()
      (fun x ->
        FStar.Classical.exists_elim False #(list a) #(fun y -> R.mem y right) ()
          (fun y -> R.intro_concat left right (W.concat x y) x y)))

let rec lemma_denote_length (element:expr -> GTot int) (xs:list expr)
  : Lemma (L.length (G.denote element xs) == L.length xs) =
  match xs with [] -> () | _ :: rest -> lemma_denote_length element rest

let lemma_bad_length word element integer boolean (x:expr)
  : Lemma (requires K.model word element integer boolean /\
      get_sort x == G.string_sort /\ bad_length x)
    (ensures L.length (word x) <> 1) =
  match G.evaluate 16 x with
  | Some xs ->
    G.lemma_evaluate word element integer boolean 16 x xs;
    lemma_denote_length element xs
  | _ -> ()

let lemma_range_empty word element integer language boolean (e:expr)
  : Lemma (requires model word element integer language boolean)
    (ensures (match range_empty e with
      | Some b -> empty_language (language e) <==> b
      | None -> True)) =
  match range_view e with
  | Some (x, y) ->
    if bad_length x then lemma_bad_length word element integer boolean x
    else if bad_length y then lemma_bad_length word element integer boolean y
    else (match K.word_value x, K.word_value y with
      | Some [lo], Some [hi] ->
        K.lemma_word_value word element integer boolean x [lo];
        K.lemma_word_value word element integer boolean y [hi];
        if lo <= hi then (
          let c : character = lo in
          assert (R.mem [c] (language e)))
      | _, _ -> ())
  | _ -> ()

let lemma_singleton_model word element integer language boolean (x:expr)
  : Lemma (requires model word element integer language boolean /\ get_sort x == G.string_sort)
    (ensures language (M.to_re x) == R.re_to_re (characters (word x))) =
  assert (M.singleton (M.to_re x) == Some x)

let lemma_singleton_range (c:character)
  : Lemma (R.equiv (R.re_range #character (fun x -> c <= x && x <= c)) (R.re_to_re [c])) =
  let pointwise (w:list character)
    : Lemma (R.mem w (R.re_range #character (fun x -> c <= x && x <= c)) <==>
        R.mem w (R.re_to_re [c])) =
    match w with [] -> () | [_] -> () | _ :: _ :: _ -> () in
  FStar.Classical.forall_intro pointwise

let lemma_equal_range (lo hi:int)
  : Lemma (requires G.valid_character lo /\ G.valid_character hi /\ lo == hi)
    (ensures R.equiv (range_language [lo] [hi]) (R.re_to_re (characters [lo]))) =
  let c : character = lo in
  assert (characters [lo] == [c]);
  lemma_singleton_range c

let lemma_character_universe ()
  : Lemma (R.equiv (range_language [0] [196607]) R.re_allchar) =
  let pointwise (w:list character)
    : Lemma (R.mem w (range_language [0] [196607]) <==> R.mem w R.re_allchar) =
    match w with [] -> () | [c] -> assert (0 <= c /\ c <= 196607) | _ :: _ :: _ -> () in
  FStar.Classical.forall_intro pointwise

let lemma_rewrite_range word element integer language boolean e out =
  lemma_native_shapes ();
  match range_view e with
  | Some (x, y) ->
    if bad_length x || bad_length y then (
      lemma_range_empty word element integer language boolean e;
      lemma_models word element integer language boolean out)
    else
      (match K.word_value x, K.word_value y with
       | Some [lo], Some [hi] ->
         if hi < lo then (
           lemma_range_empty word element integer language boolean e;
           lemma_models word element integer language boolean out)
         else (
           K.lemma_word_value word element integer boolean x [lo];
           K.lemma_word_value word element integer boolean y [hi];
           lemma_singleton_model word element integer language boolean x;
           lemma_equal_range lo hi)
       | _, _ -> ())
  | _ -> ()

let lemma_empty_test word element integer language boolean (r:expr)
  : Lemma (requires model word element integer language boolean /\
      get_sort r == regex_sort)
    (ensures boolean (is_empty r) == true <==> empty_language (language r)) =
  lemma_native_shapes ();
  let n = S.empty_expr regex_sort in
  assert (S.view n == S.Empty);
  assert (get_sort n == regex_sort);
  assert (equality_view (is_empty r) == Some (r, n));
  assert (boolean (is_empty r) == true <==> R.equiv (language r) (language n));
  lemma_models word element integer language boolean n;
  assert (language n == R.re_empty)

let lemma_boolean_pair word element integer language boolean (both:bool) (x y:expr)
  : Lemma (requires model word element integer language boolean /\
      get_sort x == bool_sort /\ get_sort y == bool_sort)
    (ensures boolean (M.connective both [x; y]) ==
      (if both then boolean x && boolean y else boolean x || boolean y)) =
  let e = M.connective both [x; y] in
  assert (M.view e == M.Connective both [x; y]);
  lemma_models word element integer language boolean e

let lemma_boolean_constant word element integer language boolean (b:bool)
  : Lemma (requires model word element integer language boolean)
    (ensures boolean (C.truth b) == b) =
  assert (M.view (C.truth b) == M.Constant b);
  lemma_models word element integer language boolean (C.truth b)

let lemma_union_empty (#a:eqtype) (left right:R.lang a)
  : Lemma (empty_language (R.re_union left right) <==>
      empty_language left /\ empty_language right) = ()

let lemma_distribute word element integer language boolean (x y z:expr)
  : Lemma (requires model word element integer language boolean /\
      get_sort x == regex_sort /\ get_sort y == regex_sort /\ get_sort z == regex_sort)
    (ensures R.equiv (language (distribute x y z))
      (R.re_inter (R.re_union (language x) (language y)) (language z))) =
  lemma_native_shapes ();
  let left = H.binary Z3.Ast.Tags.op_re_inter "re.inter" x z in
  let right = H.binary Z3.Ast.Tags.op_re_inter "re.inter" y z in
  assert (S.view left == S.Inter x z);
  assert (S.view right == S.Inter y z);
  assert (S.view (distribute x y z) == S.Union left right);
  lemma_models word element integer language boolean left;
  lemma_models word element integer language boolean right;
  lemma_models word element integer language boolean (distribute x y z)

let lemma_rewrite_empty word element integer language boolean (r out:expr)
  : Lemma (requires model word element integer language boolean /\
      get_sort r == regex_sort /\ rewrite_empty r == Some out)
    (ensures boolean out == true <==> empty_language (language r)) =
  lemma_models word element integer language boolean r;
  lemma_models word element integer language boolean out;
  lemma_boolean_constant word element integer language boolean true;
  lemma_boolean_constant word element integer language boolean false;
  match S.view r with
  | S.Empty -> ()
  | S.Full ->
    assert (language r == R.re_full);
    assert (R.mem [] (language r))
  | S.Epsilon ->
    assert (language r == R.re_to_re []);
    assert (R.mem [] (language r))
  | S.Star a ->
    FStar.Classical.exists_intro (fun n -> R.mem [] (R.re_pow (language a) n)) 0
  | S.Union a b | S.Concat a b ->
    lemma_empty_test word element integer language boolean a;
    lemma_empty_test word element integer language boolean b;
    if S.view r = S.Concat a b then (
      lemma_concat_empty (language a) (language b);
      lemma_boolean_pair word element integer language boolean false (is_empty a) (is_empty b))
    else (
      lemma_union_empty (language a) (language b);
      lemma_boolean_pair word element integer language boolean true (is_empty a) (is_empty b))
  | S.Inter a b ->
    (match S.view a, S.view b with
     | S.Union x y, _ ->
       lemma_models word element integer language boolean a;
       lemma_distribute word element integer language boolean x y b;
       lemma_empty_test word element integer language boolean (distribute x y b)
     | _, S.Union x y ->
       lemma_models word element integer language boolean b;
       lemma_distribute word element integer language boolean x y a;
       lemma_empty_test word element integer language boolean (distribute x y a)
     | _, _ -> ())
  | _ ->
    (match M.singleton r with
     | Some x -> assert (R.mem (characters (word x)) (language r))
     | _ ->
       if H.view r = H.AllChar then assert (R.mem [0] (language r))
       else lemma_range_empty word element integer language boolean r)

let lemma_rewrite_boolean word element integer language boolean e out =
  match equality_view e with
  | Some (x, y) ->
    assert (boolean e == true <==> R.equiv (language x) (language y));
    lemma_models word element integer language boolean x;
    lemma_models word element integer language boolean y;
    if S.view y = S.Empty then
      lemma_rewrite_empty word element integer language boolean x out
    else lemma_rewrite_empty word element integer language boolean y out
  | _ -> ()

let lemma_check_values word element integer language boolean x y =
  if get_sort x = bool_sort then
    if rewrite_boolean x = Some y then
      lemma_rewrite_boolean word element integer language boolean x y
    else lemma_rewrite_boolean word element integer language boolean y x
  else if rewrite_range x = Some y then
    lemma_rewrite_range word element integer language boolean x y
  else lemma_rewrite_range word element integer language boolean y x

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#base:sort -> Type0) sigma i rho regex_project boolean_project
    word element integer language boolean x y =
  lemma_check_values word element integer language boolean x y;
  assert (Z3.Ast.Scope.scoped [] x /\ Z3.Ast.Scope.scoped [] y /\
    get_sort x == get_sort y);
  if get_sort x = bool_sort then (
    assert (boolean x == C.typed_boolean sigma i rho boolean_project x);
    assert (boolean y == C.typed_boolean sigma i rho boolean_project y);
    assert (boolean_project bool_sort (V.evaluate sigma i [] rho x) ==
      boolean_project bool_sort (V.evaluate sigma i [] rho y)))
  else (
    assert (get_sort x == regex_sort);
    assert (R.equiv (language x) (S.typed_language sigma i rho regex_project x));
    assert (R.equiv (language y) (S.typed_language sigma i rho regex_project y));
    assert (R.equiv (regex_project regex_sort (V.evaluate sigma i [] rho x))
      (regex_project regex_sort (V.evaluate sigma i [] rho y))))
#pop-options
