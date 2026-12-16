module Z3.Regex.GroundDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module L = FStar.List.Tot

let lemma_models word language element integer boolean predicate e
  : Lemma (requires model word language element integer boolean predicate)
    (ensures language e == S.meaning (S.view e) language /\
      language e == H.meaning language boolean predicate e /\
      language e == K.meaning language e /\
      (boolean e == true <==> M.meaning word language boolean e)) = ()

let rec lemma_characters (element:expr -> GTot int) (es:list expr) (ns:list int)
  : Lemma (requires (forall n. G.valid_character n ==> element (G.character n) == n) /\
      characters es == Some ns)
    (ensures G.denote element es == ns) =
  match es with
  | [] -> ()
  | e::rest ->
    (match character e, characters rest with
     | Some _, Some tail -> lemma_characters element rest tail
     | _, _ -> ())

let lemma_ground word language element integer boolean predicate e w =
  match G.evaluate 16 e with
  | Some es ->
    G.lemma_evaluate word element integer boolean 16 e es;
    lemma_characters element es w
  | _ -> ()

let lemma_rotate (prefix:list int) (h:int) (rest:list int)
  : Lemma (Q.concat (Q.concat prefix [h]) rest == Q.concat prefix (h::rest)) =
  R.lemma_concat_assoc prefix [h] rest

let lemma_allchar (w:list int)
  : Lemma ((L.length w == 1) <==> R.mem w R.re_allchar) =
  match w with [] -> () | [_] -> () | _::_::_ -> ()

let lemma_star_empty (l:R.lang int)
  : Lemma (R.mem [] (R.re_star l)) =
  FStar.Classical.exists_intro (fun n -> R.mem [] (R.re_pow l n)) 0

let lemma_in_star (l:R.lang int) (w:list int)
  : Lemma (requires R.mem w l) (ensures R.mem w (R.re_star l)) =
  R.lemma_concat_empty_r w;
  R.intro_concat l (R.re_pow l 0) w w [];
  FStar.Classical.exists_intro (fun n -> R.mem w (R.re_pow l n)) 1

let lemma_star_step (l:R.lang int) (w:list int)
  : Lemma (requires R.mem w (R.re_concat l (R.re_star l)))
          (ensures R.mem w (R.re_star l)) =
  R.elim_concat l (R.re_star l) w (R.mem w (R.re_star l))
    (fun first last -> lemma_in_star l first; W.lemma_star_closed_concat l first last)

let partial (p:prop) (result:option bool) =
  forall b. result == Some b ==> (b == true <==> p)
let lemma_disjoin (p q:prop) (x y:option bool)
  : Lemma (requires partial p x /\ partial q y)
    (ensures partial (p \/ q) (disjoin x y)) =
  match x, y with
  | Some true, _ | _, Some true | Some false, Some false -> ()
  | _, _ -> ()
let lemma_conjoin (p q:prop) (x y:option bool)
  : Lemma (requires partial p x /\ partial q y)
    (ensures partial (p /\ q) (conjoin x y)) =
  match x, y with
  | Some false, _ | _, Some false | Some true, Some true -> ()
  | _, _ -> ()
let lemma_negate (p:prop) (x:option bool)
  : Lemma (requires partial p x)
    (ensures partial (~p) (negate x)) =
  match x with Some true | Some false | None -> ()

let lemma_diff_step (fuel:pos) (r x y:expr) (w:list int)
  : Lemma (requires S.view r == S.Diff x y)
    (ensures decide fuel r w ==
      conjoin (decide (fuel-1) x w) (negate (decide (fuel-1) y w))) = ()
let lemma_diff_mem (x y:R.lang int) (w:list int)
  : Lemma (R.mem w (R.re_diff x y) <==> (R.mem w x /\ ~(R.mem w y))) = ()

let rec lemma_decide word language element integer boolean predicate fuel r w b
  : Lemma (requires model word language element integer boolean predicate /\ decide fuel r w == Some b)
          (ensures decided language r w b)
          (decreases %[fuel; 0; 0]) =
  assert (fuel > 0);
  lemma_models word language element integer boolean predicate r;
  match S.view r with
  | S.Union x y | S.Inter x y | S.Diff x y ->
    (match decide (fuel-1) x w with
     | Some v -> lemma_decide word language element integer boolean predicate (fuel-1) x w v
     | _ -> ());
    (match decide (fuel-1) y w with
     | Some v -> lemma_decide word language element integer boolean predicate (fuel-1) y w v
     | _ -> ());
    let left = decide (fuel-1) x w in
    let right = decide (fuel-1) y w in
    assert (partial (R.mem w (language x)) left);
    assert (partial (R.mem w (language y)) right);
    (match S.view r with
     | S.Union _ _ -> lemma_disjoin (R.mem w (language x)) (R.mem w (language y)) left right
     | S.Inter _ _ -> lemma_conjoin (R.mem w (language x)) (R.mem w (language y)) left right
     | _ ->
       lemma_diff_step fuel r x y w;
       assert (language r == R.re_diff (language x) (language y));
       lemma_diff_mem (language x) (language y) w;
       lemma_negate (R.mem w (language y)) right;
       lemma_conjoin (R.mem w (language x)) (~(R.mem w (language y))) left (negate right))
  | S.Complement x ->
    (match decide (fuel-1) x w with
     | Some v ->
       lemma_decide word language element integer boolean predicate (fuel-1) x w v;
       assert (partial (R.mem w (language x)) (Some v));
       lemma_negate (R.mem w (language x)) (Some v)
     | _ -> ())
  | S.Concat x y -> lemma_split word language element integer boolean predicate (fuel-1) x y [] w
  | S.Star x ->
    if w = [] then lemma_star_empty (language x)
    else (
      lemma_split word language element integer boolean predicate (fuel-1) x r [] w;
      lemma_star_step (language x) w)
  | S.Empty | S.Full | S.Epsilon -> ()
  | _ ->
    (match M.singleton r with
     | Some e ->
       (match ground e with
        | Some xs ->
          lemma_ground word language element integer boolean predicate e xs;
          assert (language r == R.re_to_re (word e))
        | _ -> ())
     | _ ->
       match H.view r with
       | H.AllChar -> lemma_allchar w
       | _ ->
         (match range_view r with
          | Some (lo, hi) ->
            (match ground lo, ground hi with
             | Some ls, Some hs ->
               lemma_ground word language element integer boolean predicate lo ls;
               lemma_ground word language element integer boolean predicate hi hs;
               assert (R.equiv (language r) (R.re_range (range_test ls hs)))
             | _, _ -> ())
          | _ ->
            (match K.view r with
             | K.Bounded x lo hi ->
               (match loop (fuel-1) x lo (hi-lo) w with
                | Some n ->
                  lemma_loop word language element integer boolean predicate (fuel-1) x lo (hi-lo) w n;
                  FStar.Classical.exists_intro
                    (fun (k:nat{lo <= k /\ k <= hi}) -> R.mem w (R.re_pow (language x) k)) n
                | _ -> ())
             | _ -> ())))
and lemma_split word language element integer boolean predicate fuel x y prefix suffix
  : Lemma (requires model word language element integer boolean predicate /\ split fuel x y prefix suffix)
    (ensures R.mem (Q.concat prefix suffix) (R.re_concat (language x) (language y)))
    (decreases %[fuel; 2; L.length suffix]) =
  if decide fuel x prefix = Some true && decide fuel y suffix = Some true then (
    lemma_decide word language element integer boolean predicate fuel x prefix true;
    lemma_decide word language element integer boolean predicate fuel y suffix true;
    R.intro_concat (language x) (language y) (Q.concat prefix suffix) prefix suffix)
  else match suffix with
    | [] -> ()
    | h::rest ->
      lemma_split word language element integer boolean predicate fuel x y (Q.concat prefix [h]) rest;
      lemma_rotate prefix h rest
and lemma_power word language element integer boolean predicate fuel x n w
  : Lemma (requires model word language element integer boolean predicate /\ power fuel x n w)
    (ensures R.mem w (R.re_pow (language x) n))
    (decreases %[fuel; 1; 0]) =
  if n > 0 then (
    assert (fuel > 0);
    lemma_split_power word language element integer boolean predicate (fuel-1) x (n-1) [] w)
and lemma_split_power word language element integer boolean predicate fuel x n prefix suffix
  : Lemma (requires model word language element integer boolean predicate /\ split_power fuel x n prefix suffix)
    (ensures R.mem (Q.concat prefix suffix) (R.re_concat (language x) (R.re_pow (language x) n)))
    (decreases %[fuel; 2; L.length suffix]) =
  if decide fuel x prefix = Some true && power fuel x n suffix then (
    lemma_decide word language element integer boolean predicate fuel x prefix true;
    lemma_power word language element integer boolean predicate fuel x n suffix;
    R.intro_concat (language x) (R.re_pow (language x) n) (Q.concat prefix suffix) prefix suffix)
  else match suffix with
    | [] -> ()
    | h::rest ->
      lemma_split_power word language element integer boolean predicate fuel x n (Q.concat prefix [h]) rest;
      lemma_rotate prefix h rest
and lemma_loop word language element integer boolean predicate fuel x lo remaining w n
  : Lemma (requires model word language element integer boolean predicate /\ loop fuel x lo remaining w == Some n)
    (ensures lo <= n /\ n <= lo+remaining /\ R.mem w (R.re_pow (language x) n))
    (decreases %[fuel; 3; remaining]) =
  if power fuel x lo w then lemma_power word language element integer boolean predicate fuel x lo w
  else (
    assert (remaining > 0);
    lemma_loop word language element integer boolean predicate fuel x (lo+1) (remaining-1) w n)

let lemma_range_sort (e lo hi:expr)
  : Lemma (requires range_view e == Some (lo, hi))
    (ensures get_sort e == H.string_regex_sort /\ get_sort lo == G.string_sort /\
      S.regex_sort (get_sort e)) =
  assert_norm (S.regex_sort H.string_regex_sort)
let lemma_singleton_shape (e:expr)
  : Lemma (requires get_sort e == G.string_sort)
    (ensures M.singleton (M.to_re e) == Some e) = ()
let lemma_empty_shape (s:sort)
  : Lemma (requires S.regex_sort s)
    (ensures S.view (S.empty_expr s) == S.Empty) = ()
let lemma_range_step (e lo hi:expr) (ls hs:list int)
  : Lemma (requires range_view e == Some (lo, hi) /\
      ground lo == Some ls /\ ground hi == Some hs)
    (ensures rewrite_range e ==
      (match ls, hs with
       | [l], [h] ->
         if l > h then Some (S.empty_expr (get_sort e))
         else if l = h then Some (M.to_re lo) else None
       | _, _ -> Some (S.empty_expr (get_sort e)))) = ()
let lemma_equal_range_word (l:int) (w:list int)
  : Lemma (R.mem w (R.re_range (range_test [l] [l])) <==> w == [l]) =
  match w with [] -> () | [_] -> () | _::_::_ -> ()
let lemma_equal_range (l:int)
  : Lemma (R.equiv (R.re_range (range_test [l] [l])) (R.re_to_re [l])) =
  let proof (w:list int)
    : Lemma (R.mem w (R.re_range (range_test [l] [l])) <==> R.mem w (R.re_to_re [l])) =
    lemma_equal_range_word l w
  in FStar.Classical.forall_intro proof
let invalid_range (ls hs:list int) =
  match ls, hs with [l], [h] -> l > h | _, _ -> true
let lemma_invalid_range_word (ls hs w:list int)
  : Lemma (requires invalid_range ls hs)
    (ensures ~(R.mem w (R.re_range (range_test ls hs)))) =
  match w with [] -> () | [_] -> () | _::_::_ -> ()
let lemma_invalid_range (ls hs:list int)
  : Lemma (requires invalid_range ls hs)
    (ensures R.equiv (R.re_range (range_test ls hs)) R.re_empty) =
  let proof (w:list int)
    : Lemma (R.mem w (R.re_range (range_test ls hs)) <==> R.mem w R.re_empty) =
    lemma_invalid_range_word ls hs w
  in FStar.Classical.forall_intro proof

let lemma_range word language element integer boolean predicate e out =
  match range_view e with
  | Some (lo, hi) ->
    lemma_range_sort e lo hi;
    (match ground lo, ground hi with
     | Some ls, Some hs ->
       lemma_range_step e lo hi ls hs;
       lemma_ground word language element integer boolean predicate lo ls;
       lemma_ground word language element integer boolean predicate hi hs;
       assert (R.equiv (language e) (R.re_range (range_test ls hs)));
       (match ls, hs with
        | [l], [h] ->
          if l > h then (
            lemma_empty_shape (get_sort e);
            lemma_models word language element integer boolean predicate out;
            lemma_invalid_range ls hs)
          else if l = h then (
            lemma_singleton_shape lo;
            assert (language out == R.re_to_re (word lo));
            lemma_equal_range l)
        | _, _ ->
          lemma_empty_shape (get_sort e);
          lemma_models word language element integer boolean predicate out;
          lemma_invalid_range ls hs)
     | _, _ -> ())
  | _ -> ()

let lemma_directed word language element integer boolean predicate x y
  : Lemma (requires model word language element integer boolean predicate /\ directed x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (get_sort x <> bool_sort ==> R.equiv (language x) (language y))) =
  if get_sort x = bool_sort then (
    lemma_models word language element integer boolean predicate x;
    lemma_models word language element integer boolean predicate y;
    match M.view x with
    | M.Member subject r ->
      (match ground subject, membership x with
       | Some w, Some b ->
         lemma_ground word language element integer boolean predicate subject w;
         lemma_decide word language element integer boolean predicate 16 r w b
       | _, _ -> ())
    | _ -> ())
  else lemma_range word language element integer boolean predicate x y

let lemma_check_values word language element integer boolean predicate x y =
  if directed x y then lemma_directed word language element integer boolean predicate x y
  else lemma_directed word language element integer boolean predicate y x

let lemma_check (#base:sort -> Type0) sigma i rho project boolean_project
    word element integer boolean predicate x y =
  lemma_check_values word (S.typed_language sigma i rho project) element integer boolean predicate x y
