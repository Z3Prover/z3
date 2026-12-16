module Z3.Seq.DecimalDispatch

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module W = Z3.Seq.WordDispatch
module H = Z3.Seq.ConditionalDispatch
module E = Z3.Seq.ElementDispatch
module R = Z3.Seq.DecimalLaws
module A = Z3.Seq.Rewrites
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let lemma_to_view (e s:expr)
  : Lemma (requires to_view e == Some s)
    (ensures get_sort s == G.string_sort /\ e == to_expr s) =
  match e with App _ [_] -> () | _ -> ()

let lemma_concat_sorts (s a b:expr)
  : Lemma (requires get_sort s == G.string_sort /\ S.view s == S.Concat [a; b])
    (ensures get_sort a == G.string_sort /\ get_sort b == G.string_sort) =
  match s with
  | App f xs -> assert (S.same_sorts f.range xs /\ xs == [a; b])
  | _ -> ()

let lemma_numeral (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (n:int)
  : Lemma (requires C.model word element integer boolean)
    (ensures integer (C.numeral n) == n) =
  assert_norm (S.number (C.numeral n) == Some n)

let rec lemma_characters (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (cs:list int)
  : Lemma (requires model word element integer boolean /\ L.for_all G.valid_character cs)
    (ensures G.denote element (L.map G.character cs) == cs)
    (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_characters word element integer boolean rest

let lemma_codes (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (cs:list int)
  : Lemma (requires model word element integer boolean /\ codes e == Some cs)
    (ensures word e == cs) =
  match G.literal e with
  | Some _ ->
    (match e with App f [] -> lemma_characters word element integer boolean f.int_params | _ -> ())
  | None ->
    (match S.view e with
     | S.Unit c ->
       (match W.character_code c with
        | Some n -> assert (c == G.character n)
        | _ -> ())
     | _ -> ())

let lemma_empty (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
  : Lemma (requires model word element integer boolean)
    (ensures word (text []) == [] /\ get_sort (text []) == G.string_sort) =
  assert_norm (codes (text []) == Some [] /\ get_sort (text []) == G.string_sort);
  lemma_codes word element integer boolean (text []) []

let lemma_short (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model word element integer boolean /\ short e)
    (ensures Q.len (word e) <= 1) =
  match codes e with
  | Some cs -> lemma_codes word element integer boolean e cs
  | None -> (match S.view e with S.At _ _ | S.Unit _ | S.Empty -> () | _ -> ())

let rec has_singleton (s:list int) (cs:list int) : bool =
  match cs with [] -> false | c :: rest -> s = [c] || has_singleton s rest

let rec lemma_tests (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (s:expr) (cs:list int)
  : Lemma (requires model word element integer boolean /\ get_sort s == G.string_sort /\
      L.for_all G.valid_character cs)
    (ensures any boolean (digit_tests s cs) == has_singleton (word s) cs)
    (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest ->
    lemma_codes word element integer boolean (text [c]) [c];
    lemma_tests word element integer boolean s rest

let lemma_samples (s:list int)
  : Lemma (has_singleton s samples == R.single_digit s) =
  match s with
  | [] -> assert_norm (has_singleton [] samples == false)
  | c :: rest ->
    (match rest with
     | [] -> assert_norm (has_singleton [c] samples ==
         (c = 48 || c = 49 || c = 50 || c = 51 || c = 52 ||
          c = 53 || c = 54 || c = 55 || c = 56 || c = 57))
     | d :: tail -> assert_norm (has_singleton (c :: d :: tail) samples == false))

let rec lemma_tests_sorted (s:expr) (cs:list int)
  : Lemma (L.for_all (fun e -> get_sort e = bool_sort) (digit_tests s cs))
    (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_tests_sorted s rest

let lemma_digit_condition (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (s:expr)
  : Lemma (requires model word element integer boolean /\ get_sort s == G.string_sort)
    (ensures boolean (digit_condition s) == R.single_digit (word s)) =
  assert_norm (L.for_all G.valid_character samples);
  lemma_tests word element integer boolean s samples;
  lemma_tests_sorted s samples;
  lemma_samples (word s)

let lemma_choose_integer (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (b x y:expr)
  : Lemma (requires model word element integer boolean /\ get_sort b == bool_sort /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures integer (H.choose b x y) == (if boolean b then integer x else integer y)) =
  assert (H.conditional (H.choose b x y) == Some (b, x, y))

let lemma_product (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures integer (S.multiply_expr x y) == integer x * integer y) =
  assert (C.integer_view (S.multiply_expr x y) == C.Product x y)

let lemma_sum (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean /\
      get_sort x == S.int_sort /\ get_sort y == S.int_sort)
    (ensures integer (C.sum [x; y]) == integer x + integer y) =
  assert (C.integer_view (C.sum [x; y]) == C.Sum [x; y])

let lemma_nonnegative (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (n:expr)
  : Lemma (requires model word element integer boolean /\ get_sort n == S.int_sort)
    (ensures boolean (nonnegative n) == (integer n >= 0)) =
  assert_norm (get_sort (C.numeral 0) == S.int_sort);
  lemma_numeral word element integer boolean 0;
  assert (boolean (E.compare true n (C.numeral 0)) ==
    (integer n >= integer (C.numeral 0)))

let lemma_equal_string (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean /\
      get_sort x == G.string_sort /\ get_sort y == G.string_sort)
    (ensures boolean (C.equal x y) == (word x = word y)) =
  assert (C.boolean_view (C.equal x y) == C.Equal x y)

let lemma_string (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer boolean /\ rewrite_string e == Some out)
    (ensures word e == word out) =
  match from_view e with
  | None -> ()
  | Some n ->
    (match S.number n with
     | Some k -> lemma_codes word element integer boolean out (R.from_int k)
     | None ->
       (match to_view n with
        | Some s ->
          lemma_short word element integer boolean s;
          lemma_digit_condition word element integer boolean s;
          lemma_empty word element integer boolean;
          R.lemma_short_round_trip (word s)
        | _ -> ()))

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims'"
let lemma_append_sum (p t result value c:int)
  : Lemma (requires p == 10 * value /\ t == c - 48 /\ result == p + t)
          (ensures result == 10 * value + c - 48) = ()
#pop-options

let lemma_append_result (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (s:expr) (c:int{R.digit c})
  : Lemma (requires model word element integer boolean /\ get_sort s == G.string_sort)
    (ensures integer (append_result s c) ==
      (if word s = [] then c - 48
       else if R.to_int (word s) >= 0 then 10 * R.to_int (word s) + c - 48 else -1)) =
  lemma_empty word element integer boolean;
  lemma_codes word element integer boolean (unit c) [c];
  assert (integer (to_expr (unit c)) == c - 48);
  assert (integer (to_expr s) == R.to_int (word s));
  lemma_numeral word element integer boolean 10;
  lemma_numeral word element integer boolean (-1);
  lemma_nonnegative word element integer boolean (to_expr (unit c));
  lemma_nonnegative word element integer boolean (to_expr s);
  lemma_equal_string word element integer boolean s (text []);
  assert (boolean (nonnegative (to_expr (unit c))) == true);
  assert (boolean (nonnegative (to_expr s)) == (R.to_int (word s) >= 0));
  assert (boolean (C.equal s (text [])) == (word s = []));
  let t = to_expr (unit c) in
  let n = to_expr s in
  let product = S.multiply_expr (C.numeral 10) n in
  let sum = C.sum [product; t] in
  let inner = H.choose (nonnegative n) sum (C.numeral (-1)) in
  let middle = H.choose (nonnegative t) inner t in
  lemma_product word element integer boolean (C.numeral 10) n;
  assert (integer product == 10 * R.to_int (word s));
  lemma_sum word element integer boolean product t;
  lemma_append_sum (integer product) (integer t) (integer sum) (R.to_int (word s)) c;
  lemma_choose_integer word element integer boolean (nonnegative n) sum (C.numeral (-1));
  assert (integer inner == (if R.to_int (word s) >= 0
    then 10 * R.to_int (word s) + c - 48 else -1));
  lemma_choose_integer word element integer boolean (nonnegative t) inner t;
  assert (integer middle == integer inner);
  lemma_choose_integer word element integer boolean (C.equal s (text [])) t middle;
  assert_norm (append_result s c == H.choose (C.equal s (text [])) t middle)

let lemma_integer (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer boolean /\ rewrite_integer e == Some out)
    (ensures integer e == integer out) =
  match to_view e with
  | None -> ()
  | Some s ->
    lemma_to_view e s;
    (match codes s with
     | Some cs -> lemma_codes word element integer boolean s cs
     | None ->
       (match from_view s with
        | Some n ->
          R.lemma_round_trip (integer n);
          lemma_nonnegative word element integer boolean n;
          lemma_numeral word element integer boolean (-1);
          lemma_choose_integer word element integer boolean
            (nonnegative n) n (C.numeral (-1))
        | None ->
          (match S.view s with
           | S.Concat [a; b] ->
             lemma_concat_sorts s a b;
             A.lemma_concat_empty_r (word b);
             (match codes a with
              | Some [48] ->
                lemma_codes word element integer boolean a [48];
                lemma_empty word element integer boolean;
                lemma_equal_string word element integer boolean b (text []);
                lemma_numeral word element integer boolean 0;
                lemma_choose_integer word element integer boolean
                  (C.equal b (text [])) (C.numeral 0) (to_expr b);
                R.lemma_leading_zero (word b)
              | _ ->
                (match codes b with
                 | Some [c] ->
                   if R.digit c then (
                     lemma_codes word element integer boolean b [c];
                     R.lemma_append_digit (word a) c;
                     lemma_append_result word element integer boolean a c)
                 | _ -> ()))
           | _ -> ())))

let lemma_literal_equality (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (n:expr) (cs:list int)
  : Lemma (requires model word element integer boolean /\ get_sort n == S.int_sort)
    (ensures boolean (literal_equality n cs) == (R.from_int (integer n) = cs)) =
  R.lemma_equal_literal (integer n) cs;
  if cs = [] then (
    lemma_numeral word element integer boolean 0;
    assert (boolean (less n (C.numeral 0)) == (integer n < 0)))
  else
    let k = R.to_int cs in
    if k >= 0 && R.from_int k = cs then (
      lemma_numeral word element integer boolean k;
      assert (boolean (C.equal n (C.numeral k)) == (integer n = k)))
    else assert (boolean (C.truth false) == false)

let lemma_from_view (e n:expr)
  : Lemma (requires from_view e == Some n)
    (ensures get_sort n == S.int_sort /\ e == from_expr n) =
  match e with App _ [_] -> () | _ -> ()

let lemma_from_value (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (converted n:expr)
  : Lemma (requires model word element integer boolean /\ from_view converted == Some n)
    (ensures get_sort n == S.int_sort /\ word converted == R.from_int (integer n)) =
  lemma_from_view converted n

let lemma_boolean_shape (e out:expr)
  : Lemma (requires rewrite_boolean e == Some out)
    (ensures (match e with
      | App _ [a; b] ->
        get_sort a == G.string_sort /\ get_sort b == G.string_sort /\ e == C.equal a b /\
        (match from_view a, codes b with
         | Some n, Some cs -> out == literal_equality n cs
         | _, _ ->
           (match from_view b, codes a with
            | Some n, Some cs -> out == literal_equality n cs
            | _, _ -> False))
      | _ -> False)) =
  match e with App _ [_; _] -> () | _ -> ()

#push-options "--fuel 0 --ifuel 0"
let lemma_literal_operand (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (converted n literal:expr) (cs:list int)
  : Lemma (requires model word element integer boolean /\
      from_view converted == Some n /\ codes literal == Some cs)
    (ensures boolean (literal_equality n cs) == (word converted = word literal)) =
  lemma_from_value word element integer boolean converted n;
  lemma_codes word element integer boolean literal cs;
  lemma_literal_equality word element integer boolean n cs

let lemma_boolean (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer boolean /\ rewrite_boolean e == Some out)
    (ensures boolean e == boolean out) =
  lemma_boolean_shape e out;
  match e with
  | App _ [a; b] ->
    lemma_equal_string word element integer boolean a b;
    (match from_view a, codes b with
     | Some n, Some cs ->
       lemma_literal_operand word element integer boolean a n b cs
     | _, _ ->
       (match from_view b, codes a with
        | Some n, Some cs ->
         lemma_literal_operand word element integer boolean b n a cs
        | _, _ -> ()))
  | _ -> ()

#pop-options

let lemma_rewrite (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e out:expr) =
  if get_sort e = G.string_sort then lemma_string word element integer boolean e out
  else if get_sort e = S.int_sort then lemma_integer word element integer boolean e out
  else lemma_boolean word element integer boolean e out

let lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\ model word element integer boolean)
    (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == get_sort y /\
      (get_sort x == G.string_sort \/ get_sort x == S.int_sort \/ get_sort x == bool_sort) /\
      (get_sort x == G.string_sort ==> word x == word y) /\
      (get_sort x == S.int_sort ==> integer x == integer y) /\
      (get_sort x == bool_sort ==> boolean x == boolean y)) =
  (match rewrite x with Some out -> lemma_rewrite word element integer boolean x out | _ -> ());
  (match rewrite y with Some out -> lemma_rewrite word element integer boolean y out | _ -> ());
  if get_sort x = G.string_sort then () else if get_sort x = S.int_sort then () else ()

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr) =
  lemma_check_values word element integer boolean x y;
  if get_sort x = G.string_sort then () else if get_sort x = S.int_sort then () else ()
#pop-options
