module Z3.Bv.Conversion

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
open FStar.List.Tot
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = Z3.Bv.Linear
module M = FStar.Math.Lemmas
module P = Z3.Arith.Linear.Semantics
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module Slice = Z3.Bv.Slice

private let lemma_cast_shape (e:expr) (w:pos) (x:expr)
  : Lemma (requires D.scoped [] e /\ cast e == Some (w, x))
          (ensures D.scoped [] x /\ get_sort x == A.int_s /\
                   get_sort e == B.bv_sort w /\ w <= 4096) =
  match e with
  | App f [_] -> (match f.int_params with [_] -> () | _ -> ())
  | _ -> ()

private let lemma_integer_shape (e:expr) (signed:bool) (w:pos) (x:expr)
  : Lemma (requires D.scoped [] e /\ to_integer e == Some (signed, w, x))
          (ensures D.scoped [] x /\ get_sort x == B.bv_sort w /\
                   get_sort e == A.int_s /\ w <= 4096) =
  match e with
  | App f [_] -> (match f.int_params with [_] -> () | _ -> ())
  | _ -> ()

private let lemma_word_atom (number:expr -> GTot int) (w:int) (e:expr)
  : Lemma (requires get_sort e == B.bv_sort w)
          (ensures atom_number number e == number e) =
  match e with App f [_] -> (match f.int_params with [_] -> () | _ -> ()) | _ -> ()

private let lemma_word_atom_value (number:expr -> GTot int) (w:int) (e:expr)
  : Lemma (requires get_sort e == B.bv_sort w)
          (ensures L.value (L.atom e) (atom_number number) == number e) =
  lemma_word_atom number w e;
  assert_norm (L.value (L.atom e) (atom_number number) ==
               0 + (1 * atom_number number e + 0))

private let lemma_signed_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                              (w:pos) (x:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] x /\
                    get_sort x == B.bv_sort w /\ w <= 4096)
          (ensures L.value (signed_form w x) (atom_number number) == S.signed w (number x)) =
  match B.numeral x with
  | Some (q, n) -> BV.lemma_numeral_parts number truth x q n
  | None ->
    assert (to_integer (signed_key w x) == Some (true, w, x));
    assert (L.value (L.atom (signed_key w x)) (atom_number number) ==
            atom_number number (signed_key w x))

let rec lemma_word_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (fuel:nat) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ word_form fuel e == Some p)
          (ensures number e == L.value p (atom_number number))
          (decreases fuel) =
  assert (fuel > 0) by (FStar.Tactics.V2.smt_sync' 1 0);
  match get_sort e with
  | SortApp (BvSymbol w) [] ->
    (match B.numeral e with
     | Some (q, n) -> BV.lemma_numeral_parts number truth e q n
     | None ->
       (match B.concat_parts e with
        | Some c ->
          BV.lemma_concat_parts number truth e c;
          let left = Some?.v (word_form (fuel - 1) c.left) in
          let right = Some?.v (word_form (fuel - 1) c.right) in
          lemma_word_form number truth (fuel - 1) c.left left;
          lemma_word_form number truth (fuel - 1) c.right right;
          L.lemma_scaled (pow2 c.right_width) left (atom_number number);
          L.lemma_add (L.scale (pow2 c.right_width) left) right (atom_number number)
        | None ->
          (match extension e with
           | Some (z, false, n, x) ->
             Slice.lemma_classify e z (Slice.Extend false n x);
             assert (number e == number x % pow2 z);
             assert (0 <= number x /\ number x < pow2 n);
             M.pow2_plus (z - n) n;
             M.lemma_mult_le_right (pow2 n) 1 (pow2 (z - n));
             assert (pow2 n <= pow2 z) by (FStar.Tactics.V2.smt_sync' 0 0);
             M.small_mod (number x) (pow2 z);
             lemma_word_form number truth (fuel - 1) x p
           | _ ->
             assert (p == L.atom e) by (FStar.Tactics.V2.smt_sync' 1 0);
             lemma_word_atom_value number w e)))
  | _ -> ()

private let lemma_sign_bit (w:pos) (n:nat{n < pow2 w})
  : Lemma (K.bit n (w - 1) == (n >= pow2 (w - 1))) =
  let p = pow2 (w - 1) in
  M.lemma_div_lt n w (w - 1);
  assert_norm (pow2 1 == 2);
  M.small_div 0 p;
  M.lemma_div_le 0 n p;
  M.small_mod (n / p) 2;
  if n < p then M.small_div n p
  else if n / p = 0 then M.small_division_lemma_2 n p

private let lemma_signed_tail (number:expr -> GTot int) (truth:expr -> GTot bool)
                              (w:pos) (x t:expr)
  : Lemma (requires model number truth /\ D.scoped [] t /\ signed_tail w x t)
          (ensures get_sort t == A.int_s /\ number t == number x - pow2 w) =
  match t with
  | App _ [u; n] ->
    lemma_integer_shape u false w x;
    let op, _ = Some?.v (int_operation t) in
    assert (number u == number x);
    if op = A.Add then (
      assert (int_numeral n == Some (-pow2 w));
      assert (number n == -pow2 w))
    else (
      assert (int_numeral n == Some (pow2 w));
      assert (number n == pow2 w));
    assert (number t == int_calculate op (L.numbers [u; n] number))
  | _ -> ()

private let lemma_signed_conditional (number:expr -> GTot int) (truth:expr -> GTot bool)
                                     (e:expr) (w:pos) (x:expr)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\
                    signed_conditional e == Some (w, x))
          (ensures D.scoped [] x /\ get_sort x == B.bv_sort w /\ w <= 4096 /\
                   number e == S.signed w (number x)) =
  match e with
  | App _ [c; t; u] ->
    lemma_integer_shape u false w x;
    let address = Some?.v (Slice.bit_test c) in
    Slice.lemma_bit_test c address;
    lemma_signed_tail number truth w x t;
    lemma_sign_bit w (number x);
    assert (truth c == K.bit (number x) (w - 1));
    assert (number u == number x);
    assert (number e == (if truth c then number t else number u))
  | _ -> ()

private let lemma_int_combine (op:A.operation) (ps:list L.form)
                             (p:L.form) (number:expr -> GTot int)
  : Lemma (requires int_combine op ps == Some p)
          (ensures L.value p number == int_calculate op (L.values ps number)) =
  match op, ps with
  | A.Add, _ -> L.lemma_sum ps number
  | A.Mul, _ -> L.lemma_product ps p number
  | A.Sub, [q] -> L.lemma_scaled (-1) q number
  | A.Sub, q :: rest ->
    L.lemma_sum rest number;
    L.lemma_scaled (-1) (L.sum rest) number;
    L.lemma_add q (L.scale (-1) (L.sum rest)) number
  | _, _ -> ()

private let lemma_integer_atom (number:expr -> GTot int) (e:expr)
  : Lemma (requires to_integer e == None)
          (ensures L.value (L.atom e) (atom_number number) == number e) =
  assert (atom_number number e == number e);
  assert_norm (L.value (L.atom e) (atom_number number) ==
               0 + (1 * atom_number number e + 0))

let rec lemma_integer_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (fuel:nat) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ integer_form fuel e == Some p)
          (ensures number e == L.value p (atom_number number))
          (decreases %[fuel; 0]) =
  assert (fuel > 0) by (FStar.Tactics.V2.smt_sync' 1 0);
  match int_numeral e with
  | Some _ -> ()
  | None ->
    (match to_integer e with
     | Some (signed, w, x) ->
       lemma_integer_shape e signed w x;
       if signed then lemma_signed_form number truth w x
       else lemma_word_form number truth (fuel - 1) x p
     | None ->
       (match signed_conditional e with
        | Some (w, x) ->
          lemma_signed_conditional number truth e w x;
          lemma_signed_form number truth w x
        | None ->
          (match int_operation e with
           | Some (op, args) ->
             let ps = Some?.v (integer_forms (fuel - 1) args) in
             lemma_integer_forms number truth (fuel - 1) args ps;
             (match int_combine op ps with
              | Some q ->
                lemma_int_combine op ps q (atom_number number);
                assert (number e == int_calculate op (L.numbers args number))
              | None ->
                assert (p == L.atom e) by (FStar.Tactics.V2.smt_sync' 1 0);
                lemma_integer_atom number e)
           | None ->
             assert (p == L.atom e) by (FStar.Tactics.V2.smt_sync' 1 0);
             lemma_integer_atom number e)))

and lemma_integer_forms (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (fuel:nat) (args:list expr) (ps:list L.form)
  : Lemma (requires assumptions number truth /\ D.scoped_args [] args /\
                    integer_forms fuel args == Some ps)
          (ensures L.numbers args number == L.values ps (atom_number number))
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | x :: rest ->
    let p = Some?.v (integer_form fuel x) in
    let tail = Some?.v (integer_forms fuel rest) in
    lemma_integer_form number truth fuel x p;
    lemma_integer_forms number truth fuel rest tail

private let lemma_signed_modulus (w q:pos) (n:int)
  : Lemma (requires w <= q)
          (ensures S.signed q n % pow2 w == n % pow2 w) =
  if n >= pow2 (q - 1) then (
    M.pow2_multiplication_modulo_lemma_1 (-1) w q;
    BV.lemma_add_residues (pow2 w) n (-pow2 q) n 0)

private let lemma_cast_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                             (e:expr) (w:pos) (x:expr)
  : Lemma (requires model number truth /\ D.scoped [] e /\ cast e == Some (w, x))
          (ensures number e == number x % pow2 w) = ()

let rec lemma_modular_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (fuel:nat) (w:pos) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ modular_form fuel w e == Some p)
          (ensures number e % pow2 w == L.value p (atom_number number) % pow2 w)
          (decreases %[fuel; 0]) =
  assert (fuel > 0) by (FStar.Tactics.V2.smt_sync' 1 0);
  if get_sort e = A.int_s then (
    match to_integer e with
    | Some (true, q, x) ->
      if q >= w then (
        lemma_integer_shape e true q x;
        lemma_signed_modulus w q (number x);
        lemma_modular_form number truth (fuel - 1) w x p)
      else lemma_integer_form number truth (fuel - 1) e p
    | _ -> lemma_integer_form number truth (fuel - 1) e p)
  else match get_sort e with
  | SortApp (BvSymbol q) [] ->
    if q < w then lemma_word_form number truth (fuel - 1) e p
    else (match cast e with
          | Some (n, x) ->
            lemma_cast_shape e n x;
            lemma_cast_value number truth e n x;
            lemma_modular_form number truth (fuel - 1) w x p;
            M.pow2_modulo_modulo_lemma_1 (number x) w q
          | None ->
            (match B.extract_parts e with
             | Some s ->
               if s.low = 0 then (
                 BV.lemma_extract_parts number truth e s;
                 assert (q == s.high + 1) by (FStar.Tactics.V2.smt_sync' 1 0);
                 assert_norm (pow2 0 == 1);
                 BV.lemma_div_one (number s.operand);
                 assert (number e == number s.operand % pow2 q)
                   by (FStar.Tactics.V2.smt_sync' 0 0);
                 lemma_modular_form number truth (fuel - 1) w s.operand p;
                 M.pow2_modulo_modulo_lemma_1 (number s.operand) w q;
                 assert (number e % pow2 w == L.value p (atom_number number) % pow2 w)
                   by (FStar.Tactics.V2.smt_sync' 0 0))
               else lemma_word_form number truth (fuel - 1) e p
             | None ->
               (match extension e with
                | Some (z, signed, n, x) ->
                  Slice.lemma_classify e z (Slice.Extend signed n x);
                  assert (number e == (if signed then S.signed n (number x) else number x) % pow2 z);
                  M.pow2_modulo_modulo_lemma_1
                    (if signed then S.signed n (number x) else number x) w z;
                  if n >= w then (
                    if signed then lemma_signed_modulus w n (number x);
                    lemma_modular_form number truth (fuel - 1) w x p)
                  else if signed then lemma_signed_form number truth n x
                  else lemma_word_form number truth (fuel - 1) x p
                | None ->
                  (match e with
                   | App f args ->
                     (match L.classify f args with
                      | Some (z, op) ->
                        let ps = Some?.v (modular_forms (fuel - 1) w args) in
                        lemma_modular_forms number truth (fuel - 1) w args ps;
                        (match L.combine op ps with
                         | Some r ->
                           L.lemma_application number f args z op;
                           L.lemma_combine op ps r (atom_number number);
                           L.lemma_calculate_residues (pow2 w) op
                             (L.numbers args number) (L.values ps (atom_number number));
                           M.pow2_modulo_modulo_lemma_1
                             (L.calculate op (L.numbers args number)) w z
                         | None -> lemma_word_form number truth (fuel - 1) e p)
                      | None -> lemma_word_form number truth (fuel - 1) e p)
                   | _ -> lemma_word_form number truth (fuel - 1) e p))))
  | _ -> ()

and lemma_modular_forms (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (fuel:nat) (w:pos) (args:list expr) (ps:list L.form)
  : Lemma (requires assumptions number truth /\ D.scoped_args [] args /\
                    modular_forms fuel w args == Some ps)
          (ensures L.residues (pow2 w) (L.numbers args number) (L.values ps (atom_number number)))
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | x :: rest ->
    let p = Some?.v (modular_form fuel w x) in
    let tail = Some?.v (modular_forms fuel w rest) in
    lemma_modular_form number truth fuel w x p;
    lemma_modular_forms number truth fuel w rest tail

private let rec lemma_all_zero (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (requires P.all_zero ms) (ensures L.terms_value ms number == 0) (decreases ms) =
  match ms with [] -> () | _ :: rest -> lemma_all_zero rest number

private let lemma_exact_zero (p:L.form) (number:expr -> GTot int)
  : Lemma (requires exact_zero p) (ensures L.value p number == 0) =
  L.lemma_collect p.L.terms [] number;
  lemma_all_zero (P.collect p.L.terms []) number

private let lemma_difference (p q:L.form) (number:expr -> GTot int)
  : Lemma (L.value (difference p q) number == L.value p number - L.value q number) =
  L.lemma_scaled (-1) q number;
  L.lemma_add p (L.scale (-1) q) number

private let lemma_same_form (p q:L.form) (number:expr -> GTot int)
  : Lemma (requires same_form p q) (ensures L.value p number == L.value q number) =
  lemma_difference p q number;
  lemma_exact_zero (difference p q) number

private let lemma_numeric_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                               (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ numeric_form e == Some p)
          (ensures number e == L.value p (atom_number number) /\
                   (match get_sort e with
                    | SortApp IntSymbol [] -> True
                    | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096
                    | _ -> False)) =
  if get_sort e = A.int_s then lemma_integer_form number truth 64 e p
  else (
    lemma_word_form number truth 64 e p;
    match get_sort e with
    | SortApp (BvSymbol w) [] ->
      assert (w > 0 /\ w <= 4096) by (FStar.Tactics.V2.smt_sync' 1 0)
    | _ -> ())

private let lemma_word_equality (number:expr -> GTot int) (truth:expr -> GTot bool)
                               (w:pos) (x y:expr)
  : Lemma (requires BV.order_model number truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures truth (R.mk_eq_expr x y) == (number x = number y)) =
  ()

private let lemma_equation_value (left right value:int) (result:bool)
  : Lemma (requires value == left - right /\ result == (left = right))
          (ensures result == (value = 0)) = ()

private let lemma_equation_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                                (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ equation_form e == Some p)
          (ensures truth e == (L.value p (atom_number number) = 0)) =
  match e with
  | App f [x; y] ->
    let left = Some?.v (numeric_form x) in
    let right = Some?.v (numeric_form y) in
    assert (f == R.eq_decl (get_sort x) /\ get_sort x == get_sort y)
      by (FStar.Tactics.V2.smt_sync' 1 0);
    assert (e == R.mk_eq_expr x y) by (FStar.Tactics.V2.smt_sync' 1 0);
    assert (p == difference left right) by (FStar.Tactics.V2.smt_sync' 1 0);
    lemma_numeric_form number truth x left;
    lemma_numeric_form number truth y right;
    lemma_difference left right (atom_number number);
    assert (L.value p (atom_number number) == number x - number y)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    if get_sort x = A.int_s then assert (truth e == (number x = number y))
    else (match get_sort x with
          | SortApp (BvSymbol w) [] ->
            assert (w > 0) by (FStar.Tactics.V2.smt_sync' 0 0);
            assert (get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
              by (FStar.Tactics.V2.smt_sync' 1 0);
            lemma_word_equality number truth w x y
          | _ -> ());
    lemma_equation_value (number x) (number y) (L.value p (atom_number number)) (truth e)
  | _ -> ()

private let lemma_impossible_equality (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ impossible_equality e)
          (ensures not (truth e)) =
  match e with
  | App _ [x; y] ->
    (match to_integer x, int_numeral y with
     | Some (false, w, word), Some n ->
       lemma_integer_shape x false w word;
       assert (0 <= number word /\ number word < pow2 w);
       assert (number x == number word /\ number y == n);
       assert (get_sort y == A.int_s);
       assert (truth e == (number x = number y))
     | _, _ ->
       let n = Some?.v (int_numeral x) in
       let _, w, word = Some?.v (to_integer y) in
       lemma_integer_shape y false w word;
       assert (0 <= number word /\ number word < pow2 w);
       assert (number y == number word /\ number x == n);
       assert (get_sort x == A.int_s);
       assert (truth e == (number x = number y)))
  | _ -> ()

private let rec lemma_cast_arguments (number:expr -> GTot int) (truth:expr -> GTot bool)
                                    (w:pos) (xs ys:list expr)
  : Lemma (requires model number truth /\ D.scoped_args [] ys /\ cast_arguments w xs ys)
          (ensures L.residues (pow2 w) (L.numbers xs number) (L.numbers ys number))
          (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    lemma_cast_value number truth y w x;
    M.modulo_modulo_lemma (number x) (pow2 w) 1;
    lemma_cast_arguments number truth w rest tail
  | _, _ -> ()

private let lemma_cast_product (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires assumptions number truth /\ D.scoped [] a /\ D.scoped [] b /\ cast_product a b)
          (ensures number a == number b) =
  let w, x = Some?.v (cast a) in
  lemma_cast_shape a w x;
  lemma_cast_value number truth a w x;
  let _, xs = Some?.v (int_operation x) in
  match b with
  | App f args ->
    assert (int_operation x == Some (A.Mul, xs) /\ L.classify f args == Some (w, L.Mul))
      by (FStar.Tactics.V2.smt_sync' 1 0);
    lemma_cast_arguments number truth w xs args;
    assert (number x == int_calculate A.Mul (L.numbers xs number))
      by (FStar.Tactics.V2.smt_sync' 0 0);
    assert (number x == L.iproduct (L.numbers xs number))
      by (FStar.Tactics.V2.smt_sync' 1 0);
    L.lemma_application number f args w L.Mul;
    L.lemma_product_residues (pow2 w) (L.numbers xs number) (L.numbers args number)
  | _ -> ()

private let lemma_word_bounds (number:expr -> GTot int) (w:pos) (e:expr)
  : Lemma (requires BV.range_model number /\ D.scoped [] e /\ get_sort e == B.bv_sort w)
          (ensures 0 <= number e /\ number e < pow2 w) =
  ()

private let lemma_upper_bound (number:expr -> GTot int) (truth:expr -> GTot bool)
                              (w:pos) (e:expr)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ get_sort e == B.bv_sort w)
          (ensures 0 <= number e /\ number e <= upper_bound w e) =
  lemma_word_bounds number w e;
  match B.numeral e with
  | Some (q, n) ->
    assert (upper_bound w e == (if q = w then n else pow2 w - 1))
      by (FStar.Tactics.V2.smt_sync' 1 0);
    BV.lemma_numeral_parts number truth e q n
  | None ->
    (match B.concat_parts e with
     | Some c ->
       BV.lemma_concat_parts number truth e c;
       (match B.numeral c.left with
        | Some (q, n) ->
          assert (upper_bound w e ==
            (if c.left_width + c.right_width = w && q = c.left_width
             then (n + 1) * pow2 c.right_width - 1 else pow2 w - 1))
            by (FStar.Tactics.V2.norm [delta_only [`%upper_bound]];
                FStar.Tactics.V2.smt_sync' 0 0);
          BV.lemma_numeral_parts number truth c.left q n;
          assert (0 <= number c.right /\ number c.right < pow2 c.right_width);
          if c.left_width + c.right_width = w && q = c.left_width then (
            assert (number e == n * pow2 c.right_width + number c.right)
              by (FStar.Tactics.V2.smt_sync' 0 0);
            assert (number e <= (n + 1) * pow2 c.right_width - 1)
              by (FStar.Tactics.V2.smt_sync' 0 0));
          assert (0 <= number e /\ number e <= upper_bound w e)
            by (FStar.Tactics.V2.smt_sync' 0 0)
        | None ->
          assert (upper_bound w e == pow2 w - 1) by (FStar.Tactics.V2.smt_sync' 1 0))
     | None ->
       (match extension e with
        | Some (q, false, n, x) ->
          assert (upper_bound w e == (if q = w then pow2 n - 1 else pow2 w - 1))
            by (FStar.Tactics.V2.smt_sync' 1 0);
          Slice.lemma_classify e q (Slice.Extend false n x);
          assert (0 <= number x /\ number x < pow2 n);
          assert (number e == number x % pow2 q);
          M.pow2_plus (q - n) n;
          M.lemma_mult_le_right (pow2 n) 1 (pow2 (q - n));
          assert (pow2 n <= pow2 q) by (FStar.Tactics.V2.smt_sync' 0 0);
          M.small_mod (number x) (pow2 q);
          assert (number e <= pow2 n - 1) by (FStar.Tactics.V2.smt_sync' 0 0)
        | _ -> ()))

private let lemma_nonwrapping_binary (number:expr -> GTot int) (truth:expr -> GTot bool)
                                     (a b:expr)
  : Lemma (requires assumptions number truth /\ D.scoped [] a /\ D.scoped [] b /\
                    nonwrapping_binary a b)
          (ensures number a == number b) =
  let _, w, word = Some?.v (to_integer a) in
  lemma_integer_shape a false w word;
  match word, b with
  | App f [x; y], App _ [u; v] ->
    lemma_integer_shape u false w x;
    lemma_integer_shape v false w y;
    assert (number a == number word /\ number u == number x /\ number v == number y);
    lemma_upper_bound number truth w x;
    lemma_upper_bound number truth w y;
    let _, op = Some?.v (L.classify f [x; y]) in
    let iop, _ = Some?.v (int_operation b) in
    L.lemma_application number f [x; y] w op;
    assert (number b == int_calculate iop (L.numbers [u; v] number));
    assert_norm (L.numbers [x; y] number == [number x; number y]);
    assert_norm (L.numbers [u; v] number == [number u; number v]);
    if op = L.Add then (
      assert (iop == A.Add);
      assert (upper_bound w x + upper_bound w y < pow2 w)
        by (FStar.Tactics.V2.norm [delta_only [`%nonwrapping_binary]];
            FStar.Tactics.V2.smt_sync' 0 0);
      assert_norm (L.calculate L.Add [number x; number y] == number x + number y);
      assert_norm (int_calculate A.Add [number u; number v] == number u + number v);
      assert (0 <= number x + number y /\ number x + number y < pow2 w)
        by (FStar.Tactics.V2.smt_sync' 0 0);
      M.small_mod (number x + number y) (pow2 w);
      assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0))
    else (
      assert (op == L.Mul /\ iop == A.Mul);
      assert (upper_bound w x * upper_bound w y < pow2 w)
        by (FStar.Tactics.V2.norm [delta_only [`%nonwrapping_binary]];
            FStar.Tactics.V2.smt_sync' 0 0);
      assert_norm (L.calculate L.Mul [number x; number y] == number x * number y);
      assert_norm (int_calculate A.Mul [number u; number v] == number u * number v);
      M.lemma_mult_le_right (number x) (number y) (upper_bound w y);
      M.lemma_mult_le_left (upper_bound w y) (number x) (upper_bound w x);
      assert (0 <= number x * number y /\ number x * number y < pow2 w)
        by (FStar.Tactics.V2.smt_sync' 0 0);
      M.small_mod (number x * number y) (pow2 w);
      assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0))
  | _, _ -> ()

#push-options "--fuel 0 --ifuel 1"
let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires assumptions number truth /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   (match get_sort a with
                    | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096
                    | SortApp IntSymbol [] | SortApp BoolSymbol [] -> True
                    | _ -> False) /\
                   (if get_sort a = bool_sort then truth a == truth b else number a == number b)) =
  assert (D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b)
    by (FStar.Tactics.V2.smt_sync' 1 0);
  match get_sort a with
  | SortApp (BvSymbol w) [] ->
    assert (w > 0 /\ w <= 4096) by (FStar.Tactics.V2.smt_sync' 1 0);
    if cast_product a b then lemma_cast_product number truth a b
    else if cast_product b a then lemma_cast_product number truth b a
    else (
      assert (get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
        by (FStar.Tactics.V2.smt_sync' 1 0);
      lemma_word_bounds number w a;
      lemma_word_bounds number w b;
      let p = Some?.v (modular_form 64 w a) in
      let q = Some?.v (modular_form 64 w b) in
      lemma_modular_form number truth 64 w a p;
      lemma_modular_form number truth 64 w b q;
      lemma_difference p q (atom_number number);
      L.lemma_zero w (difference p q) (atom_number number);
      BV.lemma_add_residues (pow2 w)
        (L.value p (atom_number number) - L.value q (atom_number number))
        (L.value q (atom_number number)) 0 (L.value q (atom_number number));
      M.small_mod (number a) (pow2 w);
      M.small_mod (number b) (pow2 w))
  | SortApp IntSymbol [] ->
    if nonwrapping_binary a b then lemma_nonwrapping_binary number truth a b
    else if nonwrapping_binary b a then lemma_nonwrapping_binary number truth b a
    else (
      let p = Some?.v (integer_form 64 a) in
      let q = Some?.v (integer_form 64 b) in
      lemma_integer_form number truth 64 a p;
      lemma_integer_form number truth 64 b q;
      lemma_same_form p q (atom_number number))
  | SortApp BoolSymbol [] ->
    (match equation_form a, equation_form b with
     | Some p, Some q ->
       lemma_equation_form number truth a p;
       lemma_equation_form number truth b q;
       if same_form p q then lemma_same_form p q (atom_number number)
       else (
         lemma_same_form p (L.scale (-1) q) (atom_number number);
         L.lemma_scaled (-1) q (atom_number number))
     | _, _ ->
       if impossible_equality a then lemma_impossible_equality number truth a
       else lemma_impossible_equality number truth b)
  | _ -> ()
#pop-options
