module Z3.Bv.Overflow

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arena.Bv.Semantics
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bv.Conversion
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = FStar.List.Tot
module Linear = Z3.Bv.Linear
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module Slice = Z3.Bv.Slice
module U = FStar.UInt

private let lemma_classify_shape (e:expr) (p:predicate)
  : Lemma (requires D.scoped [] e /\ classify e == Some p)
          (ensures p.width <= 4096 /\ (p.operation = B.op_nego \/ binary_tag p.operation) /\
                   D.scoped [] p.left /\ D.scoped [] p.right /\
                   get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width /\
                   get_sort e == bool_sort)
  =
  match e with
  | App f args ->
    (match f.int_params, f.interp, args with
     | [w], Some op, [x] ->
       assert (w > 0);
       assert (p == { width = w; operation = op; left = x; right = x });
       assert (f.domain == [B.bv_sort w]);
       assert (sorts_match [x] [B.bv_sort w])
     | [w], Some op, [x; y] ->
       assert (w > 0);
       assert (p == { width = w; operation = op; left = x; right = y });
       assert (f.domain == [B.bv_sort w; B.bv_sort w]);
       assert (sorts_match [x; y] [B.bv_sort w; B.bv_sort w])
     | _ -> ())
  | _ -> ()

private let lemma_classify (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (e:expr) (p:predicate)
  : Lemma (requires context number truth /\ D.scoped [] e /\ classify e == Some p)
          (ensures p.width <= 4096 /\ (p.operation = B.op_nego \/ binary_tag p.operation) /\
                   D.scoped [] p.left /\ D.scoped [] p.right /\
                   get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width /\
                   0 <= number p.left /\ number p.left < pow2 p.width /\
                   0 <= number p.right /\ number p.right < pow2 p.width /\
                   get_sort e == bool_sort /\
                   truth e == value p.width p.operation (number p.left) (number p.right))
  = lemma_classify_shape e p

private let lemma_application (number:expr -> GTot int) (truth:expr -> GTot bool)
                             (w:pos) (op:decl_kind) (x y:expr)
  : Lemma (requires context number truth /\ w <= 4096 /\ binary_tag op /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped [] (application w op [x; y]) /\
                   get_sort (application w op [x; y]) == bool_sort /\
                   truth (application w op [x; y]) == value w op (number x) (number y))
  =
  assert (classify (application w op [x; y]) ==
    Some { width = w; operation = op; left = x; right = y });
  assert (D.scoped [] (application w op [x; y]));
  lemma_classify number truth (application w op [x; y])
    { width = w; operation = op; left = x; right = y }

private let lemma_and (truth:expr -> GTot bool) (x y:expr)
  : Lemma (requires BV.boolean_model truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures D.scoped [] (conjunction x y) /\ get_sort (conjunction x y) == bool_sort /\
                   truth (conjunction x y) == (truth x && truth y))
  =
  BV.lemma_boolean_cons y [];
  BV.lemma_boolean_cons x [y];
  BV.lemma_boolean_junction truth [x; y]

private let lemma_not (truth:expr -> GTot bool) (x:expr)
  : Lemma (requires BV.boolean_model truth /\ D.scoped [] x /\ get_sort x == bool_sort)
          (ensures D.scoped [] (R.mk_not_expr x) /\ get_sort (R.mk_not_expr x) == bool_sort /\
                   truth (R.mk_not_expr x) == not (truth x))
  =
  BV.lemma_boolean_cons x [];
  BV.lemma_boolean_app R.not_decl [x]

private let lemma_boolean_eq (truth:expr -> GTot bool) (x y:expr)
  : Lemma (requires BV.boolean_model truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures D.scoped [] (R.mk_eq_expr x y) /\ get_sort (R.mk_eq_expr x y) == bool_sort /\
                   truth (R.mk_eq_expr x y) == (truth x = truth y))
  = BV.lemma_equality_shape x y

private let lemma_word_eq (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (w:pos) (x y:expr)
  : Lemma (requires BV.order_model number truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped [] (R.mk_eq_expr x y) /\ get_sort (R.mk_eq_expr x y) == bool_sort /\
                   truth (R.mk_eq_expr x y) == (number x = number y))
  = BV.lemma_equality_shape x y

private let lemma_arithmetic (number:expr -> GTot int) (w:pos) (op:decl_kind) (x y:expr)
  : Lemma (requires Linear.model number /\ w <= 4096 /\
                    (op = B.op_add \/ op = B.op_sub \/ op = B.op_mul) /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped [] (arithmetic w op x y) /\
                   get_sort (arithmetic w op x y) == B.bv_sort w /\
                   number (arithmetic w op x y) ==
                     (if op = B.op_add then number x + number y
                      else if op = B.op_sub then number x - number y
                      else number x * number y) % pow2 w)
  =
  match arithmetic w op x y with
  | App f args ->
    assert (args == [x; y]);
    assert (f.domain == [B.bv_sort w; B.bv_sort w]);
    assert (D.scoped_args [] [x; y]);
    assert (sorts_match [x; y] [B.bv_sort w; B.bv_sort w]);
    assert (D.scoped [] (App f args));
    let operator = if op = B.op_add then Linear.Add else if op = B.op_sub then Linear.Sub else Linear.Mul in
    assert (Linear.classify f args == Some (w, operator));
    Linear.lemma_application number f args w operator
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

private let lemma_bit_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (e:expr) (a:Slice.address)
  : Lemma (requires Slice.guard_model number truth /\ D.scoped [] e /\
                    Slice.bit_test e == Some a)
          (ensures truth e == K.bit (number a.argument) a.index)
  = ()

private let lemma_sign (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (w:pos) (x:expr)
  : Lemma (requires Slice.guard_model number truth /\ w <= 4096 /\
                    D.scoped [] x /\ get_sort x == B.bv_sort w)
          (ensures D.scoped [] (sign w x) /\ get_sort (sign w x) == bool_sort /\
                   truth (sign w x) == (number x >= pow2 (w - 1)))
  =
  assert (Slice.bit_test (sign w x) ==
    Some { Slice.width = w; Slice.argument = x; Slice.index = w - 1 });
  assert (D.scoped [] (sign w x));
  assert (get_sort (sign w x) == bool_sort);
  lemma_bit_value number truth (sign w x)
    { Slice.width = w; Slice.argument = x; Slice.index = w - 1 };
  assert (0 <= number x /\ number x < pow2 w);
  lemma_sign_bit w (number x)

private let lemma_sign_change (number:expr -> GTot int) (truth:expr -> GTot bool)
                             (w:pos) (x y:expr)
  : Lemma (requires Slice.guard_model number truth /\ w <= 4096 /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures
            D.scoped [] (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w y))) /\
            get_sort (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w y))) == bool_sort /\
            truth (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w y))) ==
              ((number x >= pow2 (w - 1)) <> (number y >= pow2 (w - 1))))
  =
  lemma_sign number truth w x;
  lemma_sign number truth w y;
  lemma_boolean_eq truth (sign w x) (sign w y);
  lemma_not truth (R.mk_eq_expr (sign w x) (sign w y))

private let lemma_extension_shape (signed:bool) (w:pos) (x:expr)
  : Lemma (requires D.scoped [] x /\ get_sort x == B.bv_sort w /\ w + w <= 4096)
          (ensures D.scoped [] (extension signed w x) /\
                   get_sort (extension signed w x) == B.bv_sort (w + w) /\
                   C.extension (extension signed w x) == Some (w + w, signed, w, x))
  =
  assert (sorts_match [x] [B.bv_sort w]);
  assert (D.scoped_args [] [x]);
  assert (L.map get_sort [x] == [B.bv_sort w]);
  if signed then (
    assert (Slice.classify (extension true w x) == Some (w + w, Slice.Extend true w x)))
  else (
    assert (Slice.classify (extension false w x) == Some (w + w, Slice.Extend false w x)))

private let lemma_extension_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                                 (e:expr) (w q:pos) (signed:bool) (x:expr)
  : Lemma (requires C.model number truth /\ D.scoped [] e /\
                    C.extension e == Some (w, signed, q, x))
          (ensures number e ==
            (if signed then S.signed q (number x) else number x) % pow2 w)
  = ()

private let lemma_extension (number:expr -> GTot int) (truth:expr -> GTot bool)
                            (signed:bool) (w:pos) (x:expr)
  : Lemma (requires context number truth /\ w + w <= 4096 /\
                    D.scoped [] x /\ get_sort x == B.bv_sort w)
          (ensures D.scoped [] (extension signed w x) /\
                   get_sort (extension signed w x) == B.bv_sort (w + w) /\
                   number (extension signed w x) ==
                     (if signed then S.signed w (number x) else number x) % pow2 (w + w))
  =
  lemma_extension_shape signed w x;
  lemma_extension_value number truth (extension signed w x) (w + w) w signed x

private let lemma_signed_comparison_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                                        (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires S.model number truth /\ D.scoped [] e /\ S.comparison e == Some c)
          (ensures truth e ==
            S.relation c.relation (S.signed c.width (number c.lhs)) (S.signed c.width (number c.rhs)))
  = ()

private let lemma_signed_compare (number:expr -> GTot int) (truth:expr -> GTot bool)
                                (w:pos) (x y:expr)
  : Lemma (requires context number truth /\ w <= 4096 /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped [] (S.compare w B.op_sle x y) /\
                   get_sort (S.compare w B.op_sle x y) == bool_sort /\
                   truth (S.compare w B.op_sle x y) ==
                     (S.signed w (number x) <= S.signed w (number y)))
  =
  assert (S.comparison (S.compare w B.op_sle x y) ==
    Some { B.width = w; B.relation = B.op_sle; B.lhs = x; B.rhs = y });
  assert (D.scoped [] (S.compare w B.op_sle x y));
  assert (get_sort (S.compare w B.op_sle x y) == bool_sort);
  lemma_signed_comparison_value number truth (S.compare w B.op_sle x y)
    { B.width = w; B.relation = B.op_sle; B.lhs = x; B.rhs = y }

private let lemma_width_bounds (w:pos)
  : Lemma (pow2 w == 2 * pow2 (w - 1) /\
           pow2 w <= pow2 (w + w) /\
           pow2 (w - 1) <= pow2 (w + w - 1) /\
           pow2 (w + w) == 2 * pow2 (w + w - 1))
  =
  M.pow2_double_mult (w - 1);
  M.pow2_plus w w;
  M.lemma_mult_le_right (pow2 w) 1 (pow2 w);
  M.pow2_plus (w - 1) w;
  M.lemma_mult_le_right (pow2 (w - 1)) 1 (pow2 w);
  M.pow2_double_mult (w + w - 1)

private let lemma_signed_representation (w:pos) (x:U.uint_t w)
  : Lemma (A.signed_value w x == S.signed w x)
  = ()

private let lemma_signed_signs (w:pos) (subtract:bool) (x y:U.uint_t w)
  : Lemma (value w (if subtract then B.op_ssubo else B.op_saddo) x y ==
    ((if subtract then (x >= pow2 (w - 1)) <> (y >= pow2 (w - 1))
      else (x >= pow2 (w - 1)) = (y >= pow2 (w - 1))) &&
     ((x >= pow2 (w - 1)) <>
      ((if subtract then x - y else x + y) % pow2 w >= pow2 (w - 1)))))
  =
  lemma_signed_representation w x;
  lemma_signed_representation w y;
  if subtract then A.signed_sub_overflow_signs w x y
  else A.signed_add_overflow_signs w x y

private let lemma_signed_product (w:pos) (x y:U.uint_t w)
  : Lemma (
    S.signed (w + w)
      ((S.signed w x % pow2 (w + w) * (S.signed w y % pow2 (w + w))) % pow2 (w + w))
    == S.signed w x * S.signed w y)
  =
  lemma_signed_representation w x;
  lemma_signed_representation w y;
  A.int2bv_mul (w + w) (A.signed_value w x) (A.signed_value w y);
  A.signed_product_widened w x y;
  lemma_signed_representation (w + w)
    (A.int2bv_value (w + w) (A.signed_value w x * A.signed_value w y))

#push-options "--fuel 0 --ifuel 0"
private let lemma_formula (number:expr -> GTot int) (truth:expr -> GTot bool) (p:predicate)
  : Lemma (requires context number truth /\ p.width <= 4096 /\
                    (p.operation = B.op_nego \/ binary_tag p.operation) /\
                    D.scoped [] p.left /\ D.scoped [] p.right /\
                    get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width /\
                    ((p.operation = B.op_umul_noovfl \/ p.operation = B.op_smul_noovfl \/
                      p.operation = B.op_smul_noudfl) ==> p.width + p.width <= 4096))
          (ensures D.scoped [] (formula p) /\ get_sort (formula p) == bool_sort /\
                   truth (formula p) == value p.width p.operation (number p.left) (number p.right))
  =
  let w = p.width in
  let op = p.operation in
  let x = p.left in
  let y = p.right in
  assert (0 <= number x /\ number x < pow2 w /\ 0 <= number y /\ number y < pow2 w);
  let nx : U.uint_t w = number x in
  let ny : U.uint_t w = number y in
  let half = pow2 (w - 1) in
  lemma_width_bounds w;
  if op = B.op_nego || op = B.op_sdivo then (
    BV.lemma_literal number truth w half;
    lemma_word_eq number truth w x (B.literal w half);
    if op = B.op_sdivo then (
      BV.lemma_literal number truth w (pow2 w - 1);
      lemma_word_eq number truth w y (B.literal w (pow2 w - 1));
      lemma_and truth (R.mk_eq_expr x (B.literal w half))
        (R.mk_eq_expr y (B.literal w (pow2 w - 1)));
      assert (formula p == conjunction (R.mk_eq_expr x (B.literal w half))
        (R.mk_eq_expr y (B.literal w (pow2 w - 1))));
      lemma_signed_representation w nx;
      lemma_signed_representation w ny;
      A.div_overflow_minimum_minus_one w nx ny)
    else A.neg_overflow_minimum w nx)
  else if op = B.op_uaddo || op = B.op_usubo then (
    let left = if op = B.op_uaddo then arithmetic w B.op_add x y else x in
    let right = if op = B.op_uaddo then x else y in
    if op = B.op_uaddo then (
      lemma_arithmetic number w B.op_add x y;
      A.unsigned_add_overflow_wrap w nx ny);
    BV.lemma_unsigned_shape w B.op_ult left right;
    BV.lemma_unsigned_parts number truth (B.unsigned w B.op_ult left right)
      { B.width = w; B.relation = B.op_ult; B.lhs = left; B.rhs = right })
  else if op = B.op_saddo || op = B.op_ssubo then (
    let result = arithmetic w (if op = B.op_saddo then B.op_add else B.op_sub) x y in
    lemma_arithmetic number w (if op = B.op_saddo then B.op_add else B.op_sub) x y;
    lemma_sign number truth w x;
    lemma_sign number truth w y;
    lemma_boolean_eq truth (sign w x) (sign w y);
    lemma_sign_change number truth w x result;
    let same = R.mk_eq_expr (sign w x) (sign w y) in
    if op = B.op_ssubo then lemma_not truth same;
    lemma_and truth (if op = B.op_saddo then same else R.mk_not_expr same)
      (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w result)));
    if op = B.op_saddo then lemma_signed_signs w false nx ny
    else (
      assert (op == B.op_ssubo);
      assert (number result == (nx - ny) % pow2 w);
      assert (truth same == ((nx >= half) = (ny >= half)));
      assert (truth (R.mk_not_expr same) == ((nx >= half) <> (ny >= half)));
      assert (truth (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w result))) ==
        ((nx >= half) <> (number result >= half)));
      assert (formula p == conjunction (R.mk_not_expr same)
        (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w result))));
      assert (truth (formula p) ==
        (((nx >= half) <> (ny >= half)) &&
         ((nx >= half) <> (number result >= half))));
      lemma_signed_signs w true nx ny))
  else if op = B.op_umulo then (
    lemma_application number truth w B.op_umul_noovfl x y;
    lemma_not truth (application w B.op_umul_noovfl [x; y]))
  else if op = B.op_smulo then (
    lemma_application number truth w B.op_smul_noovfl x y;
    lemma_application number truth w B.op_smul_noudfl x y;
    lemma_and truth (application w B.op_smul_noovfl [x; y])
      (application w B.op_smul_noudfl [x; y]);
    lemma_not truth (conjunction (application w B.op_smul_noovfl [x; y])
                                (application w B.op_smul_noudfl [x; y])))
  else (
    let signed = op <> B.op_umul_noovfl in
    let ex = extension signed w x in
    let ey = extension signed w y in
    let product = arithmetic (w + w) B.op_mul ex ey in
    lemma_extension number truth signed w x;
    lemma_extension number truth signed w y;
    lemma_arithmetic number (w + w) B.op_mul ex ey;
    if not signed then (
      M.pow2_plus w w;
      M.small_mod nx (pow2 (w + w));
      M.small_mod ny (pow2 (w + w));
      assert (number ex == nx /\ number ey == ny);
      A.unsigned_product_widened w nx ny;
      assert (number product == nx * ny);
      let high = B.order_slice (w + w) (w + w - 1) w product in
      BV.lemma_slice_shape (w + w) (w + w - 1) w product;
      BV.lemma_extract_parts number truth high
        { B.source_width = w + w; B.high = w + w - 1; B.low = w; B.operand = product };
      BV.lemma_literal number truth w 0;
      lemma_word_eq number truth w high (B.literal w 0);
      BV.lemma_div_bound w w (number product);
      M.small_mod (number product / pow2 w) (pow2 w);
      assert (number high == nx * ny / pow2 w);
      A.unsigned_mul_overflow_high w nx ny)
    else (
      let bound = if op = B.op_smul_noovfl then half - 1 else pow2 (w + w) - half in
      M.pow2_plus w w;
      lemma_signed_representation w nx;
      lemma_signed_representation w ny;
      lemma_signed_product w nx ny;
      assert (S.signed (w + w) (number product) == S.signed w nx * S.signed w ny);
      BV.lemma_literal number truth (w + w) bound;
      if op = B.op_smul_noovfl then (
        lemma_signed_compare number truth (w + w) product (B.literal (w + w) bound);
        assert (S.signed (w + w) (number (B.literal (w + w) bound)) == half - 1))
      else (
        lemma_signed_compare number truth (w + w) (B.literal (w + w) bound) product;
        assert (S.signed (w + w) (number (B.literal (w + w) bound)) == -half))))
#pop-options

private let lemma_trivial (w:pos) (op:decl_kind) (x y:U.uint_t w)
  : Lemma (requires
      (op = B.op_umul_noovfl /\ (x = 0 \/ y = 0 \/ x = 1 \/ y = 1)) \/
      ((op = B.op_smul_noovfl \/ op = B.op_smul_noudfl) /\
       (x = 0 \/ y = 0 \/ (w > 1 /\ (x = 1 \/ y = 1)))))
          (ensures value w op x y)
  =
  S.lemma_signed_bounds w x;
  S.lemma_signed_bounds w y;
  if w > 1 then (
    M.pow2_plus 1 (w - 2);
    assert_norm (pow2 1 == 2);
    assert (pow2 (w - 1) > 1))

let lemma_rewrite number truth e result =
  match classify e with
  | None -> ()
  | Some p ->
    lemma_classify number truth e p;
    match B.numeral p.left, B.numeral p.right with
    | Some (a, x), Some (b, y) ->
      BV.lemma_numeral_parts number truth p.left a x;
      BV.lemma_numeral_parts number truth p.right b y
    | left, right ->
      (match left with
       | Some (a, x) -> BV.lemma_numeral_parts number truth p.left a x
       | None -> ());
      (match right with
       | Some (b, y) -> BV.lemma_numeral_parts number truth p.right b y
       | None -> ());
      let w = p.width in
      let op = p.operation in
      let zero = left = Some (w, 0) || right = Some (w, 0) in
      let one = left = Some (w, 1) || right = Some (w, 1) in
      if (op = B.op_umul_noovfl && (zero || one)) ||
         ((op = B.op_smul_noovfl || op = B.op_smul_noudfl) && (zero || (w > 1 && one)))
      then lemma_trivial w op (number p.left) (number p.right)
      else lemma_formula number truth p

private let lemma_multiply_complement (w:pos) (signed:bool) (x y:int)
  : Lemma (
    value w (if signed then B.op_smulo else B.op_umulo) x y ==
    not (if signed then value w B.op_smul_noovfl x y && value w B.op_smul_noudfl x y
         else value w B.op_umul_noovfl x y))
  = ()

#push-options "--fuel 0 --ifuel 0"
private let lemma_definition (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires context number truth /\ D.scoped [] e /\ definition e == Some result)
          (ensures get_sort e == bool_sort /\ get_sort result == bool_sort /\ truth e == truth result)
  =
  match classify e with
  | None -> ()
  | Some p ->
    lemma_classify number truth e p;
    if p.operation = B.op_umulo then (
      let upper = { p with operation = B.op_umul_noovfl } in
      lemma_formula number truth upper;
      lemma_not truth (formula upper);
      lemma_multiply_complement p.width false (number p.left) (number p.right))
    else if p.operation = B.op_smulo then (
      let upper = { p with operation = B.op_smul_noovfl } in
      let lower = { p with operation = B.op_smul_noudfl } in
      lemma_formula number truth upper;
      lemma_formula number truth lower;
      lemma_and truth (formula upper) (formula lower);
      lemma_not truth (conjunction (formula upper) (formula lower));
      lemma_multiply_complement p.width true (number p.left) (number p.right))
    else lemma_formula number truth p
#pop-options

let lemma_check number truth a b =
  if rewrite a = Some b then lemma_rewrite number truth a b
  else if rewrite b = Some a then lemma_rewrite number truth b a
  else if definition a = Some b then lemma_definition number truth a b
  else lemma_definition number truth b a
