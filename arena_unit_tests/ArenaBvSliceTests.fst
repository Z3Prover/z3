module ArenaBvSliceTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Checker.InMemory
module B = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module S = Z3.Bv.Slice
module T = ArenaBvLinearTests
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax

let rec sum_widths (ws:list int) : Tot int (decreases ws) =
  match ws with [] -> 0 | w :: rest -> w + sum_widths rest

let concat (ws:list int) (args:list expr) : expr =
  App { decl_name = "concat"; domain = L.map get_sort args; range = B.bv_sort (sum_widths ws);
        interp = Some B.op_concat; int_params = ws } args

let extract (w:pos) (hi low:nat) (x:expr) : expr =
  App { decl_name = "extract"; domain = [B.bv_sort w]; range = B.bv_sort (hi - low + 1);
        interp = Some B.op_extract; int_params = [w; hi; low] } [x]

let extend (signed:bool) (w:pos) (extra:nat) (x:expr) : expr =
  App { decl_name = "extend"; domain = [B.bv_sort w]; range = B.bv_sort (w + extra);
        interp = Some (if signed then B.op_sign_extend else B.op_zero_extend);
        int_params = [w; extra] } [x]

let cases (w:pos) : bool =
  let x = T.variable w "x" in let y = T.variable w "y" in
  let joined = concat [w; w] [x; y] in
  C.check (extract (2 * w) (2 * w - 1) w joined) x &&
  C.check (extract (2 * w) (w - 1) 0 joined) y &&
  C.check (extract w (w - 1) 0 x) x &&
  C.check (extend false w 3 x) (concat [3; w] [T.num 3 0; x]) &&
  C.check (extend false (w + 1) 2 (extend false w 1 x)) (extend false w 3 x) &&
  C.check (extend true (w + 1) 2 (extend true w 1 x)) (extend true w 3 x) &&
  C.check (extend true (w + 1) 2 (extend false w 1 x)) (extend false w 3 x) &&
  C.check (extract (w + 3) (w + 2) w (extend false w 3 x)) (T.num 3 0) &&
  not (C.check joined (concat [w; w] [y; x]))

let x = T.variable 8 "x"
let y = T.variable 8 "y"
let split = concat [3; 5] [extract 8 7 5 x; extract 8 4 0 x]
let nested = extract 6 3 1 (extract 8 6 1 x)
let flat = extract 8 4 2 x
let crossing = extract 16 11 4 (concat [8; 8] [x; y])
let crossing_target = concat [4; 4] [extract 8 3 0 x; extract 8 7 4 y]
let sign_fill = extract 11 10 8 (extend true 8 3 x)
let sign_bit = extract 8 7 7 x
let sign_target = concat [1; 1; 1] [sign_bit; sign_bit; sign_bit]
let bad_concat = concat [4; 4] [x; y]
let bad_extract = extract 8 8 8 x

let rec deep (n:nat) (e:expr) : Tot expr (decreases n) =
  if n = 0 then e else extend false 8 0 (deep (n - 1) e)

let high_bit_wrong : bool =
  let a = T.variable 64 "a" in
  not (S.check (concat [1; 64] [T.num 1 1; a]) (concat [1; 64] [T.num 1 0; a]))

let composed_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let joined = concat [w; w] [a; b] in
  let swapped = concat [w; w] [b; a] in
  let mask = concat [w; w] [T.num w (pow2 w - 1); T.num w 0] in
  C.check (T.binary (2 * w) B.op_xor joined swapped)
    (concat [w; w] [T.binary w B.op_xor a b; T.binary w B.op_xor b a]) &&
  C.check (extract (2 * w) (2 * w - 1) w (T.unary (2 * w) B.op_not joined))
    (T.unary w B.op_not a) &&
  C.check (T.binary (w + 3) B.op_or (extend false w 3 a) (extend false w 3 b))
    (extend false w 3 (T.binary w B.op_or a b)) &&
  C.check (extend true w 3 (T.unary w B.op_not a))
    (T.unary (w + 3) B.op_not (extend true w 3 a)) &&
  C.check (T.binary (2 * w) B.op_or joined mask)
    (concat [w; w] [T.num w (pow2 w - 1); b]) &&
  C.check (T.binary (2 * w) B.op_xor joined mask)
    (concat [w; w] [T.unary w B.op_not a; b]) &&
  not (C.check (T.binary (2 * w) B.op_xor joined swapped) (T.num (2 * w) 0)) &&
  not (C.check (extend false w 3 (T.unary w B.op_not a))
    (T.unary (w + 3) B.op_not (extend false w 3 a)))

let wrong_bit_address =
  let a = T.variable 9 "a" in
  not (C.check (T.binary 8 B.op_xor (extract 9 7 0 a) (extract 9 8 1 a)) (T.num 8 0))

let mixed_malformed =
  let bad = App { decl_name = "bad-and"; domain = [B.bv_sort 8]; range = B.bv_sort 8;
                 interp = Some B.op_and; int_params = [8] } [x; y] in
  not (C.check (extract 8 3 0 bad) (extract 8 3 0 x))

let distributed_source = extract 8 3 0 (T.unary 8 B.op_not x)
let distributed_target = T.unary 4 B.op_not (extract 8 3 0 x)
let wrong_offsets_source = T.binary 4 B.op_xor (extract 8 3 0 x) (extract 8 4 1 x)
let wrong_offsets_target = T.num 4 0

let many_addresses (w:pos) (count:nat) : expr =
  let a = T.variable (w + count) "a" in
  let rec slices (n:nat) : Tot (list expr) (decreases n) =
    if n = 0 then [] else extract (w + count) (w + n - 2) (n - 1) a :: slices (n - 1) in
  ArenaBvBitwiseTests.nary w B.op_or (slices count)

let address_limit = many_addresses 8 9
let work_limit = many_addresses 2048 6
let work_boundary = many_addresses 2048 5

let double_not (w:pos) (e:expr) = T.unary w B.op_not (T.unary w B.op_not e)

let lemma_cases () : Lemma (
  cases 1 /\ cases 8 /\ cases 65 /\ cases 256 /\
  composed_cases 1 /\ composed_cases 8 /\ composed_cases 65 /\ composed_cases 256 /\
  wrong_bit_address /\ mixed_malformed /\
  C.check distributed_source distributed_target /\
  not (C.check wrong_offsets_source wrong_offsets_target) /\
  S.check_bit 2048 0 work_boundary (double_not 2048 work_boundary) /\
  not (S.check_bit 8 0 address_limit (double_not 8 address_limit)) /\
  not (S.check_bit 2048 0 work_limit (double_not 2048 work_limit)) /\
  C.check split x /\ C.check nested flat /\ C.check crossing crossing_target /\
  C.check sign_fill sign_target /\ high_bit_wrong /\
  not (C.check (extract 8 4 2 x) (extract 8 5 3 x)) /\
  not (C.check (extract 8 4 2 x) (extract 8 4 2 y)) /\
  not (C.check bad_concat x) /\ not (C.check bad_extract (T.num 1 0)) /\
  not (S.check (deep 64 x) x) /\
  not (S.check (T.variable 4097 "a") (T.variable 4097 "a")) /\
  S.normalize_bit S.BooleanGuards 0 8 0 x == None /\ S.normalize_bit S.BooleanGuards 64 8 8 x == None) =
  assert_norm (cases 1);
  assert_norm (cases 8);
  assert_norm (cases 65);
  assert_norm (cases 256);
  assert_norm (composed_cases 1);
  assert_norm (composed_cases 8);
  assert_norm (composed_cases 65);
  assert_norm (composed_cases 256);
  assert_norm wrong_bit_address;
  assert_norm mixed_malformed;
  assert_norm (C.check distributed_source distributed_target);
  assert_norm (not (C.check wrong_offsets_source wrong_offsets_target));
  assert_norm (S.check_bit 2048 0 work_boundary (double_not 2048 work_boundary));
  assert_norm (not (S.check_bit 8 0 address_limit (double_not 8 address_limit)));
  assert_norm (not (S.check_bit 2048 0 work_limit (double_not 2048 work_limit)));
  assert_norm (C.check split x);
  assert_norm (C.check nested flat);
  assert_norm (C.check crossing crossing_target);
  assert_norm (C.check sign_fill sign_target);
  assert_norm high_bit_wrong;
  assert_norm (not (C.check (extract 8 4 2 x) (extract 8 5 3 x)));
  assert_norm (not (C.check (extract 8 4 2 x) (extract 8 4 2 y)));
  assert_norm (not (C.check bad_concat x));
  assert_norm (not (C.check bad_extract (T.num 1 0)));
  assert_norm (not (S.check (deep 64 x) x));
  assert_norm (not (S.check (T.variable 4097 "a") (T.variable 4097 "a")));
  assert_norm (S.normalize_bit S.BooleanGuards 0 8 0 x == None);
  assert_norm (S.normalize_bit S.BooleanGuards 64 8 8 x == None)

fn test_slice_engine ()
  requires emp
  ensures emp
{
  lemma_cases ();
  let reconstructed = check_bitvector_rewrite split x;
  assert (pure reconstructed);
  let boundary = check_bitvector_rewrite crossing crossing_target;
  assert (pure boundary);
  let fill = check_bitvector_rewrite sign_fill sign_target;
  assert (pure fill);
  let distributed = check_bitvector_rewrite distributed_source distributed_target;
  assert (pure distributed);
  let bad_offsets = check_bitvector_rewrite wrong_offsets_source wrong_offsets_target;
  assert (pure (not bad_offsets));
  let wrong_source = check_bitvector_rewrite (extract 8 4 2 x) (extract 8 4 2 y);
  assert (pure (not wrong_source));
}

let arithmetic_cases (w:pos) : bool =
  let a = T.variable (w + 4) "a" in let b = T.variable (w + 4) "b" in
  let low e = extract (w + 4) (w - 1) 0 e in
  let x = T.variable w "x" in let y = T.variable w "y" in
  C.check (low (T.add (w + 4) a b)) (T.add w (low a) (low b)) &&
  C.check (low (T.unary (w + 4) B.op_neg a)) (T.unary w B.op_neg (low a)) &&
  C.check (low (T.binary (w + 4) B.op_sub a b)) (T.binary w B.op_sub (low a) (low b)) &&
  C.check (low (T.binary (w + 4) B.op_mul (T.num (w + 4) 3) a))
    (T.binary w B.op_mul (T.num w (3 % pow2 w)) (low a)) &&
  C.check (low (T.add (w + 4) (concat [4; w] [T.num 4 9; x])
                               (concat [4; w] [T.num 4 3; y]))) (T.add w x y)

let arithmetic_source = extract 8 3 0 (T.add 8 x y)
let arithmetic_target = T.add 4 (extract 8 3 0 x) (extract 8 3 0 y)
let carry_source = extract 8 3 1 (T.add 8 x y)
let carry_target = T.add 3 (extract 8 3 1 x) (extract 8 3 1 y)
let precision_source = extract 8 3 1 (T.add 8 x (T.num 8 8))
let precision_target = extract 8 3 1 x

let trimmed_source = extract 16 7 1
  (T.add 16 (concat [8; 8] [T.num 8 193; x]) (concat [8; 8] [T.num 8 72; y]))
let trimmed_target = extract 8 7 1 (T.add 8 y x)

let lost_overflow_source = concat [4; 4]
  [T.num 4 0; T.add 4 (extract 8 3 0 x) (extract 8 3 0 y)]
let lost_overflow_target = T.add 8 (concat [4; 4] [T.num 4 0; extract 8 3 0 x])
                                 (concat [4; 4] [T.num 4 0; extract 8 3 0 y])

let lemma_arithmetic_cases () : Lemma (
  arithmetic_cases 1 /\ arithmetic_cases 8 /\ arithmetic_cases 65 /\ arithmetic_cases 256 /\
  C.check arithmetic_source arithmetic_target /\ C.check trimmed_source trimmed_target /\
  not (C.check carry_source carry_target) /\
  not (C.check precision_source precision_target) /\
  not (C.check lost_overflow_source lost_overflow_target) /\
  not (C.check (extract 8 3 0 x) (extract 8 4 1 x)) /\
  Z3.Bv.Linear.normalize 64 9 x == None) =
  assert_norm (arithmetic_cases 1);
  assert_norm (arithmetic_cases 8);
  assert_norm (arithmetic_cases 65);
  assert_norm (arithmetic_cases 256);
  assert_norm (C.check arithmetic_source arithmetic_target);
  assert_norm (C.check trimmed_source trimmed_target);
  assert_norm (not (C.check carry_source carry_target));
  assert_norm (not (C.check precision_source precision_target));
  assert_norm (not (C.check lost_overflow_source lost_overflow_target));
  assert_norm (not (C.check (extract 8 3 0 x) (extract 8 4 1 x)));
  assert_norm (Z3.Bv.Linear.normalize 64 9 x == None)

fn test_arithmetic_projection ()
  requires emp
  ensures emp
{
  lemma_arithmetic_cases ();
  let distributed = check_bitvector_rewrite arithmetic_source arithmetic_target;
  assert (pure distributed);
  let trimmed = check_bitvector_rewrite trimmed_source trimmed_target;
  assert (pure trimmed);
  let bad_carry = check_bitvector_rewrite carry_source carry_target;
  assert (pure (not bad_carry));
  let bad_precision = check_bitvector_rewrite precision_source precision_target;
  assert (pure (not bad_precision));
  let bad_overflow = check_bitvector_rewrite lost_overflow_source lost_overflow_target;
  assert (pure (not bad_overflow));
}

let repeat (w:pos) (count:nat) (x:expr) : expr =
  App { decl_name = "repeat"; domain = [B.bv_sort w]; range = B.bv_sort (w * count);
        interp = Some B.op_repeat; int_params = [w; count] } [x]

let repeat_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  C.check (repeat w 1 a) a &&
  C.check (repeat w 3 a) (concat [w; w; w] [a; a; a]) &&
  C.check (repeat (3 * w) 2 (repeat w 3 a)) (repeat w 6 a) &&
  C.check (repeat w 3 (T.unary w B.op_not a))
    (T.unary (3 * w) B.op_not (repeat w 3 a)) &&
  C.check (T.binary (3 * w) B.op_xor (repeat w 3 a) (repeat w 3 b))
    (repeat w 3 (T.binary w B.op_xor a b)) &&
  C.check (extend true w 3 a)
    (concat [3; w] [repeat 1 3 (extract w (w - 1) (w - 1) a); a])

let repeat_source = repeat 8 3 x
let repeat_target = concat [8; 8; 8] [x; x; x]
let wrong_period_source = repeat 4 2 (extract 8 3 0 x)
let wrong_period_target = x
let repeat_high_source = repeat 1 65 (T.num 1 1)
let repeat_high_target = T.num 65 (pow2 64 - 1)
let malformed_repeat =
  App { decl_name = "repeat"; domain = [B.bv_sort 8]; range = B.bv_sort 24;
        interp = Some B.op_repeat; int_params = [8; 2] } [x]
let opaque_repeat =
  App { decl_name = "repeat"; domain = [B.bv_sort 8]; range = B.bv_sort 24;
        interp = None; int_params = [8; 3] } [x]

let malformed_repeat_cases : bool =
  let f = { decl_name = "repeat"; domain = [B.bv_sort 8]; range = B.bv_sort 24;
            interp = Some B.op_repeat; int_params = [8; 3] } in
  L.for_all (fun (g:func_decl) -> S.classify (App g [x]) = None)
    [{ f with int_params = [8; -3] };
     { f with int_params = [4; 6] };
     { f with int_params = [8; 3; 0] };
     { f with domain = [B.bv_sort 4] }]

let lemma_repeat_cases () : Lemma (
  repeat_cases 1 /\ repeat_cases 8 /\ repeat_cases 65 /\ repeat_cases 256 /\
  malformed_repeat_cases /\
  C.check repeat_source repeat_target /\
  not (C.check wrong_period_source wrong_period_target) /\
  not (C.check repeat_high_source repeat_high_target) /\
  not (C.check (extract 24 8 1 repeat_source) x) /\
  not (C.check malformed_repeat repeat_target) /\
  not (C.check opaque_repeat repeat_target) /\
  S.classify (repeat 8 0 x) == None /\
  not (S.check (repeat 256 17 (T.variable 256 "a")) (repeat 256 17 (T.variable 256 "a")))) =
  assert_norm (repeat_cases 1);
  assert_norm (repeat_cases 8);
  assert_norm (repeat_cases 65);
  assert_norm (repeat_cases 256);
  assert_norm malformed_repeat_cases;
  assert_norm (C.check repeat_source repeat_target);
  assert_norm (not (C.check wrong_period_source wrong_period_target));
  assert_norm (not (C.check repeat_high_source repeat_high_target));
  assert_norm (not (C.check (extract 24 8 1 repeat_source) x));
  assert_norm (not (C.check malformed_repeat repeat_target));
  assert_norm (not (C.check opaque_repeat repeat_target));
  assert_norm (S.classify (repeat 8 0 x) == None);
  assert_norm (not (S.check (repeat 256 17 (T.variable 256 "a")) (repeat 256 17 (T.variable 256 "a"))))

fn test_periodic_slices ()
  requires emp
  ensures emp
{
  lemma_repeat_cases ();
  let expanded = check_bitvector_rewrite repeat_source repeat_target;
  assert (pure expanded);
  let bad_period = check_bitvector_rewrite wrong_period_source wrong_period_target;
  assert (pure (not bad_period));
  let bad_high = check_bitvector_rewrite repeat_high_source repeat_high_target;
  assert (pure (not bad_high));
}

let rotate (left:bool) (w:pos) (amount:int) (x:expr) : expr =
  App { decl_name = "rotate"; domain = [B.bv_sort w]; range = B.bv_sort w;
        interp = Some (if left then B.op_rotate_left else B.op_rotate_right);
        int_params = [w; amount] } [x]

let ext_rotate (left:bool) (w:pos) (x amount:expr) : expr =
  T.binary w (if left then B.op_ext_rotate_left else B.op_ext_rotate_right) x amount

let rotation_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let expanded = if w = 1 then a
                 else concat [w - 1; 1]
                   [extract w (w - 2) 0 a; extract w (w - 1) (w - 1) a] in
  C.check (rotate true w (3 * w) a) a &&
  C.check (rotate true w 3 (rotate false w 3 a)) a &&
  C.check (rotate true w 5 (rotate true w 3 a)) (rotate true w 8 a) &&
  C.check (ext_rotate true w a (T.num w 1)) (rotate true w (w + 1) a) &&
  C.check (ext_rotate false w a (T.num w 1)) (rotate false w (w + 1) a) &&
  C.check (rotate true w 3 (T.binary w B.op_xor a b))
    (T.binary w B.op_xor (rotate true w 3 a) (rotate true w 3 b)) &&
  C.check (rotate true w (w + 1) (T.num w 1)) (T.num w (if w = 1 then 1 else 2)) &&
  C.check (rotate true w 1 a) expanded

let rotation_x = T.variable 13 "x"
let rotation_source = rotate true 13 17 rotation_x
let rotation_target = concat [9; 4] [extract 13 8 0 rotation_x; extract 13 12 9 rotation_x]
let wrong_rotation_direction = rotate false 13 17 rotation_x
let wrong_rotation_period = rotate true 13 1 rotation_x
let wide_rotation_source = ext_rotate true 65 (T.num 65 (pow2 64)) (T.num 65 (pow2 64 + 2))
let wide_rotation_target = T.num 65 (pow2 17)
let truncated_rotation_target = T.num 65 2

let malformed_rotation_cases : bool =
  let f = { decl_name = "rotate_left"; domain = [B.bv_sort 8]; range = B.bv_sort 8;
            interp = Some B.op_rotate_left; int_params = [8; 1] } in
  L.for_all (fun (g:func_decl) -> S.classify (App g [x]) = None)
    [{ f with int_params = [8; -1] }; { f with int_params = [4; 1] };
     { f with int_params = [8] }; { f with range = B.bv_sort 9 };
     { f with domain = [B.bv_sort 4] }; { f with interp = None }] &&
  S.classify (ext_rotate true 8 x (T.num 4 1)) = None &&
  S.classify (ext_rotate true 8 x (T.num 8 256)) = None &&
  S.classify (ext_rotate true 8 x y) = None

let lemma_rotation_cases () : Lemma (
  rotation_cases 1 /\ rotation_cases 8 /\ rotation_cases 13 /\
  rotation_cases 65 /\ rotation_cases 256 /\ malformed_rotation_cases /\
  C.check rotation_source rotation_target /\
  not (C.check rotation_source wrong_rotation_direction) /\
  not (C.check rotation_source wrong_rotation_period) /\
  C.check wide_rotation_source wide_rotation_target /\
  not (C.check wide_rotation_source truncated_rotation_target) /\
  C.check (rotate true 13 4294967295 rotation_x) (rotate true 13 8 rotation_x) /\
  C.check (rotate true 65 1 (T.num 65 (pow2 64))) (T.num 65 1) /\
  C.check (rotate false 65 1 (T.num 65 1)) (T.num 65 (pow2 64))) =
  assert_norm (rotation_cases 1);
  assert_norm (rotation_cases 8);
  assert_norm (rotation_cases 13);
  assert_norm (rotation_cases 65);
  assert_norm (rotation_cases 256);
  assert_norm malformed_rotation_cases;
  assert_norm (C.check rotation_source rotation_target);
  assert_norm (not (C.check rotation_source wrong_rotation_direction));
  assert_norm (not (C.check rotation_source wrong_rotation_period));
  assert_norm (C.check wide_rotation_source wide_rotation_target);
  assert_norm (not (C.check wide_rotation_source truncated_rotation_target));
  assert_norm (C.check (rotate true 13 4294967295 rotation_x) (rotate true 13 8 rotation_x));
  assert_norm (C.check (rotate true 65 1 (T.num 65 (pow2 64))) (T.num 65 1));
  assert_norm (C.check (rotate false 65 1 (T.num 65 1)) (T.num 65 (pow2 64)))

fn test_constant_rotations ()
  requires emp
  ensures emp
{
  lemma_rotation_cases ();
  let expanded = check_bitvector_rewrite rotation_source rotation_target;
  assert (pure expanded);
  let bad_direction = check_bitvector_rewrite rotation_source wrong_rotation_direction;
  assert (pure (not bad_direction));
  let wide_amount = check_bitvector_rewrite wide_rotation_source wide_rotation_target;
  assert (pure wide_amount);
  let bad_amount = check_bitvector_rewrite wide_rotation_source truncated_rotation_target;
  assert (pure (not bad_amount));
}

let shift_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let sign = extract w (w - 1) (w - 1) a in
  let signed_one = if w = 1 then a
                   else concat [1; w - 1] [sign; extract w (w - 1) 1 a] in
  let logical_one = if w = 1 then T.num 1 0
                    else concat [1; w - 1] [T.num 1 0; extract w (w - 1) 1 a] in
  let left_one = if w = 1 then T.num 1 0
                 else concat [w - 1; 1] [extract w (w - 2) 0 a; T.num 1 0] in
  let all_sign = repeat 1 w sign in
  let negative = T.num w (pow2 (w - 1)) in
  let all_ones = T.num w (pow2 w - 1) in
  let shifted (op:decl_kind) (n:int) (e:expr) : expr = T.binary w op e (T.num w n) in
  C.check (shifted B.op_ashr 0 a) a &&
  C.check (shifted B.op_ashr 1 a) signed_one &&
  S.check (shifted B.op_lshr 1 a) logical_one &&
  S.check (shifted B.op_shl 1 a) left_one &&
  C.check (shifted B.op_ashr w a) all_sign &&
  S.check (shifted B.op_lshr w a) (T.num w 0) &&
  S.check (shifted B.op_shl w a) (T.num w 0) &&
  C.check (shifted B.op_ashr w negative) all_ones &&
  C.check (shifted B.op_ashr 1 (shifted B.op_ashr 1 a))
    (shifted B.op_ashr (if w = 1 then 1 else 2) a) &&
  C.check (shifted B.op_ashr 1 (T.unary w B.op_not a))
    (T.unary w B.op_not (shifted B.op_ashr 1 a)) &&
  C.check (shifted B.op_ashr 1 (T.binary w B.op_xor a b))
    (T.binary w B.op_xor (shifted B.op_ashr 1 a) (shifted B.op_ashr 1 b))

let shift_x = T.variable 13 "x"
let shift_source = T.binary 13 B.op_ashr shift_x (T.num 13 3)
let shift_target = concat [3; 10]
  [repeat 1 3 (extract 13 12 12 shift_x); extract 13 12 3 shift_x]
let logical_shift_target = T.binary 13 B.op_lshr shift_x (T.num 13 3)
let saturated_shift_source = T.binary 13 B.op_ashr shift_x (T.num 13 17)
let masked_shift_target = T.binary 13 B.op_ashr shift_x (T.num 13 4)
let wide_shift_source = T.binary 65 B.op_ashr (T.num 65 (pow2 64)) (T.num 65 (pow2 64 + 2))
let wide_shift_target = T.num 65 (pow2 65 - 1)
let truncated_shift_target = T.binary 65 B.op_ashr (T.num 65 (pow2 64)) (T.num 65 2)

let malformed_shift_cases : bool =
  let amount = T.num 13 1 in
  let f = { decl_name = "bvashr"; domain = [B.bv_sort 13; B.bv_sort 13]; range = B.bv_sort 13;
            interp = Some B.op_ashr; int_params = [13] } in
  L.for_all (fun (g:func_decl) -> S.classify (App g [shift_x; amount]) = None)
    [{ f with int_params = [8] }; { f with int_params = [13; 1] };
     { f with range = B.bv_sort 12 }; { f with domain = [B.bv_sort 13] };
     { f with interp = None }] &&
  S.classify (T.binary 13 B.op_ashr shift_x (T.num 4 1)) = None &&
  S.classify (T.binary 13 B.op_ashr shift_x (T.num 13 (-1))) = None &&
  S.classify (T.binary 13 B.op_ashr shift_x (T.num 13 8192)) = None &&
  not (C.check (T.binary 13 B.op_ashr shift_x (T.variable 13 "count")) (T.num 13 0))

let lemma_shift_cases () : Lemma (
  shift_cases 1 /\ shift_cases 8 /\ shift_cases 13 /\ shift_cases 65 /\ shift_cases 256 /\
  malformed_shift_cases /\ C.check shift_source shift_target /\
  not (S.check (T.binary 13 B.op_shl shift_x (T.num 13 3)) logical_shift_target) /\
  not (S.check (T.binary 13 B.op_lshr (T.unary 13 B.op_not shift_x) (T.num 13 3))
    (T.unary 13 B.op_not logical_shift_target)) /\
  not (C.check shift_source logical_shift_target) /\
  not (C.check saturated_shift_source masked_shift_target) /\
  C.check wide_shift_source wide_shift_target /\
  not (C.check wide_shift_source truncated_shift_target) /\
  C.check (extract 13 6 1 shift_source) (extract 13 9 4 shift_x)) =
  assert_norm (shift_cases 1);
  assert_norm (shift_cases 8);
  assert_norm (shift_cases 13);
  assert_norm (shift_cases 65);
  assert_norm (shift_cases 256);
  assert_norm malformed_shift_cases;
  assert_norm (C.check shift_source shift_target);
  assert_norm (not (S.check (T.binary 13 B.op_shl shift_x (T.num 13 3)) logical_shift_target));
  assert_norm (not (S.check (T.binary 13 B.op_lshr (T.unary 13 B.op_not shift_x) (T.num 13 3))
    (T.unary 13 B.op_not logical_shift_target)));
  assert_norm (not (C.check shift_source logical_shift_target));
  assert_norm (not (C.check saturated_shift_source masked_shift_target));
  assert_norm (C.check wide_shift_source wide_shift_target);
  assert_norm (not (C.check wide_shift_source truncated_shift_target));
  assert_norm (C.check (extract 13 6 1 shift_source) (extract 13 9 4 shift_x))

fn test_constant_shifts ()
  requires emp
  ensures emp
{
  lemma_shift_cases ();
  let expanded = check_bitvector_rewrite shift_source shift_target;
  assert (pure expanded);
  let bad_sign = check_bitvector_rewrite shift_source logical_shift_target;
  assert (pure (not bad_sign));
  let saturated = check_bitvector_rewrite wide_shift_source wide_shift_target;
  assert (pure saturated);
  let bad_count = check_bitvector_rewrite wide_shift_source truncated_shift_target;
  assert (pure (not bad_count));
}

let condition (name:string) : expr =
  App { decl_name = name; domain = []; range = bool_sort; interp = None; int_params = [] } []

let choice (w:pos) (c t u:expr) : expr =
  App (B.term_ite_decl (B.bv_sort w)) [c; t; u]

let choice_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let c = condition "c" in let d = condition "d" in
  let selected = choice w c a b in
  let nested = choice w c (choice w d a b) (choice w d b a) in
  let negated = choice w c (T.unary w B.op_not a) (T.unary w B.op_not b) in
  S.check (T.unary w B.op_not selected) negated &&
  S.check (concat [w; w] [selected; selected])
    (choice (2 * w) c (concat [w; w] [a; a]) (concat [w; w] [b; b])) &&
  S.check (extract w (w - 1) (w - 1) nested)
    (choice 1 c
      (choice 1 d (extract w (w - 1) (w - 1) a) (extract w (w - 1) (w - 1) b))
      (choice 1 d (extract w (w - 1) (w - 1) b) (extract w (w - 1) (w - 1) a))) &&
  S.check (choice (w + 3) c (extend false w 3 a) (extend false w 3 b))
    (extend false w 3 selected) &&
  S.check (choice (w + 3) c (extend true w 3 a) (extend true w 3 b))
    (extend true w 3 selected) &&
  S.check (T.binary w B.op_and selected a)
    (choice w c (T.binary w B.op_and a a) (T.binary w B.op_and b a)) &&
  not (S.check (T.unary w B.op_not selected)
    (choice w d (T.unary w B.op_not a) (T.unary w B.op_not b))) &&
  not (S.check (choice w c (T.num w (pow2 w - 1)) (T.num w 0)) a)

let choice_guard = condition "c"
let choice_source = extract 13 7 3 (choice 13 choice_guard shift_x (T.variable 13 "y"))
let choice_target = choice 5 choice_guard
  (extract 13 7 3 shift_x) (extract 13 7 3 (T.variable 13 "y"))
let wrong_choice_guard = choice 5 (condition "other")
  (extract 13 7 3 shift_x) (extract 13 7 3 (T.variable 13 "y"))
let swapped_choice_branches = choice 5 choice_guard
  (extract 13 7 3 (T.variable 13 "y")) (extract 13 7 3 shift_x)
let wide_choice_source = choice 65 choice_guard (T.num 65 (pow2 64)) (T.num 65 0)
let wide_choice_target = concat [1; 64]
  [choice 1 choice_guard (T.num 1 1) (T.num 1 0); T.num 64 0]
let truncated_choice_target = choice 65 choice_guard (T.num 65 0) (T.num 65 0)

let malformed_choice_cases : bool =
  let f = B.term_ite_decl (B.bv_sort 8) in
  L.for_all (fun (g:func_decl) ->
    B.ite_parts (App g [choice_guard; x; y]) = None &&
    not (S.check (T.unary 8 B.op_not (App g [choice_guard; x; y]))
      (choice 8 choice_guard (T.unary 8 B.op_not x) (T.unary 8 B.op_not y))))
    [{ f with decl_name = "not-if" }; { f with int_params = [8] };
     { f with domain = [bool_sort; B.bv_sort 8] }; { f with range = B.bv_sort 7 };
     { f with interp = None }] &&
  B.ite_parts (choice 8 (T.variable 1 "not-Boolean") x y) = None &&
  B.ite_parts (choice 8 choice_guard x (T.variable 7 "wrong-width")) = None &&
  not (S.check (choice 8 (T.variable 1 "not-Boolean") x y) x) &&
  not (S.check (choice 8 choice_guard x (T.variable 7 "wrong-width")) x)

let lemma_choice_cases () : Lemma (
  choice_cases 1 /\ choice_cases 8 /\ choice_cases 13 /\ choice_cases 65 /\ choice_cases 256 /\
  malformed_choice_cases /\ C.check choice_source choice_target /\
  not (C.check choice_source wrong_choice_guard) /\
  not (C.check choice_source swapped_choice_branches) /\
  C.check wide_choice_source wide_choice_target /\
  not (C.check wide_choice_source truncated_choice_target)) =
  assert_norm (choice_cases 1);
  assert_norm (choice_cases 8);
  assert_norm (choice_cases 13);
  assert_norm (choice_cases 65);
  assert_norm (choice_cases 256);
  assert_norm malformed_choice_cases;
  assert_norm (C.check choice_source choice_target);
  assert_norm (not (C.check choice_source wrong_choice_guard));
  assert_norm (not (C.check choice_source swapped_choice_branches));
  assert_norm (C.check wide_choice_source wide_choice_target);
  assert_norm (not (C.check wide_choice_source truncated_choice_target))

fn test_conditional_projections ()
  requires emp
  ensures emp
{
  lemma_choice_cases ();
  let distributed = check_bitvector_rewrite choice_source choice_target;
  assert (pure distributed);
  let bad_guard = check_bitvector_rewrite choice_source wrong_choice_guard;
  assert (pure (not bad_guard));
  let bad_branches = check_bitvector_rewrite choice_source swapped_choice_branches;
  assert (pure (not bad_branches));
  let wide = check_bitvector_rewrite wide_choice_source wide_choice_target;
  assert (pure wide);
  let bad_high_bit = check_bitvector_rewrite wide_choice_source truncated_choice_target;
  assert (pure (not bad_high_bit));
}

let bit_predicate (w:pos) (k:nat) (x:expr) : expr =
  App { decl_name = "bit2bool"; domain = [B.bv_sort w]; range = bool_sort;
        interp = Some B.op_bit2bool; int_params = [w; k] } [x]

let guard_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let top = extract w (w - 1) (w - 1) a in
  let other_top = extract w (w - 1) (w - 1) b in
  let bit = bit_predicate w (w - 1) a in
  let one = R.mk_eq_expr top (T.num 1 1) in
  let zero = R.mk_eq_expr top (T.num 1 0) in
  let c = condition "c" in
  let lhs = R.mk_eq_expr (choice 1 c top other_top) (T.num 1 1) in
  let rhs = App BS.boolean_ite_decl [c; bit; bit_predicate w (w - 1) b] in
  S.check_boolean bit one &&
  S.check_boolean (R.mk_not_expr bit) zero &&
  S.check_boolean (R.mk_eq_expr bit one) R.true_expr &&
  S.check_boolean lhs rhs &&
  S.check (choice (w + 3) one (T.num (w + 3) 1) (T.num (w + 3) 0))
    (extend false 1 (w + 2) top) &&
  S.check (choice (w + 3) zero (T.num (w + 3) 1) (T.num (w + 3) 0))
    (extend false 1 (w + 2) (T.unary 1 B.op_not top)) &&
  S.check (T.binary w B.op_ashr a (T.num w w))
    (choice w bit (T.num w (pow2 w - 1)) (T.num w 0)) &&
  not (S.check_boolean bit zero) &&
  not (S.check_boolean bit (R.mk_not_expr one))

let guard_eq_source = choice 8 (R.mk_eq_expr (extract 13 7 7 shift_x) (T.num 1 1))
  (T.num 8 1) (T.num 8 0)
let guard_eq_target = extend false 1 7 (extract 13 7 7 shift_x)
let sign_guard_target = choice 13 (bit_predicate 13 12 shift_x) (T.num 13 8191) (T.num 13 0)
let inverted_sign_guard = choice 13 (R.mk_not_expr (bit_predicate 13 12 shift_x))
  (T.num 13 8191) (T.num 13 0)
let boolean_guard_source = bit_predicate 13 12 shift_x
let boolean_guard_target = R.mk_eq_expr (extract 13 12 12 shift_x) (T.num 1 1)
let inverted_boolean_guard = R.mk_eq_expr (extract 13 12 12 shift_x) (T.num 1 0)
let wide_guard_word = T.variable 65 "wide-guard"
let wide_guard_source = choice 8 (bit_predicate 65 64 wide_guard_word) (T.num 8 1) (T.num 8 0)
let wide_guard_target = extend false 1 7 (extract 65 64 64 wide_guard_word)
let truncated_guard_target = extend false 1 7 (extract 65 0 0 wide_guard_word)
let malformed_guard_source = bit_predicate 13 13 shift_x

let complex_guard_word =
  let args = L.map (T.variable 1) ["g0"; "g1"; "g2"; "g3"; "g4"; "g5"; "g6"; "g7"; "g8"] in
  App { decl_name = "bvor"; domain = L.map get_sort args; range = B.bv_sort 1;
        interp = Some B.op_or; int_params = [1] } args
let complex_guard = bit_predicate 1 0 complex_guard_word
let opaque_guard_source = T.unary 1 B.op_not
  (choice 1 complex_guard (T.variable 1 "a") (T.variable 1 "b"))
let opaque_guard_target = choice 1 complex_guard
  (T.unary 1 B.op_not (T.variable 1 "a")) (T.unary 1 B.op_not (T.variable 1 "b"))

let malformed_guard_cases : bool =
  let f = { decl_name = "bit2bool"; domain = [B.bv_sort 13]; range = bool_sort;
            interp = Some B.op_bit2bool; int_params = [13; 12] } in
  L.for_all (fun (g:func_decl) -> S.bit_test (App g [shift_x]) = None &&
    not (S.check_boolean (App g [shift_x]) boolean_guard_target))
    [{ f with int_params = [13; -1] }; { f with int_params = [13; 13] };
     { f with int_params = [0; 0] }; { f with int_params = [13; 12; 0] };
     { f with domain = [bool_sort] }; { f with range = B.bv_sort 1 }; { f with interp = None }] &&
  S.bit_test (App f []) = None && S.bit_test (App f [shift_x; shift_x]) = None &&
  not (S.check_boolean
    (R.mk_eq_expr (T.num 13 0) (T.num 13 2)) R.true_expr) &&
  not (S.check_boolean
    (R.mk_eq_expr (T.num 13 0) (T.num 13 4096)) R.true_expr) &&
  not (S.check_boolean boolean_guard_source (condition "independent")) &&
  not (S.check_boolean boolean_guard_source guard_eq_target)

let lemma_guard_cases () : Lemma (
  guard_cases 1 /\ guard_cases 8 /\ guard_cases 13 /\ guard_cases 65 /\ guard_cases 256 /\
  malformed_guard_cases /\ C.check guard_eq_source guard_eq_target /\
  C.check saturated_shift_source sign_guard_target /\
  not (C.check saturated_shift_source inverted_sign_guard) /\
  C.check boolean_guard_source boolean_guard_target /\
  not (C.check boolean_guard_source inverted_boolean_guard) /\
  C.check wide_guard_source wide_guard_target /\
  not (C.check wide_guard_source truncated_guard_target) /\
  not (C.check malformed_guard_source boolean_guard_target) /\
  not (S.check_bit_mode S.BooleanGuards 1 0 opaque_guard_source opaque_guard_target) /\
  C.check opaque_guard_source opaque_guard_target) =
  assert_norm (guard_cases 1);
  assert_norm (guard_cases 8);
  assert_norm (guard_cases 13);
  assert_norm (guard_cases 65);
  assert_norm (guard_cases 256);
  assert_norm malformed_guard_cases;
  assert_norm (C.check guard_eq_source guard_eq_target);
  assert_norm (C.check saturated_shift_source sign_guard_target);
  assert_norm (not (C.check saturated_shift_source inverted_sign_guard));
  assert_norm (C.check boolean_guard_source boolean_guard_target);
  assert_norm (not (C.check boolean_guard_source inverted_boolean_guard));
  assert_norm (C.check wide_guard_source wide_guard_target);
  assert_norm (not (C.check wide_guard_source truncated_guard_target));
  assert_norm (not (C.check malformed_guard_source boolean_guard_target));
  assert_norm (not (S.check_bit_mode S.BooleanGuards 1 0 opaque_guard_source opaque_guard_target));
  assert_norm (C.check opaque_guard_source opaque_guard_target)

fn test_guard_projections ()
  requires emp
  ensures emp
{
  lemma_guard_cases ();
  let equality = check_bitvector_rewrite guard_eq_source guard_eq_target;
  assert (pure equality);
  let sign_fill = check_bitvector_rewrite saturated_shift_source sign_guard_target;
  assert (pure sign_fill);
  let wrong_sign = check_bitvector_rewrite saturated_shift_source inverted_sign_guard;
  assert (pure (not wrong_sign));
  let boolean = check_bitvector_rewrite boolean_guard_source boolean_guard_target;
  assert (pure boolean);
  let wrong_polarity = check_bitvector_rewrite boolean_guard_source inverted_boolean_guard;
  assert (pure (not wrong_polarity));
  let wide = check_bitvector_rewrite wide_guard_source wide_guard_target;
  assert (pure wide);
  let wrong_index = check_bitvector_rewrite wide_guard_source truncated_guard_target;
  assert (pure (not wrong_index));
  let malformed = check_bitvector_rewrite malformed_guard_source boolean_guard_target;
  assert (pure (not malformed));
  let opaque_guard = check_bitvector_rewrite opaque_guard_source opaque_guard_target;
  assert (pure opaque_guard);
}

let pack (args:list expr) : expr =
  App { decl_name = "mkbv"; domain = L.map (fun _ -> bool_sort) args;
        range = B.bv_sort (L.length args); interp = Some B.op_mkbv;
        int_params = [L.length args] } args

let rec copies (n:nat) (e:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else e :: copies (n - 1) e

let packed_cases (w:pos) : bool =
  let k:nat = w - 1 in
  let p = condition "packed-p" in
  let repeated = pack (copies w p) in
  let high = pack (L.append (copies k R.false_expr) [R.true_expr]) in
  C.check high (T.num w (pow2 k)) &&
  C.check repeated (choice w p (T.num w (pow2 w - 1)) (T.num w 0)) &&
  C.check (bit_predicate w 0 repeated) p &&
  C.check (bit_predicate w k repeated) p

let packed_p = condition "packed-p"
let packed_q = condition "packed-q"
let packed_r = condition "packed-r"
let packed_source = pack [packed_p; packed_q; R.mk_not_expr packed_p; packed_r]
let packed_piece (p:expr) = choice 1 p (T.num 1 1) (T.num 1 0)
let packed_target = concat [1; 1; 1; 1]
  (L.map packed_piece [packed_r; R.mk_not_expr packed_p; packed_q; packed_p])
let reversed_packed_target = concat [1; 1; 1; 1]
  (L.map packed_piece [packed_p; packed_q; R.mk_not_expr packed_p; packed_r])
let packed_select = bit_predicate 3 1 (pack [packed_p; packed_q; packed_r])
let wide_packed_word = pack (L.append (copies 64 R.false_expr) [packed_p])
let wide_packed_select = bit_predicate 65 64 wide_packed_word

let malformed_packed_cases : bool =
  let f = { decl_name = "mkbv"; domain = [bool_sort; bool_sort]; range = B.bv_sort 2;
            interp = Some B.op_mkbv; int_params = [2] } in
  let args = [R.true_expr; R.false_expr] in
  L.for_all (fun (g:func_decl) ->
    not (C.check (App g args) (T.num 2 1)))
    [{ f with int_params = [1] }; { f with int_params = [2; 0] };
     { f with domain = [bool_sort] }; { f with interp = None }] &&
  not (C.check (pack [T.num 1 1; R.false_expr]) (T.num 2 1))

let lemma_packed_cases () : Lemma (
  packed_cases 1 /\ packed_cases 8 /\ packed_cases 13 /\ packed_cases 65 /\ packed_cases 256 /\
  malformed_packed_cases /\ C.check packed_source packed_target /\
  not (C.check packed_source reversed_packed_target) /\
  C.check packed_select packed_q /\ not (C.check packed_select packed_p) /\
  C.check wide_packed_select packed_p /\
  not (C.check wide_packed_word (T.num 65 0))) =
  assert_norm (packed_cases 1);
  assert_norm (packed_cases 8);
  assert_norm (packed_cases 13);
  assert_norm (packed_cases 65);
  assert_norm (packed_cases 256);
  assert_norm malformed_packed_cases;
  assert_norm (C.check packed_source packed_target);
  assert_norm (not (C.check packed_source reversed_packed_target));
  assert_norm (C.check packed_select packed_q);
  assert_norm (not (C.check packed_select packed_p));
  assert_norm (C.check wide_packed_select packed_p);
  assert_norm (not (C.check wide_packed_word (T.num 65 0)))

fn test_packed_projections ()
  requires emp
  ensures emp
{
  lemma_packed_cases ();
  let packed = check_bitvector_rewrite packed_source packed_target;
  assert (pure packed);
  let reversed = check_bitvector_rewrite packed_source reversed_packed_target;
  assert (pure (not reversed));
  let selected = check_bitvector_rewrite packed_select packed_q;
  assert (pure selected);
  let wrong_index = check_bitvector_rewrite packed_select packed_p;
  assert (pure (not wrong_index));
  let wide = check_bitvector_rewrite wide_packed_select packed_p;
  assert (pure wide);
  let truncated = check_bitvector_rewrite wide_packed_word (T.num 65 0);
  assert (pure (not truncated));
}

let boolean_and (args:list expr) = App (R.and_decl args) args
let boolean_or (a b:expr) = App (R.or_decl [a; b]) [a; b]
let boolean_xor (a b:expr) = App BS.boolean_xor_decl [a; b]
let word_and (w:pos) (args:list expr) =
  App { decl_name = "bvand"; domain = L.map get_sort args; range = B.bv_sort w;
        interp = Some B.op_and; int_params = [w] } args
let word_or (w:pos) (args:list expr) =
  App { decl_name = "bvor"; domain = L.map get_sort args; range = B.bv_sort w;
        interp = Some B.op_or; int_params = [w] } args

let connector_cases (w:pos) : bool =
  let k:nat = w - 1 in
  let a = T.variable w "connector-a" in let b = T.variable w "connector-b" in
  let c = T.variable w "connector-c" in
  let pa = bit_predicate w k a in let pb = bit_predicate w k b in
  let pc = bit_predicate w k c in
  let disjunction = boolean_or pa pb in
  let exclusive = boolean_xor pa pb in
  let conjunction = boolean_and [pa; pb; pc] in
  let word_or_bit = bit_predicate w k (T.binary w B.op_or a b) in
  let word_xor = bit_predicate w k (T.binary w B.op_xor a b) in
  C.check word_or_bit disjunction && C.check word_xor exclusive &&
  C.check (bit_predicate w k (word_or w [a; b; c]))
    (App (R.or_decl [pa; pb; pc]) [pa; pb; pc]) &&
  C.check (bit_predicate w k (word_and w [a; b; c])) conjunction &&
  C.check (choice w disjunction (T.num w (pow2 w - 1)) (T.num w 0))
    (T.binary w B.op_or (choice w pa (T.num w (pow2 w - 1)) (T.num w 0))
                       (choice w pb (T.num w (pow2 w - 1)) (T.num w 0))) &&
  not (C.check word_or_bit exclusive) && not (C.check word_xor disjunction) &&
  not (C.check (bit_predicate w k (word_and w [a; b; c])) (boolean_or pa pb))

let connector_a = T.variable 8 "connector-a"
let connector_b = T.variable 8 "connector-b"
let connector_c = T.variable 8 "connector-c"
let connector_pa = bit_predicate 8 2 connector_a
let connector_pb = bit_predicate 8 2 connector_b
let connector_pc = bit_predicate 8 2 connector_c
let connector_or_source = bit_predicate 8 2 (T.binary 8 B.op_or connector_a connector_b)
let connector_or_target = boolean_or connector_pa connector_pb
let connector_xor_source = bit_predicate 8 2 (T.binary 8 B.op_xor connector_a connector_b)
let connector_xor_target = boolean_xor connector_pa connector_pb
let connector_and_source = bit_predicate 8 2 (word_and 8 [connector_a; connector_b; connector_c])
let connector_and_target = boolean_and [connector_pa; connector_pb; connector_pc]
let connector_wide_source = bit_predicate 65 64
  (T.binary 65 B.op_or (T.variable 65 "connector-a") (T.variable 65 "connector-b"))
let connector_wide_target = boolean_or (bit_predicate 65 64 (T.variable 65 "connector-a"))
  (bit_predicate 65 64 (T.variable 65 "connector-b"))
let connector_bad_target =
  App { (R.or_decl [connector_pa; connector_pb]) with int_params = [8] } [connector_pa; connector_pb]
let connector_ternary_source = bit_predicate 8 2 (word_or 8 [connector_a; connector_b; connector_c])
let connector_ternary_target = App (R.or_decl [connector_pa; connector_pb; connector_pc])
  [connector_pa; connector_pb; connector_pc]
let connector_wide_ternary_source = bit_predicate 65 64
  (word_or 65 [T.variable 65 "connector-a"; T.variable 65 "connector-b"; T.num 65 (pow2 64)])
let connector_bad_ternary_target =
  App { (R.or_decl [connector_pa; connector_pb; connector_pc]) with domain = [bool_sort; bool_sort] }
    [connector_pa; connector_pb; connector_pc]
let connector_empty_or = App (R.or_decl []) []
let connector_unary_or = App (R.or_decl [packed_p]) [packed_p]
let connector_budget_guard =
  let args = L.map condition ["or0"; "or1"; "or2"; "or3"; "or4"; "or5"; "or6"; "or7"; "or8"] in
  App (R.or_decl args) args
let connector_budget_source = boolean_or connector_budget_guard R.false_expr
let connector_budget_word_source = pack [connector_budget_source]
let connector_budget_word_target = pack [connector_budget_guard]

let connector_budget_cases : bool =
  not (S.equivalent 1 (S.normalize_guard S.NaryGuards 64 connector_budget_source)
    (S.normalize_guard S.NaryGuards 64 connector_budget_guard)) &&
  C.check connector_budget_source connector_budget_guard &&
  not (C.check connector_budget_source (R.mk_not_expr connector_budget_guard)) &&
  S.check_bit_mode S.BooleanGuards 1 0 connector_budget_word_source connector_budget_word_target &&
  not (S.check_bit_mode S.NaryGuards 1 0 connector_budget_word_source connector_budget_word_target) &&
  C.check connector_budget_word_source connector_budget_word_target

let connector_edge_cases : bool =
  C.check (boolean_and []) R.true_expr &&
  C.check (boolean_and [packed_p]) packed_p &&
  C.check connector_empty_or R.false_expr &&
  C.check connector_unary_or packed_p &&
  C.check (boolean_and [packed_p; R.mk_not_expr packed_p; packed_q]) R.false_expr &&
  C.check (boolean_or packed_p (R.mk_not_expr packed_p)) R.true_expr &&
  C.check (boolean_xor packed_p packed_p) R.false_expr &&
  C.check (pack [boolean_and [connector_pa; connector_pb; connector_pc]])
    (word_and 1 [packed_piece connector_pa; packed_piece connector_pb; packed_piece connector_pc]) &&
  not (C.check connector_or_source connector_bad_target) &&
  C.check connector_ternary_source connector_ternary_target &&
  not (C.check connector_ternary_source connector_or_target) &&
  not (C.check connector_ternary_source connector_bad_ternary_target) &&
  C.check connector_wide_ternary_source R.true_expr &&
  not (C.check connector_wide_ternary_source R.false_expr) &&
  not (C.check (App (R.or_decl [T.num 1 1]) [T.num 1 1]) R.true_expr) &&
  not (C.check (boolean_and [T.num 1 1]) R.true_expr)

let lemma_connector_cases () : Lemma (
  connector_cases 1 /\ connector_cases 8 /\ connector_cases 13 /\ connector_cases 65 /\
  connector_cases 256 /\ connector_edge_cases /\ connector_budget_cases /\
  C.check connector_or_source connector_or_target /\
  C.check connector_xor_source connector_xor_target /\
  C.check connector_and_source connector_and_target /\
  not (C.check connector_or_source connector_xor_target) /\
  not (C.check connector_and_source connector_or_target) /\
  C.check connector_wide_source connector_wide_target /\
  not (C.check connector_or_source connector_bad_target) /\
  C.check connector_ternary_source connector_ternary_target) =
  assert_norm (connector_cases 1);
  assert_norm (connector_cases 8);
  assert_norm (connector_cases 13);
  assert_norm (connector_cases 65);
  assert_norm (connector_cases 256);
  assert_norm connector_edge_cases;
  assert_norm connector_budget_cases;
  assert_norm (C.check connector_or_source connector_or_target);
  assert_norm (C.check connector_xor_source connector_xor_target);
  assert_norm (C.check connector_and_source connector_and_target);
  assert_norm (not (C.check connector_or_source connector_xor_target));
  assert_norm (not (C.check connector_and_source connector_or_target));
  assert_norm (C.check connector_wide_source connector_wide_target);
  assert_norm (not (C.check connector_or_source connector_bad_target));
  assert_norm (C.check connector_ternary_source connector_ternary_target)

fn test_connector_projections ()
  requires emp
  ensures emp
{
  lemma_connector_cases ();
  let disjunction = check_bitvector_rewrite connector_or_source connector_or_target;
  assert (pure disjunction);
  let exclusive = check_bitvector_rewrite connector_xor_source connector_xor_target;
  assert (pure exclusive);
  let conjunction = check_bitvector_rewrite connector_and_source connector_and_target;
  assert (pure conjunction);
  let confused = check_bitvector_rewrite connector_or_source connector_xor_target;
  assert (pure (not confused));
  let wrong_and = check_bitvector_rewrite connector_and_source connector_or_target;
  assert (pure (not wrong_and));
  let wide = check_bitvector_rewrite connector_wide_source connector_wide_target;
  assert (pure wide);
  let malformed = check_bitvector_rewrite connector_or_source connector_bad_target;
  assert (pure (not malformed));
  let ternary = check_bitvector_rewrite connector_ternary_source connector_ternary_target;
  assert (pure ternary);
  let dropped_operand = check_bitvector_rewrite connector_ternary_source connector_or_target;
  assert (pure (not dropped_operand));
  let wide_ternary = check_bitvector_rewrite connector_wide_ternary_source R.true_expr;
  assert (pure wide_ternary);
  let budget_fallback = check_bitvector_rewrite connector_budget_source connector_budget_guard;
  assert (pure budget_fallback);
  let packed_fallback = check_bitvector_rewrite connector_budget_word_source connector_budget_word_target;
  assert (pure packed_fallback);
}
