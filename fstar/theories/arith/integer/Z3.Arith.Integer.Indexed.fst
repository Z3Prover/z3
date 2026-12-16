module Z3.Arith.Integer.Indexed

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

module U = FStar.UInt
module M = FStar.Math.Lemmas

let lemma_zero_width (op:operation) (x y:int)
  : Lemma (value 0 op x y == 0) =
  reveal_opaque (`%value) (value 0 op x y)

let lemma_band_zero (width:nat) (x:int)
  : Lemma (value width BitAnd x 0 == 0) =
  reveal_opaque (`%value) (value width BitAnd x 0);
  if width = 0 then ()
  else
    let a:U.uint_t width = U.to_uint_t width x in
    assert (U.to_uint_t width 0 == 0);
    U.logand_lemma_1 a

let lemma_lshr_zero (width:nat) (x:int)
  : Lemma (value width LogicalRight x 0 == x % pow2 width) =
  reveal_opaque (`%value) (value width LogicalRight x 0);
  if width = 0 then ()
  else
    let a:U.uint_t width = U.to_uint_t width x in
    assert (U.to_uint_t width 0 == 0);
    U.shift_right_value_lemma a 0

let lemma_shl_zero (width:nat) (x:int)
  : Lemma (value width ShiftLeft x 0 == x % pow2 width) =
  reveal_opaque (`%value) (value width ShiftLeft x 0);
  if width = 0 then ()
  else
    let a:U.uint_t width = U.to_uint_t width x in
    assert (U.to_uint_t width 0 == 0);
    U.shift_left_value_lemma a 0

let lemma_band_zero_left (width:nat) (x:int)
  : Lemma (value width BitAnd 0 x == 0) =
  reveal_opaque (`%value) (value width BitAnd 0 x);
  if width > 0 then (
    let a:U.uint_t width = U.to_uint_t width x in
    assert (U.to_uint_t width 0 == 0);
    U.logand_lemma_1 a;
    U.logand_commutative a 0)

let lemma_shl_zero_operand (width:nat) (amount:int)
  : Lemma (value width ShiftLeft 0 amount == 0) =
  reveal_opaque (`%value) (value width ShiftLeft 0 amount);
  if width = 0 then ()
  else (
    let b:U.uint_t width = U.to_uint_t width amount in
    assert (U.to_uint_t width 0 == 0);
    if b < width then U.shift_left_value_lemma #width 0 b)

let lemma_band_mask (width:pos) (bits:pos{bits < width}) (x:int)
  : Lemma (value width BitAnd x (pow2 bits - 1) == x % pow2 bits) =
  reveal_opaque (`%value) (value width BitAnd x (pow2 bits - 1));
  let a:U.uint_t width = U.to_uint_t width x in
  U.logand_mask a bits;
  assert (U.to_uint_t width (pow2 bits - 1) == pow2 bits - 1);
  M.pow2_modulo_modulo_lemma_1 x bits width

let lemma_shl_literal (width:pos) (x amount:int)
    (normalized:nat{normalized == amount % pow2 width /\ normalized < width})
  : Lemma (value width ShiftLeft x amount == (x * pow2 normalized) % pow2 width) =
  reveal_opaque (`%value) (value width ShiftLeft x amount);
  let a:U.uint_t width = U.to_uint_t width x in
  assert (U.to_uint_t width amount == normalized);
  U.shift_left_value_lemma a normalized;
  M.lemma_mod_mul_distr_l x (pow2 normalized) (pow2 width)
