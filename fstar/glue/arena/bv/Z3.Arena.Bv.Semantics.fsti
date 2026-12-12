module Z3.Arena.Bv.Semantics

// Ghost semantic facts, not producer certificates or runtime matchers.
// Integer values are unsigned representatives; boolean sequences are MSB first.
// Consequently SMT bit i is sequence position w-1-i.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt
module I = FStar.Int
module V = FStar.BitVector
module S = FStar.Seq.Base
module P = FStar.Seq.Properties
module M = FStar.Math.Lemmas
module B = FStar.BV

let modulus (w:pos) : GTot pos = pow2 w
let int2bv_value (w:pos) (x:int) : GTot (U.uint_t w) = x % pow2 w
let neg_value (w:pos) (x:U.uint_t w) : GTot (U.uint_t w) = (-x) % pow2 w
let signed_value (w:pos) (x:U.uint_t w) : GTot int =
  if x < pow2 (w-1) then x else x - pow2 w

val bounded_mod_identity (w:pos) (x:U.uint_t w)
  : Lemma (int2bv_value w x == x)

val double_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.lognot #w (U.lognot #w x) == x)

val neg_value_is_uint_minus (w:pos) (x:U.uint_t w)
  : Lemma (neg_value w x == U.minus #w x)

val double_negation (w:pos) (x:U.uint_t w)
  : Lemma (neg_value w (neg_value w x) == x)

val add_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.add_mod #w x 0 == x /\ U.add_mod #w 0 x == x)

val sub_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.sub_mod #w x 0 == x)

val sub_self (w:pos) (x:U.uint_t w)
  : Lemma (U.sub_mod #w x x == 0)

val mul_one (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x 1 == x /\ U.mul_mod #w 1 x == x)

val mul_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x 0 == 0 /\ U.mul_mod #w 0 x == 0)

val and_idempotent (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x x == x)

val or_idempotent (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x x == x)

val xor_self (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x x == 0)

val and_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x 0 == 0)

val and_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x (pow2 w-1) == x)

val or_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x 0 == x)

val or_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x (pow2 w-1) == pow2 w-1)

val xor_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x 0 == x)

val xor_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x (pow2 w-1) == U.lognot #w x)

val and_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logand #w (U.logand #w x y) z == U.logand #w x (U.logand #w y z))

val or_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logor #w (U.logor #w x y) z == U.logor #w x (U.logor #w y z))

val xor_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logxor #w (U.logxor #w x y) z == U.logxor #w x (U.logxor #w y z))

val add_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.add_mod #w (U.add_mod #w x y) z == U.add_mod #w x (U.add_mod #w y z))

val mul_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.mul_mod #w (U.mul_mod #w x y) z == U.mul_mod #w x (U.mul_mod #w y z))

val subtraction_as_add_neg (w:pos) (x y:U.uint_t w)
  : Lemma (U.sub_mod #w x y == U.add_mod #w x (neg_value w y))

val negation_add_distribution (w:pos) (x y:U.uint_t w)
  : Lemma (neg_value w (U.add_mod #w x y) == U.add_mod #w (neg_value w x) (neg_value w y))

val multiplication_add_distribution (w:pos) (x y z:U.uint_t w)
  : Lemma (U.mul_mod #w (U.add_mod #w x y) z == U.add_mod #w (U.mul_mod #w x z) (U.mul_mod #w y z))

val negation_equality (w:pos) (x y:U.uint_t w)
  : Lemma ((neg_value w x == neg_value w y) <==> (x == y))

val unsigned_comparison_reflexivity (w:pos) (x:U.uint_t w)
  : Lemma (x <= x /\ ~(x < x))

val unsigned_comparison_bounds (w:pos) (x:U.uint_t w)
  : Lemma (0 <= x /\ x <= pow2 w-1 /\ ~(x < 0) /\ ~(pow2 w-1 < x))

val comparison_normalization (x y:int)
  : Lemma ((x > y <==> y < x) /\ (x >= y <==> y <= x) /\ (x < y <==> ~(y <= x)))

val signed_comparison_reflexivity (w:pos) (x:U.uint_t w)
  : Lemma (signed_value w x <= signed_value w x /\ ~(signed_value w x < signed_value w x))

val signed_comparison_bounds (w:pos) (x:U.uint_t w)
  : Lemma (-pow2 (w-1) <= signed_value w x /\ signed_value w x < pow2 (w-1))

val int2bv_add (w:pos) (x y:int)
  : Lemma (int2bv_value w (x+y) == U.add_mod #w (int2bv_value w x) (int2bv_value w y))

val int2bv_sub (w:pos) (x y:int)
  : Lemma (int2bv_value w (x-y) == U.sub_mod #w (int2bv_value w x) (int2bv_value w y))

val int2bv_mul (w:pos) (x y:int)
  : Lemma (int2bv_value w (x*y) == U.mul_mod #w (int2bv_value w x) (int2bv_value w y))

val int2bv_neg (w:pos) (x:int)
  : Lemma (int2bv_value w (-x) == neg_value w (int2bv_value w x))

val mul_ones_negation (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x (pow2 w-1) == neg_value w x /\
           U.mul_mod #w (pow2 w-1) x == neg_value w x)

val signed_roundtrip_same (w:pos) (x:U.uint_t w)
  : Lemma (int2bv_value w (signed_value w x) == x)

val unsigned_roundtrip_narrow (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k x == int2bv_value k (int2bv_value w x))

val integer_conversion_narrow (w:pos) (k:pos{k<=w}) (x:int)
  : Lemma (int2bv_value k (int2bv_value w x) == int2bv_value k x)

val signed_roundtrip_narrow (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k (signed_value w x) == int2bv_value k x)

val unsigned_roundtrip_wider (w:pos) (k:pos{w<=k}) (x:U.uint_t w)
  : Lemma (int2bv_value k x == x)

let extract_bits (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : GTot (V.bv_t (hi-lo+1)) = S.slice a (w-1-hi) (w-lo)
let concat_bits (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : GTot (V.bv_t (n+m)) = S.append a b
let bit_value (w:pos) (a:V.bv_t w) (i:nat{i<w}) : GTot bool = S.index a (w-1-i)
let zero_extend_bits (w:pos) (k:nat) (a:V.bv_t w)
  : GTot (V.bv_t (w+k)) = S.append (S.create k false) a
let sign_extend_bits (w:pos) (k:nat) (a:V.bv_t w)
  : GTot (V.bv_t (w+k)) = S.append (S.create k (S.index a 0)) a

val sequence_extensionality (a b:S.seq bool)
  : Lemma (requires (S.length a == S.length b /\
      (forall (i:nat{i<S.length a}). S.index a i == S.index b i)))
    (ensures (a == b))

val extract_full (w:pos) (a:V.bv_t w)
  : Lemma (extract_bits w a (w-1) 0 == a)

val extract_nested (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
    (h:nat{h<hi-lo+1}) (l:nat{l<=h})
  : Lemma (extract_bits (hi-lo+1) (extract_bits w a hi lo) h l == extract_bits w a (lo+h) (lo+l))

val concat_associative (n m k:pos) (a:V.bv_t n) (b:V.bv_t m) (c:V.bv_t k)
  : Lemma (concat_bits (n+m) k (concat_bits n m a b) c == concat_bits n (m+k) a (concat_bits m k b c))

val slice_concat_left (a b:S.seq bool) (i:nat) (j:nat{i<=j /\ j<=S.length a})
  : Lemma (S.slice (S.append a b) i j == S.slice a i j)

val slice_concat_right (a b:S.seq bool) (i:nat) (j:nat{i<=j /\ j<=S.length b})
  : Lemma (S.slice (S.append a b) (S.length a+i) (S.length a+j) == S.slice b i j)

val slice_concat_crossing (a b:S.seq bool) (i:nat{i<=S.length a}) (j:nat{j<=S.length b})
  : Lemma (S.slice (S.append a b) i (S.length a+j) == S.append (S.slice a i (S.length a)) (S.slice b 0 j))

val adjacent_slices (a:S.seq bool) (i:nat) (j:nat{i<=j}) (k:nat{j<=k /\ k<=S.length a})
  : Lemma (S.append (S.slice a i j) (S.slice a j k) == S.slice a i k)

val adjacent_extracts_merge (w:pos) (a:V.bv_t w) (hi:nat{hi<w})
    (mid:nat{mid<hi}) (lo:nat{lo<=mid})
  : Lemma (concat_bits (hi-mid) (mid-lo+1) (extract_bits w a hi (mid+1)) (extract_bits w a mid lo) == extract_bits w a hi lo)

val extract_concat_low (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{hi<m}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == extract_bits m b hi lo)

val extract_concat_high (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{m<=hi /\ hi<n+m}) (lo:nat{m<=lo /\ lo<=hi})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == extract_bits n a (hi-m) (lo-m))

val extract_concat_crossing (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{m<=hi /\ hi<n+m}) (lo:nat{lo<m})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == concat_bits (hi-m+1) (m-lo) (extract_bits n a (hi-m) 0) (extract_bits m b (m-1) lo))

val create_append (n m:nat) (v:bool)
  : Lemma (S.append (S.create n v) (S.create m v) == S.create (n+m) v)

val zero_extension_fusion (w:pos) (k l:nat) (a:V.bv_t w)
  : Lemma (zero_extend_bits (w+k) l (zero_extend_bits w k a) == zero_extend_bits w (k+l) a)

val sign_extension_fusion (w:pos) (k l:nat) (a:V.bv_t w)
  : Lemma (sign_extend_bits (w+k) l (sign_extend_bits w k a) == sign_extend_bits w (k+l) a)

val sign_of_positive_zero_extension (w:pos) (k:pos) (l:nat) (a:V.bv_t w)
  : Lemma (sign_extend_bits (w+k) l (zero_extend_bits w k a) == zero_extend_bits w (k+l) a)

val extract_zero_extension_low (w:pos) (k:nat) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (w+k) (zero_extend_bits w k a) hi lo == extract_bits w a hi lo)

val extract_sign_extension_low (w:pos) (k:nat) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (w+k) (sign_extend_bits w k a) hi lo == extract_bits w a hi lo)

val concat_equality_split (n m:pos) (a c:V.bv_t n) (b d:V.bv_t m)
  : Lemma ((concat_bits n m a b == concat_bits n m c d) <==> (a == c /\ b == d))

val bit_through_extract (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi}) (i:nat{i<hi-lo+1})
  : Lemma (bit_value (hi-lo+1) (extract_bits w a hi lo) i == bit_value w a (lo+i))

val bit_through_concat_low (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (i:nat{i<m})
  : Lemma (bit_value (n+m) (concat_bits n m a b) i == bit_value m b i)

val bit_through_concat_high (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (i:nat{m<=i /\ i<n+m})
  : Lemma (bit_value (n+m) (concat_bits n m a b) i == bit_value n a (i-m))

val bit_through_not (w:pos) (a:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.lognot_vec #w a) i == not (bit_value w a i))

val bit_through_and (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logand_vec #w a b) i == (bit_value w a i && bit_value w b i))

val bit_through_or (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logor_vec #w a b) i == (bit_value w a i || bit_value w b i))

val bit_through_xor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logxor_vec #w a b) i == (bit_value w a i <> bit_value w b i))

val bit_through_ite (w:pos) (a b:V.bv_t w) (c:bool) (i:nat{i<w})
  : Lemma (bit_value w (if c then a else b) i == (if c then bit_value w a i else bit_value w b i))

val width_one_bit_equality (a:V.bv_t 1) (v:bool)
  : Lemma ((a == S.create 1 v) <==> (bit_value 1 a 0 == v))

val shift_zero_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.shift_left_vec #w a 0 == a /\ V.shift_right_vec #w a 0 == a /\ V.shift_arithmetic_right_vec #w a 0 == a)

val shift_overlarge_bits (w:pos) (a:V.bv_t w) (s:nat{w<=s})
  : Lemma (V.shift_left_vec #w a s == S.create w false /\ V.shift_right_vec #w a s == S.create w false /\
    V.shift_arithmetic_right_vec #w a s == S.create w (S.index a 0))

val shift_left_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_left_vec #w a s == concat_bits (w-s) s (extract_bits w a (w-s-1) 0) (S.create s false))

val shift_right_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_right_vec #w a s == concat_bits s (w-s) (S.create s false) (extract_bits w a (w-1) s))

val arithmetic_shift_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_arithmetic_right_vec #w a s == concat_bits s (w-s) (S.create s (S.index a 0)) (extract_bits w a (w-1) s))

val rotate_left_modulo (w:pos) (a:V.bv_t w) (s:nat)
  : Lemma (V.rotate_left_vec #w a s == V.rotate_left_vec #w a (s % w))

val rotate_right_modulo (w:pos) (a:V.bv_t w) (s:nat)
  : Lemma (V.rotate_right_vec #w a s == V.rotate_right_vec #w a (s % w))

val rotate_left_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.rotate_left_vec #w a s == concat_bits (w-s) s (extract_bits w a (w-s-1) 0) (extract_bits w a (w-1) (w-s)))

val rotate_right_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.rotate_right_vec #w a s == concat_bits s (w-s) (extract_bits w a (s-1) 0) (extract_bits w a (w-1) s))

val rotate_full_width (w:pos) (a:V.bv_t w)
  : Lemma (V.rotate_left_vec #w a w == a /\ V.rotate_right_vec #w a w == a)

val and_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logand_vec #w a (V.lognot_vec #w a) == S.create w false)

val or_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logor_vec #w a (V.lognot_vec #w a) == S.create w true)

val xor_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logxor_vec #w a (V.lognot_vec #w a) == S.create w true)

val shift_zero_operand_bits (w:pos) (s:nat)
  : Lemma (V.shift_left_vec #w (S.create w false) s == S.create w false /\
    V.shift_right_vec #w (S.create w false) s == S.create w false /\
    V.shift_arithmetic_right_vec #w (S.create w false) s == S.create w false)

val ubv2int_concat (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : Lemma (U.from_vec #(n+m) (concat_bits n m a b) == U.from_vec #n a * pow2 m + U.from_vec #m b)

val extract_low_value (w:pos) (a:V.bv_t w) (k:pos{k<=w})
  : Lemma (U.from_vec #k (extract_bits w a (k-1) 0) == U.from_vec #w a % pow2 k)

val extract_value (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.from_vec #(hi-lo+1) (extract_bits w a hi lo) == (U.from_vec #w a / pow2 lo) % pow2 (hi-lo+1))

let udiv_value (w:pos) (x y:U.uint_t w) : GTot (U.uint_t w) =
  if y=0 then pow2 w-1 else U.udiv #w x y
let urem_value (w:pos) (x y:U.uint_t w) : GTot (U.uint_t w) =
  if y=0 then x else x % y
let sdiv_value (w:pos) (x y:U.uint_t w) : GTot (U.uint_t w) =
  let a = signed_value w x in
  let b = signed_value w y in
  if b=0 then (if a<0 then 1 else pow2 w-1)
  else int2bv_value w I.(a /- b)
let srem_integer (a:int) (b:int{b<>0}) : GTot int = a - I.(a /- b) * b
let srem_value (w:pos) (x y:U.uint_t w) : GTot (U.uint_t w) =
  let a = signed_value w x in
  let b = signed_value w y in
  if b=0 then x else int2bv_value w (srem_integer a b)
let smod_value (w:pos) (x y:U.uint_t w) : GTot (U.uint_t w) =
  let a = signed_value w x in
  let b = signed_value w y in
  if b=0 then x else
  let r = srem_integer a b in
  int2bv_value w (if r=0 || (r<0)=(b<0) then r else r+b)

val signed_zero_iff (w:pos) (x:U.uint_t w)
  : Lemma ((signed_value w x == 0) <==> (x == 0))

val signed_ones (w:pos)
  : Lemma (signed_value w (pow2 w-1) == -1)

val signed_one (w:pos{w>1})
  : Lemma (signed_value w 1 == 1)

val zero_remainder (w:pos) (y:U.uint_t w)
  : Lemma (urem_value w 0 y == 0 /\ srem_value w 0 y == 0 /\ smod_value w 0 y == 0)

val unsigned_division_one (w:pos) (x:U.uint_t w)
  : Lemma (udiv_value w x 1 == x /\ urem_value w x 1 == 0)

val unsigned_division_zero (w:pos) (x:U.uint_t w)
  : Lemma (udiv_value w x 0 == pow2 w-1 /\ urem_value w x 0 == x)

val unsigned_division_power_two (w:pos) (x:U.uint_t w) (k:nat{k<w})
  : Lemma (udiv_value w x (U.pow2_n #w k) == U.shift_right #w x k /\
    urem_value w x (U.pow2_n #w k) == x % pow2 k)

val unsigned_remainder_power_two_mask (w:pos) (x:U.uint_t w) (k:pos{k<w})
  : Lemma (urem_value w x (U.pow2_n #w k) == U.logand #w x (U.pow2_n #w k-1))

val trunc_division_units (x:int)
  : Lemma (I.(x /- 1) == x /\ I.(x /- (-1)) == -x)

val signed_division_one (w:pos{w>1}) (x:U.uint_t w)
  : Lemma (sdiv_value w x 1 == x /\ srem_value w x 1 == 0 /\ smod_value w x 1 == 0)

val signed_division_minus_one (w:pos) (x:U.uint_t w)
  : Lemma (sdiv_value w x (pow2 w-1) == neg_value w x /\
    srem_value w x (pow2 w-1) == 0 /\ smod_value w x (pow2 w-1) == 0)

val signed_division_zero (w:pos) (x:U.uint_t w)
  : Lemma (sdiv_value w x 0 == (if signed_value w x<0 then 1 else pow2 w-1) /\
    srem_value w x 0 == x /\ smod_value w x 0 == x)

val signed_width_one_division (x:U.uint_t 1)
  : Lemma (sdiv_value 1 x 1 == x /\ srem_value 1 x 1 == 0 /\ smod_value 1 x 1 == 0)

val minimum_signed_division_overflow (w:pos)
  : Lemma (sdiv_value w (U.pow2_n #w (w-1)) (pow2 w-1) == pow2 (w-1))

let regular_division_value (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w)
  : GTot (U.uint_t w) = if not hardware && y=0 then div0 x else internal x y
val regular_to_internal_guarded (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w)
  : Lemma (regular_division_value w hardware internal div0 x y ==
    (if hardware then internal x y else if y=0 then div0 x else internal x y))

val regular_to_internal_nonzero (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w{y<>0})
  : Lemma (regular_division_value w hardware internal div0 x y == internal x y)

val regular_external_zero (w:pos)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x:U.uint_t w)
  : Lemma (regular_division_value w false internal div0 x 0 == div0 x)

type associative_operator = | Add | Multiply | And | Or | Xor
let binary_value (w:pos) (op:associative_operator) (x y:U.uint_t w)
  : GTot (U.uint_t w) = match op with
  | Add -> U.add_mod #w x y | Multiply -> U.mul_mod #w x y
  | And -> U.logand #w x y | Or -> U.logor #w x y | Xor -> U.logxor #w x y
let identity_value (w:pos) (op:associative_operator) : GTot (U.uint_t w) =
  match op with | Multiply -> 1 | And -> pow2 w-1 | _ -> 0
val binary_associative (w:pos) (op:associative_operator) (x y z:U.uint_t w)
  : Lemma (binary_value w op (binary_value w op x y) z == binary_value w op x (binary_value w op y z))

val binary_commutative (w:pos) (op:associative_operator) (x y:U.uint_t w)
  : Lemma (binary_value w op x y == binary_value w op y x)

val binary_identity (w:pos) (op:associative_operator) (x:U.uint_t w)
  : Lemma (binary_value w op x (identity_value w op) == x /\ binary_value w op (identity_value w op) x == x)

let rec fold_values (w:pos) (op:associative_operator) (xs:list (U.uint_t w))
  : GTot (U.uint_t w) (decreases xs) = match xs with
  | [] -> identity_value w op | x::tail -> binary_value w op x (fold_values w op tail)
val nary_flatten (w:pos) (op:associative_operator) (inner rest:list (U.uint_t w))
  : Lemma (fold_values w op (FStar.List.Tot.Base.append inner rest) ==
    binary_value w op (fold_values w op inner) (fold_values w op rest))


let rec negate_values (w:pos) (xs:list (U.uint_t w))
  : GTot (list (U.uint_t w)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> neg_value w x :: negate_values w tail
val nary_negation_distribution (w:pos) (xs:list (U.uint_t w))
  : Lemma (neg_value w (fold_values w Add xs) == fold_values w Add (negate_values w xs))


let rec int_fold (xs:list int) : GTot int (decreases xs) = match xs with
  | [] -> 0 | x::tail -> x + int_fold tail
let rec convert_values (w:pos) (xs:list int)
  : GTot (list (U.uint_t w)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> int2bv_value w x :: convert_values w tail
val nary_int2bv_add (w:pos) (xs:list int)
  : Lemma (int2bv_value w (int_fold xs) == fold_values w Add (convert_values w xs))


val and_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x (U.lognot #w x) == 0)

val or_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x (U.lognot #w x) == pow2 w-1)

val xor_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x (U.lognot #w x) == pow2 w-1)

val complement_zero_ones (w:pos)
  : Lemma (U.lognot #w 0 == pow2 w-1 /\ U.lognot #w (pow2 w-1) == 0)

val extract_ite (w:pos) (a b:V.bv_t w) (c:bool) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (if c then a else b) hi lo ==
    (if c then extract_bits w a hi lo else extract_bits w b hi lo))

val extract_not (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.lognot_vec #w a) hi lo == V.lognot_vec #(hi-lo+1) (extract_bits w a hi lo))

val extract_and (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logand_vec #w a b) hi lo == V.logand_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))

val extract_or (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logor_vec #w a b) hi lo == V.logor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))

val extract_xor (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logxor_vec #w a b) hi lo == V.logxor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))

val complement_concat (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : Lemma (V.lognot_vec #(n+m) (concat_bits n m a b) == concat_bits n m (V.lognot_vec #n a) (V.lognot_vec #m b))

val extract_fill (n:pos) (v:bool) (hi:nat{hi<n}) (lo:nat{lo<=hi})
  : Lemma (extract_bits n (S.create n v) hi lo == S.create (hi-lo+1) v)

val extract_extension_high (w:pos) (k:pos) (a:V.bv_t w) (v:bool)
    (hi:nat{w<=hi /\ hi<w+k}) (lo:nat{w<=lo /\ lo<=hi})
  : Lemma (extract_bits (w+k) (concat_bits k w (S.create k v) a) hi lo == S.create (hi-lo+1) v)

val extract_extension_crossing (w:pos) (k:pos) (a:V.bv_t w) (v:bool)
    (hi:nat{w<=hi /\ hi<w+k}) (lo:nat{lo<w})
  : Lemma (extract_bits (w+k) (concat_bits k w (S.create k v) a) hi lo ==
    concat_bits (hi-w+1) (w-lo) (S.create (hi-w+1) v) (extract_bits w a (w-1) lo))

val signed_value_is_int (w:pos) (x:U.uint_t w)
  : Lemma (signed_value w x == I.from_uint #w x)

val signed_integer_roundtrip (w:pos) (x:I.int_t w)
  : Lemma (signed_value w (int2bv_value w x) == x)

val signed_roundtrip_wider (w:pos) (k:pos{w<=k}) (x:U.uint_t w)
  : Lemma (int2bv_value k (signed_value w x) ==
    (if x<pow2 (w-1) then x else x+pow2 k-pow2 w))

let neg_overflow (w:pos) (x:U.uint_t w) : GTot bool = signed_value w x = -pow2 (w-1)
let div_overflow (w:pos) (x y:U.uint_t w) : GTot bool = neg_overflow w x && signed_value w y = -1
let unsigned_add_overflow (w:pos) (x y:U.uint_t w) : GTot bool = x+y >= pow2 w
let signed_add_overflow (w:pos) (x y:U.uint_t w) : GTot bool =
  not (I.fits (signed_value w x+signed_value w y) w)
let signed_sub_overflow (w:pos) (x y:U.uint_t w) : GTot bool =
  not (I.fits (signed_value w x-signed_value w y) w)
let unsigned_mul_overflow (w:pos) (x y:U.uint_t w) : GTot bool = x*y >= pow2 w
let signed_mul_overflow (w:pos) (x y:U.uint_t w) : GTot bool =
  not (I.fits (signed_value w x*signed_value w y) w)
val neg_overflow_minimum (w:pos) (x:U.uint_t w)
  : Lemma (neg_overflow w x <==> x == pow2 (w-1))

val div_overflow_minimum_minus_one (w:pos) (x y:U.uint_t w)
  : Lemma (div_overflow w x y <==> (x == pow2 (w-1) /\ y == pow2 w-1))

val unsigned_add_overflow_wrap (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_add_overflow w x y <==> U.add_mod #w x y < x)

val unsigned_product_widened (w:pos) (x y:U.uint_t w)
  : Lemma (int2bv_value (w+w) (x*y) == x*y)

val unsigned_mul_overflow_high (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_mul_overflow w x y <==> ~(int2bv_value (w+w) (x*y) / pow2 w == 0))

val signed_product_widened (w:pos) (x y:U.uint_t w)
  : Lemma (signed_value (w+w) (int2bv_value (w+w) (signed_value w x*signed_value w y)) == signed_value w x*signed_value w y)

val signed_mul_overflow_widened (w:pos) (x y:U.uint_t w)
  : Lemma (signed_mul_overflow w x y <==>
    (let p = signed_value (w+w) (int2bv_value (w+w) (signed_value w x*signed_value w y)) in
     ~( -pow2 (w-1) <= p /\ p <= pow2 (w-1)-1)))

val smt_neg_overflow (w:pos) (x:I.int_t w)
  : Lemma (B.bvnego #w (B.int2bv #w (I.to_uint #w x)) == (x = I.min_int w))

val smt_div_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsdivo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == (x = I.min_int w && y = -1))

val smt_unsigned_add_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvuaddo #w (B.int2bv #w x) (B.int2bv #w y) == (U.add_mod #w x y < x))

val smt_unsigned_sub_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvusubo #w (B.int2bv #w x) (B.int2bv #w y) == (x<y))

val smt_unsigned_mul_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvumulo #w (B.int2bv #w x) (B.int2bv #w y) <==> ~(int2bv_value (w+w) (x*y) / pow2 w == 0))

val smt_signed_add_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsaddo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x+y) w))

val smt_signed_sub_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvssubo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x-y) w))

val smt_signed_mul_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsmulo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x*y) w))

val unsigned_bits_inverse (w:pos) (a:V.bv_t w)
  : Lemma (U.to_vec #w (U.from_vec #w a) == a)

val unsigned_bits_injective (w:pos) (a b:V.bv_t w)
  : Lemma ((U.from_vec #w a == U.from_vec #w b) <==> (a == b))

val bit_sign_case (w:pos) (a:V.bv_t w)
  : Lemma (bit_value w a (w-1) <==> U.from_vec #w a >= pow2 (w-1))

val sbv2int_sign_case (w:pos) (a:V.bv_t w)
  : Lemma (I.from_vec #w a == (if bit_value w a (w-1) then U.from_vec #w a-pow2 w else U.from_vec #w a))

val signed_bits_value (w:pos) (a:V.bv_t w)
  : Lemma (I.from_vec #w a == signed_value w (U.from_vec #w a))

val fill_unsigned_value (k:pos) (v:bool)
  : Lemma (U.from_vec #k (S.create k v) == (if v then pow2 k-1 else 0))

val zero_extension_value (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (U.from_vec #(w+k) (zero_extend_bits w k a) == U.from_vec #w a)

val sign_extension_value (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (U.from_vec #(w+k) (sign_extend_bits w k a) == int2bv_value (w+k) (signed_value w (U.from_vec #w a)))

let integer_to_bits (w:pos) (x:int) : GTot (V.bv_t w) = U.to_vec #w (int2bv_value w x)
val int2bv_ubv2int_narrow_bits (w:pos) (k:pos{k<=w}) (a:V.bv_t w)
  : Lemma (integer_to_bits k (U.from_vec #w a) == extract_bits w a (k-1) 0)

val int2bv_sbv2int_narrow_bits (w:pos) (k:pos{k<=w}) (a:V.bv_t w)
  : Lemma (integer_to_bits k (I.from_vec #w a) == extract_bits w a (k-1) 0)

val int2bv_ubv2int_wider_bits (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (integer_to_bits (w+k) (U.from_vec #w a) == zero_extend_bits w k a)

val int2bv_sbv2int_wider_bits (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (integer_to_bits (w+k) (I.from_vec #w a) == sign_extend_bits w k a)

val low_extract_add_value (w:pos) (k:pos{k<=w}) (x y:U.uint_t w)
  : Lemma (int2bv_value k (U.add_mod #w x y) == U.add_mod #k (int2bv_value k x) (int2bv_value k y))

val low_extract_mul_value (w:pos) (k:pos{k<=w}) (x y:U.uint_t w)
  : Lemma (int2bv_value k (U.mul_mod #w x y) == U.mul_mod #k (int2bv_value k x) (int2bv_value k y))

val low_extract_neg_value (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k (neg_value w x) == neg_value k (int2bv_value k x))

val signed_wrap_unsigned (w:pos) (x:int)
  : Lemma (I.to_uint #w (I.to_int_t w x) == int2bv_value w x)

val signed_unsigned_inverse (w:pos) (x:U.uint_t w)
  : Lemma (I.to_uint #w (I.from_uint #w x) == x)

val smt_signed_division_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsdiv #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (sdiv_value w x y))

val smt_signed_remainder_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsrem #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (srem_value w x y))

val smt_signed_modulo_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsmod #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (smod_value w x y))

val signed_add_overflow_signs (w:pos) (x y:U.uint_t w)
  : Lemma (signed_add_overflow w x y <==>
    ((x>=pow2 (w-1) <==> y>=pow2 (w-1)) /\
     ~(x>=pow2 (w-1) <==> U.add_mod #w x y>=pow2 (w-1))))

val signed_sub_overflow_signs (w:pos) (x y:U.uint_t w)
  : Lemma (signed_sub_overflow w x y <==>
    (~(x>=pow2 (w-1) <==> y>=pow2 (w-1)) /\
     ~(x>=pow2 (w-1) <==> U.sub_mod #w x y>=pow2 (w-1))))

val signed_add_overflow_bits (w:pos) (a b:V.bv_t w)
  : Lemma (signed_add_overflow w (U.from_vec #w a) (U.from_vec #w b) <==>
    ((bit_value w a (w-1) == bit_value w b (w-1)) /\
     ~(bit_value w a (w-1) == bit_value w (U.to_vec #w (U.add_mod #w (U.from_vec #w a) (U.from_vec #w b))) (w-1))))

val signed_sub_overflow_bits (w:pos) (a b:V.bv_t w)
  : Lemma (signed_sub_overflow w (U.from_vec #w a) (U.from_vec #w b) <==>
    (~(bit_value w a (w-1) == bit_value w b (w-1)) /\
     ~(bit_value w a (w-1) == bit_value w (U.to_vec #w (U.sub_mod #w (U.from_vec #w a) (U.from_vec #w b))) (w-1))))

val signed_mul_upper_widened (w:pos) (x y:U.uint_t w)
  : Lemma ((signed_value w x*signed_value w y <= pow2 (w-1)-1) <==>
    signed_value (w+w) (U.mul_mod #(w+w) (int2bv_value (w+w) (signed_value w x)) (int2bv_value (w+w) (signed_value w y))) <= pow2 (w-1)-1)

val signed_mul_lower_widened (w:pos) (x y:U.uint_t w)
  : Lemma ((-pow2 (w-1) <= signed_value w x*signed_value w y) <==>
    -pow2 (w-1) <= signed_value (w+w) (U.mul_mod #(w+w) (int2bv_value (w+w) (signed_value w x)) (int2bv_value (w+w) (signed_value w y))))

val unsigned_mul_high_extract_bits (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_mul_overflow w x y <==>
    ~(extract_bits (w+w) (U.to_vec #(w+w) (int2bv_value (w+w) (x*y))) (w+w-1) w == S.create w false))

val unsigned_bounds_to_equality (w:pos) (x:U.uint_t w)
  : Lemma ((x<=0 <==> x==0) /\ (pow2 w-1<=x <==> x==pow2 w-1))

val signed_bounds_to_equality (w:pos) (x:U.uint_t w)
  : Lemma ((signed_value w x <= -pow2 (w-1) <==> x == pow2 (w-1)) /\
    (pow2 (w-1)-1 <= signed_value w x <==> x == pow2 (w-1)-1))

val width_one_unsigned_predicate (x:U.uint_t 1)
  : Lemma ((x==1 <==> U.nth #1 x 0) /\ (x==0 <==> ~(U.nth #1 x 0)))

let mkbv_bits (w:pos) (lsb:S.seq bool{S.length lsb==w}) : GTot (V.bv_t w) =
  S.init_ghost w (fun i -> S.index lsb (w-1-i))
val bit_through_mkbv (w:pos) (lsb:S.seq bool{S.length lsb==w}) (i:nat{i<w})
  : Lemma (bit_value w (mkbv_bits w lsb) i == S.index lsb i)

val mkbv_concat_single_bits (w:pos) (lsb:S.seq bool{S.length lsb==w}) (i:nat{i<w})
  : Lemma (extract_bits w (mkbv_bits w lsb) i i == S.create 1 (S.index lsb i))

let boolean_to_bit (v:bool) : GTot (V.bv_t 1) = S.create 1 v
let bitcomp_value (w:pos) (a b:V.bv_t w) : GTot (V.bv_t 1) = boolean_to_bit (S.eq a b)
val bitcomp_equality (w:pos) (a b:V.bv_t w)
  : Lemma (bitcomp_value w a b == (if a==b then S.create 1 true else S.create 1 false))

val reduction_and (w:pos) (a:V.bv_t w)
  : Lemma ((forall (i:nat{i<w}). bit_value w a i) <==> a==S.create w true)

val reduction_or (w:pos) (a:V.bv_t w)
  : Lemma ((exists (i:nat{i<w}). bit_value w a i) <==> ~(a==S.create w false))

val carry_boolean (a b c:bool)
  : Lemma (((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)>=2) <==>
    ((a && b) || (a && c) || (b && c)))

val xor3_boolean (a b c:bool)
  : Lemma ((((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) % 2 == 1) <==> ((a<>b)<>c))

let rec sequences_width (pieces:list (S.seq bool)) : GTot nat (decreases pieces) =
  match pieces with | [] -> 0 | a::tail -> S.length a + sequences_width tail
let rec concat_sequences (pieces:list (S.seq bool))
  : GTot (s:S.seq bool{S.length s==sequences_width pieces}) (decreases pieces) =
  match pieces with | [] -> S.empty | a::tail -> S.append a (concat_sequences tail)
val nary_concat_flatten (inner rest:list (S.seq bool))
  : Lemma (concat_sequences (FStar.List.Tot.Base.append inner rest) == S.append (concat_sequences inner) (concat_sequences rest))


let rec nary_concat_complement (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (list (s:S.seq bool{S.length s>0})) (decreases pieces) = match pieces with
  | [] -> [] | a::tail -> V.lognot_vec #(S.length a) a :: nary_concat_complement tail

let rec repeat_bits (w:pos) (a:V.bv_t w) (count:nat)
  : GTot (V.bv_t (w*count)) (decreases count) =
  if count=0 then S.empty else S.append a (repeat_bits w a (count-1))
val repeat_one (w:pos) (a:V.bv_t w)
  : Lemma (repeat_bits w a 1 == a)

val repeat_fusion (w:pos) (a:V.bv_t w) (n m:nat)
  : Lemma (S.append (repeat_bits w a n) (repeat_bits w a m) == repeat_bits w a (n+m))


let rec int_product (xs:list int) : GTot int (decreases xs) = match xs with
  | [] -> 1 | x::tail -> x * int_product tail
val nary_int2bv_mul (w:pos) (xs:list int)
  : Lemma (int2bv_value w (int_product xs) == fold_values w Multiply (convert_values w xs))


type bitwise_operator = op:associative_operator{op=And || op=Or || op=Xor}
let boolean_binary (op:bitwise_operator) (a b:bool) : GTot bool =
  match op with | And -> a && b | Or -> a || b | _ -> a <> b
let rec boolean_fold (op:bitwise_operator) (xs:list bool) : GTot bool (decreases xs) =
  match xs with | [] -> op=And | x::tail -> boolean_binary op x (boolean_fold op tail)
let rec operand_bits (w:pos) (xs:list (U.uint_t w)) (i:nat{i<w})
  : GTot (list bool) (decreases xs) = match xs with
  | [] -> [] | x::tail -> U.nth #w x (w-1-i) :: operand_bits w tail i
val nary_bit_binary (w:pos) (op:bitwise_operator) (x y:U.uint_t w) (i:nat{i<w})
  : Lemma (U.nth #w (binary_value w op x y) (w-1-i) ==
    boolean_binary op (U.nth #w x (w-1-i)) (U.nth #w y (w-1-i)))

val bit_through_nary_bitwise (w:pos) (op:bitwise_operator) (xs:list (U.uint_t w)) (i:nat{i<w})
  : Lemma (U.nth #w (fold_values w op xs) (w-1-i) == boolean_fold op (operand_bits w xs i))


let rec positive_pieces_width (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (n:nat{n>=FStar.List.Tot.Base.length pieces}) (decreases pieces) =
  match pieces with | [] -> 0 | a::tail -> S.length a + positive_pieces_width tail
let rec concat_positive_pieces (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (s:S.seq bool{S.length s==positive_pieces_width pieces}) (decreases pieces) =
  match pieces with | [] -> S.empty | a::tail -> S.append a (concat_positive_pieces tail)
val nary_concat_not (pieces:list (s:S.seq bool{S.length s>0}){FStar.List.Tot.Base.length pieces>0})
  : Lemma (V.lognot_vec #(positive_pieces_width pieces) (concat_positive_pieces pieces) ==
    concat_positive_pieces (nary_concat_complement pieces))

let rec truncate_values (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : GTot (list (U.uint_t k)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> int2bv_value k x :: truncate_values w k tail
val nary_low_extract_add (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : Lemma (int2bv_value k (fold_values w Add xs) == fold_values k Add (truncate_values w k xs))


val nary_low_extract_mul (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : Lemma (int2bv_value k (fold_values w Multiply xs) == fold_values k Multiply (truncate_values w k xs))


val rotation_multiple_of_width (w:pos) (a:V.bv_t w) (s:nat{s%w=0})
  : Lemma (V.rotate_left_vec #w a s == a /\ V.rotate_right_vec #w a s == a)

let nand_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logand_vec #w a b)
let nor_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logor_vec #w a b)
let xnor_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logxor_vec #w a b)
val bit_through_nand (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (nand_bits w a b) i == not (bit_value w a i && bit_value w b i))

val bit_through_nor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (nor_bits w a b) i == not (bit_value w a i || bit_value w b i))

val bit_through_xnor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (xnor_bits w a b) i == (bit_value w a i == bit_value w b i))

module L = FStar.List.Tot.Base

val singleton_extract (w:pos) (a:V.bv_t w) (i:nat{i<w})
  : Lemma (extract_bits w a i i==S.create 1 (bit_value w a i))

val repeat_singleton_fill (count:nat) (v:bool)
  : Lemma (repeat_bits 1 (S.create 1 v) count==S.create count v)

val extract_partition (n m:pos) (a:V.bv_t (n+m))
  : Lemma (concat_bits n m (extract_bits (n+m) a (n+m-1) m) (extract_bits (n+m) a (m-1) 0)==a)

let rec nary_extract_plan_bits
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (hi:nat{hi<positive_pieces_width pieces}) (lo:nat{lo<=hi})
  : GTot (s:S.seq bool{S.length s==hi-lo+1}) (decreases pieces) =
  match pieces with
  | [] -> S.create (hi-lo+1) false
  | a::tail -> match tail with
    | [] -> extract_bits (S.length a) a hi lo
    | _::_ ->
      let n=S.length a in let m=positive_pieces_width tail in
      if hi<m then nary_extract_plan_bits tail hi lo
      else if lo>=m then extract_bits n a (hi-m) (lo-m)
      else S.append (extract_bits n a (hi-m) 0) (nary_extract_plan_bits tail (m-1) lo)

val nary_extract_plan_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (hi:nat{hi<positive_pieces_width pieces}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (positive_pieces_width pieces) (concat_positive_pieces pieces) hi lo==
      nary_extract_plan_bits pieces hi lo)

let rec nary_concat_bit_plan
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (i:nat{i<positive_pieces_width pieces}) : GTot bool (decreases pieces) =
  match pieces with
  | [] -> false
  | a::tail -> match tail with
    | [] -> bit_value (S.length a) a i
    | _::_ ->
      let m=positive_pieces_width tail in
      if i<m then nary_concat_bit_plan tail i else bit_value (S.length a) a (i-m)

val nary_concat_bit_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (i:nat{i<positive_pieces_width pieces})
  : Lemma (bit_value (positive_pieces_width pieces) (concat_positive_pieces pieces) i==nary_concat_bit_plan pieces i)


val sequence_equality_value (a b:S.seq bool)
  : Lemma ((a==b)<==>S.eq a b)

let rec nary_equality_plan
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (other:V.bv_t (positive_pieces_width pieces)) : GTot bool (decreases pieces) =
  match pieces with
  | [] -> true
  | a::tail -> match tail with
    | [] -> S.eq a other
    | _::_ ->
      let n=S.length a in let m=positive_pieces_width tail in
      S.eq a (extract_bits (n+m) other (n+m-1) m) &&
      nary_equality_plan tail (extract_bits (n+m) other (m-1) 0)

val nary_equality_plan_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (other:V.bv_t (positive_pieces_width pieces))
  : Lemma ((concat_positive_pieces pieces==other)<==>nary_equality_plan pieces other)


let rec positive_chunks_value (pieces:list (s:S.seq bool{S.length s>0})) : GTot int (decreases pieces) =
  match pieces with | [] -> 0
  | a::tail -> U.from_vec #(S.length a) a * pow2 (positive_pieces_width tail) + positive_chunks_value tail

val positive_chunks_value_sound (pieces:list (s:S.seq bool{S.length s>0}))
  : Lemma (U.from_vec #(positive_pieces_width pieces) (concat_positive_pieces pieces)==positive_chunks_value pieces)


val scalar_extract_bits (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.from_vec #(hi-lo+1) (extract_bits w (U.to_vec #w x) hi lo)==int2bv_value (hi-lo+1) (x / pow2 lo))

val scalar_extension_bits (w:pos) (x:U.uint_t w) (count:nat) (signed:bool)
  : Lemma (U.from_vec #(w+count)
      (if signed then sign_extend_bits w count (U.to_vec #w x) else zero_extend_bits w count (U.to_vec #w x))==
    int2bv_value (w+count) (if signed then signed_value w x else x))

let rec concat_boolean_singletons (xs:list bool)
  : GTot (s:S.seq bool{S.length s==L.length xs}) (decreases xs) =
  match xs with | [] -> S.empty
  | x::tail -> S.append (concat_boolean_singletons tail) (S.create 1 x)

val boolean_singletons_sound (xs:list bool{L.length xs>0})
  : Lemma (concat_boolean_singletons xs==mkbv_bits (L.length xs) (S.seq_of_list xs))
