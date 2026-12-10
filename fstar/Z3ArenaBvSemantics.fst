module Z3ArenaBvSemantics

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

let bounded_mod_identity (w:pos) (x:U.uint_t w)
  : Lemma (int2bv_value w x == x) = M.small_mod x (pow2 w)

let double_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.lognot #w (U.lognot #w x) == x) = U.lognot_self #w x

let neg_value_is_uint_minus (w:pos) (x:U.uint_t w)
  : Lemma (neg_value w x == U.minus #w x) = U.lemma_minus_eq_zero_sub #w x

let double_negation (w:pos) (x:U.uint_t w)
  : Lemma (neg_value w (neg_value w x) == x) =
  M.lemma_mod_sub_distr 0 (-x) (pow2 w);
  bounded_mod_identity w x

let add_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.add_mod #w x 0 == x /\ U.add_mod #w 0 x == x) = bounded_mod_identity w x
let sub_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.sub_mod #w x 0 == x) = bounded_mod_identity w x
let sub_self (w:pos) (x:U.uint_t w)
  : Lemma (U.sub_mod #w x x == 0) = ()
let mul_one (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x 1 == x /\ U.mul_mod #w 1 x == x) = bounded_mod_identity w x
let mul_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x 0 == 0 /\ U.mul_mod #w 0 x == 0) = ()

let and_idempotent (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x x == x) = U.logand_self #w x
let or_idempotent (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x x == x) = U.logor_self #w x
let xor_self (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x x == 0) = U.logxor_self #w x
let and_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x 0 == 0) = U.logand_lemma_1 #w x
let and_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x (pow2 w-1) == x) = U.logand_lemma_2 #w x
let or_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x 0 == x) = U.logor_lemma_1 #w x
let or_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x (pow2 w-1) == pow2 w-1) = U.logor_lemma_2 #w x
let xor_zero (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x 0 == x) = U.logxor_lemma_1 #w x
let xor_ones (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x (pow2 w-1) == U.lognot #w x) = U.logxor_lemma_2 #w x

let and_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logand #w (U.logand #w x y) z == U.logand #w x (U.logand #w y z)) = U.logand_associative #w x y z
let or_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logor #w (U.logor #w x y) z == U.logor #w x (U.logor #w y z)) = U.logor_associative #w x y z
let xor_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.logxor #w (U.logxor #w x y) z == U.logxor #w x (U.logxor #w y z)) = U.logxor_associative #w x y z

let add_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.add_mod #w (U.add_mod #w x y) z == U.add_mod #w x (U.add_mod #w y z)) =
  M.lemma_mod_plus_distr_l (x+y) z (pow2 w);
  M.lemma_mod_plus_distr_r x (y+z) (pow2 w)
let mul_associative (w:pos) (x y z:U.uint_t w)
  : Lemma (U.mul_mod #w (U.mul_mod #w x y) z == U.mul_mod #w x (U.mul_mod #w y z)) =
  assert ((x*y)*z == x*(y*z));
  M.lemma_mod_mul_distr_l (x*y) z (pow2 w);
  M.lemma_mod_mul_distr_r x (y*z) (pow2 w)
let subtraction_as_add_neg (w:pos) (x y:U.uint_t w)
  : Lemma (U.sub_mod #w x y == U.add_mod #w x (neg_value w y)) =
  M.lemma_mod_add_distr x (-y) (pow2 w)
let negation_add_distribution (w:pos) (x y:U.uint_t w)
  : Lemma (neg_value w (U.add_mod #w x y) == U.add_mod #w (neg_value w x) (neg_value w y)) =
  M.lemma_mod_sub_distr 0 (x+y) (pow2 w);
  M.modulo_distributivity (-x) (-y) (pow2 w)
let multiplication_add_distribution (w:pos) (x y z:U.uint_t w)
  : Lemma (U.mul_mod #w (U.add_mod #w x y) z == U.add_mod #w (U.mul_mod #w x z) (U.mul_mod #w y z)) =
  assert ((x+y)*z == x*z+y*z);
  M.lemma_mod_mul_distr_l (x+y) z (pow2 w);
  M.modulo_distributivity (x*z) (y*z) (pow2 w)
let negation_equality (w:pos) (x y:U.uint_t w)
  : Lemma ((neg_value w x == neg_value w y) <==> (x == y)) =
  double_negation w x; double_negation w y

let unsigned_comparison_reflexivity (w:pos) (x:U.uint_t w)
  : Lemma (x <= x /\ ~(x < x)) = ()
let unsigned_comparison_bounds (w:pos) (x:U.uint_t w)
  : Lemma (0 <= x /\ x <= pow2 w-1 /\ ~(x < 0) /\ ~(pow2 w-1 < x)) = ()
let comparison_normalization (x y:int)
  : Lemma ((x > y <==> y < x) /\ (x >= y <==> y <= x) /\ (x < y <==> ~(y <= x))) = ()
let signed_comparison_reflexivity (w:pos) (x:U.uint_t w)
  : Lemma (signed_value w x <= signed_value w x /\ ~(signed_value w x < signed_value w x)) = ()
let signed_comparison_bounds (w:pos) (x:U.uint_t w)
  : Lemma (-pow2 (w-1) <= signed_value w x /\ signed_value w x < pow2 (w-1)) =
  M.pow2_double_mult (w-1)

let int2bv_add (w:pos) (x y:int)
  : Lemma (int2bv_value w (x+y) == U.add_mod #w (int2bv_value w x) (int2bv_value w y)) =
  M.modulo_distributivity x y (pow2 w)
let int2bv_sub (w:pos) (x y:int)
  : Lemma (int2bv_value w (x-y) == U.sub_mod #w (int2bv_value w x) (int2bv_value w y)) =
  M.lemma_mod_sub_distr x y (pow2 w);
  M.lemma_mod_plus_distr_l x (-(y % pow2 w)) (pow2 w)
let int2bv_mul (w:pos) (x y:int)
  : Lemma (int2bv_value w (x*y) == U.mul_mod #w (int2bv_value w x) (int2bv_value w y)) =
  M.lemma_mod_mul_distr_l x y (pow2 w);
  M.lemma_mod_mul_distr_r (x % pow2 w) y (pow2 w)
let int2bv_neg (w:pos) (x:int)
  : Lemma (int2bv_value w (-x) == neg_value w (int2bv_value w x)) =
  M.lemma_mod_sub_distr 0 x (pow2 w)
let mul_ones_negation (w:pos) (x:U.uint_t w)
  : Lemma (U.mul_mod #w x (pow2 w-1) == neg_value w x /\
           U.mul_mod #w (pow2 w-1) x == neg_value w x) =
  M.lemma_mod_sub_0 (pow2 w);
  bounded_mod_identity w x;
  int2bv_mul w (-1) x;
  int2bv_mul w x (-1)
let signed_roundtrip_same (w:pos) (x:U.uint_t w)
  : Lemma (int2bv_value w (signed_value w x) == x) =
  if x < pow2 (w-1) then bounded_mod_identity w x
  else (M.sub_div_mod_1 x (pow2 w); bounded_mod_identity w x)
let unsigned_roundtrip_narrow (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k x == int2bv_value k (int2bv_value w x)) = bounded_mod_identity w x
let integer_conversion_narrow (w:pos) (k:pos{k<=w}) (x:int)
  : Lemma (int2bv_value k (int2bv_value w x) == int2bv_value k x) =
  M.pow2_modulo_modulo_lemma_1 x k w
let signed_roundtrip_narrow (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k (signed_value w x) == int2bv_value k x) =
  signed_roundtrip_same w x;
  integer_conversion_narrow w k (signed_value w x)
let unsigned_roundtrip_wider (w:pos) (k:pos{w<=k}) (x:U.uint_t w)
  : Lemma (int2bv_value k x == x) =
  M.pow2_le_compat k w; M.small_mod x (pow2 k)

// Sequence semantics: [lo,hi] are inclusive SMT indices, not slice offsets.
let extract_bits (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : GTot (V.bv_t (hi-lo+1)) = S.slice a (w-1-hi) (w-lo)
let concat_bits (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : GTot (V.bv_t (n+m)) = S.append a b
let bit_value (w:pos) (a:V.bv_t w) (i:nat{i<w}) : GTot bool = S.index a (w-1-i)
let zero_extend_bits (w:pos) (k:nat) (a:V.bv_t w)
  : GTot (V.bv_t (w+k)) = S.append (S.create k false) a
let sign_extend_bits (w:pos) (k:nat) (a:V.bv_t w)
  : GTot (V.bv_t (w+k)) = S.append (S.create k (S.index a 0)) a

let sequence_extensionality (a b:S.seq bool)
  : Lemma (requires (S.length a == S.length b /\
      (forall (i:nat{i<S.length a}). S.index a i == S.index b i)))
    (ensures (a == b)) = S.lemma_eq_intro a b; S.lemma_eq_elim a b

let extract_full (w:pos) (a:V.bv_t w)
  : Lemma (extract_bits w a (w-1) 0 == a) = P.slice_length a
let extract_nested (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
    (h:nat{h<hi-lo+1}) (l:nat{l<=h})
  : Lemma (extract_bits (hi-lo+1) (extract_bits w a hi lo) h l == extract_bits w a (lo+h) (lo+l)) =
  P.slice_slice a (w-1-hi) (w-lo) (hi-lo-h) (hi-lo+1-l)
let concat_associative (n m k:pos) (a:V.bv_t n) (b:V.bv_t m) (c:V.bv_t k)
  : Lemma (concat_bits (n+m) k (concat_bits n m a b) c == concat_bits n (m+k) a (concat_bits m k b c)) =
  S.append_assoc a b c

let slice_concat_left (a b:S.seq bool) (i:nat) (j:nat{i<=j /\ j<=S.length a})
  : Lemma (S.slice (S.append a b) i j == S.slice a i j) =
  sequence_extensionality (S.slice (S.append a b) i j) (S.slice a i j)
let slice_concat_right (a b:S.seq bool) (i:nat) (j:nat{i<=j /\ j<=S.length b})
  : Lemma (S.slice (S.append a b) (S.length a+i) (S.length a+j) == S.slice b i j) =
  sequence_extensionality (S.slice (S.append a b) (S.length a+i) (S.length a+j)) (S.slice b i j)
let slice_concat_crossing (a b:S.seq bool) (i:nat{i<=S.length a}) (j:nat{j<=S.length b})
  : Lemma (S.slice (S.append a b) i (S.length a+j) == S.append (S.slice a i (S.length a)) (S.slice b 0 j)) =
  sequence_extensionality (S.slice (S.append a b) i (S.length a+j)) (S.append (S.slice a i (S.length a)) (S.slice b 0 j))
let adjacent_slices (a:S.seq bool) (i:nat) (j:nat{i<=j}) (k:nat{j<=k /\ k<=S.length a})
  : Lemma (S.append (S.slice a i j) (S.slice a j k) == S.slice a i k) =
  sequence_extensionality (S.append (S.slice a i j) (S.slice a j k)) (S.slice a i k)
let adjacent_extracts_merge (w:pos) (a:V.bv_t w) (hi:nat{hi<w})
    (mid:nat{mid<hi}) (lo:nat{lo<=mid})
  : Lemma (concat_bits (hi-mid) (mid-lo+1) (extract_bits w a hi (mid+1)) (extract_bits w a mid lo) == extract_bits w a hi lo) =
  adjacent_slices a (w-1-hi) (w-1-mid) (w-lo)
let extract_concat_low (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{hi<m}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == extract_bits m b hi lo) =
  slice_concat_right a b (m-1-hi) (m-lo)
let extract_concat_high (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{m<=hi /\ hi<n+m}) (lo:nat{m<=lo /\ lo<=hi})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == extract_bits n a (hi-m) (lo-m)) =
  slice_concat_left a b (n+m-1-hi) (n+m-lo)
let extract_concat_crossing (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (hi:nat{m<=hi /\ hi<n+m}) (lo:nat{lo<m})
  : Lemma (extract_bits (n+m) (concat_bits n m a b) hi lo == concat_bits (hi-m+1) (m-lo) (extract_bits n a (hi-m) 0) (extract_bits m b (m-1) lo)) =
  slice_concat_crossing a b (n+m-1-hi) (m-lo)

let create_append (n m:nat) (v:bool)
  : Lemma (S.append (S.create n v) (S.create m v) == S.create (n+m) v) =
  sequence_extensionality (S.append (S.create n v) (S.create m v)) (S.create (n+m) v)
let zero_extension_fusion (w:pos) (k l:nat) (a:V.bv_t w)
  : Lemma (zero_extend_bits (w+k) l (zero_extend_bits w k a) == zero_extend_bits w (k+l) a) =
  S.append_assoc (S.create l false) (S.create k false) a; create_append l k false
let sign_extension_fusion (w:pos) (k l:nat) (a:V.bv_t w)
  : Lemma (sign_extend_bits (w+k) l (sign_extend_bits w k a) == sign_extend_bits w (k+l) a) =
  if k=0 then S.lemma_empty (S.create 0 (S.index a 0)) else ();
  S.append_assoc (S.create l (S.index a 0)) (S.create k (S.index a 0)) a;
  create_append l k (S.index a 0)
let sign_of_positive_zero_extension (w:pos) (k:pos) (l:nat) (a:V.bv_t w)
  : Lemma (sign_extend_bits (w+k) l (zero_extend_bits w k a) == zero_extend_bits w (k+l) a) =
  zero_extension_fusion w k l a
let extract_zero_extension_low (w:pos) (k:nat) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (w+k) (zero_extend_bits w k a) hi lo == extract_bits w a hi lo) =
  slice_concat_right (S.create k false) a (w-1-hi) (w-lo)
let extract_sign_extension_low (w:pos) (k:nat) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (w+k) (sign_extend_bits w k a) hi lo == extract_bits w a hi lo) =
  slice_concat_right (S.create k (S.index a 0)) a (w-1-hi) (w-lo)
let concat_equality_split (n m:pos) (a c:V.bv_t n) (b d:V.bv_t m)
  : Lemma ((concat_bits n m a b == concat_bits n m c d) <==> (a == c /\ b == d)) =
  if S.append a b == S.append c d then (
    S.lemma_eq_refl (S.append a b) (S.append c d);
    P.lemma_append_inj a b c d;
    S.lemma_eq_elim a c; S.lemma_eq_elim b d) else ()

let bit_through_extract (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi}) (i:nat{i<hi-lo+1})
  : Lemma (bit_value (hi-lo+1) (extract_bits w a hi lo) i == bit_value w a (lo+i)) = ()
let bit_through_concat_low (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (i:nat{i<m})
  : Lemma (bit_value (n+m) (concat_bits n m a b) i == bit_value m b i) = ()
let bit_through_concat_high (n m:pos) (a:V.bv_t n) (b:V.bv_t m) (i:nat{m<=i /\ i<n+m})
  : Lemma (bit_value (n+m) (concat_bits n m a b) i == bit_value n a (i-m)) = ()
let bit_through_not (w:pos) (a:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.lognot_vec #w a) i == not (bit_value w a i)) = V.lognot_vec_definition #w a (w-1-i)
let bit_through_and (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logand_vec #w a b) i == (bit_value w a i && bit_value w b i)) = V.logand_vec_definition #w a b (w-1-i)
let bit_through_or (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logor_vec #w a b) i == (bit_value w a i || bit_value w b i)) = V.logor_vec_definition #w a b (w-1-i)
let bit_through_xor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (V.logxor_vec #w a b) i == (bit_value w a i <> bit_value w b i)) = V.logxor_vec_definition #w a b (w-1-i)
let bit_through_ite (w:pos) (a b:V.bv_t w) (c:bool) (i:nat{i<w})
  : Lemma (bit_value w (if c then a else b) i == (if c then bit_value w a i else bit_value w b i)) = ()
let width_one_bit_equality (a:V.bv_t 1) (v:bool)
  : Lemma ((a == S.create 1 v) <==> (bit_value 1 a 0 == v)) =
  if bit_value 1 a 0 == v then sequence_extensionality a (S.create 1 v) else ()

let shift_zero_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.shift_left_vec #w a 0 == a /\ V.shift_right_vec #w a 0 == a /\ V.shift_arithmetic_right_vec #w a 0 == a) = ()
let shift_overlarge_bits (w:pos) (a:V.bv_t w) (s:nat{w<=s})
  : Lemma (V.shift_left_vec #w a s == S.create w false /\ V.shift_right_vec #w a s == S.create w false /\
    V.shift_arithmetic_right_vec #w a s == S.create w (S.index a 0)) = ()
let shift_left_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_left_vec #w a s == concat_bits (w-s) s (extract_bits w a (w-s-1) 0) (S.create s false)) = ()
let shift_right_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_right_vec #w a s == concat_bits s (w-s) (S.create s false) (extract_bits w a (w-1) s)) = ()
let arithmetic_shift_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.shift_arithmetic_right_vec #w a s == concat_bits s (w-s) (S.create s (S.index a 0)) (extract_bits w a (w-1) s)) = ()
let rotate_left_modulo (w:pos) (a:V.bv_t w) (s:nat)
  : Lemma (V.rotate_left_vec #w a s == V.rotate_left_vec #w a (s % w)) = M.lemma_mod_twice s w
let rotate_right_modulo (w:pos) (a:V.bv_t w) (s:nat)
  : Lemma (V.rotate_right_vec #w a s == V.rotate_right_vec #w a (s % w)) = M.lemma_mod_twice s w
let rotate_left_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.rotate_left_vec #w a s == concat_bits (w-s) s (extract_bits w a (w-s-1) 0) (extract_bits w a (w-1) (w-s))) = M.small_mod s w
let rotate_right_concat_decomposition (w:pos) (a:V.bv_t w) (s:pos{s<w})
  : Lemma (V.rotate_right_vec #w a s == concat_bits s (w-s) (extract_bits w a (s-1) 0) (extract_bits w a (w-1) s)) = M.small_mod s w
let rotate_full_width (w:pos) (a:V.bv_t w)
  : Lemma (V.rotate_left_vec #w a w == a /\ V.rotate_right_vec #w a w == a) =
  V.rotate_left_vec_full_identity #w a; V.rotate_right_vec_full_identity #w a

let and_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logand_vec #w a (V.lognot_vec #w a) == S.create w false) =
  sequence_extensionality (V.logand_vec #w a (V.lognot_vec #w a)) (S.create w false)
let or_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logor_vec #w a (V.lognot_vec #w a) == S.create w true) =
  sequence_extensionality (V.logor_vec #w a (V.lognot_vec #w a)) (S.create w true)
let xor_complement_bits (w:pos) (a:V.bv_t w)
  : Lemma (V.logxor_vec #w a (V.lognot_vec #w a) == S.create w true) =
  sequence_extensionality (V.logxor_vec #w a (V.lognot_vec #w a)) (S.create w true)
let shift_zero_operand_bits (w:pos) (s:nat)
  : Lemma (V.shift_left_vec #w (S.create w false) s == S.create w false /\
    V.shift_right_vec #w (S.create w false) s == S.create w false /\
    V.shift_arithmetic_right_vec #w (S.create w false) s == S.create w false) =
  sequence_extensionality (V.shift_left_vec #w (S.create w false) s) (S.create w false);
  sequence_extensionality (V.shift_right_vec #w (S.create w false) s) (S.create w false)

let ubv2int_concat (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : Lemma (U.from_vec #(n+m) (concat_bits n m a b) == U.from_vec #n a * pow2 m + U.from_vec #m b) =
  U.append_lemma #n #m a b
let extract_low_value (w:pos) (a:V.bv_t w) (k:pos{k<=w})
  : Lemma (U.from_vec #k (extract_bits w a (k-1) 0) == U.from_vec #w a % pow2 k) =
  if k=w then (extract_full w a; bounded_mod_identity w (U.from_vec #w a))
  else U.slice_right_lemma #w a k
let extract_value (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.from_vec #(hi-lo+1) (extract_bits w a hi lo) == (U.from_vec #w a / pow2 lo) % pow2 (hi-lo+1)) =
  if lo=0 then extract_low_value w a (hi+1)
  else (
    U.slice_left_lemma #w a (w-lo);
    extract_low_value (w-lo) (S.slice a 0 (w-lo)) (hi-lo+1);
    P.slice_slice a 0 (w-lo) (w-1-hi) (w-lo))

// Total SMT-LIB internal division: never use integer division at zero.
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

let signed_zero_iff (w:pos) (x:U.uint_t w)
  : Lemma ((signed_value w x == 0) <==> (x == 0)) = ()
let signed_ones (w:pos)
  : Lemma (signed_value w (pow2 w-1) == -1) = M.pow2_double_mult (w-1)
let signed_one (w:pos{w>1})
  : Lemma (signed_value w 1 == 1) = M.pow2_lt_compat (w-1) 0
let unsigned_division_one (w:pos) (x:U.uint_t w)
  : Lemma (udiv_value w x 1 == x /\ urem_value w x 1 == 0) = ()
let unsigned_division_zero (w:pos) (x:U.uint_t w)
  : Lemma (udiv_value w x 0 == pow2 w-1 /\ urem_value w x 0 == x) = ()
let unsigned_division_power_two (w:pos) (x:U.uint_t w) (k:nat{k<w})
  : Lemma (udiv_value w x (U.pow2_n #w k) == U.shift_right #w x k /\
    urem_value w x (U.pow2_n #w k) == x % pow2 k) =
  U.shift_right_value_lemma #w x k
let unsigned_remainder_power_two_mask (w:pos) (x:U.uint_t w) (k:pos{k<w})
  : Lemma (urem_value w x (U.pow2_n #w k) == U.logand #w x (U.pow2_n #w k-1)) =
  U.logand_mask #w x k
let trunc_division_units (x:int)
  : Lemma (I.(x /- 1) == x /\ I.(x /- (-1)) == -x) = ()
let signed_division_one (w:pos{w>1}) (x:U.uint_t w)
  : Lemma (sdiv_value w x 1 == x /\ srem_value w x 1 == 0 /\ smod_value w x 1 == 0) =
  signed_one w; trunc_division_units (signed_value w x); signed_roundtrip_same w x
let signed_division_minus_one (w:pos) (x:U.uint_t w)
  : Lemma (sdiv_value w x (pow2 w-1) == neg_value w x /\
    srem_value w x (pow2 w-1) == 0 /\ smod_value w x (pow2 w-1) == 0) =
  signed_ones w; trunc_division_units (signed_value w x);
  signed_roundtrip_same w x; int2bv_neg w (signed_value w x)
let signed_division_zero (w:pos) (x:U.uint_t w)
  : Lemma (sdiv_value w x 0 == (if signed_value w x<0 then 1 else pow2 w-1) /\
    srem_value w x 0 == x /\ smod_value w x 0 == x) = ()
let signed_width_one_division (x:U.uint_t 1)
  : Lemma (sdiv_value 1 x 1 == x /\ srem_value 1 x 1 == 0 /\ smod_value 1 x 1 == 0) =
  signed_division_minus_one 1 x; double_negation 1 x
let minimum_signed_division_overflow (w:pos)
  : Lemma (sdiv_value w (U.pow2_n #w (w-1)) (pow2 w-1) == pow2 (w-1)) =
  signed_division_minus_one w (U.pow2_n #w (w-1));
  M.pow2_double_mult (w-1);
  M.lemma_mod_plus (pow2 (w-1)) (-1) (pow2 w);
  bounded_mod_identity w (U.pow2_n #w (w-1))

// div0 is an arbitrary semantic parameter. No equation about its value.
// This generic schema applies separately to all five internal operations.
let regular_division_value (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w)
  : GTot (U.uint_t w) = if not hardware && y=0 then div0 x else internal x y
let regular_to_internal_guarded (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w)
  : Lemma (regular_division_value w hardware internal div0 x y ==
    (if hardware then internal x y else if y=0 then div0 x else internal x y)) = ()
let regular_to_internal_nonzero (w:pos) (hardware:bool)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x y:U.uint_t w{y<>0})
  : Lemma (regular_division_value w hardware internal div0 x y == internal x y) = ()
let regular_external_zero (w:pos)
    (internal:(U.uint_t w -> U.uint_t w -> GTot (U.uint_t w)))
    (div0:(U.uint_t w -> GTot (U.uint_t w))) (x:U.uint_t w)
  : Lemma (regular_division_value w false internal div0 x 0 == div0 x) = ()

// Arbitrary arities: folds include the empty suffix identity explicitly.
type associative_operator = | Add | Multiply | And | Or | Xor
let binary_value (w:pos) (op:associative_operator) (x y:U.uint_t w)
  : GTot (U.uint_t w) = match op with
  | Add -> U.add_mod #w x y | Multiply -> U.mul_mod #w x y
  | And -> U.logand #w x y | Or -> U.logor #w x y | Xor -> U.logxor #w x y
let identity_value (w:pos) (op:associative_operator) : GTot (U.uint_t w) =
  match op with | Multiply -> 1 | And -> pow2 w-1 | _ -> 0
let binary_associative (w:pos) (op:associative_operator) (x y z:U.uint_t w)
  : Lemma (binary_value w op (binary_value w op x y) z == binary_value w op x (binary_value w op y z)) =
  match op with
  | Add -> add_associative w x y z | Multiply -> mul_associative w x y z
  | And -> and_associative w x y z | Or -> or_associative w x y z | Xor -> xor_associative w x y z
let binary_commutative (w:pos) (op:associative_operator) (x y:U.uint_t w)
  : Lemma (binary_value w op x y == binary_value w op y x) =
  match op with
  | Add | Multiply -> () | And -> U.logand_commutative #w x y
  | Or -> U.logor_commutative #w x y | Xor -> U.logxor_commutative #w x y
let binary_identity (w:pos) (op:associative_operator) (x:U.uint_t w)
  : Lemma (binary_value w op x (identity_value w op) == x /\ binary_value w op (identity_value w op) x == x) =
  binary_commutative w op (identity_value w op) x;
  match op with
  | Add -> add_zero w x | Multiply -> mul_one w x | And -> and_ones w x
  | Or -> or_zero w x | Xor -> xor_zero w x
let rec fold_values (w:pos) (op:associative_operator) (xs:list (U.uint_t w))
  : GTot (U.uint_t w) (decreases xs) = match xs with
  | [] -> identity_value w op | x::tail -> binary_value w op x (fold_values w op tail)
let rec nary_flatten (w:pos) (op:associative_operator) (inner rest:list (U.uint_t w))
  : Lemma (fold_values w op (FStar.List.Tot.Base.append inner rest) ==
    binary_value w op (fold_values w op inner) (fold_values w op rest))
    (decreases inner) = match inner with
  | [] -> binary_identity w op (fold_values w op rest)
  | x::tail -> nary_flatten w op tail rest;
      binary_associative w op x (fold_values w op tail) (fold_values w op rest)
let rec negate_values (w:pos) (xs:list (U.uint_t w))
  : GTot (list (U.uint_t w)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> neg_value w x :: negate_values w tail
let rec nary_negation_distribution (w:pos) (xs:list (U.uint_t w))
  : Lemma (neg_value w (fold_values w Add xs) == fold_values w Add (negate_values w xs))
    (decreases xs) = match xs with
  | [] -> () | x::tail -> nary_negation_distribution w tail;
      negation_add_distribution w x (fold_values w Add tail)
let rec int_fold (xs:list int) : GTot int (decreases xs) = match xs with
  | [] -> 0 | x::tail -> x + int_fold tail
let rec convert_values (w:pos) (xs:list int)
  : GTot (list (U.uint_t w)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> int2bv_value w x :: convert_values w tail
let rec nary_int2bv_add (w:pos) (xs:list int)
  : Lemma (int2bv_value w (int_fold xs) == fold_values w Add (convert_values w xs))
    (decreases xs) = match xs with
  | [] -> () | x::tail -> nary_int2bv_add w tail; int2bv_add w x (int_fold tail)

let and_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logand #w x (U.lognot #w x) == 0) =
  let point (i:nat{i<w}) : Lemma (U.nth #w (U.logand #w x (U.lognot #w x)) i == U.nth #w 0 i) =
    U.logand_definition #w x (U.lognot #w x) i;
    U.lognot_definition #w x i; U.zero_nth_lemma #w i in
  FStar.Classical.forall_intro point;
  U.nth_lemma #w (U.logand #w x (U.lognot #w x)) 0
let or_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logor #w x (U.lognot #w x) == pow2 w-1) =
  let point (i:nat{i<w}) : Lemma (U.nth #w (U.logor #w x (U.lognot #w x)) i == U.nth #w (pow2 w-1) i) =
    U.logor_definition #w x (U.lognot #w x) i;
    U.lognot_definition #w x i; U.ones_nth_lemma #w i in
  FStar.Classical.forall_intro point;
  U.nth_lemma #w (U.logor #w x (U.lognot #w x)) (pow2 w-1)
let xor_complement (w:pos) (x:U.uint_t w)
  : Lemma (U.logxor #w x (U.lognot #w x) == pow2 w-1) =
  let point (i:nat{i<w}) : Lemma (U.nth #w (U.logxor #w x (U.lognot #w x)) i == U.nth #w (pow2 w-1) i) =
    U.logxor_definition #w x (U.lognot #w x) i;
    U.lognot_definition #w x i; U.ones_nth_lemma #w i in
  FStar.Classical.forall_intro point;
  U.nth_lemma #w (U.logxor #w x (U.lognot #w x)) (pow2 w-1)
let complement_zero_ones (w:pos)
  : Lemma (U.lognot #w 0 == pow2 w-1 /\ U.lognot #w (pow2 w-1) == 0) =
  U.lognot_lemma_1 #w; U.lognot_self #w 0

let extract_ite (w:pos) (a b:V.bv_t w) (c:bool) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (if c then a else b) hi lo ==
    (if c then extract_bits w a hi lo else extract_bits w b hi lo)) = ()
let extract_not (w:pos) (a:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.lognot_vec #w a) hi lo == V.lognot_vec #(hi-lo+1) (extract_bits w a hi lo)) =
  sequence_extensionality (extract_bits w (V.lognot_vec #w a) hi lo) (V.lognot_vec #(hi-lo+1) (extract_bits w a hi lo))
let extract_and (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logand_vec #w a b) hi lo == V.logand_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo)) =
  sequence_extensionality (extract_bits w (V.logand_vec #w a b) hi lo) (V.logand_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))
let extract_or (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logor_vec #w a b) hi lo == V.logor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo)) =
  sequence_extensionality (extract_bits w (V.logor_vec #w a b) hi lo) (V.logor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))
let extract_xor (w:pos) (a b:V.bv_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (extract_bits w (V.logxor_vec #w a b) hi lo == V.logxor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo)) =
  sequence_extensionality (extract_bits w (V.logxor_vec #w a b) hi lo) (V.logxor_vec #(hi-lo+1) (extract_bits w a hi lo) (extract_bits w b hi lo))
let complement_concat (n m:pos) (a:V.bv_t n) (b:V.bv_t m)
  : Lemma (V.lognot_vec #(n+m) (concat_bits n m a b) == concat_bits n m (V.lognot_vec #n a) (V.lognot_vec #m b)) =
  sequence_extensionality (V.lognot_vec #(n+m) (concat_bits n m a b)) (concat_bits n m (V.lognot_vec #n a) (V.lognot_vec #m b))
let extract_fill (n:pos) (v:bool) (hi:nat{hi<n}) (lo:nat{lo<=hi})
  : Lemma (extract_bits n (S.create n v) hi lo == S.create (hi-lo+1) v) =
  sequence_extensionality (extract_bits n (S.create n v) hi lo) (S.create (hi-lo+1) v)
let extract_extension_high (w:pos) (k:pos) (a:V.bv_t w) (v:bool)
    (hi:nat{w<=hi /\ hi<w+k}) (lo:nat{w<=lo /\ lo<=hi})
  : Lemma (extract_bits (w+k) (concat_bits k w (S.create k v) a) hi lo == S.create (hi-lo+1) v) =
  extract_concat_high k w (S.create k v) a hi lo; extract_fill k v (hi-w) (lo-w)
let extract_extension_crossing (w:pos) (k:pos) (a:V.bv_t w) (v:bool)
    (hi:nat{w<=hi /\ hi<w+k}) (lo:nat{lo<w})
  : Lemma (extract_bits (w+k) (concat_bits k w (S.create k v) a) hi lo ==
    concat_bits (hi-w+1) (w-lo) (S.create (hi-w+1) v) (extract_bits w a (w-1) lo)) =
  extract_concat_crossing k w (S.create k v) a hi lo; extract_fill k v (hi-w) 0

let signed_value_is_int (w:pos) (x:U.uint_t w)
  : Lemma (signed_value w x == I.from_uint #w x) = ()
let signed_integer_roundtrip (w:pos) (x:I.int_t w)
  : Lemma (signed_value w (int2bv_value w x) == x) =
  M.pow2_double_mult (w-1);
  if x>=0 then M.small_mod x (pow2 w)
  else (M.lemma_mod_plus x 1 (pow2 w); M.small_mod (x+pow2 w) (pow2 w))
let signed_roundtrip_wider (w:pos) (k:pos{w<=k}) (x:U.uint_t w)
  : Lemma (int2bv_value k (signed_value w x) ==
    (if x<pow2 (w-1) then x else x+pow2 k-pow2 w)) =
  M.pow2_le_compat k w;
  if x<pow2 (w-1) then M.small_mod x (pow2 k)
  else (M.lemma_mod_plus (x-pow2 w) 1 (pow2 k); M.small_mod (x+pow2 k-pow2 w) (pow2 k))

// Predicates on values; bridges to actual SMT-LIB BV predicates follow below.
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
let neg_overflow_minimum (w:pos) (x:U.uint_t w)
  : Lemma (neg_overflow w x <==> x == pow2 (w-1)) = M.pow2_double_mult (w-1)
let div_overflow_minimum_minus_one (w:pos) (x y:U.uint_t w)
  : Lemma (div_overflow w x y <==> (x == pow2 (w-1) /\ y == pow2 w-1)) =
  neg_overflow_minimum w x; M.pow2_double_mult (w-1)
let unsigned_add_overflow_wrap (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_add_overflow w x y <==> U.add_mod #w x y < x) =
  if x+y<pow2 w then M.small_mod (x+y) (pow2 w)
  else (M.lemma_mod_plus (x+y-pow2 w) 1 (pow2 w); M.small_mod (x+y-pow2 w) (pow2 w))
let unsigned_product_widened (w:pos) (x y:U.uint_t w)
  : Lemma (int2bv_value (w+w) (x*y) == x*y) =
  M.pow2_plus w w; M.lemma_mult_lt_sqr x y (pow2 w); M.small_mod (x*y) (pow2 (w+w))
let unsigned_mul_overflow_high (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_mul_overflow w x y <==> ~(int2bv_value (w+w) (x*y) / pow2 w == 0)) =
  unsigned_product_widened w x y;
  if x*y<pow2 w then M.small_division_lemma_1 (x*y) (pow2 w)
  else M.lemma_div_mod (x*y) (pow2 w)
let signed_product_widened (w:pos) (x y:U.uint_t w)
  : Lemma (signed_value (w+w) (int2bv_value (w+w) (signed_value w x*signed_value w y)) == signed_value w x*signed_value w y) =
  signed_comparison_bounds w x; signed_comparison_bounds w y;
  M.pow2_plus (w-1) (w-1); M.pow2_double_mult (w+w-2);
  assert (-pow2 (w+w-1) <= signed_value w x*signed_value w y /\ signed_value w x*signed_value w y < pow2 (w+w-1));
  signed_integer_roundtrip (w+w) (signed_value w x*signed_value w y)
let signed_mul_overflow_widened (w:pos) (x y:U.uint_t w)
  : Lemma (signed_mul_overflow w x y <==>
    (let p = signed_value (w+w) (int2bv_value (w+w) (signed_value w x*signed_value w y)) in
     ~( -pow2 (w-1) <= p /\ p <= pow2 (w-1)-1))) = signed_product_widened w x y

let smt_neg_overflow (w:pos) (x:I.int_t w)
  : Lemma (B.bvnego #w (B.int2bv #w (I.to_uint #w x)) == (x = I.min_int w)) = B.signed_int2bv_bvnego #w x
let smt_div_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsdivo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == (x = I.min_int w && y = -1)) = B.signed_int2bv_bvsdivo #w x y
let smt_unsigned_add_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvuaddo #w (B.int2bv #w x) (B.int2bv #w y) == (U.add_mod #w x y < x)) =
  B.int2bv_bvuaddo #w x y; unsigned_add_overflow_wrap w x y
let smt_unsigned_sub_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvusubo #w (B.int2bv #w x) (B.int2bv #w y) == (x<y)) = B.int2bv_bvusubo #w x y
let smt_unsigned_mul_overflow (w:pos) (x y:U.uint_t w)
  : Lemma (B.bvumulo #w (B.int2bv #w x) (B.int2bv #w y) <==> ~(int2bv_value (w+w) (x*y) / pow2 w == 0)) =
  B.int2bv_bvumulo #w x y; unsigned_mul_overflow_high w x y
let smt_signed_add_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsaddo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x+y) w)) = B.signed_int2bv_bvsaddo #w x y
let smt_signed_sub_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvssubo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x-y) w)) = B.signed_int2bv_bvssubo #w x y
let smt_signed_mul_overflow (w:pos) (x y:I.int_t w)
  : Lemma (B.bvsmulo #w (B.int2bv #w (I.to_uint #w x)) (B.int2bv #w (I.to_uint #w y)) == not (I.fits (x*y) w)) = B.signed_int2bv_bvsmulo #w x y

let unsigned_bits_inverse (w:pos) (a:V.bv_t w)
  : Lemma (U.to_vec #w (U.from_vec #w a) == a) =
  U.inverse_vec_lemma #w a; S.lemma_eq_elim a (U.to_vec #w (U.from_vec #w a))
let unsigned_bits_injective (w:pos) (a b:V.bv_t w)
  : Lemma ((U.from_vec #w a == U.from_vec #w b) <==> (a == b)) =
  unsigned_bits_inverse w a; unsigned_bits_inverse w b
let bit_sign_case (w:pos) (a:V.bv_t w)
  : Lemma (bit_value w a (w-1) <==> U.from_vec #w a >= pow2 (w-1)) =
  unsigned_bits_inverse w a; U.lemma_msb_pow2 #w (U.from_vec #w a)
let sbv2int_sign_case (w:pos) (a:V.bv_t w)
  : Lemma (I.from_vec #w a == (if bit_value w a (w-1) then U.from_vec #w a-pow2 w else U.from_vec #w a)) =
  bit_sign_case w a
let signed_bits_value (w:pos) (a:V.bv_t w)
  : Lemma (I.from_vec #w a == signed_value w (U.from_vec #w a)) = ()
let fill_unsigned_value (k:pos) (v:bool)
  : Lemma (U.from_vec #k (S.create k v) == (if v then pow2 k-1 else 0)) =
  if v then U.ones_from_vec_lemma #k else U.zero_from_vec_lemma #k
let zero_extension_value (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (U.from_vec #(w+k) (zero_extend_bits w k a) == U.from_vec #w a) =
  if k=0 then (S.lemma_empty (S.create 0 false); S.append_empty_l a)
  else (U.append_lemma #k #w (S.create k false) a; fill_unsigned_value k false)
let sign_extension_value (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (U.from_vec #(w+k) (sign_extend_bits w k a) == int2bv_value (w+k) (signed_value w (U.from_vec #w a))) =
  if k=0 then (
    S.lemma_empty (S.create 0 (S.index a 0)); S.append_empty_l a;
    signed_roundtrip_same w (U.from_vec #w a))
  else (
    U.append_lemma #k #w (S.create k (S.index a 0)) a;
    fill_unsigned_value k (S.index a 0); bit_sign_case w a;
    M.pow2_plus k w; signed_roundtrip_wider w (w+k) (U.from_vec #w a))
let integer_to_bits (w:pos) (x:int) : GTot (V.bv_t w) = U.to_vec #w (int2bv_value w x)
let int2bv_ubv2int_narrow_bits (w:pos) (k:pos{k<=w}) (a:V.bv_t w)
  : Lemma (integer_to_bits k (U.from_vec #w a) == extract_bits w a (k-1) 0) =
  extract_low_value w a k; unsigned_bits_inverse k (extract_bits w a (k-1) 0)
let int2bv_sbv2int_narrow_bits (w:pos) (k:pos{k<=w}) (a:V.bv_t w)
  : Lemma (integer_to_bits k (I.from_vec #w a) == extract_bits w a (k-1) 0) =
  signed_bits_value w a; signed_roundtrip_narrow w k (U.from_vec #w a);
  int2bv_ubv2int_narrow_bits w k a
let int2bv_ubv2int_wider_bits (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (integer_to_bits (w+k) (U.from_vec #w a) == zero_extend_bits w k a) =
  zero_extension_value w k a; unsigned_roundtrip_wider w (w+k) (U.from_vec #w a);
  unsigned_bits_inverse (w+k) (zero_extend_bits w k a)
let int2bv_sbv2int_wider_bits (w:pos) (k:nat) (a:V.bv_t w)
  : Lemma (integer_to_bits (w+k) (I.from_vec #w a) == sign_extend_bits w k a) =
  signed_bits_value w a; sign_extension_value w k a;
  unsigned_bits_inverse (w+k) (sign_extend_bits w k a)

let low_extract_add_value (w:pos) (k:pos{k<=w}) (x y:U.uint_t w)
  : Lemma (int2bv_value k (U.add_mod #w x y) == U.add_mod #k (int2bv_value k x) (int2bv_value k y)) =
  integer_conversion_narrow w k (x+y); int2bv_add k x y
let low_extract_mul_value (w:pos) (k:pos{k<=w}) (x y:U.uint_t w)
  : Lemma (int2bv_value k (U.mul_mod #w x y) == U.mul_mod #k (int2bv_value k x) (int2bv_value k y)) =
  integer_conversion_narrow w k (x*y); int2bv_mul k x y
let low_extract_neg_value (w:pos) (k:pos{k<=w}) (x:U.uint_t w)
  : Lemma (int2bv_value k (neg_value w x) == neg_value k (int2bv_value k x)) =
  integer_conversion_narrow w k (-x); int2bv_neg k x
let signed_wrap_unsigned (w:pos) (x:int)
  : Lemma (I.to_uint #w (I.to_int_t w x) == int2bv_value w x) =
  M.pow2_double_mult (w-1)
let signed_unsigned_inverse (w:pos) (x:U.uint_t w)
  : Lemma (I.to_uint #w (I.from_uint #w x) == x) = ()
let smt_signed_division_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsdiv #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (sdiv_value w x y)) =
  signed_zero_iff w y;
  signed_value_is_int w x; signed_value_is_int w y;
  signed_unsigned_inverse w x; signed_unsigned_inverse w y;
  B.signed_int2bv_bvsdiv #w (I.from_uint #w x) (I.from_uint #w y);
  signed_wrap_unsigned w I.(signed_value w x /- signed_value w y)
let smt_signed_remainder_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsrem #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (srem_value w x y)) =
  signed_zero_iff w y;
  signed_value_is_int w x; signed_value_is_int w y;
  signed_unsigned_inverse w x; signed_unsigned_inverse w y;
  B.signed_int2bv_bvsrem #w (I.from_uint #w x) (I.from_uint #w y);
  signed_integer_roundtrip w (I.mod #w (I.from_uint #w x) (I.from_uint #w y));
  signed_roundtrip_same w (I.to_uint #w (I.mod #w (I.from_uint #w x) (I.from_uint #w y)))
let smt_signed_modulo_nonzero (w:pos) (x:U.uint_t w) (y:U.uint_t w{y<>0})
  : Lemma (B.bvsmod #w (B.int2bv #w x) (B.int2bv #w y) == B.int2bv #w (smod_value w x y)) =
  signed_zero_iff w y;
  signed_value_is_int w x; signed_value_is_int w y;
  signed_unsigned_inverse w x; signed_unsigned_inverse w y;
  B.signed_int2bv_bvsmod #w (I.from_uint #w x) (I.from_uint #w y);
  let r = srem_integer (signed_value w x) (signed_value w y) in
  signed_wrap_unsigned w (if r=0 || (r<0)=(signed_value w y<0) then r else r+signed_value w y)

let signed_add_overflow_signs (w:pos) (x y:U.uint_t w)
  : Lemma (signed_add_overflow w x y <==>
    ((x>=pow2 (w-1) <==> y>=pow2 (w-1)) /\
     ~(x>=pow2 (w-1) <==> U.add_mod #w x y>=pow2 (w-1)))) =
  M.pow2_double_mult (w-1);
  if x+y<pow2 w then M.small_mod (x+y) (pow2 w)
  else (M.lemma_mod_plus (x+y-pow2 w) 1 (pow2 w); M.small_mod (x+y-pow2 w) (pow2 w))
let signed_sub_overflow_signs (w:pos) (x y:U.uint_t w)
  : Lemma (signed_sub_overflow w x y <==>
    (~(x>=pow2 (w-1) <==> y>=pow2 (w-1)) /\
     ~(x>=pow2 (w-1) <==> U.sub_mod #w x y>=pow2 (w-1)))) =
  M.pow2_double_mult (w-1);
  if x>=y then M.small_mod (x-y) (pow2 w)
  else (M.lemma_mod_plus (x-y) 1 (pow2 w); M.small_mod (x-y+pow2 w) (pow2 w))
let signed_add_overflow_bits (w:pos) (a b:V.bv_t w)
  : Lemma (signed_add_overflow w (U.from_vec #w a) (U.from_vec #w b) <==>
    ((bit_value w a (w-1) == bit_value w b (w-1)) /\
     ~(bit_value w a (w-1) == bit_value w (U.to_vec #w (U.add_mod #w (U.from_vec #w a) (U.from_vec #w b))) (w-1)))) =
  bit_sign_case w a; bit_sign_case w b;
  U.inverse_num_lemma #w (U.add_mod #w (U.from_vec #w a) (U.from_vec #w b));
  bit_sign_case w (U.to_vec #w (U.add_mod #w (U.from_vec #w a) (U.from_vec #w b)));
  signed_add_overflow_signs w (U.from_vec #w a) (U.from_vec #w b)
let signed_sub_overflow_bits (w:pos) (a b:V.bv_t w)
  : Lemma (signed_sub_overflow w (U.from_vec #w a) (U.from_vec #w b) <==>
    (~(bit_value w a (w-1) == bit_value w b (w-1)) /\
     ~(bit_value w a (w-1) == bit_value w (U.to_vec #w (U.sub_mod #w (U.from_vec #w a) (U.from_vec #w b))) (w-1)))) =
  bit_sign_case w a; bit_sign_case w b;
  U.inverse_num_lemma #w (U.sub_mod #w (U.from_vec #w a) (U.from_vec #w b));
  bit_sign_case w (U.to_vec #w (U.sub_mod #w (U.from_vec #w a) (U.from_vec #w b)));
  signed_sub_overflow_signs w (U.from_vec #w a) (U.from_vec #w b)
let signed_mul_upper_widened (w:pos) (x y:U.uint_t w)
  : Lemma ((signed_value w x*signed_value w y <= pow2 (w-1)-1) <==>
    signed_value (w+w) (U.mul_mod #(w+w) (int2bv_value (w+w) (signed_value w x)) (int2bv_value (w+w) (signed_value w y))) <= pow2 (w-1)-1) =
  int2bv_mul (w+w) (signed_value w x) (signed_value w y); signed_product_widened w x y
let signed_mul_lower_widened (w:pos) (x y:U.uint_t w)
  : Lemma ((-pow2 (w-1) <= signed_value w x*signed_value w y) <==>
    -pow2 (w-1) <= signed_value (w+w) (U.mul_mod #(w+w) (int2bv_value (w+w) (signed_value w x)) (int2bv_value (w+w) (signed_value w y)))) =
  int2bv_mul (w+w) (signed_value w x) (signed_value w y); signed_product_widened w x y
let unsigned_mul_high_extract_bits (w:pos) (x y:U.uint_t w)
  : Lemma (unsigned_mul_overflow w x y <==>
    ~(extract_bits (w+w) (U.to_vec #(w+w) (int2bv_value (w+w) (x*y))) (w+w-1) w == S.create w false)) =
  let a = U.to_vec #(w+w) (int2bv_value (w+w) (x*y)) in
  extract_value (w+w) a (w+w-1) w;
  U.inverse_num_lemma #(w+w) (int2bv_value (w+w) (x*y));
  unsigned_bits_injective w (extract_bits (w+w) a (w+w-1) w) (S.create w false);
  fill_unsigned_value w false;
  unsigned_product_widened w x y;
  M.lemma_div_lt (x*y) (w+w) w;
  bounded_mod_identity w (x*y / pow2 w);
  unsigned_mul_overflow_high w x y

let unsigned_bounds_to_equality (w:pos) (x:U.uint_t w)
  : Lemma ((x<=0 <==> x==0) /\ (pow2 w-1<=x <==> x==pow2 w-1)) = ()
let signed_bounds_to_equality (w:pos) (x:U.uint_t w)
  : Lemma ((signed_value w x <= -pow2 (w-1) <==> x == pow2 (w-1)) /\
    (pow2 (w-1)-1 <= signed_value w x <==> x == pow2 (w-1)-1)) =
  M.pow2_double_mult (w-1)
let width_one_unsigned_predicate (x:U.uint_t 1)
  : Lemma ((x==1 <==> U.nth #1 x 0) /\ (x==0 <==> ~(U.nth #1 x 0))) =
  U.lemma_msb_pow2 #1 x

// MKBV inputs are LSB first, so reverse the sequence used as its value.
let mkbv_bits (w:pos) (lsb:S.seq bool{S.length lsb==w}) : GTot (V.bv_t w) =
  S.init_ghost w (fun i -> S.index lsb (w-1-i))
let bit_through_mkbv (w:pos) (lsb:S.seq bool{S.length lsb==w}) (i:nat{i<w})
  : Lemma (bit_value w (mkbv_bits w lsb) i == S.index lsb i) =
  S.init_ghost_index w (fun j -> S.index lsb (w-1-j))
let mkbv_concat_single_bits (w:pos) (lsb:S.seq bool{S.length lsb==w}) (i:nat{i<w})
  : Lemma (extract_bits w (mkbv_bits w lsb) i i == S.create 1 (S.index lsb i)) =
  bit_through_mkbv w lsb i;
  sequence_extensionality (extract_bits w (mkbv_bits w lsb) i i) (S.create 1 (S.index lsb i))
let boolean_to_bit (v:bool) : GTot (V.bv_t 1) = S.create 1 v
let bitcomp_value (w:pos) (a b:V.bv_t w) : GTot (V.bv_t 1) = boolean_to_bit (S.eq a b)
let bitcomp_equality (w:pos) (a b:V.bv_t w)
  : Lemma (bitcomp_value w a b == (if a==b then S.create 1 true else S.create 1 false)) =
  if S.eq a b then S.lemma_eq_elim a b else if a==b then S.lemma_eq_refl a b else ()
let reduction_and (w:pos) (a:V.bv_t w)
  : Lemma ((forall (i:nat{i<w}). bit_value w a i) <==> a==S.create w true) =
  if (forall (i:nat{i<w}). bit_value w a i) then (
    let point (i:nat{i<w}) : Lemma (S.index a i == S.index (S.create w true) i) =
      assert (bit_value w a (w-1-i)) in
    FStar.Classical.forall_intro point; sequence_extensionality a (S.create w true)) else ()
let reduction_or (w:pos) (a:V.bv_t w)
  : Lemma ((exists (i:nat{i<w}). bit_value w a i) <==> ~(a==S.create w false)) =
  if ~(exists (i:nat{i<w}). bit_value w a i) then (
    let point (i:nat{i<w}) : Lemma (S.index a i == S.index (S.create w false) i) =
      assert (~(bit_value w a (w-1-i))) in
    FStar.Classical.forall_intro point; sequence_extensionality a (S.create w false)) else ()
let carry_boolean (a b c:bool)
  : Lemma (((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)>=2) <==>
    ((a && b) || (a && c) || (b && c))) = ()
let xor3_boolean (a b c:bool)
  : Lemma ((((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) % 2 == 1) <==> ((a<>b)<>c)) = ()

let rec sequences_width (pieces:list (S.seq bool)) : GTot nat (decreases pieces) =
  match pieces with | [] -> 0 | a::tail -> S.length a + sequences_width tail
let rec concat_sequences (pieces:list (S.seq bool))
  : GTot (s:S.seq bool{S.length s==sequences_width pieces}) (decreases pieces) =
  match pieces with | [] -> S.empty | a::tail -> S.append a (concat_sequences tail)
let rec nary_concat_flatten (inner rest:list (S.seq bool))
  : Lemma (concat_sequences (FStar.List.Tot.Base.append inner rest) == S.append (concat_sequences inner) (concat_sequences rest))
    (decreases inner) = match inner with
  | [] -> S.append_empty_l (concat_sequences rest)
  | a::tail -> nary_concat_flatten tail rest; S.append_assoc a (concat_sequences tail) (concat_sequences rest)
let rec nary_concat_complement (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (list (s:S.seq bool{S.length s>0})) (decreases pieces) = match pieces with
  | [] -> [] | a::tail -> V.lognot_vec #(S.length a) a :: nary_concat_complement tail

let rec repeat_bits (w:pos) (a:V.bv_t w) (count:nat)
  : GTot (V.bv_t (w*count)) (decreases count) =
  if count=0 then S.empty else S.append a (repeat_bits w a (count-1))
let repeat_one (w:pos) (a:V.bv_t w)
  : Lemma (repeat_bits w a 1 == a) = S.append_empty_r a
let rec repeat_fusion (w:pos) (a:V.bv_t w) (n m:nat)
  : Lemma (S.append (repeat_bits w a n) (repeat_bits w a m) == repeat_bits w a (n+m))
    (decreases n) = if n=0 then S.append_empty_l (repeat_bits w a m)
    else (repeat_fusion w a (n-1) m; S.append_assoc a (repeat_bits w a (n-1)) (repeat_bits w a m))

let rec int_product (xs:list int) : GTot int (decreases xs) = match xs with
  | [] -> 1 | x::tail -> x * int_product tail
let rec nary_int2bv_mul (w:pos) (xs:list int)
  : Lemma (int2bv_value w (int_product xs) == fold_values w Multiply (convert_values w xs))
    (decreases xs) = match xs with
  | [] -> bounded_mod_identity w 1 | x::tail -> nary_int2bv_mul w tail; int2bv_mul w x (int_product tail)

type bitwise_operator = op:associative_operator{op=And || op=Or || op=Xor}
let boolean_binary (op:bitwise_operator) (a b:bool) : GTot bool =
  match op with | And -> a && b | Or -> a || b | _ -> a <> b
let rec boolean_fold (op:bitwise_operator) (xs:list bool) : GTot bool (decreases xs) =
  match xs with | [] -> op=And | x::tail -> boolean_binary op x (boolean_fold op tail)
let rec operand_bits (w:pos) (xs:list (U.uint_t w)) (i:nat{i<w})
  : GTot (list bool) (decreases xs) = match xs with
  | [] -> [] | x::tail -> U.nth #w x (w-1-i) :: operand_bits w tail i
let nary_bit_binary (w:pos) (op:bitwise_operator) (x y:U.uint_t w) (i:nat{i<w})
  : Lemma (U.nth #w (binary_value w op x y) (w-1-i) ==
    boolean_binary op (U.nth #w x (w-1-i)) (U.nth #w y (w-1-i))) =
  match op with
  | And -> U.logand_definition #w x y (w-1-i)
  | Or -> U.logor_definition #w x y (w-1-i)
  | _ -> U.logxor_definition #w x y (w-1-i)
let rec bit_through_nary_bitwise (w:pos) (op:bitwise_operator) (xs:list (U.uint_t w)) (i:nat{i<w})
  : Lemma (U.nth #w (fold_values w op xs) (w-1-i) == boolean_fold op (operand_bits w xs i))
    (decreases xs) = match xs with
  | [] -> (match op with | And -> U.ones_nth_lemma #w (w-1-i) | _ -> U.zero_nth_lemma #w (w-1-i))
  | x::tail -> bit_through_nary_bitwise w op tail i; nary_bit_binary w op x (fold_values w op tail) i
let rec positive_pieces_width (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (n:nat{n>=FStar.List.Tot.Base.length pieces}) (decreases pieces) =
  match pieces with | [] -> 0 | a::tail -> S.length a + positive_pieces_width tail
let rec concat_positive_pieces (pieces:list (s:S.seq bool{S.length s>0}))
  : GTot (s:S.seq bool{S.length s==positive_pieces_width pieces}) (decreases pieces) =
  match pieces with | [] -> S.empty | a::tail -> S.append a (concat_positive_pieces tail)
let rec nary_concat_not (pieces:list (s:S.seq bool{S.length s>0}){FStar.List.Tot.Base.length pieces>0})
  : Lemma (V.lognot_vec #(positive_pieces_width pieces) (concat_positive_pieces pieces) ==
    concat_positive_pieces (nary_concat_complement pieces)) (decreases pieces) =
  match pieces with
  | [] -> ()
  | a::tail -> match tail with
    | [] -> S.append_empty_r a; S.append_empty_r (V.lognot_vec #(S.length a) a)
    | _::_ -> nary_concat_not tail;
      complement_concat (S.length a) (positive_pieces_width tail) a (concat_positive_pieces tail)
let rec truncate_values (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : GTot (list (U.uint_t k)) (decreases xs) = match xs with
  | [] -> [] | x::tail -> int2bv_value k x :: truncate_values w k tail
let rec nary_low_extract_add (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : Lemma (int2bv_value k (fold_values w Add xs) == fold_values k Add (truncate_values w k xs))
    (decreases xs) = match xs with
  | [] -> () | x::tail -> nary_low_extract_add w k tail; low_extract_add_value w k x (fold_values w Add tail)
let rec nary_low_extract_mul (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : Lemma (int2bv_value k (fold_values w Multiply xs) == fold_values k Multiply (truncate_values w k xs))
    (decreases xs) = match xs with
  | [] -> bounded_mod_identity k 1
  | x::tail -> nary_low_extract_mul w k tail; low_extract_mul_value w k x (fold_values w Multiply tail)
let rotation_multiple_of_width (w:pos) (a:V.bv_t w) (s:nat{s%w=0})
  : Lemma (V.rotate_left_vec #w a s == a /\ V.rotate_right_vec #w a s == a) =
  rotate_left_modulo w a s; rotate_right_modulo w a s; rotate_full_width w a

// Native NAND/NOR/XNOR elimination has no arithmetic precondition.
let nand_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logand_vec #w a b)
let nor_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logor_vec #w a b)
let xnor_bits (w:pos) (a b:V.bv_t w) : GTot (V.bv_t w) = V.lognot_vec #w (V.logxor_vec #w a b)
let bit_through_nand (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (nand_bits w a b) i == not (bit_value w a i && bit_value w b i)) =
  bit_through_not w (V.logand_vec #w a b) i; bit_through_and w a b i
let bit_through_nor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (nor_bits w a b) i == not (bit_value w a i || bit_value w b i)) =
  bit_through_not w (V.logor_vec #w a b) i; bit_through_or w a b i
let bit_through_xnor (w:pos) (a b:V.bv_t w) (i:nat{i<w})
  : Lemma (bit_value w (xnor_bits w a b) i == (bit_value w a i == bit_value w b i)) =
  bit_through_not w (V.logxor_vec #w a b) i; bit_through_xor w a b i

// Structural plan identities for arbitrary heterogeneous positive chunks.
module L = FStar.List.Tot.Base

let singleton_extract (w:pos) (a:V.bv_t w) (i:nat{i<w})
  : Lemma (extract_bits w a i i==S.create 1 (bit_value w a i)) =
  sequence_extensionality (extract_bits w a i i) (S.create 1 (bit_value w a i))

let rec repeat_singleton_fill (count:nat) (v:bool)
  : Lemma (repeat_bits 1 (S.create 1 v) count==S.create count v) (decreases count) =
  if count=0 then S.lemma_empty (S.create 0 v)
  else (repeat_singleton_fill (count-1) v; create_append 1 (count-1) v)

let extract_partition (n m:pos) (a:V.bv_t (n+m))
  : Lemma (concat_bits n m (extract_bits (n+m) a (n+m-1) m) (extract_bits (n+m) a (m-1) 0)==a) =
  adjacent_extracts_merge (n+m) a (n+m-1) (m-1) 0;
  extract_full (n+m) a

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

let rec nary_extract_plan_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (hi:nat{hi<positive_pieces_width pieces}) (lo:nat{lo<=hi})
  : Lemma (extract_bits (positive_pieces_width pieces) (concat_positive_pieces pieces) hi lo==
      nary_extract_plan_bits pieces hi lo) (decreases pieces) =
  match pieces with
  | [] -> ()
  | a::tail -> match tail with
    | [] -> S.append_empty_r a
    | _::_ ->
      let n=S.length a in let m=positive_pieces_width tail in
      if hi<m then (
        extract_concat_low n m a (concat_positive_pieces tail) hi lo;
        nary_extract_plan_sound tail hi lo)
      else if lo>=m then extract_concat_high n m a (concat_positive_pieces tail) hi lo
      else (
        extract_concat_crossing n m a (concat_positive_pieces tail) hi lo;
        nary_extract_plan_sound tail (m-1) lo)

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

let rec nary_concat_bit_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (i:nat{i<positive_pieces_width pieces})
  : Lemma (bit_value (positive_pieces_width pieces) (concat_positive_pieces pieces) i==nary_concat_bit_plan pieces i)
    (decreases pieces) =
  match pieces with
  | [] -> ()
  | a::tail -> match tail with
    | [] -> S.append_empty_r a
    | _::_ ->
      let n=S.length a in let m=positive_pieces_width tail in
      if i<m then (bit_through_concat_low n m a (concat_positive_pieces tail) i; nary_concat_bit_sound tail i)
      else bit_through_concat_high n m a (concat_positive_pieces tail) i

let sequence_equality_value (a b:S.seq bool)
  : Lemma ((a==b)<==>S.eq a b) =
  if S.eq a b then S.lemma_eq_elim a b
  else if a==b then S.lemma_eq_refl a b else ()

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

let rec nary_equality_plan_sound
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (other:V.bv_t (positive_pieces_width pieces))
  : Lemma ((concat_positive_pieces pieces==other)<==>nary_equality_plan pieces other)
    (decreases pieces) =
  match pieces with
  | [] -> ()
  | a::tail -> match tail with
    | [] -> S.append_empty_r a; sequence_equality_value a other
    | _::_ ->
      let n=S.length a in let m=positive_pieces_width tail in
      let high=extract_bits (n+m) other (n+m-1) m in
      let low=extract_bits (n+m) other (m-1) 0 in
      extract_partition n m other;
      concat_equality_split n m a high (concat_positive_pieces tail) low;
      sequence_equality_value a high;
      nary_equality_plan_sound tail low

let rec positive_chunks_value (pieces:list (s:S.seq bool{S.length s>0})) : GTot int (decreases pieces) =
  match pieces with | [] -> 0
  | a::tail -> U.from_vec #(S.length a) a * pow2 (positive_pieces_width tail) + positive_chunks_value tail

let rec positive_chunks_value_sound (pieces:list (s:S.seq bool{S.length s>0}))
  : Lemma (U.from_vec #(positive_pieces_width pieces) (concat_positive_pieces pieces)==positive_chunks_value pieces)
    (decreases pieces) =
  match pieces with
  | [] -> ()
  | a::tail -> match tail with
    | [] -> S.append_empty_r a
    | _::_ -> positive_chunks_value_sound tail;
      U.append_lemma #(S.length a) #(positive_pieces_width tail) a (concat_positive_pieces tail)

let scalar_extract_bits (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.from_vec #(hi-lo+1) (extract_bits w (U.to_vec #w x) hi lo)==int2bv_value (hi-lo+1) (x / pow2 lo)) =
  extract_value w (U.to_vec #w x) hi lo; U.inverse_num_lemma #w x

let scalar_extension_bits (w:pos) (x:U.uint_t w) (count:nat) (signed:bool)
  : Lemma (U.from_vec #(w+count)
      (if signed then sign_extend_bits w count (U.to_vec #w x) else zero_extend_bits w count (U.to_vec #w x))==
    int2bv_value (w+count) (if signed then signed_value w x else x)) =
  U.inverse_num_lemma #w x;
  if signed then sign_extension_value w count (U.to_vec #w x)
  else (zero_extension_value w count (U.to_vec #w x); unsigned_roundtrip_wider w (w+count) x)

// Native mkbv expansion concatenates singleton ITE results in reverse order.
let rec concat_boolean_singletons (xs:list bool)
  : GTot (s:S.seq bool{S.length s==L.length xs}) (decreases xs) =
  match xs with | [] -> S.empty
  | x::tail -> S.append (concat_boolean_singletons tail) (S.create 1 x)

let rec boolean_singletons_sound (xs:list bool{L.length xs>0})
  : Lemma (concat_boolean_singletons xs==mkbv_bits (L.length xs) (S.seq_of_list xs)) (decreases xs) =
  match xs with | [] -> ()
  | x::tail ->
    S.lemma_seq_of_list_cons x tail;
    (match tail with | [] -> () | _::_ -> boolean_singletons_sound tail);
    let n=L.length xs in let k=L.length tail in
    let point (j:nat{j<n})
      : Lemma (S.index (concat_boolean_singletons xs) j==S.index (mkbv_bits n (S.seq_of_list xs)) j) =
      bit_through_mkbv n (S.seq_of_list xs) (n-1-j);
      if j<k then (
        S.lemma_index_app1 (concat_boolean_singletons tail) (S.create 1 x) j;
        bit_through_mkbv k (S.seq_of_list tail) (k-1-j);
        S.lemma_index_app2 (S.create 1 x) (S.seq_of_list tail) (n-1-j))
      else (
        S.lemma_index_app2 (concat_boolean_singletons tail) (S.create 1 x) j;
        S.lemma_index_app1 (S.create 1 x) (S.seq_of_list tail) 0) in
    FStar.Classical.forall_intro point;
    sequence_extensionality (concat_boolean_singletons xs) (mkbv_bits n (S.seq_of_list xs))
