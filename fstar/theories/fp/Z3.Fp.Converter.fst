module Z3.Fp.Converter

(* ----------------------------------------------------------------- *)
(* A self-contained power-of-two function (consistent with the         *)
(* seq-theory style of not depending on FStar.Math.Lemmas for its      *)
(* *definitions*; we do use a couple of its lemmas below for the        *)
(* bias/unbias proof, which is standard modular-arithmetic reasoning,   *)
(* not a structural-induction technique we want to keep self-contained).*)
(* ----------------------------------------------------------------- *)

let rec lemma_pow2_pos (n:nat)
  : Lemma (pow2 n > 0)
  = if n = 0 then () else lemma_pow2_pos (n - 1)

(* ----------------------------------------------------------------- *)
(* Bit patterns (fpa2bv_converter.cpp's `split_fp` triple: sign bit,    *)
(* exponent field, significand field).                                 *)
(* ----------------------------------------------------------------- *)

(* sign: `false` = 0 = positive, `true` = 1 = negative, matching
   fpa2bv_converter.cpp's mk_is_pos/mk_is_neg (which compare the raw
   sign bitvector against the 0/1 numeral). *)
let lemma_classes_exhaustive (#ebits #sbits:pos) (x: bits ebits sbits)
  : Lemma (is_nan x || is_inf x || is_zero x || is_denormal x || is_normal x)
  = ()

let lemma_classes_disjoint (#ebits #sbits:pos) (x: bits ebits sbits)
  : Lemma ((is_nan x      ==> ~(is_inf x || is_zero x || is_denormal x || is_normal x)) /\
           (is_inf x      ==> ~(is_zero x || is_denormal x || is_normal x)) /\
           (is_zero x     ==> ~(is_denormal x || is_normal x)) /\
           (is_denormal x ==> ~(is_normal x)))
  = ()

(* is_pinf / is_ninf partition is_inf by sign; is_pzero / is_nzero
   partition is_zero by sign; is_pos / is_neg are complementary. *)
let lemma_pos_neg_exclusive (#ebits #sbits:pos) (x: bits ebits sbits)
  : Lemma (is_pos x <> is_neg x)
  = ()

let lemma_inf_sign_partition (#ebits #sbits:pos) (x: bits ebits sbits)
  : Lemma (requires is_inf x) (ensures is_pinf x <> is_ninf x)
  = ()

let lemma_zero_sign_partition (#ebits #sbits:pos) (x: bits ebits sbits)
  : Lemma (requires is_zero x) (ensures is_pzero x <> is_nzero x)
  = ()

(* ----------------------------------------------------------------- *)
(* Bias / unbias (fpa2bv_converter.cpp mk_bias 3952, mk_unbias 3961)    *)
(*                                                                      *)
(* Modeled over `e : nat{e < pow2 ebits}` (the raw unsigned value of    *)
(* an `ebits`-bit exponent field), with all bitvector addition/         *)
(* extraction/concatenation translated to the corresponding mod/div     *)
(* arithmetic on that value.                                            *)
(* ----------------------------------------------------------------- *)

(* mk_bias: result = e + (2^(ebits-1) - 1), as an ebits-bit (i.e. mod
   2^ebits) addition. *)
let lemma_bias_plus_one (ebits:pos{ebits >= 2}) (e:nat{e < pow2 ebits})
  : Lemma (let m = pow2 ebits in
           let half = pow2 (ebits - 1) in
           ((bias ebits e) + 1) % m == (e + half) % m)
  =
  let m = pow2 ebits in
  let half = pow2 (ebits - 1) in
  lemma_pow2_pos (ebits - 1);
  // bias ebits e == (e + (half - 1)) % m
  // (bias ebits e + 1) % m == ((e + (half-1)) % m + 1) % m
  //                        == (e + (half-1) + 1) % m      [mod/add fact]
  //                        == (e + half) % m
  FStar.Math.Lemmas.lemma_mod_add_distr 1 (e + (half - 1)) m

(* Step 2: the round-trip. We split on whether e < half or e >= half,
   mirroring the hand-verification: in the first case, (e+half) is
   already < m, in the second case it wraps around by subtracting m
   exactly once (since e < m = 2*half). *)
let lemma_bias_unbias_inverse (ebits:pos{ebits >= 2}) (e:nat{e < pow2 ebits})
  : Lemma (unbias ebits (bias ebits e) == e)
  =
  let m = pow2 ebits in
  let half = pow2 (ebits - 1) in
  lemma_pow2_pos (ebits - 1);
  assert (m == 2 * half);
  lemma_bias_plus_one ebits e;
  let f = bias ebits e in
  let e_plus_one = (f + 1) % m in
  assert (e_plus_one == (e + half) % m);
  if e < half then begin
    // e + half < 2*half = m, so the mod is a no-op.
    FStar.Math.Lemmas.small_mod (e + half) m;
    assert (e_plus_one == e + half);
    // leading = (e+half) / half == 1, since half <= e+half < 2*half.
    FStar.Math.Lemmas.lemma_div_plus e 1 half; // (e + 1*half)/half == e/half + 1
    assert (e_plus_one / half == e / half + 1);
    FStar.Math.Lemmas.small_div e half;
    assert (e_plus_one / half == 1);
    // rest = (e+half) mod half == e mod half == e.
    FStar.Math.Lemmas.lemma_mod_plus e 1 half;
    FStar.Math.Lemmas.small_mod e half
  end else begin
    // half <= e < m = 2*half, so e + half is in [m, m+half), and the
    // mod subtracts exactly one copy of m.
    assert (e + half >= m /\ e + half < m + half);
    FStar.Math.Lemmas.lemma_mod_sub (e + half) m 1;
    assert (e_plus_one == e + half - m);
    assert (e_plus_one == e - half);
    // leading = (e - half) / half == 0, since 0 <= e - half < half.
    FStar.Math.Lemmas.small_div (e - half) half;
    // rest = (e - half) mod half == e - half.
    FStar.Math.Lemmas.small_mod (e - half) half
  end
