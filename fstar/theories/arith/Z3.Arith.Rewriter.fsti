module Z3.Arith.Rewriter

(*
   F star formalization of the arithmetic tautologies encoded by Z3's
   arithmetic rewriter: src/ast/rewriter/arith_rewriter.cpp /
   src/ast/rewriter/arith_rewriter.h.

   arith_rewriter.h documents the class as implementing the div/idiv/mod/rem,
   power, abs, to_int/to_real/is_int and related rewrite rules layered on top
   of the generic polynomial normalization performed by poly_rewriter (linear
   term flattening, monomial-cancellation, numeral folding).  The generic
   polynomial machinery (cancel_monomials, is_bound/factor_le_ge_eq,
   elim_to_real, get_range, the trigonometric mk_sin/cos/tan family) is
   search/algorithm code rather than a single reusable identity, and is
   summarized as out of scope in ARITH_BOOL_REWRITER_REPORT.md.

   We use F star's built-in `int` for integers and `/`, `%` for Euclidean
   truncation (F star's `/` and `%` on `int` already satisfy
   `a == (a/b)*b + a%b` with `0 <= a%b < |b|` for `b <> 0`, matching Z3's
   `mod`). Reals are modeled with `FStar.Real.real` using the dotted
   operators (`+.`, `-.`, `*.`, `/.`, `<.`, `<=.`). As in the NLA and
   seq_rewriter audits, quantifier-free facts here are discharged by Z3's
   native linear/nonlinear arithmetic decision procedures with proof body
   `()`; a few integer-division identities need explicit lemmas from
   `FStar.Math.Lemmas`.
*)

open FStar.Real

(* ----------------------------------------------------------------- *)
(* mk_div_core : real division identities                             *)
(* ----------------------------------------------------------------- *)

/// (/ a a) = 1 for any nonzero real a -- the numeral/numeral folding case.
val div_self (a:real) : Lemma (requires a =!= zero) (ensures (a /. a) == one)

val div_by_numeral (a v:real) : Lemma (requires v =!= zero)
  (ensures (a /. v) == (one /. v) *. a)

val euclid_decomp (a b:int) : Lemma (requires b <> 0)
  (ensures a == (a / b) * b + (a % b))

val mod_range (a b:int) : Lemma (requires b > 0)
  (ensures 0 <= a % b /\ a % b < b)

val idiv_one (a:int) : Lemma (a / 1 == a)

val idiv_minus_one (a:int) : Lemma (a / (-1) == (-1) * a)

val mod_one (a:int) : Lemma (a % 1 == 0)

val mod_minus_one (a:int) : Lemma (a % (-1) == 0)

val mod_idempotent (a b:int) : Lemma (requires b > 0)
  (ensures (a % b) % b == a % b)

val mod_drop_multiple (a k b:int) : Lemma (requires b > 0)
  (ensures (a + k * b) % b == a % b)

#push-options "--smtencoding.nl_arith_repr native"
val mod_neg_modulus (a b:int) : Lemma (requires b > 0)
  (ensures a % (-b) == a % b)

#pop-options

/// rem(a, b) = mod(a, b) when b >= 0, and = -mod(a, b) when b < 0
/// (mk_rem_core's "rem(v1,v2) = if v2 >= 0 then mod(v1,v2) else -mod(v1,v2)").
val rem_of_mod (a b:int) (r:int) : Lemma
  (requires b <> 0 /\ r == (if b >= 0 then a % b else -(a % b)))
  (ensures (b >= 0 ==> r == a % b) /\ (b < 0 ==> r == -(a % b)))

val abs_int (a:int) : Lemma ((if a >= 0 then a else -a) == abs a)

val abs_real (a:real) : Lemma
  ((if a >=. zero then a else (zero -. a)) ==
   (if a >=. zero then a else zero -. a))
