(*
   theories/seq/Z3.Seq.LengthAbstraction.fst

   A formalization of `src/util/len_abs.h`/`len_abs.cpp`'s ultimately
   periodic abstraction of a set of word lengths, and a proof that it
   is a sound over-approximation of the length set of a regular
   language (`theories/regex/Z3.Regex.Semantics.fst`), connecting back to the same
   `lang a`/`re_*` combinators `theories/regex/Z3.Regex.Info.fst` already formalizes
   `get_info`'s `nullable`/`[min_length, max_length]` fields against.

   Correspondence with `len_abs.h`:

     len_abs          ~  `len_abs { lo, hi, period, residues }`: the
                         concrete set this abstracts is
                         `{ n : lo <= n <= hi, (n mod period) in residues }`
                         (the class's own doc comment, verbatim).
     gamma            ~  the "containment Lambda subseteq value"
                         relation the header documents as the only
                         contract every operation must uphold.
     la_sound         ~  the length-set soundness contract `get_info`
                         itself is built on (`info_sound` in
                         theories/regex/Z3.Regex.Info.fst, generalized from a plain
                         interval to this richer periodic domain).

   Representation simplification: `residues` is modeled as an
   unbounded predicate `nat -> prop` (exactly as `theories/regex/Z3.Regex.Semantics.fst`'s
   `lang a = seq a -> prop` models a language) rather than a 64-bit
   bitmask, and `period` as an arbitrary positive `nat` rather than
   one capped at `len_abs::max_period = 64`. Both are
   implementation/storage constraints (so that `len_abs` fits in two
   machine words), not semantic ones; dropping them lets the
   abstraction's *mathematical* content be stated and proved without
   reproducing bit-level masking arithmetic.

   Scope reduction for `star`/`plus`/`loop`: the real `len_abs::gcd()`
   computes the tightest period for which every element of the
   abstracted set is a multiple, for an *arbitrary* residue pattern
   (e.g. period 6, residues {0,2,3,4} still has gcd 1, but period 4,
   residues {0} has gcd 4), via a bounded scan whose termination
   argument is itself a nontrivial periodic-set fact. This module
   instead takes the target period/gcd `g` as an explicit parameter
   together with the proof obligation `only_multiples_of abs g`
   ("every length `abs` contains is a multiple of `g`") -- i.e. it
   proves the soundness property `len_abs::gcd()` is *used for*
   generically, for whatever `g` a caller can justify, rather than
   reconstructing the scanning algorithm that finds the tightest such
   `g` from `(lo, hi, period, residues)` alone.
   `lemma_only_multiples_of_period` discharges this obligation for
   exactly the header's own motivating shape ("(a^4)* ... bounds
   [0, oo), yet |z| in 4N"): an abstraction whose only possible
   residue is 0.

   `concat`/`unite`/`meet`/`opt`, by contrast, are formalized in full
   generality (arbitrary periods and residue sets on both operands),
   matching `len_abs.cpp`'s own formulas up to the choice of common
   modulus: this module always combines via the *product* of the two
   periods (always a valid common multiple, see `bounded_lcm`'s doc
   comment in `len_abs.cpp` for why the real code prefers the tighter
   `lcm`/`gcd`-adaptive modulus instead) rather than the real
   `common_period`'s lcm-or-gcd choice -- again a precision, not a
   soundness, simplification: using a looser common multiple can only
   make the resulting residue set less selective, never cause it to
   omit a length that is actually reachable.
*)
module Z3.Seq.LengthAbstraction

open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Regex.Bounds
open FStar.Math.Euclid
module Classical = FStar.Classical
module ML = FStar.Math.Lemmas

#set-options "--z3rlimit 40"

(* ----------------------------------------------------------------- *)
(* A plain, non-negative `gcd` on `nat`, and the divisibility-chaining *)
(* lemmas needed to propagate a per-operand periodicity fact through  *)
(* `unite`/`meet`/`concat`'s combined residue sets below -- this is    *)
(* the number-theoretic core of `len_abs::gcd()`'s *use*, even though  *)
(* the scanning algorithm that *computes* the tightest such value is   *)
(* still not reconstructed (see `la_period_for_star` further down).    *)
(* ----------------------------------------------------------------- *)

let gcd_witness (a b:nat) : int =
  let (_, _, d) = euclid_gcd a b in d

val lemma_gcd_witness_is_gcd (a b:nat) : Lemma (is_gcd a b (gcd_witness a b))

unfold let ngcd (a b:nat) : nat =
  let d = gcd_witness a b in
  if d >= 0 then d else -d

val lemma_is_gcd_negate (a b d:int)
  : Lemma (requires is_gcd a b d) (ensures is_gcd a b (-d))

#push-options "--z3rlimit 50"
val lemma_ngcd_is_gcd (a b:nat) : Lemma (is_gcd a b (ngcd a b))

#pop-options

(* `ngcd a b` divides any `m` that `a` (resp. `b`) itself divides --
   used to propagate "every length is a multiple of `mult_a`" (or
   `mult_b`) facts down to "... a multiple of `ngcd mult_a mult_b`". *)
val lemma_ngcd_dvd_chain_l (am bm:pos) (m:nat)
  : Lemma (requires ngcd am bm > 0 /\ m % am == 0) (ensures m % (ngcd am bm) == 0)

val lemma_ngcd_dvd_chain_r (am bm:pos) (m:nat)
  : Lemma (requires ngcd am bm > 0 /\ m % bm == 0) (ensures m % (ngcd am bm) == 0)

val lemma_ngcd_dvd_period_l (am bm:pos) (pa pc:pos)
  : Lemma (requires ngcd am bm > 0 /\ pa % am == 0)
          (ensures (pa * pc) % (ngcd am bm) == 0)

val lemma_ngcd_dvd_period_r (am bm:pos) (pb pc:pos)
  : Lemma (requires ngcd am bm > 0 /\ pb % bm == 0)
          (ensures (pc * pb) % (ngcd am bm) == 0)

val lemma_mod_via_period (period mult:pos) (n:int)
  : Lemma (requires period % mult == 0)
          (ensures (n % period) % mult == n % mult)

val lemma_mod_add_zero (g:pos) (m n:nat)
  : Lemma (requires m % g == 0 /\ n % g == 0) (ensures (m + n) % g == 0)

type residue_set = nat -> prop

noeq type len_abs = {
  la_lo       : nat;
  la_hi       : ebound;
  (* `1` ~ `is_trivial()`: no periodicity tracked, `la_residues`
     ignored (mirrors that `len_abs.cpp` only ever consults
     `m_residues` once `m_period > 1`). *)
  la_period   : pos;
  la_residues : residue_set;
  (* `0` ~ "no extra fact known"; else a value such that every length
     `a` contains is provably a multiple of `la_mult` -- a single
     extra divisibility fact, tracked alongside the main
     `(lo,hi,period,residues)` quadruple, that generalizes
     `la_period_for_star`'s old "exact singleton" special case to any
     chain of `unite`/`meet`/`concat`/`star`/`plus`/`loop` of
     already-periodic sub-expressions (see `la_mult_sound` below).
     This does *not* reconstruct `len_abs::gcd()`'s real multi-residue
     scan (which can find periods like `6` for `(aa)*|(aaa)*`'s
     `{0,2,3,4}` from first principles); it only ever propagates a
     *single* divisor fact compositionally. *)
  la_mult     : nat;
}

(* The concrete set of lengths `a` soundly contains, verbatim from
   `len_abs.h`'s own doc comment. *)
let gamma (a:len_abs) (n:nat) : prop =
  a.la_lo <= n /\ eb_le n a.la_hi /\
  (a.la_period <= 1 \/ a.la_residues (n % a.la_period))

(* The fact `len_abs::gcd()` is relied on to establish: every length
   `abs` contains is a multiple of `g`. (Relocated above `la_sound` so
   `la_mult_sound` below can refer to it.) *)
let only_multiples_of (abs:len_abs) (g:pos) : prop =
  forall (n:nat). gamma abs n ==> n % g == 0

(* Soundness of the extra `la_mult` divisibility fact. Deliberately
   stated at two different levels depending on `la_period`:
   - `la_period > 1`: a purely *structural*, window-independent fact
     about the residue formula itself (quantified over `r < period`,
     not over `gamma`/reachability) -- needed because `unite`/
     `meet`/`concat`'s combined residue formulas can admit lengths
     outside either operand's original `[lo,hi]` window, so a
     window-level (`only_multiples_of`) argument alone can't be
     transported compositionally across these binary combinators.
   - `la_period <= 1`: no residue formula is tracked at all, so we
     fall back to the simpler window-level `only_multiples_of`,
     sufficient for the non-periodic base cases (`la_exact`). *)
let la_mult_sound (abs:len_abs) : prop =
  abs.la_mult > 0 ==>
    (if abs.la_period > 1 then
       abs.la_period % abs.la_mult == 0 /\
       (forall (r:nat). r < abs.la_period ==> abs.la_residues r ==> r % abs.la_mult == 0)
     else
       only_multiples_of abs abs.la_mult)

(* "Soundness" of a `len_abs` relative to a language `l`: every word
   `l` accepts has a length `a` contains, and the extra `la_mult` fact
   (if any) soundly holds -- the length-set analogue of `info_sound`
   (theories/regex/Z3.Regex.Info.fst), generalized to the periodic domain. *)
let la_sound (#a:eqtype) (abs:len_abs) (l:lang a) : prop =
  (forall (w:seq a). mem w l ==> gamma abs (len w)) /\ la_mult_sound abs

(* Monotonicity: an abstraction sound for `l` remains sound for any
   `l'` whose words are a subset of `l`'s -- used throughout
   `theories/regex/Z3.Regex.Info.fst` to carry a sub-expression's `la` field through
   combinators (`inter`/`diff`/`xor`) whose result language is a
   subset of an operand's, without needing a dedicated `len_abs`
   combinator for each one. *)
val lemma_la_sound_monotone (#a:eqtype) (abs:len_abs) (l l':lang a)
  : Lemma (requires la_sound abs l /\ (forall (w:seq a). mem w l' ==> mem w l))
          (ensures la_sound abs l')

let la_empty : len_abs = { la_lo = 1; la_hi = Bound 0; la_period = 1; la_residues = (fun _ -> False); la_mult = 0 }

val lemma_gamma_empty (n:nat) : Lemma (~(gamma la_empty n))

let la_exact (n:nat) : len_abs = { la_lo = n; la_hi = Bound n; la_period = 1; la_residues = (fun _ -> False); la_mult = n }

(* A non-periodic abstraction carrying only a plain `[lo, hi]` bound
   -- the `len_abs` analogue of `theories/regex/Z3.Regex.Info.fst`'s own
   `min_length`/`max_length` pair, used wherever no periodicity is
   tracked (e.g. `complement`, or any interval already established by
   other means). *)
let la_trivial (lo:nat) (hi:ebound) : len_abs =
  { la_lo = lo; la_hi = hi; la_period = 1; la_residues = (fun _ -> False); la_mult = 0 }

val lemma_la_trivial_sound (#a:eqtype) (lo:nat) (hi:ebound) (l:lang a)
  : Lemma (requires forall (w:seq a). mem w l ==> lo <= len w /\ eb_le (len w) hi)
          (ensures la_sound (la_trivial lo hi) l)

val lemma_gamma_exact (n m:nat) : Lemma (gamma (la_exact n) m <==> m == n)

let la_unite (a b:len_abs) : len_abs =
  let lo = if a.la_lo <= b.la_lo then a.la_lo else b.la_lo in
  let hi = eb_max a.la_hi b.la_hi in
  if a.la_period <= 1 || b.la_period <= 1 then
    { la_lo = lo; la_hi = hi; la_period = 1; la_residues = (fun _ -> False); la_mult = 0 }
  else
    let q : pos = a.la_period * b.la_period in
    let mult = if a.la_mult > 0 && b.la_mult > 0 then ngcd a.la_mult b.la_mult else 0 in
    { la_lo = lo; la_hi = hi; la_period = q;
      la_residues = (fun r -> a.la_residues (r % a.la_period) \/ b.la_residues (r % b.la_period));
      la_mult = mult }

(* Shared structural argument for `unite`'s/`meet`'s/`concat`'s `la_mult`:
   a length `r` that is known reachable via `abs1`'s own residue
   formula at `r % abs1.la_period` is a multiple of `abs1.la_mult`
   (straight from `abs1`'s own `la_mult_sound`), hence also a multiple
   of `ngcd abs1.la_mult abs2.la_mult`. *)
val lemma_mult_via_residue_l (abs1 abs2:len_abs) (r:nat)
  : Lemma (requires la_mult_sound abs1 /\ abs1.la_period > 1 /\ abs1.la_mult > 0 /\ abs2.la_mult > 0 /\
                    ngcd abs1.la_mult abs2.la_mult > 0 /\ abs1.la_residues (r % abs1.la_period))
          (ensures r % (ngcd abs1.la_mult abs2.la_mult) == 0)

val lemma_mult_via_residue_r (abs1 abs2:len_abs) (r:nat)
  : Lemma (requires la_mult_sound abs2 /\ abs2.la_period > 1 /\ abs1.la_mult > 0 /\ abs2.la_mult > 0 /\
                    ngcd abs1.la_mult abs2.la_mult > 0 /\ abs2.la_residues (r % abs2.la_period))
          (ensures r % (ngcd abs1.la_mult abs2.la_mult) == 0)

val lemma_mult_period_combined (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2 /\
                    abs1.la_period > 1 /\ abs2.la_period > 1 /\
                    abs1.la_mult > 0 /\ abs2.la_mult > 0 /\ ngcd abs1.la_mult abs2.la_mult > 0)
          (ensures (abs1.la_period * abs2.la_period) % (ngcd abs1.la_mult abs2.la_mult) == 0)

#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
val lemma_la_mult_unite (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_unite abs1 abs2))

#pop-options

val lemma_la_unite_sound (#a:eqtype) (abs1 abs2:len_abs) (l1 l2:lang a)
  : Lemma (requires la_sound abs1 l1 /\ la_sound abs2 l2)
          (ensures la_sound (la_unite abs1 abs2) (re_union l1 l2))

let la_meet (a b:len_abs) : len_abs =
  let lo = if a.la_lo >= b.la_lo then a.la_lo else b.la_lo in
  let hi = eb_min a.la_hi b.la_hi in
  if a.la_period <= 1 || b.la_period <= 1 then
    { la_lo = lo; la_hi = hi; la_period = 1; la_residues = (fun _ -> False); la_mult = 0 }
  else
    let q : pos = a.la_period * b.la_period in
    let mult = if a.la_mult > 0 && b.la_mult > 0 then ngcd a.la_mult b.la_mult else 0 in
    { la_lo = lo; la_hi = hi; la_period = q;
      la_residues = (fun r -> a.la_residues (r % a.la_period) /\ b.la_residues (r % b.la_period));
      la_mult = mult }

(* `la_mult_sound` of `la_meet`'s result, isolated as its own lemma. *)
#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
val lemma_la_mult_meet (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_meet abs1 abs2))

#pop-options

(* `meet` is sound for intersecting two abstractions of *the same*
   language: both bound/period/residue constraints survive, exactly
   `len_abs.h`'s own documented use ("combining two independently
   computed abstractions of the same language"). *)
val lemma_la_meet_sound (#a:eqtype) (abs1 abs2:len_abs) (l:lang a)
  : Lemma (requires la_sound abs1 l /\ la_sound abs2 l)
          (ensures la_sound (la_meet abs1 abs2) l)

let la_opt (a:len_abs) : len_abs =
  { la_lo = 0; la_hi = a.la_hi; la_period = a.la_period;
    la_residues = (fun r -> r == 0 \/ a.la_residues r);
    (* `la_opt`'s claimed set at `la_period <= 1` is the *whole*
       `[lo,hi]` interval (no periodicity filter), not just `{0, lo}`
       -- so `a`'s `la_mult` cannot be soundly reused there (e.g.
       `opt(exact n)`'s set is `[0,n]`, not uniformly divisible by
       `n`). Only propagate when `a` itself is genuinely periodic. *)
    la_mult = (if a.la_period > 1 then a.la_mult else 0) }

val lemma_la_mult_opt (abs:len_abs)
  : Lemma (requires la_mult_sound abs) (ensures la_mult_sound (la_opt abs))

val lemma_la_opt_sound (#a:eqtype) (abs:len_abs) (l:lang a)
  : Lemma (requires la_sound abs l) (ensures la_sound (la_opt abs) (re_opt l))

let la_concat (a b:len_abs) : len_abs =
  let lo = a.la_lo + b.la_lo in
  let hi = eb_add a.la_hi b.la_hi in
  if a.la_period <= 1 || b.la_period <= 1 then
    { la_lo = lo; la_hi = hi; la_period = 1; la_residues = (fun _ -> False); la_mult = 0 }
  else
    let q : pos = a.la_period * b.la_period in
    let conv (r:nat) : prop =
      exists (i:nat) (j:nat).
        i < q /\ j < q /\ a.la_residues (i % a.la_period) /\ b.la_residues (j % b.la_period) /\ (i + j) % q == r
    in
    let mult = if a.la_mult > 0 && b.la_mult > 0 then ngcd a.la_mult b.la_mult else 0 in
    { la_lo = lo; la_hi = hi; la_period = q; la_residues = conv; la_mult = mult }

#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
val lemma_la_mult_concat (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_concat abs1 abs2))

#pop-options

val lemma_la_concat_sound (#a:eqtype) (abs1 abs2:len_abs) (l1 l2:lang a)
  : Lemma (requires la_sound abs1 l1 /\ la_sound abs2 l2)
          (ensures la_sound (la_concat abs1 abs2) (re_concat l1 l2))

val lemma_only_multiples_of_scan (abs:len_abs) (g:pos)
  : Lemma (requires abs.la_period % g == 0 /\
                    (forall (r:nat). r < abs.la_period ==> abs.la_residues r ==> r % g == 0))
          (ensures only_multiples_of abs g)

let la_gcd_example : len_abs =
  { la_lo = 0; la_hi = Infinite; la_period = 6; la_residues = (fun r -> r == 2 \/ r == 4); la_mult = 0 }

val lemma_la_gcd_worked_example ()
  : Lemma (only_multiples_of la_gcd_example 2)

val lemma_only_multiples_of_period (abs:len_abs)
  : Lemma (requires abs.la_period > 1 /\ (forall (r:nat). 0 < r /\ r < abs.la_period ==> ~(abs.la_residues r)))
          (ensures only_multiples_of abs abs.la_period)

let la_period_for_star (abs:len_abs) : pos =
  if abs.la_mult > 1 then abs.la_mult else 1

val lemma_la_period_for_star (abs:len_abs)
  : Lemma (requires la_mult_sound abs) (ensures only_multiples_of abs (la_period_for_star abs))

val lemma_pow_gcd_period (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
    (hsound: (w:seq a -> Lemma (requires mem w l) (ensures gamma abs (len w))))
    (n:nat) (w:seq a)
  : Lemma (requires only_multiples_of abs g /\ mem w (re_pow l n)) (ensures len w % g == 0)

let la_star (a:len_abs) (g:pos) : len_abs =
  let hi = (match a.la_hi with Bound 0 -> Bound 0 | _ -> Infinite) in
  { la_lo = 0; la_hi = hi; la_period = g; la_residues = (fun r -> r == 0);
    la_mult = (if g > 1 then g else 0) }

val lemma_la_star_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_star abs g) (re_star l))

let la_plus (a:len_abs) (g:pos) : len_abs =
  let hi = (match a.la_hi with Bound 0 -> Bound 0 | _ -> Infinite) in
  { la_lo = a.la_lo; la_hi = hi; la_period = g; la_residues = (fun r -> r == 0);
    la_mult = (if g > 1 then g else 0) }

val lemma_la_plus_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_plus abs g) (re_plus l))

let la_loop (a:len_abs) (g:pos) (lo:nat) (hi:ebound) : len_abs =
  let lo' = lo * a.la_lo in
  let hi' = (match hi with Bound h -> eb_scale h a.la_hi | Infinite -> Infinite) in
  { la_lo = lo'; la_hi = hi'; la_period = g; la_residues = (fun r -> r == 0);
    la_mult = (if g > 1 then g else 0) }

val lemma_la_loop_bounded_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a) (lo hi:nat)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_loop abs g lo (Bound hi)) (re_loop l lo hi))

val lemma_la_loop_lo_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a) (lo:nat)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_loop abs g lo Infinite) (re_loop_lo l lo))
