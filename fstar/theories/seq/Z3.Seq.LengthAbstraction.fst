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

let lemma_gcd_witness_is_gcd (a b:nat) : Lemma (is_gcd a b (gcd_witness a b)) = ()

let lemma_is_gcd_negate (a b d:int)
  : Lemma (requires is_gcd a b d) (ensures is_gcd a b (-d))
  = let aux (x:int) : Lemma (requires x `divides` a /\ x `divides` b) (ensures x `divides` (-d)) =
      divides_minus x d
    in
    divides_opp d a;
    divides_opp d b;
    Classical.forall_intro (Classical.move_requires aux)

#push-options "--z3rlimit 50"
let lemma_ngcd_is_gcd (a b:nat) : Lemma (is_gcd a b (ngcd a b))
  = lemma_gcd_witness_is_gcd a b;
    let d = gcd_witness a b in
    if d < 0 then lemma_is_gcd_negate a b d
#pop-options

(* `ngcd a b` divides any `m` that `a` (resp. `b`) itself divides --
   used to propagate "every length is a multiple of `mult_a`" (or
   `mult_b`) facts down to "... a multiple of `ngcd mult_a mult_b`". *)
let lemma_ngcd_dvd_chain_l (am bm:pos) (m:nat)
  : Lemma (requires ngcd am bm > 0 /\ m % am == 0) (ensures m % (ngcd am bm) == 0)
  = lemma_ngcd_is_gcd am bm;
    mod_divides m am;
    divides_transitive (ngcd am bm) am m;
    divides_mod m (ngcd am bm)

let lemma_ngcd_dvd_chain_r (am bm:pos) (m:nat)
  : Lemma (requires ngcd am bm > 0 /\ m % bm == 0) (ensures m % (ngcd am bm) == 0)
  = lemma_ngcd_is_gcd am bm;
    mod_divides m bm;
    divides_transitive (ngcd am bm) bm m;
    divides_mod m (ngcd am bm)

(* If `ngcd am bm` divides a period `pa` (witnessed by `pa % am == 0`),
   it divides any product `pa * pc` too -- used to show the combined
   period `pa * pb` of `unite`/`meet`/`concat`'s result remains a
   multiple of the chosen combined `mult`. *)
let lemma_ngcd_dvd_period_l (am bm:pos) (pa pc:pos)
  : Lemma (requires ngcd am bm > 0 /\ pa % am == 0)
          (ensures (pa * pc) % (ngcd am bm) == 0)
  = lemma_ngcd_dvd_chain_l am bm pa;
    mod_divides pa (ngcd am bm);
    divides_mult_right pc pa (ngcd am bm);
    divides_mod (pc * pa) (ngcd am bm)

let lemma_ngcd_dvd_period_r (am bm:pos) (pb pc:pos)
  : Lemma (requires ngcd am bm > 0 /\ pb % bm == 0)
          (ensures (pc * pb) % (ngcd am bm) == 0)
  = lemma_ngcd_dvd_chain_r am bm pb;
    mod_divides pb (ngcd am bm);
    divides_mult_right pc pb (ngcd am bm);
    divides_mod (pc * pb) (ngcd am bm)

(* `(n % period) % mult == n % mult`, given `mult` divides `period` --
   the standard "project a finer modulus through a coarser one"
   identity, used to go from a residue-level fact (about `n % period`)
   to an `n`-level one (about `n` itself). *)
let lemma_mod_via_period (period mult:pos) (n:int)
  : Lemma (requires period % mult == 0)
          (ensures (n % period) % mult == n % mult)
  = ML.lemma_div_mod period mult;
    ML.modulo_modulo_lemma n mult (period / mult)

(* Sum of two multiples of `g` is a multiple of `g`. *)
let lemma_mod_add_zero (g:pos) (m n:nat)
  : Lemma (requires m % g == 0 /\ n % g == 0) (ensures (m + n) % g == 0)
  = ML.modulo_distributivity m n g

(* ----------------------------------------------------------------- *)
(* The abstract domain                                                 *)
(* ----------------------------------------------------------------- *)

(* A residue set is modeled as a predicate, exactly as `Z3.Regex.Semantics
   .fst`'s `lang a = seq a -> prop` models a language: this is a purely
   mathematical specification of which length-residues are possible,
   not executable code, so there is no need to reproduce `len_abs.cpp`'s
   64-bit-bitmask representation here. *)
let lemma_la_sound_monotone (#a:eqtype) (abs:len_abs) (l l':lang a)
  : Lemma (requires la_sound abs l /\ (forall (w:seq a). mem w l' ==> mem w l))
          (ensures la_sound abs l')
  = ()

(* ----------------------------------------------------------------- *)
(* `empty`/`exact`                                                    *)
(* ----------------------------------------------------------------- *)

let lemma_gamma_empty (n:nat) : Lemma (~(gamma la_empty n)) = ()

(* Every length this abstraction contains is exactly `n`, so (for
   `n > 0`) it is trivially a multiple of `n` itself -- the simplest
   non-zero `la_mult` fact, and exactly what lets `la_period_for_star`
   recover the header's `(a^4)*` motivating case. *)
let lemma_la_trivial_sound (#a:eqtype) (lo:nat) (hi:ebound) (l:lang a)
  : Lemma (requires forall (w:seq a). mem w l ==> lo <= len w /\ eb_le (len w) hi)
          (ensures la_sound (la_trivial lo hi) l)
  = ()

let lemma_gamma_exact (n m:nat) : Lemma (gamma (la_exact n) m <==> m == n) = ()

(* ----------------------------------------------------------------- *)
(* `unite`                                                            *)
(* ----------------------------------------------------------------- *)

let lemma_mult_via_residue_l (abs1 abs2:len_abs) (r:nat)
  : Lemma (requires la_mult_sound abs1 /\ abs1.la_period > 1 /\ abs1.la_mult > 0 /\ abs2.la_mult > 0 /\
                    ngcd abs1.la_mult abs2.la_mult > 0 /\ abs1.la_residues (r % abs1.la_period))
          (ensures r % (ngcd abs1.la_mult abs2.la_mult) == 0)
  = lemma_mod_via_period abs1.la_period abs1.la_mult r;
    lemma_ngcd_dvd_chain_l abs1.la_mult abs2.la_mult r

let lemma_mult_via_residue_r (abs1 abs2:len_abs) (r:nat)
  : Lemma (requires la_mult_sound abs2 /\ abs2.la_period > 1 /\ abs1.la_mult > 0 /\ abs2.la_mult > 0 /\
                    ngcd abs1.la_mult abs2.la_mult > 0 /\ abs2.la_residues (r % abs2.la_period))
          (ensures r % (ngcd abs1.la_mult abs2.la_mult) == 0)
  = lemma_mod_via_period abs2.la_period abs2.la_mult r;
    lemma_ngcd_dvd_chain_r abs1.la_mult abs2.la_mult r

(* `la_mult_sound` of the combined period `q = p1 * p2`, whenever both
   operands' own `la_mult` facts are known. *)
let lemma_mult_period_combined (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2 /\
                    abs1.la_period > 1 /\ abs2.la_period > 1 /\
                    abs1.la_mult > 0 /\ abs2.la_mult > 0 /\ ngcd abs1.la_mult abs2.la_mult > 0)
          (ensures (abs1.la_period * abs2.la_period) % (ngcd abs1.la_mult abs2.la_mult) == 0)
  = lemma_ngcd_dvd_period_l abs1.la_mult abs2.la_mult abs1.la_period abs2.la_period

(* `la_mult_sound` of `la_unite`'s result, isolated as its own lemma
   (rather than inlined into `lemma_la_unite_sound`) so the SMT query
   stays small and focused. *)
#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
let lemma_la_mult_unite (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_unite abs1 abs2))
  = if abs1.la_period > 1 && abs2.la_period > 1 && abs1.la_mult > 0 && abs2.la_mult > 0
       && ngcd abs1.la_mult abs2.la_mult > 0 then begin
      let q = abs1.la_period * abs2.la_period in
      let mult = ngcd abs1.la_mult abs2.la_mult in
      lemma_mult_period_combined abs1 abs2;
      let aux (r:nat)
        : Lemma (requires r < q /\ (abs1.la_residues (r % abs1.la_period) \/ abs2.la_residues (r % abs2.la_period)))
                (ensures r % mult == 0) =
        if abs1.la_residues (r % abs1.la_period) then lemma_mult_via_residue_l abs1 abs2 r
        else lemma_mult_via_residue_r abs1 abs2 r
      in
      Classical.forall_intro (Classical.move_requires aux);
      ML.lemma_mult_lt_left abs1.la_period 1 abs2.la_period;
      assert (q > 1);
      assert ((la_unite abs1 abs2).la_period == q);
      assert ((la_unite abs1 abs2).la_mult == mult);
      assert (forall (r:nat). (la_unite abs1 abs2).la_residues r <==>
                              (abs1.la_residues (r % abs1.la_period) \/ abs2.la_residues (r % abs2.la_period)));
      assert (forall (r:nat). r < q ==> (la_unite abs1 abs2).la_residues r ==> r % mult == 0)
    end
#pop-options

let lemma_la_unite_sound (#a:eqtype) (abs1 abs2:len_abs) (l1 l2:lang a)
  : Lemma (requires la_sound abs1 l1 /\ la_sound abs2 l2)
          (ensures la_sound (la_unite abs1 abs2) (re_union l1 l2))
  = let goal (w:seq a) : Lemma (requires mem w (re_union l1 l2)) (ensures gamma (la_unite abs1 abs2) (len w)) =
      if mem w l1 then begin
        if abs1.la_period > 1 && abs2.la_period > 1 then
          ML.modulo_modulo_lemma (len w) abs1.la_period abs2.la_period
      end else begin
        if abs1.la_period > 1 && abs2.la_period > 1 then
          ML.modulo_modulo_lemma (len w) abs2.la_period abs1.la_period
      end
    in
    Classical.forall_intro (Classical.move_requires goal);
    lemma_la_mult_unite abs1 abs2

(* ----------------------------------------------------------------- *)
(* `meet`                                                             *)
(* ----------------------------------------------------------------- *)

#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
let lemma_la_mult_meet (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_meet abs1 abs2))
  = if abs1.la_period > 1 && abs2.la_period > 1 && abs1.la_mult > 0 && abs2.la_mult > 0
       && ngcd abs1.la_mult abs2.la_mult > 0 then begin
      let q = abs1.la_period * abs2.la_period in
      let mult = ngcd abs1.la_mult abs2.la_mult in
      lemma_mult_period_combined abs1 abs2;
      let aux (r:nat)
        : Lemma (requires r < q /\ (abs1.la_residues (r % abs1.la_period) /\ abs2.la_residues (r % abs2.la_period)))
                (ensures r % mult == 0) =
        lemma_mult_via_residue_l abs1 abs2 r
      in
      Classical.forall_intro (Classical.move_requires aux);
      ML.lemma_mult_lt_left abs1.la_period 1 abs2.la_period;
      assert (q > 1);
      assert ((la_meet abs1 abs2).la_period == q);
      assert ((la_meet abs1 abs2).la_mult == mult);
      assert (forall (r:nat). (la_meet abs1 abs2).la_residues r <==>
                              (abs1.la_residues (r % abs1.la_period) /\ abs2.la_residues (r % abs2.la_period)))
    end
#pop-options

(* `meet` is sound for intersecting two abstractions of *the same*
   language: both bound/period/residue constraints survive, exactly
   `len_abs.h`'s own documented use ("combining two independently
   computed abstractions of the same language"). *)
let lemma_la_meet_sound (#a:eqtype) (abs1 abs2:len_abs) (l:lang a)
  : Lemma (requires la_sound abs1 l /\ la_sound abs2 l)
          (ensures la_sound (la_meet abs1 abs2) l)
  = let goal (w:seq a) : Lemma (requires mem w l) (ensures gamma (la_meet abs1 abs2) (len w)) =
      if abs1.la_period > 1 && abs2.la_period > 1 then begin
        ML.modulo_modulo_lemma (len w) abs1.la_period abs2.la_period;
        ML.modulo_modulo_lemma (len w) abs2.la_period abs1.la_period
      end
    in
    Classical.forall_intro (Classical.move_requires goal);
    lemma_la_mult_meet abs1 abs2

(* ----------------------------------------------------------------- *)
(* `opt`                                                              *)
(* ----------------------------------------------------------------- *)

let lemma_la_mult_opt (abs:len_abs)
  : Lemma (requires la_mult_sound abs) (ensures la_mult_sound (la_opt abs))
  = if abs.la_period > 1 && abs.la_mult > 0 then begin
      let aux (r:nat) : Lemma (requires r < abs.la_period /\ (r == 0 \/ abs.la_residues r))
                               (ensures r % abs.la_mult == 0) = () in
      Classical.forall_intro (Classical.move_requires aux)
    end

let lemma_la_opt_sound (#a:eqtype) (abs:len_abs) (l:lang a)
  : Lemma (requires la_sound abs l) (ensures la_sound (la_opt abs) (re_opt l))
  = let goal (w:seq a) : Lemma (requires mem w (re_opt l)) (ensures gamma (la_opt abs) (len w)) = () in
    Classical.forall_intro (Classical.move_requires goal);
    lemma_la_mult_opt abs

(* ----------------------------------------------------------------- *)
(* `concat`                                                           *)
(* ----------------------------------------------------------------- *)

(* Convolution of the two (lifted) residue sets modulo the common
   period `q`: `r` is reachable iff it is `i + j` (mod `q`) for some
   reachable `i` from `a`'s residues and `j` from `b`'s. *)
#push-options "--fuel 4 --ifuel 4 --z3rlimit 100"
let lemma_la_mult_concat (abs1 abs2:len_abs)
  : Lemma (requires la_mult_sound abs1 /\ la_mult_sound abs2)
          (ensures la_mult_sound (la_concat abs1 abs2))
  = if abs1.la_period > 1 && abs2.la_period > 1 && abs1.la_mult > 0 && abs2.la_mult > 0
       && ngcd abs1.la_mult abs2.la_mult > 0 then begin
      let q = abs1.la_period * abs2.la_period in
      let mult = ngcd abs1.la_mult abs2.la_mult in
      lemma_mult_period_combined abs1 abs2;
      let aux (r:nat)
        : Lemma (requires r < q /\
                          (exists (i:nat) (j:nat).
                             i < q /\ j < q /\ abs1.la_residues (i % abs1.la_period) /\
                             abs2.la_residues (j % abs2.la_period) /\ (i + j) % q == r))
                (ensures r % mult == 0) =
        Classical.exists_elim (r % mult == 0)
          #nat #(fun i -> exists (j:nat). j < q /\ i < q /\
                    abs1.la_residues (i % abs1.la_period) /\ abs2.la_residues (j % abs2.la_period) /\ (i + j) % q == r)
          () (fun i ->
            Classical.exists_elim (r % mult == 0)
              #nat #(fun j -> j < q /\ i < q /\
                        abs1.la_residues (i % abs1.la_period) /\ abs2.la_residues (j % abs2.la_period) /\ (i + j) % q == r)
              () (fun j ->
                lemma_mult_via_residue_l abs1 abs2 i;
                lemma_mult_via_residue_r abs1 abs2 j;
                lemma_mod_add_zero mult i j;
                lemma_mod_via_period q mult (i + j)))
      in
      ML.lemma_mult_lt_left abs1.la_period 1 abs2.la_period;
      assert (q > 1);
      assert ((la_concat abs1 abs2).la_period == q);
      assert ((la_concat abs1 abs2).la_mult == mult);
      assert (forall (r:nat). (la_concat abs1 abs2).la_residues r <==>
                              (exists (i:nat) (j:nat).
                                 i < q /\ j < q /\ abs1.la_residues (i % abs1.la_period) /\
                                 abs2.la_residues (j % abs2.la_period) /\ (i + j) % q == r));
      let residue (r:nat)
        : Lemma (requires r < q /\ (la_concat abs1 abs2).la_residues r)
                (ensures r % mult == 0) =
        aux r
      in
      Classical.forall_intro (Classical.move_requires residue)
    end
#pop-options

let lemma_la_concat_sound (#a:eqtype) (abs1 abs2:len_abs) (l1 l2:lang a)
  : Lemma (requires la_sound abs1 l1 /\ la_sound abs2 l2)
          (ensures la_sound (la_concat abs1 abs2) (re_concat l1 l2))
  = let goal (w:seq a) : Lemma (requires mem w (re_concat l1 l2)) (ensures gamma (la_concat abs1 abs2) (len w)) =
      elim_concat l1 l2 w (gamma (la_concat abs1 abs2) (len w)) (fun w1 w2 ->
        lemma_len_concat w1 w2;
        if abs1.la_period > 1 && abs2.la_period > 1 then begin
          let q = abs1.la_period * abs2.la_period in
          let i = (len w1) % q in
          let j = (len w2) % q in
          ML.modulo_modulo_lemma (len w1) abs1.la_period abs2.la_period;
          ML.modulo_modulo_lemma (len w2) abs2.la_period abs1.la_period;
          ML.modulo_distributivity (len w1) (len w2) q;
          Classical.exists_intro (fun (j':nat) ->
            j' < q /\ i < q /\ abs1.la_residues (i % abs1.la_period) /\ abs2.la_residues (j' % abs2.la_period) /\ (i + j') % q == (len w) % q) j;
          Classical.exists_intro (fun (i':nat) ->
            exists (j':nat). j' < q /\ i' < q /\ abs1.la_residues (i' % abs1.la_period) /\ abs2.la_residues (j' % abs2.la_period) /\ (i' + j') % q == (len w) % q) i
        end)
    in
    Classical.forall_intro (Classical.move_requires goal);
    lemma_la_mult_concat abs1 abs2

(* ----------------------------------------------------------------- *)
(* A general multi-residue `gcd` certificate                          *)
(* ----------------------------------------------------------------- *)

(* The general form of the structural fact `la_mult_sound` already
   requires of `la_mult` (`period % g == 0` and every present residue
   is a multiple of `g`), exposed here as its own reusable lemma, with
   `g` an arbitrary caller-supplied candidate rather than only ever
   `abs.la_period` itself (`lemma_only_multiples_of_period`'s "only
   residue 0" case) or `abs.la_mult` (`la_period_for_star`'s
   compositionally-propagated single divisor). This is exactly what
   `len_abs::gcd()`'s real scanning algorithm computes a *witness*
   for, generalized to *arbitrary* residue patterns (e.g. period 6,
   residues `{2, 4}`, true gcd 2 -- a shape with more than one
   residue and no residue equal to 0, so neither
   `lemma_only_multiples_of_period` nor any single-divisor
   `la_mult`-style propagation from one sub-expression can derive it).
   Checking a *given* candidate `g` this way is exactly the soundness
   obligation the real scan's output must discharge; *finding* the
   tightest such `g` automatically from `(lo, hi, period, residues)`
   alone would additionally require `residues` to be decidable (the
   real `uint64_t` bitmask `len_abs.cpp` actually uses, but not part
   of this module's abstract `residue_set = nat -> prop`), so remains
   future work -- see `lemma_la_gcd_worked_example` below for a
   concrete instance where this lemma recovers the real gcd `2` by
   hand, exactly reproducing what a genuine scan would discover. *)
let lemma_only_multiples_of_scan (abs:len_abs) (g:pos)
  : Lemma (requires abs.la_period % g == 0 /\
                    (forall (r:nat). r < abs.la_period ==> abs.la_residues r ==> r % g == 0))
          (ensures only_multiples_of abs g)
  = let aux (n:nat) : Lemma (requires gamma abs n) (ensures n % g == 0) =
      lemma_mod_via_period abs.la_period g n
    in
    Classical.forall_intro (Classical.move_requires aux)

(* The worked example: period 6, residues `{2, 4}` (e.g. the lengths
   of some `l1 . l2`-style combination where neither operand's own
   `la_mult` was known) -- a genuinely multi-residue shape with true
   gcd 2, verified here via `lemma_only_multiples_of_scan` rather than
   via any single-divisor `la_mult` propagation, in the same spirit as
   `len_abs.h`'s own motivating `(aa)*|(aaa)*` example. *)
let lemma_la_gcd_worked_example ()
  : Lemma (only_multiples_of la_gcd_example 2)
  = lemma_only_multiples_of_scan la_gcd_example 2

(* ----------------------------------------------------------------- *)
(* `star`/`plus`/`loop`: sound for any externally-justified gcd `g`    *)
(* ----------------------------------------------------------------- *)

(* Discharges `only_multiples_of` for exactly `len_abs.h`'s own
   motivating shape: an abstraction whose only possible residue is 0
   (e.g. `(a^4)*`'s operand, period 4, residues {0}). This is the one
   instance `lemma_only_multiples_of_period` needs no scan to
   recognize, since "only residue 0" already *is* the periodicity
   fact being established, rather than something to search for. *)
let lemma_only_multiples_of_period (abs:len_abs)
  : Lemma (requires abs.la_period > 1 /\ (forall (r:nat). 0 < r /\ r < abs.la_period ==> ~(abs.la_residues r)))
          (ensures only_multiples_of abs abs.la_period)
  = ()

(* A fully computable, always-safe choice of `g` for `star`/`plus`/
   `loop`, usable directly by `theories/regex/Z3.Regex.Info.fst`'s `compute_info`
   (which cannot carry explicit proof terms): `abs`'s own `la_mult`
   field, whenever it carries a nontrivial (`>1`) fact -- this
   generalizes the old "exact singleton" special case to any chain of
   `unite`/`meet`/`concat`/`star`/`plus`/`loop` of already-periodic
   sub-expressions that `la_mult_sound` has propagated a divisor fact
   through (e.g. `la_exact n`, or `unite (la_exact n) (la_exact m)`'s
   `ngcd n m`). Falls back to `1` (no constraint) otherwise -- the
   real `len_abs::gcd()`'s general multi-residue scan (able to find,
   e.g., period `6` for `(aa)*|(aaa)*`'s residues `{0,2,3,4}` from
   first principles) is still not reconstructed here. *)
let lemma_la_period_for_star (abs:len_abs)
  : Lemma (requires la_mult_sound abs) (ensures only_multiples_of abs (la_period_for_star abs))
  = if abs.la_mult > 1 then begin
      if abs.la_period > 1 then begin
        let aux (n:nat) : Lemma (requires gamma abs n) (ensures n % abs.la_mult == 0) =
          lemma_mod_via_period abs.la_period abs.la_mult n
        in
        Classical.forall_intro (Classical.move_requires aux)
      end
    end

(* Every member of `re_pow l n` has a length that is a multiple of
   `g`, given `abs` soundly bounds `l` and every length `abs` contains
   is itself a multiple of `g` -- the key arithmetic fact underlying
   `star`/`plus`/`loop`'s periodicity, proved once by induction on `n`
   and reused by all three combinators below. *)
let rec lemma_pow_gcd_period (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
    (hsound: (w:seq a -> Lemma (requires mem w l) (ensures gamma abs (len w))))
    (n:nat) (w:seq a)
  : Lemma (requires only_multiples_of abs g /\ mem w (re_pow l n)) (ensures len w % g == 0)
  = if n = 0 then ()
    else
      elim_concat l (re_pow l (n - 1)) w (len w % g == 0) (fun w1 w2 ->
        hsound w1;
        lemma_pow_gcd_period abs g l hsound (n - 1) w2;
        lemma_len_concat w1 w2;
        lemma_mod_add_zero g (len w1) (len w2))

let lemma_la_star_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_star abs g) (re_star l))
  = let goal (w:seq a) : Lemma (requires mem w (re_star l)) (ensures gamma (la_star abs g) (len w)) =
      let hsound (w':seq a) : Lemma (requires mem w' l) (ensures gamma abs (len w')) = () in
      Classical.exists_elim (gamma (la_star abs g) (len w)) #nat #(fun n -> mem w (re_pow l n)) ()
        (fun n ->
           lemma_pow_gcd_period abs g l hsound n w;
           (if abs.la_hi = Bound 0 then begin
              let hmax (w':seq a) : Lemma (requires mem w' l) (ensures len w' <= 0) = hsound w' in
              lemma_pow_max_length l 0 hmax n w
            end))
    in
    Classical.forall_intro (Classical.move_requires goal)

let lemma_la_plus_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_plus abs g) (re_plus l))
  = let goal (w:seq a) : Lemma (requires mem w (re_plus l)) (ensures gamma (la_plus abs g) (len w)) =
      let hsound (w':seq a) : Lemma (requires mem w' l) (ensures gamma abs (len w')) = () in
      Classical.exists_elim (gamma (la_plus abs g) (len w)) #(n:nat{n >= 1}) #(fun n -> mem w (re_pow l n)) ()
        (fun n ->
           lemma_pow_gcd_period abs g l hsound n w;
           let hmin (w':seq a) : Lemma (requires mem w' l) (ensures abs.la_lo <= len w') = hsound w' in
           lemma_pow_min_length l abs.la_lo hmin n w;
           ML.lemma_mult_le_right abs.la_lo 1 n;
           (if abs.la_hi = Bound 0 then begin
              let hmax (w':seq a) : Lemma (requires mem w' l) (ensures len w' <= 0) = hsound w' in
              lemma_pow_max_length l 0 hmax n w
            end))
    in
    Classical.forall_intro (Classical.move_requires goal)

let lemma_la_loop_bounded_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a) (lo hi:nat)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_loop abs g lo (Bound hi)) (re_loop l lo hi))
  = let goal (w:seq a) : Lemma (requires mem w (re_loop l lo hi)) (ensures gamma (la_loop abs g lo (Bound hi)) (len w)) =
      let hsound (w':seq a) : Lemma (requires mem w' l) (ensures gamma abs (len w')) = () in
      Classical.exists_elim (gamma (la_loop abs g lo (Bound hi)) (len w)) #(n:nat{lo <= n /\ n <= hi}) #(fun n -> mem w (re_pow l n)) ()
        (fun n ->
           lemma_pow_gcd_period abs g l hsound n w;
           let hmin (w':seq a) : Lemma (requires mem w' l) (ensures abs.la_lo <= len w') = hsound w' in
           lemma_pow_min_length l abs.la_lo hmin n w;
           ML.lemma_mult_le_right abs.la_lo lo n;
           (match abs.la_hi with
            | Bound bnd ->
              let hmax (w':seq a) : Lemma (requires mem w' l) (ensures len w' <= bnd) = hsound w' in
              lemma_pow_max_length l bnd hmax n w;
              ML.lemma_mult_le_right bnd n hi
            | Infinite -> ()))
    in
    Classical.forall_intro (Classical.move_requires goal)

let lemma_la_loop_lo_sound (#a:eqtype) (abs:len_abs) (g:pos) (l:lang a) (lo:nat)
  : Lemma (requires la_sound abs l /\ only_multiples_of abs g)
          (ensures la_sound (la_loop abs g lo Infinite) (re_loop_lo l lo))
  = let hsound (w':seq a) : Lemma (requires mem w' l) (ensures gamma abs (len w')) = () in
    let goal (w:seq a) : Lemma (requires mem w (re_loop_lo l lo)) (ensures gamma (la_loop abs g lo Infinite) (len w)) =
      elim_concat (re_pow l lo) (re_star l) w (gamma (la_loop abs g lo Infinite) (len w)) (fun w1 w2 ->
        lemma_pow_gcd_period abs g l hsound lo w1;
        let hmin (w':seq a) : Lemma (requires mem w' l) (ensures abs.la_lo <= len w') = hsound w' in
        lemma_pow_min_length l abs.la_lo hmin lo w1;
        lemma_len_concat w1 w2;
        Classical.exists_elim ((len w2) % g == 0) #nat #(fun n -> mem w2 (re_pow l n)) ()
          (fun n -> lemma_pow_gcd_period abs g l hsound n w2);
        lemma_mod_add_zero g (len w1) (len w2))
    in
    Classical.forall_intro (Classical.move_requires goal)
