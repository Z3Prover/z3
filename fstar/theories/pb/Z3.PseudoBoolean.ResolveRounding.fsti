module Z3.PseudoBoolean.ResolveRounding

(*
   Audit of PR #12512 (issue #12345): `pb::solver::round_to_one(bool_var)`
   in src/sat/smt/pb_solver.cpp, used by conflict resolution with
   `sat.pb.resolve=rounding`.

   The active constraint is `sum_v |m_coeffs[v]| * lit_v >= m_bound`, where
   `lit_v` is `v` for a positive and `not v` for a negative coefficient.
   `round_to_one(w)` takes `c = |m_coeffs[w]|` and, for every variable whose
   literal is not false on the current trail and whose coefficient has a
   remainder `q = |coeff| % c <> 0`, lowers the coefficient by `q` and the
   bound by `q` (weakening). It then calls `divide(c)`, which rounds every
   coefficient magnitude and the bound up after dividing by `c`.

   Before the fix the weakened coefficient was stored as `|coeff| - q`, so a
   negative coefficient became positive and its literal flipped. The fix
   stores `-( |coeff| - q )` for a negative coefficient.

   An entry models one `m_coeffs[v]`: the signed coefficient, the value of
   `v` under an arbitrary assignment (the semantics), and whether its literal
   is false on the current trail (the `is_false(l)` branch condition, which
   is independent of the assignment). Soundness statements quantify over all
   entries, so they hold for every assignment and every trail.

   Results:
   - post-state: the rounded constraint is implied by the original one for
     every assignment, provided the bound does not underflow;
   - when the constraint is falsified on the current trail, as during
     conflict resolution, the bound stays positive (`SASSERT(m_bound > 0)`);
   - pre-state: it coincides with the post-state unless a non-false literal
     with a negative coefficient is partially weakened;
   - issue #12345: with the issue's `pble` constraint and its model, the
     pre-fix rounding excludes that model and the fixed rounding keeps it.
*)

/// One `m_coeffs[v]`: signed coefficient, value of `v`, and whether the
/// literal of `v` is false on the current trail.
type entry = { c: int; x: bool; f: bool }

val abs (i:int) : nat
val lit (e:entry) : bool

/// Left-hand side `sum |c| * [lit]` under the entries' assignment.
val lhs (es:list entry) : nat

/// Sum of the magnitudes of the literals that are not false on the trail.
val nonfalse (es:list entry) : nat

/// Remainder removed from one entry by the weakening loop.
val rem_of (m:pos) (e:entry) : nat

/// Total amount subtracted from `m_bound` by the weakening loop.
val qsum (m:pos) (es:list entry) : nat

/// `(a + m - 1) / m`.
val ceil_div (a:nat) (m:pos) : nat

/// Weakening loop of `round_to_one(bool_var)` before the fix.
val weaken_pre (m:pos) (es:list entry) : list entry

/// Weakening loop of `round_to_one(bool_var)` after the fix.
val weaken_post (m:pos) (es:list entry) : list entry

/// `divide(c)` on the coefficients.
val divide (m:pos) (es:list entry) : list entry

/// `round_to_one` before and after the fix: new coefficients and bound.
val round_pre (m:pos) (es:list entry) (k:nat{qsum m es <= k}) : list entry & nat
val round_post (m:pos) (es:list entry) (k:nat{qsum m es <= k}) : list entry & nat

/// Weakening never subtracts more than a non-false magnitude.
val lemma_qsum_le_nonfalse (m:pos) (es:list entry)
  : Lemma (qsum m es <= nonfalse es)

/// A falsified constraint keeps a positive bound: `SASSERT(m_bound > 0)`.
val lemma_bound_positive (m:pos) (es:list entry) (k:nat)
  : Lemma (requires nonfalse es < k)
          (ensures qsum m es < k)

/// The fixed weakening is sound: it lowers the left-hand side by at most
/// the amount it subtracts from the bound.
val lemma_weaken_post (m:pos) (es:list entry)
  : Lemma (lhs (weaken_post m es) + qsum m es >= lhs es)

/// `divide(c)` is sound for every positive divisor.
val lemma_divide (m:pos) (es:list entry) (k:nat)
  : Lemma (requires lhs es >= k)
          (ensures lhs (divide m es) >= ceil_div k m)

/// Post-state: the fixed `round_to_one` derives an implied constraint.
val lemma_round_post_sound (m:pos) (es:list entry) (k:nat{qsum m es <= k})
  : Lemma (requires lhs es >= k)
          (ensures (let (es', k') = round_post m es k in lhs es' >= k'))

/// Pre-state: the old weakening agrees with the fixed one on every entry
/// that is not a partially weakened negative coefficient.
val lemma_pre_agrees (m:pos) (es:list entry)
  : Lemma (requires forall e. FStar.List.Tot.memP e es ==>
                       rem_of m e = 0 \/ e.c >= 0 \/ rem_of m e = abs e.c)
          (ensures weaken_pre m es == weaken_post m es)

/// Issue #12345: `2*b2 + 3*(not b1) + 2*(not b3) + 1*(not b0) >= 6`, the
/// normal form of `((_ pble 2 2 3 2 1) (not b2) b1 b3 b0)`, rounded by 2
/// on a trail where b0, b3 are true and b1, b2 false (falsified: the
/// non-false magnitude is 3 < 6). The values are the issue's model
/// b0 = b1 = false, b2 = b3 = true.
val issue_entries : list entry

val lemma_issue_falsified (_:unit)
  : Lemma (nonfalse issue_entries < 6 /\ qsum 2 issue_entries <= 6)

val lemma_issue (_:unit)
  : Lemma (requires qsum 2 issue_entries <= 6)
          (ensures lhs issue_entries >= 6 /\
                   (let (es, k) = round_pre 2 issue_entries 6 in lhs es < k) /\
                   (let (es, k) = round_post 2 issue_entries 6 in lhs es >= k))
