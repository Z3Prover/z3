module Z3.PseudoBoolean.Pb2bvTotalizer

(*
   theories/pb/Z3.PseudoBoolean.Pb2bvTotalizer.fst

   Focused audit of PR #12521 (issue #12483): the totalizer encoding
   of pseudo-Boolean constraints in src/ast/rewriter/pb2bv_rewriter.cpp
   (`mk_le_tot`, `mk_ge_tot`, `flip`, `bounded_addition`, `tot_adder`).

   A constraint sum_i c_i * [x_i] <= k (resp. >= k) is modelled by a
   nonempty list of literals with a coefficient and a truth value. All
   branch decisions of the encoder depend only on the coefficients and
   on k, never on the literal values, so evaluating the generated
   formula under one assignment is modelled by running the encoder with
   that assignment's literal values. A result `Some b` means that the
   encoder produced a formula whose value is `b`; `None` means that the
   encoder declined (`return false`) and pb2bv uses another encoding.

   `bounded_addition k` is modelled including `tot_adder`'s skipped
   pairs and the final `coeffs[0].back() == k` test, and is proved to
   encode sum >= k for k >= 1, and "some literal is true" for k = 0.

   The pre-fix `mk_le_tot` / `mk_ge_tot` compared `bound.get_unsigned()`
   with k. `get_unsigned()` is only specified on [0, 2^32); outside it
   asserts in debug builds and truncates in release builds. The pre-fix
   model is therefore parametric in any `get_unsigned_t`, a function
   that is exact on [0, 2^32), so every pre-state statement holds for
   all such behaviours.

   "Correct" below is partial correctness: whenever the encoder produces
   a formula (`Some b`), the formula is equivalent to the constraint.
   Both versions keep the `!_k.is_unsigned()` guard, so a recursive call
   with a negative bound declines (`None`) instead of producing a
   formula; the fallback encodings are out of scope.

   Results:
   - post-state: `le_tot_post` is correct for every bound, and
     `ge_tot_post` for every positive bound (mk_le_ge handles k <= 0
     before dispatching to the totalizer). It also never declines a
     bound at or beyond the coefficient sum: it returns true for
     `<=` and false for `>`;
   - pre-state: `ge_tot_pre` is correct for positive bounds, and
     `le_tot_pre` is correct unless the bound equals the sum of the
     coefficients, for every `get_unsigned` behaviour. When the bound
     equals the sum it encodes "some literal is false" instead of true,
     which is wrong whenever all literals are true (issue #12483). When
     the bound exceeds the sum, depending on `get_unsigned` it either
     produces a correct formula or declines, e.g. for 1*[x] <= 2 with
     get_unsigned(-1) = 0;
   - `mk_ge_tot` with k = 0 still encodes "some literal is true"
     after the fix; the fixed `mk_le_tot` no longer calls it with 0.
*)

/// A pseudo-Boolean term: a nonnegative coefficient and the current
/// value of its literal.
type lit = { coeff: nat; value: bool }

/// A totalizer node: one output per level, as (level, value of the
/// output literal), mirroring `tot_adder`'s parallel `o` / `oc`.
type node = list (nat & bool)

/// A tot_adder pair: (level, value of the conjunction, used). Pairs
/// that are not used still contribute their level to `oc`.
type entry = nat & bool & bool

/// Models `rational::get_unsigned()`, exact on [0, 2^32).
type get_unsigned_t = b:int -> n:nat{0 <= b /\ b < 4294967296 ==> n = b}

val lsum (ls:list lit) : nat
val csum (ls:list lit) : nat
val has_true (ls:list lit) : bool
val neg_all (ls:list lit) : r:list lit{FStar.List.Tot.length r = FStar.List.Tot.length ls}

val lemma_neg_all (ls:list lit)
  : Lemma (csum (neg_all ls) = csum ls /\ lsum (neg_all ls) = csum ls - lsum ls)

/// `bounded_addition(sz, args, k)`.
val bounded_addition (k:nat) (ls:list lit{Cons? ls}) : bool

val lemma_bounded_addition (k:nat) (ls:list lit{Cons? ls})
  : Lemma ((k >= 1 ==> (bounded_addition k ls <==> lsum ls >= k)) /\
           (k = 0 ==> bounded_addition k ls = has_true ls))

val is_unsigned (r:int) : bool
val measure (r:int) : nat

/// `mk_le_tot` / `mk_ge_tot` before the fix.
val le_tot_pre (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int) : option bool
val ge_tot_pre (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int) : option bool

/// `mk_le_tot` / `mk_ge_tot` after the fix.
val le_tot_post (ls:list lit{Cons? ls}) (kk:int) : option bool
val ge_tot_post (ls:list lit{Cons? ls}) (kk:int) : option bool

val lemma_post_le (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (match le_tot_post ls kk with
           | Some b -> b <==> lsum ls <= kk
           | None -> True)

val lemma_post_ge (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0)
          (ensures (match ge_tot_post ls kk with
                    | Some b -> b <==> lsum ls >= kk
                    | None -> True))

val lemma_pre_ge (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0)
          (ensures (match ge_tot_pre gu ls kk with
                    | Some b -> b <==> lsum ls >= kk
                    | None -> True))

val lemma_pre_le_not_tight (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires csum ls <> kk)
          (ensures (match le_tot_pre gu ls kk with
                    | Some b -> b <==> lsum ls <= kk
                    | None -> True))

val lemma_pre_le_tight (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0 /\ csum ls = kk /\ is_unsigned kk)
          (ensures le_tot_pre gu ls kk == Some (has_true (neg_all ls)))

val lemma_pre_le_wrong (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0 /\ csum ls = kk /\ is_unsigned kk /\
                    (forall l. FStar.List.Tot.memP l ls ==> l.value))
          (ensures le_tot_pre gu ls kk == Some false /\ lsum ls <= kk)

/// Issue #12483: a + 2b <= 3 with a and b true.
val issue_lits : l:list lit{Cons? l}

val lemma_issue_pre (gu:get_unsigned_t)
  : Lemma (le_tot_pre gu issue_lits 3 == Some false /\ lsum issue_lits = 3)

val lemma_issue_post (_:unit)
  : Lemma (le_tot_post issue_lits 3 == Some true /\ ge_tot_post issue_lits 4 == Some false /\
           ge_tot_post issue_lits 3 == Some true)

/// The fixed dispatch never declines a bound at or beyond the coefficient sum.
val lemma_post_le_at_sum (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires is_unsigned kk /\ csum ls <= kk)
          (ensures le_tot_post ls kk == Some true /\ lsum ls <= kk)

val lemma_post_ge_above_sum (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires is_unsigned kk /\ csum ls < kk)
          (ensures ge_tot_post ls kk == Some false /\ ~(lsum ls >= kk))

/// An out-of-range get_unsigned behaviour: every value outside [0, 2^32) maps to 0.
val gu_zero : get_unsigned_t

val one_true : l:list lit{Cons? l}

/// 1*[x] <= 2 with x true: the old mk_le_tot recurses into mk_ge_tot with bound -1,
/// which declines (no formula), while the fixed one returns true.
val lemma_pre_le_negative_bound_declines (_:unit)
  : Lemma (le_tot_pre gu_zero one_true 2 == None /\ lsum one_true <= 2 /\
           le_tot_post one_true 2 == Some true)

val lemma_post_ge_zero (ls:list lit{Cons? ls})
  : Lemma (requires not (has_true ls))
          (ensures ge_tot_post ls 0 == Some false)
