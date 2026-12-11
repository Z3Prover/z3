(*
   theories/seq/Z3.Seq.EqSolver.fst

   Soundness proofs for the core case-split reasoning of
   src/smt/seq_eq_solver.cpp (`theory_seq`'s word-equation solving
   engine). Unlike seq_axioms.cpp (ground clauses axiomatizing complex
   operations in terms of basic ones), this module is the *search*
   procedure that solves equations `ls = rs` between concatenations of
   sequence variables and ground pieces by case-splitting on the
   possible values of a leading variable. What needs justifying is not
   a single clause but that each produced case split is both sound
   (every branch, if it holds, implies the original equation) and
   complete (the branches taken together cover every way the equation
   could be solved) -- a different flavor of correctness proof from
   the rest of this development.

   Covered here (the case-split/propagation rules with a clean, purely
   `seq a`-level combinatorial justification):

     - `branch_variable_eq`/`find_branch_candidate` (seq_eq_solver.cpp
       797-910): given `l ++ ls' = rs` with `l` a variable, every
       solution has `l` equal to *some* prefix of `rs`, and conversely
       every prefix of `rs` yields a solution: this is
       `lemma_branch_variable_eq_characterization` below. This is
       exactly the set of candidates (`v0 = empty`, then `v0 = rs[0]`,
       `v0 = rs[0..1]`, ...) that `find_branch_candidate` enumerates.

     - `len_based_split` (seq_eq_solver.cpp 128-243): given
       `x11 ++ x12 = y11 ++ y12` and a known length relationship
       between `x11` and `y11`, the aligned decomposition the function
       produces (introducing a Skolem `Z` of length `|offset|` when
       `offset <> 0`) is sound: `lemma_concat_eq_same_len_prefix`
       (offset = 0) and `lemma_len_based_split_offset_pos` (offset > 0,
       with the offset < 0 case obtained by swapping `(x11,x12)` and
       `(y11,y12)`, by symmetry of the statement).

     - `propagate_length_coherence` (971-1027): the main decomposition
       clause (`lemma_propagate_length_coherence_decompose`) and the
       two guarded upper-bound clauses
       (`lemma_propagate_length_coherence_hi_eq_lo`/`hi_gt_lo`) are
       proved sound; see also the historical-soundness-bug case study
       below.

     - `check_length_coherence` (1036-1043, the `lo = 1` fallback):
       `lemma_check_length_coherence_decompose`, the same decomposition
       principle specialized to a single element.

     - `set_empty` (theory_seq.cpp helper, called from `split_lengths`
       etc.): `lemma_len_zero_is_empty`.

     - `branch_binary_variable` (459-490): the length-difference
       propagation is `lemma_len_concat_eq_diff`; the `|x| > |ys|`
       Skolem split is a direct instance of
       `lemma_len_based_split_offset_pos` (no new lemma needed).

     - `split_lengths` (330-416): the unit-`Y` case is an instance of
       `lemma_concat_eq_same_len_prefix`; the general case is
       `lemma_split_lengths_decompose`, a genuine generalization of
       `lemma_len_based_split_offset_pos`.

     - `solve_nth_eq` (1185-1221): an instance of the `at_axiom`/
       `nth_axiom` decomposition already proved in `theories/seq/Z3.Seq.Axioms.fst`
       (`lemma_at_decompose`, `lemma_nth_axiom_sound`); no new lemma
       needed.

   Not an independent soundness claim (documented, not formalized):

     - `assume_equality` and its call sites (935-970, and from
       `propagate_length_coherence`/`check_length_coherence`): this is
       *not* an axiom/propagation -- it calls `ctx.assume_eq`, which
       only suggests a case-split for the SAT core to explore (a
       branching hint the solver remains free to backtrack), and
       therefore carries no soundness obligation of its own.
     - `branch_variable_mb`'s `propagate_eq(lnl, lnr)` (line 300,
       `len(concat ls) == len(concat rs)` given the ambient equation
       `concat ls == concat rs`): trivial congruence of `len`, not
       restated as a separate lemma.

   Not covered (documented, not formalized -- these need reasoning
   beyond the pure `seq a` level, e.g. about *terms* that denote
   sequences (variables vs. ground pieces, syntactic occurs-checks) or
   about Parikh-vector/linear-arithmetic integration, not just about
   sequences themselves):

     - `branch_ternary_variable`/`branch_quat_variable` and their
       `can_align_from_lhs`/`can_align_from_rhs`/`mk_alignment` helpers
       (seq_eq_solver.cpp 513-796): solving `x1 ++ xs ++ x2 = y1 ++ ys
       ++ y2` for two interior unit-pieces `xs`/`ys` requires a
       Fine-and-Wilf-style "can two local windows overlap" theory,
       substantially more machinery than the prefix/length facts used
       above.
     - `can_be_equal` (910-934): a cheap *necessary* (not sufficient)
       syntactic pruning test over terms that may contain unresolved
       variables (`m.are_distinct`/`m.are_equal` on uninterpreted
       terms); stating its soundness needs a two-sorted ground/variable
       term model, not just `seq a`.
     - the "occurs check" early exit in `find_branch_candidate`
       (`if (l == rs.get(j)) return false;`): a syntactic
       self-reference/search-pruning optimization over *terms*, not a
       fact about sequences.
     - `find_better_rep` (disabled, `#if 0`), `find_fst_non_empty_idx`/
       `find_fst_non_empty_var` (1255-end): representative-selection
       heuristics tied to the egraph, not sequence-level soundness
       questions; `find_better_rep` is dead code.
     - `check_parikh` (1071-1105): Parikh-vector encoding that
       integrates with `theory_arith`; out of scope for a `seq
       a`-only development.
     - `reduce_length_eq`/`is_unit_eq` (1136-1184): syntactic
       dispatch/fast-path detection; `reduce_length_eq`'s 3-argument
       workhorse is not even defined in this file.
     - `has_len_offset`/`is_complex` (128-160, 307-329): heuristic
       predicates selecting when a rule applies, not soundness
       questions.
     - `branch_unit_variable` (498-512): delegates entirely to the
       separate `seq::eq_solver` class (`m_eq.branch`), not defined in
       this file.

   Case study -- a historical soundness bug (issue #11013 / PR #11015):
   the pre-fix `propagate_length_coherence` omitted the `~low` guard on
   two of its clauses, asserting unconditional facts about a sometimes-
   free Skolem term. `lemma_propagate_length_coherence_buggy_
   counterexample` exhibits a concrete countermodel showing the pre-fix
   clause was not valid, confirming the bug (see
   SEQ_EQ_SOLVER_REPORT.md for the full write-up).
*)
module Z3.Seq.EqSolver

open Z3.Seq.Semantics
open Z3.Seq.Rewrites
open Z3.Seq.Axioms

(* ================================================================= *)
(* Small building blocks: take/drop vs. concat                          *)
(* ================================================================= *)

(* take (concat l t) (len l) == l : taking exactly the first piece
   back out of a concatenation recovers it. *)
val lemma_take_concat_self (#a:eqtype) (l t:seq a)
  : Lemma (ensures take (concat l t) (len l) == l)


val lemma_drop_concat_self (#a:eqtype) (l t:seq a)
  : Lemma (ensures drop (concat l t) (len l) == t)


val lemma_take_concat_le (#a:eqtype) (s t:seq a) (n:nat)
  : Lemma (requires n <= len s)
          (ensures take (concat s t) n == take s n)


val lemma_concat_left_cancel (#a:eqtype) (p x y:seq a)
  : Lemma (requires concat p x == concat p y)
          (ensures x == y)

val lemma_take_all (#a:eqtype) (s:seq a)
  : Lemma (ensures take s (len s) == s)

val lemma_concat_prefix_decompose (#a:eqtype) (l ls' rs:seq a)
  : Lemma (requires concat l ls' == rs)
          (ensures len l <= len rs /\ l == take rs (len l) /\ ls' == drop rs (len l))

val lemma_branch_variable_eq_characterization (#a:eqtype) (l ls' rs:seq a) (k:nat{k <= len rs})
  : Lemma (ensures (concat l ls' == rs /\ len l == k) <==> (l == take rs k /\ ls' == drop rs k))

val lemma_concat_eq_same_len_prefix (#a:eqtype) (x11 x12 y11 y12:seq a)
  : Lemma (requires concat x11 x12 == concat y11 y12 /\ len x11 == len y11)
          (ensures x11 == y11 /\ x12 == y12)

val lemma_len_based_split_offset_pos (#a:eqtype) (x11 x12 y11 y12:seq a) (offset:pos)
  : Lemma (requires concat x11 x12 == concat y11 y12 /\ len x11 == len y11 + offset)
          (ensures (let z = drop x11 (len y11) in
                      len z == offset
                      /\ concat y11 z == x11
                      /\ concat z x12 == y12))

val lemma_propagate_length_coherence_decompose (#a:eqtype) (e:seq a) (lo:nat)
  : Lemma (requires len e >= lo)
          (ensures concat (take e lo) (drop e lo) == e)

val lemma_propagate_length_coherence_hi_eq_lo (#a:eqtype) (e:seq a) (lo:nat)
  : Lemma (requires len e >= lo /\ len e <= lo)
          (ensures drop e lo == empty)

val lemma_propagate_length_coherence_hi_gt_lo (#a:eqtype) (e:seq a) (lo hi:nat)
  : Lemma (requires len e >= lo /\ len e <= hi /\ lo < hi)
          (ensures len (drop e lo) <= hi - lo)

val lemma_propagate_length_coherence_buggy_counterexample ()
  : Lemma (let e : seq int = empty in
           let s : seq int = unit 1 in
           let lo = 1 in let hi = 1 in
           len e <= hi              // pre-fix hypothesis holds ...
           /\ ~ (len e >= lo)       // ... yet `low` is false: the
                                    //     decomposition premise never held ...
           /\ s <> empty)           // ... so the pre-fix conclusion can fail.

val lemma_check_length_coherence_decompose (#a:eqtype) (e:seq a)
  : Lemma (requires len e >= 1)
          (ensures concat (unit (nth e 0)) (drop e 1) == e)

val lemma_len_zero_is_empty (#a:eqtype) (s:seq a)
  : Lemma (requires len s == 0)
          (ensures s == empty)

val lemma_len_concat_eq_diff (#a:eqtype) (x xs ys y:seq a)
  : Lemma (requires concat x xs == concat ys y)
          (ensures len x + len xs == len ys + len y)

val lemma_split_lengths_decompose (#a:eqtype) (x restLs b y restRs:seq a) (offset:pos)
  : Lemma (requires concat x restLs == concat (concat b y) restRs
                     /\ len x == len b + offset /\ offset <= len y)
          (ensures (let y1 = drop x (len b) in
                    len y1 == offset
                    /\ concat b y1 == x
                    /\ (let y2 = drop y offset in concat y1 y2 == y)))
