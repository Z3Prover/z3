(*
   theories/regex/Z3.Regex.Rewrites.fst

   Semantic-preservation (language-equivalence) proofs for the
   `mk_re_*` regex-rewrite functions dispatched from
   `seq_rewriter::mk_app_core` (src/ast/rewriter/seq_rewriter.cpp:154-369,
   the `OP_RE_*` cases). Each theorem below states, at the `lang a`
   level of theories/regex/Z3.Regex.Semantics.fst, that one syntactic rewrite rule from the
   named C++ function is sound: `equiv` (same accepted words) holds
   between the pre-rewrite and post-rewrite shapes.

   Scope: the structural/algebraic rewrite rules of each `mk_re_*`
   function that do not depend on `rex::info`/`min_length`/`max_length`
   static analysis (already the subject of REGEX_REPORT.md) or on the
   heuristic subset/range-predicate search machinery
   (`is_subset`/`merge_regex_sets`/`try_collapse_re_union`/
   `try_collapse_re_inter`/`range_predicate` algebra). Those are listed
   explicitly as "Not covered" per function below, mirroring the
   scoping convention used throughout SEQ_REWRITER_REPORT.md.

   See SEQ_REWRITER_REPORT.md, Part 3, for the per-function coverage
   table this file is the proof companion to.
*)
module Z3.Regex.Rewrites

open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Seq.Rewrites
module Classical = FStar.Classical

(* ================================================================= *)
(* Foundational lemmas (reused by several `mk_re_*` theorems below)   *)
(* ================================================================= *)

(* w1 in L^i, w2 in L^j ==> w1++w2 in L^(i+j). The "easy" (subset)
   direction of pow-addition; used wherever a rewrite rule *combines*
   two bounded-repetition languages (e.g. the `mk_re_loop`/
   `mk_re_concat` loop-addition rules below). *)
val lemma_pow_concat_intro (#a:eqtype) (l:lang a) (i j:nat) (w1 w2:seq a)
  : Lemma (requires mem w1 (re_pow l i) /\ mem w2 (re_pow l j))
          (ensures mem (concat w1 w2) (re_pow l (i + j)))


val lemma_pow_add (#a:eqtype) (l:lang a) (m k:nat)
  : Lemma (equiv (re_pow l (m + k)) (re_concat (re_pow l m) (re_pow l k)))


val lemma_pow_allchar_len (#a:eqtype) (n:nat) (w:seq a)
  : Lemma (ensures mem w (re_pow re_allchar n) <==> len w = n)


val lemma_plus_allchar_eq_nonempty (#a:eqtype)
  : Lemma (equiv #a (re_plus re_allchar) (re_compl (re_to_re empty)))

val lemma_plus_closed_concat (#a:eqtype) (l:lang a) (w1 w2:seq a)
  : Lemma (requires mem w1 (re_plus l) /\ mem w2 (re_plus l))
          (ensures mem (concat w1 w2) (re_plus l))

val lemma_pow_plus_closed (#a:eqtype) (l:lang a) (n:nat{n >= 1}) (w:seq a)
  : Lemma (requires mem w (re_pow (re_plus l) n))
          (ensures mem w (re_plus l))


val lemma_re_plus_plus_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_plus (re_plus l)) (re_plus l))

val lemma_star_closed_concat (#a:eqtype) (l:lang a) (w1 w2:seq a)
  : Lemma (requires mem w1 (re_star l) /\ mem w2 (re_star l))
          (ensures mem (concat w1 w2) (re_star l))

val lemma_pow_star_closed (#a:eqtype) (l:lang a) (n:nat) (w:seq a)
  : Lemma (requires mem w (re_pow (re_star l) n))
          (ensures mem w (re_star l))


val lemma_re_star_star_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_star (re_star l)) (re_star l))

val lemma_re_plus_empty (#a:eqtype)
  : Lemma (equiv (re_plus (re_empty #a)) re_empty)

val lemma_re_plus_full (#a:eqtype)
  : Lemma (equiv (re_plus (re_full #a)) re_full)

val lemma_pow_epsilon (#a:eqtype) (n:nat) (w:seq a)
  : Lemma (ensures mem w (re_pow (re_to_re empty) n) <==> w == empty)


val lemma_re_plus_epsilon (#a:eqtype)
  : Lemma (equiv (re_plus (re_to_re #a empty)) (re_to_re empty))

val lemma_re_plus_star_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_plus (re_star l)) (re_star l))

val lemma_pow_mono (#a:eqtype) (l1 l2:lang a) (n:nat) (w:seq a)
  : Lemma (requires (forall (u:seq a). mem u l1 ==> mem u l2) /\ mem w (re_pow l1 n))
          (ensures mem w (re_pow l2 n))


val lemma_star_mono (#a:eqtype) (l1 l2:lang a) (w:seq a)
  : Lemma (requires (forall (u:seq a). mem u l1 ==> mem u l2) /\ mem w (re_star l1))
          (ensures mem w (re_star l2))

val lemma_concat_mono (#a:eqtype) (l1 l2 l1' l2':lang a) (w:seq a)
  : Lemma (requires (forall (u:seq a). mem u l1 ==> mem u l1')
                   /\ (forall (u:seq a). mem u l2 ==> mem u l2')
                   /\ mem w (re_concat l1 l2))
          (ensures mem w (re_concat l1' l2'))

val lemma_l_subset_plus (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w l) (ensures mem w (re_plus l))

val lemma_plus_subset_star (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w (re_plus l)) (ensures mem w (re_star l))

val lemma_re_star_full (#a:eqtype) : Lemma (equiv (re_star (re_full #a)) re_full)

val lemma_re_star_allchar (#a:eqtype) : Lemma (equiv (re_star (re_allchar #a)) re_full)

val lemma_re_star_empty (#a:eqtype) : Lemma (equiv (re_star (re_empty #a)) (re_to_re empty))

val lemma_re_star_epsilon (#a:eqtype) : Lemma (equiv (re_star (re_to_re #a empty)) (re_to_re empty))

val lemma_re_star_plus_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_star (re_plus l)) (re_star l))

val lemma_re_star_union_epsilon (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_star (re_union (re_to_re empty) l)) (re_star l))

val lemma_re_star_union_star_absorb (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_star (re_union (re_star l1) l2)) (re_star (re_union l1 l2)))

val lemma_re_star_concat_star_star (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_star (re_concat (re_star l1) (re_star l2))) (re_star (re_union l1 l2)))

val lemma_concat_congr (#a:eqtype) (l1 l2 l1' l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2')
          (ensures equiv (re_concat l1 l2) (re_concat l1' l2'))

val lemma_reverse_pow (#a:eqtype) (l:lang a) (n:nat)
  : Lemma (ensures equiv (re_reverse (re_pow l n)) (re_pow (re_reverse l) n))


val lemma_reverse_star (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_reverse (re_star l)) (re_star (re_reverse l)))

val lemma_reverse_plus (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_reverse (re_plus l)) (re_plus (re_reverse l)))

val lemma_reverse_union (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_reverse (re_union l1 l2)) (re_union (re_reverse l1) (re_reverse l2)))

val lemma_reverse_inter (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_reverse (re_inter l1 l2)) (re_inter (re_reverse l1) (re_reverse l2)))

val lemma_reverse_diff (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_reverse (re_diff l1 l2)) (re_diff (re_reverse l1) (re_reverse l2)))

val lemma_reverse_xor (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_reverse (re_xor l1 l2)) (re_xor (re_reverse l1) (re_reverse l2)))

val lemma_reverse_complement (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_reverse (re_compl l)) (re_compl (re_reverse l)))

val lemma_reverse_opt (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_reverse (re_opt l)) (re_opt (re_reverse l)))

val lemma_reverse_loop (#a:eqtype) (l:lang a) (lo hi:nat)
  : Lemma (equiv (re_reverse (re_loop l lo hi)) (re_loop (re_reverse l) lo hi))

val lemma_star_pow_comm (#a:eqtype) (l:lang a) (n:nat)
  : Lemma (equiv (re_concat (re_star l) (re_pow l n)) (re_concat (re_pow l n) (re_star l)))

val lemma_reverse_loop_lo (#a:eqtype) (l:lang a) (lo:nat)
  : Lemma (equiv (re_reverse (re_loop_lo l lo)) (re_loop_lo (re_reverse l) lo))

val lemma_union_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union l l) l)

val lemma_union_empty_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union (re_empty #a) l) l)

val lemma_union_empty_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union l (re_empty #a)) l)

val lemma_union_full_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union (re_full #a) l) re_full)

val lemma_union_full_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union l (re_full #a)) re_full)

val lemma_union_absorb_subset (#a:eqtype) (l1 l2:lang a)
  : Lemma (requires (forall (w:seq a). mem w l2 ==> mem w l1))
          (ensures equiv (re_union l1 l2) l1)

val lemma_re_union_star_epsilon (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union (re_star l) (re_to_re empty)) (re_star l))

val lemma_union_compl_full (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_union l (re_compl l)) re_full)

val lemma_inter_union_compl_demorgan (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_compl (re_inter l1 l2)) (re_union (re_compl l1) (re_compl l2)))

val lemma_compl_empty (#a:eqtype) : Lemma (equiv (re_compl (re_empty #a)) re_full)

val lemma_compl_full (#a:eqtype) : Lemma (equiv (re_compl (re_full #a)) re_empty)

val lemma_compl_epsilon_is_plus_allchar (#a:eqtype)
  : Lemma (equiv (re_compl (re_to_re #a empty)) (re_plus re_allchar))

val lemma_inter_idem (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter l l) l)

val lemma_inter_empty_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter (re_empty #a) l) re_empty)

val lemma_inter_empty_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter l (re_empty #a)) re_empty)

val lemma_inter_full_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter (re_full #a) l) l)

val lemma_inter_full_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter l (re_full #a)) l)

val lemma_inter_compl_empty (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_inter l (re_compl l)) re_empty)

val lemma_xor_self_empty (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_xor l l) re_empty)

val lemma_xor_empty_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_xor (re_empty #a) l) l)

val lemma_xor_empty_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_xor l (re_empty #a)) l)

val lemma_xor_full_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_xor (re_full #a) l) (re_compl l))

val lemma_xor_full_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_xor l (re_full #a)) (re_compl l))

val lemma_xor_compl_compl (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_xor (re_compl l1) (re_compl l2)) (re_xor l1 l2))

val lemma_xor_compl_l (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_xor (re_compl l1) l2) (re_compl (re_xor l1 l2)))

val lemma_xor_compl_r (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_xor l1 (re_compl l2)) (re_compl (re_xor l1 l2)))

val lemma_loop_empty_inverted (#a:eqtype) (l:lang a) (lo hi:nat)
  : Lemma (requires lo > hi) (ensures equiv (re_loop l lo hi) re_empty)

val lemma_loop_0_0 (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_loop l 0 0) (re_to_re empty))

val lemma_loop_1_1 (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_loop l 1 1) l)

val lemma_loop_lo_zero_is_star (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_loop_lo l 0) (re_star l))

val lemma_range_empty_of_unsat (#a:eqtype) (in_range:a -> bool)
  : Lemma (requires (forall (x:a). in_range x = false))
          (ensures equiv (re_range in_range) re_empty)

val lemma_range_singleton (#a:eqtype) (in_range:a -> bool) (c:a)
  : Lemma (requires (forall (x:a). (in_range x = true) <==> x == c))
          (ensures equiv (re_range in_range) (re_to_re (unit c)))

val lemma_concat_full_full (#a:eqtype) : Lemma (equiv (re_concat (re_full #a) re_full) re_full)

val lemma_concat_empty_lang_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat (re_empty #a) l) re_empty)

val lemma_concat_empty_lang_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat l (re_empty #a)) re_empty)

val lemma_concat_to_re (#a:eqtype) (s t:seq a)
  : Lemma (equiv (re_concat (re_to_re s) (re_to_re t)) (re_to_re (concat s t)))

val lemma_concat_star_star_self (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat (re_star l) (re_star l)) (re_star l))

val lemma_concat_star_self_comm (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat (re_star l) l) (re_concat l (re_star l)))
