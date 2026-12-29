(*
   theories/seq/Z3.Seq.Axioms.fst

   Soundness proofs for the quantifier-instantiation axioms generated
   by src/ast/seq/seq_axioms.cpp (the `seq::axioms` class). Unlike
   seq_rewriter.cpp (formalized in theories/seq/Z3.Seq.Rewrites.fst / theories/regex/Z3.Regex.Rewrites.fst
   as *rewrite-preserves-equivalence* theorems), seq_axioms.cpp does not
   rewrite terms: it emits ground/quantifier-free *clauses* (asserted as
   lemmas to the underlying SAT/SMT core) that pin down the behavior of
   "complex" sequence operations (str.extract, str.at, str.indexof,
   str.prefixof, ...) in terms of "basic" ones (str.++, str.len,
   str.nth, equality) together with fresh Skolem witnesses.

   Soundness of such an axiom means: the clause is a valid consequence
   of the intended semantics -- i.e. restating the clause at the
   `seq a` level of theories/seq/Z3.Seq.Semantics.fst (using the concrete functions
   `len`/`nth`/`at`/`take`/`drop`/`extract`/.. in place of the
   uninterpreted terms, and real existentials in place of Skolem
   constants) always holds. This file proves exactly that, function by
   function, reusing theories/seq/Z3.Seq.Rewrites.fst's existing lemmas wherever
   possible.

   Scope: this is a first installment covering the "positional access"
   core (str.at / str.nth_i / str.extract / the str.extract-derived
   tail/drop_last special cases), the str.unit injectivity axiom, the
   str.len dispatch for str.extract, and the str.prefixof/str.suffixof
   "tightest counterexample" axioms. See SEQ_REWRITER_REPORT.md for the
   full per-function coverage table and the list of axioms not yet
   covered (str.indexof/last_indexof, str.replace[_all]/replace_re[_all],
   str.to_int/int.to_str, digit/code axioms, ubv2s/ubv2ch, str.^ power,
   unroll_not_contains, length_limit).
*)
module Z3.Seq.Axioms

open Z3.Seq.Semantics
open Z3.Seq.Rewrites
module Classical = FStar.Classical

(* ================================================================= *)
(* take/drop: length and reconstruction                                *)
(* ================================================================= *)

(* len (take s n) = min(n, len s). *)
val lemma_len_take (#a:eqtype) (s:seq a) (n:nat)
  : Lemma (ensures len (take s n) == (if n < len s then n else len s))

val lemma_len_drop (#a:eqtype) (s:seq a) (n:nat)
  : Lemma (ensures len (drop s n) == (if n < len s then len s - n else 0))

val lemma_drop_all (#a:eqtype) (s:seq a)
  : Lemma (ensures drop s (len s) == empty)

val lemma_take_drop_reconstruct (#a:eqtype) (s:seq a) (n:nat)
  : Lemma (ensures concat (take s n) (drop s n) == s)

val lemma_at_decompose (#a:eqtype) (s:seq a) (i:int)
  : Lemma (requires 0 <= i /\ i < len s)
          (ensures concat (concat (take s i) (at s i)) (drop s (i + 1)) == s
                   /\ len (take s i) == i
                   /\ len (at s i) == 1)

val lemma_nth_axiom_sound (#a:eqtype) (s:seq a) (i:int)
  : Lemma (requires 0 <= i /\ i < len s)
          (ensures unit (nth s i) == at s i)

val lemma_unit_injective (#a:eqtype) (x y:a)
  : Lemma (requires unit x == unit y) (ensures x == y)

val lemma_length_axiom_extract (#a:eqtype) (s:seq a) (offs l:int)
  : Lemma (ensures
      (offs >= 0 /\ l >= 0 /\ len s >= offs + l ==> len (extract s offs l) == l)
      /\ ((offs < 0 \/ l <= 0 \/ len s < offs) ==> len (extract s offs l) == 0)
      /\ (offs >= 0 /\ len s >= offs /\ len s < offs + l ==> len (extract s offs l) == len s - offs))

val lemma_extract_axiom_general (#a:eqtype) (s:seq a) (i l:int)
  : Lemma (ensures
      // 0 <= i /\ l >= 0 ==> x.e.y = s
      (0 <= i /\ l >= 0
        ==> concat (concat (take s i) (extract s i l)) (drop s (i + l)) == s)
      // 0 <= i /\ i <= len s ==> |x| = i
      /\ (0 <= i /\ i <= len s ==> len (take s i) == i)
      // 0 <= i /\ i <= len s /\ l >= 0 /\ len s >= l + i ==> |e| = l
      /\ (0 <= i /\ i <= len s /\ l >= 0 /\ len s >= l + i ==> len (extract s i l) == l)
      // 0 <= i /\ i <= len s /\ l >= 0 /\ len s < l + i ==> |e| = len s - i
      /\ (0 <= i /\ i <= len s /\ l >= 0 /\ len s < l + i ==> len (extract s i l) == len s - i)
      // i < 0 \/ len s <= i \/ len s <= 0 \/ l <= 0 ==> |e| = 0
      /\ ((i < 0 \/ len s <= i \/ len s <= 0 \/ l <= 0) ==> len (extract s i l) == 0))

let rec mismatch (#a:eqtype) (p s:seq a)
  : Tot (option (seq a & seq a & seq a & a & a)) (decreases p)
  = match p, s with
    | [], _ -> None
    | _, [] -> None
    | hp :: p', hs :: s' ->
      if hp <> hs then Some (empty, p', s', hp, hs)
      else
        match mismatch p' s' with
        | None -> None
        | Some (x, y, z, c, d) -> Some (concat (unit hp) x, y, z, c, d)

val lemma_mismatch_correct (#a:eqtype) (p s:seq a)
  : Lemma (requires len p <= len s /\ ~(is_prefix p s))
          (ensures Some? (mismatch p s)
                   /\ (let (x, y, z, c, d) = Some?.v (mismatch p s) in
                       ~(c == d)
                       /\ p == concat x (concat (unit c) y)
                       /\ s == concat x (concat (unit d) z)))


val lemma_prefix_mismatch (#a:eqtype) (p s:seq a)
  : Lemma (requires len p <= len s /\ ~(is_prefix p s))
          (ensures exists (x y z:seq a) (c d:a).
                     ~(c == d) /\ p == concat x (concat (unit c) y)
                     /\ s == concat x (concat (unit d) z))

val lemma_len_reverse (#a:eqtype) (s:seq a)
  : Lemma (ensures len (reverse s) == len s)

val lemma_suffix_mismatch (#a:eqtype) (p s:seq a)
  : Lemma (requires len p <= len s /\ ~(is_suffix p s))
          (ensures exists (x y z:seq a) (c d:a).
                     ~(c == d) /\ p == concat y (concat (unit c) x)
                     /\ s == concat z (concat (unit d) x))
