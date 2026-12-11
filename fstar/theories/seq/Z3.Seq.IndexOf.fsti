(*
   theories/seq/Z3.Seq.IndexOf.fst

   Soundness proofs for the `str.indexof`/`str.last_indexof`/`str.replace`
   axioms of src/ast/seq/seq_axioms.cpp (`seq::axioms::indexof_axiom`,
   `last_indexof_axiom`, `replace_axiom`). These all pivot on "first
   (or last) occurrence of a pattern in a sequence", which is modeled
   here via ground-truth functions `first_occ`/`last_occ`, rather than
   reconstructed solely from Skolem witnesses + `tightest_prefix`-style
   side conditions (the Z3 encoding's approach). Proving the clauses
   against this ground-truth model is what "soundness" means here: Z3's
   clause-based characterization and this direct definition agree.

   `replace_all_axiom` (seq_axioms.cpp:1325-1379) is not formalized: the
   C++ implementation itself is incomplete and unconditionally throws
   `default_exception("no support for replace-all")` (seq_axioms.cpp:1354,
   dead code below guarded by `#if 0`), so there is no shipped behavior
   to verify.
*)
module Z3.Seq.IndexOf

open Z3.Seq.Semantics
open Z3.Seq.Rewrites
open Z3.Seq.Axioms

(* len s == 0 <=> s == empty. Small bridging fact, proved locally to
   avoid a cross-module dependency on the regex development. *)
val lemma_len_zero_iff_empty (#a:eqtype) (s:seq a)
  : Lemma (ensures (len s == 0) == (s == empty))

val lemma_is_prefix_at_decompose (#a:eqtype) (t pat:seq a) (k:nat)
  : Lemma (requires k <= len t /\ is_prefix pat (drop t k))
          (ensures concat (concat (take t k) pat) (drop t (k + len pat)) == t
                   /\ len (take t k) == k)

let rec first_occ (#a:eqtype) (t pat:seq a) : Tot (option nat) (decreases t)
  = if is_prefix pat t then Some 0
    else
      match t with
      | [] -> None
      | _ :: t' ->
        (match first_occ t' pat with
         | None -> None
         | Some k -> Some (k + 1))

(* str.indexof(t, pat, off) (both the 2-arg form, off = 0, and the
   3-arg form). *)
let index_of (#a:eqtype) (t pat:seq a) (off:int) : int =
  if off < 0 || off > len t then -1
  else
    match first_occ (drop t off) pat with
    | None -> -1
    | Some k -> off + k

(* `first_occ` finds an occurrence exactly when `contains` says there
   is one. *)
val lemma_first_occ_some_iff_contains (#a:eqtype) (t pat:seq a)
  : Lemma (ensures Some? (first_occ t pat) == contains t pat)


val lemma_contains_drop_mono (#a:eqtype) (t pat:seq a) (off:nat)
  : Lemma (ensures contains (drop t off) pat ==> contains t pat)


val lemma_first_occ_bound (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (first_occ t pat))
          (ensures Some?.v (first_occ t pat) <= len t)


val lemma_first_occ_is_prefix (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (first_occ t pat))
          (ensures is_prefix pat (drop t (Some?.v (first_occ t pat))))


val lemma_first_occ_decompose (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (first_occ t pat))
          (ensures (let k = Some?.v (first_occ t pat) in
                      concat (concat (take t k) pat) (drop t (k + len pat)) == t
                      /\ len (take t k) == k))

val lemma_first_occ_minimal (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (first_occ t pat))
          (ensures (let k = Some?.v (first_occ t pat) in
                      forall (j:nat). j < k ==> ~(is_prefix pat (drop t j))))


val lemma_indexof_ge_m1 (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (ensures index_of t pat off >= -1)

val lemma_indexof_not_contains (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires ~(contains t pat))
          (ensures index_of t pat off == -1)

val lemma_indexof_empty_t (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires len t == 0)
          (ensures len pat == 0 \/ index_of t pat off == -1)

val lemma_indexof_empty_pat (#a:eqtype) (t pat:seq a)
  : Lemma (requires len pat == 0)
          (ensures index_of t pat 0 == 0)

val lemma_indexof_decompose (#a:eqtype) (t pat:seq a)
  : Lemma (requires contains t pat /\ len pat > 0)
          (ensures (let k = index_of t pat 0 in
                      k >= 0
                      /\ concat (concat (take t k) pat) (drop t (k + len pat)) == t
                      /\ len (take t k) == k
                      /\ (forall (j:nat). j < k ==> ~(is_prefix pat (drop t j)))))

val lemma_indexof_offset_ge_len_nonempty (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires off >= len t /\ len pat > 0)
          (ensures index_of t pat off == -1)

val lemma_indexof_offset_eq_len_empty_pat (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires off == len t /\ len pat == 0)
          (ensures index_of t pat off == off)

val lemma_indexof_offset_neg (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires off < 0) (ensures index_of t pat off == -1)

val lemma_indexof_offset_shift (#a:eqtype) (t pat:seq a) (off:int)
  : Lemma (requires 0 <= off /\ off <= len t)
          (ensures (let y = drop t off in
                      concat (take t off) y == t
                      /\ len (take t off) == off
                      /\ (index_of y pat 0 == -1 ==> index_of t pat off == -1)
                      /\ (index_of y pat 0 >= 0 ==> index_of t pat off == index_of y pat 0 + off)))

let rec last_occ (#a:eqtype) (t pat:seq a) : Tot (option nat) (decreases t)
  = match t with
    | [] -> if is_prefix pat empty then Some 0 else None
    | _ :: t' ->
      (match last_occ t' pat with
       | Some k -> Some (k + 1)
       | None -> if is_prefix pat t then Some 0 else None)

let last_index_of (#a:eqtype) (t pat:seq a) : int =
  match last_occ t pat with
  | None -> -1
  | Some k -> k

val lemma_last_occ_some_iff_contains (#a:eqtype) (t pat:seq a)
  : Lemma (ensures Some? (last_occ t pat) == contains t pat)


val lemma_last_occ_bound (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (last_occ t pat))
          (ensures Some?.v (last_occ t pat) <= len t)


val lemma_last_occ_is_prefix (#a:eqtype) (t pat:seq a)
  : Lemma (requires Some? (last_occ t pat))
          (ensures is_prefix pat (drop t (Some?.v (last_occ t pat))))


val lemma_last_indexof_not_contains (#a:eqtype) (t pat:seq a)
  : Lemma (requires ~(contains t pat))
          (ensures last_index_of t pat == -1)

val lemma_last_indexof_empty_t (#a:eqtype) (t pat:seq a)
  : Lemma (requires len t == 0)
          (ensures len pat == 0 \/ last_index_of t pat == -1)

val lemma_last_indexof_empty_pat (#a:eqtype) (t pat:seq a)
  : Lemma (requires len pat == 0)
          (ensures last_index_of t pat == len t)


val lemma_last_indexof_decompose (#a:eqtype) (t pat:seq a)
  : Lemma (requires contains t pat)
          (ensures (let k = last_index_of t pat in
                      k >= 0
                      /\ concat (concat (take t k) pat) (drop t (k + len pat)) == t
                      /\ len (take t k) == k))

val lemma_replace_at_first_occ (#a:eqtype) (u pat rep:seq a)
  : Lemma (requires Some? (first_occ u pat))
          (ensures (let k = Some?.v (first_occ u pat) in
                      replace u pat rep == concat (concat (take u k) rep) (drop u (k + len pat))))


val lemma_replace_axiom_decompose (#a:eqtype) (u pat rep:seq a)
  : Lemma (requires contains u pat /\ len pat > 0)
          (ensures (let k = index_of u pat 0 in
                      k >= 0
                      /\ concat (concat (take u k) pat) (drop u (k + len pat)) == u
                      /\ replace u pat rep == concat (concat (take u k) rep) (drop u (k + len pat))))
