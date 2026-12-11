(*
   theories/regex/Z3.Regex.Bounds.fst

   Shared length-bound machinery used by both `theories/regex/Z3.Regex.Info.fst`
   (the plain `[min_length, max_length]` interval tracked by
   `seq_util::rex::info`) and `theories/seq/Z3.Seq.LengthAbstraction.fst` (the richer
   periodic `len_abs` refinement, `src/util/len_abs.h`): the
   possibly-infinite bound type `ebound`, its interval arithmetic
   (`eb_add`/`eb_max`/`eb_min`/`eb_scale`/`eb_le`), and the generic
   facts about `re_pow`'s length (`lemma_pow_min_length`,
   `lemma_pow_max_length`, `lemma_pow_nullable_intro`/`_forces`) that
   both files' `star`/`plus`/`loop` soundness proofs are built on.

   This file exists purely to break what would otherwise be a
   circular module dependency: `theories/regex/Z3.Regex.Info.fst`'s `info` record
   gained a `len_abs` field (see its own header), so it now needs
   `theories/seq/Z3.Seq.LengthAbstraction.fst`'s definitions, while `theories/seq/Z3.Seq.LengthAbstraction.fst` in
   turn needs this bound machinery that used to live directly in
   `theories/regex/Z3.Regex.Info.fst`. Factoring it out here lets both depend on it
   without depending on each other.
*)
module Z3.Regex.Bounds

open Z3.Seq.Semantics
open Z3.Regex.Semantics
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* Auxiliary sequence facts not already in Z3.Regex.Semantics               *)
(* ----------------------------------------------------------------- *)

(* `concat s t` is empty iff both `s` and `t` are: the key fact used
   throughout to reason about which repetitions of a loop/star/plus
   can possibly denote the empty word. *)
val lemma_concat_empty_iff (#a:eqtype) (s t:seq a)
  : Lemma (concat s t == empty <==> (s == empty /\ t == empty))

val lemma_len_concat (#a:eqtype) (s t:seq a)
  : Lemma (len (concat s t) == len s + len t)

val lemma_len_zero (#a:eqtype) (w:seq a) : Lemma (len w == 0 <==> w == empty)

val lemma_len_reverse (#a:eqtype) (s:seq a)
  : Lemma (len (reverse s) == len s)

val lemma_pow_nullable_forces (#a:eqtype) (l:lang a) (n:nat{n >= 1})
  : Lemma (requires mem empty (re_pow l n)) (ensures mem empty l)

val lemma_pow_nullable_intro (#a:eqtype) (l:lang a) (n:nat)
  : Lemma (requires mem empty l) (ensures mem empty (re_pow l n))

val lemma_pow_min_length (#a:eqtype) (l:lang a) (m:nat)
    (hmin: (w:seq a -> Lemma (requires mem w l) (ensures m <= len w)))
    (n:nat) (w:seq a)
  : Lemma (requires mem w (re_pow l n)) (ensures n * m <= len w)

val lemma_pow_max_length (#a:eqtype) (l:lang a) (bnd:nat)
    (hmax: (w:seq a -> Lemma (requires mem w l) (ensures len w <= bnd)))
    (n:nat) (w:seq a)
  : Lemma (requires mem w (re_pow l n)) (ensures len w <= n * bnd)

type ebound =
  | Bound    : nat -> ebound
  | Infinite

let eb_le (n:nat) (b:ebound) : bool =
  match b with
  | Bound m -> n <= m
  | Infinite -> true

let eb_add (b1 b2:ebound) : ebound =
  match b1, b2 with
  | Bound m1, Bound m2 -> Bound (m1 + m2)
  | _, _ -> Infinite

let eb_max (b1 b2:ebound) : ebound =
  match b1, b2 with
  | Bound m1, Bound m2 -> Bound (if m1 >= m2 then m1 else m2)
  | _, _ -> Infinite

let eb_min (b1 b2:ebound) : ebound =
  match b1, b2 with
  | Bound m1, Bound m2 -> Bound (if m1 <= m2 then m1 else m2)
  | Bound m1, Infinite -> Bound m1
  | Infinite, Bound m2 -> Bound m2
  | Infinite, Infinite -> Infinite

let eb_scale (n:nat) (b:ebound) : ebound =
  match b with
  | Bound m -> Bound (n * m)
  | Infinite -> if n = 0 then Bound 0 else Infinite
