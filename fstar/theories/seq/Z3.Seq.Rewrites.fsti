(*
   theories/seq/Z3.Seq.Rewrites.fst

   Statements and F* proofs of equality-preservation for the core
   rewrite rules of Z3's sequence rewriter,
   src/ast/rewriter/seq_rewriter.cpp, with respect to the
   axiomatization in theories/seq/Z3.Seq.Semantics.fst.

   Each lemma below is annotated with the Z3 function and rule (and,
   where applicable, source comment) that it formalizes.
*)
module Z3.Seq.Rewrites

open Z3.Seq.Semantics

(* ================================================================= *)
(* Helper lemmas (structural properties needed by the rules below)    *)
(* ================================================================= *)

(* concat is associative.
   Z3: seq_rewriter.cpp mk_seq_concat, comment "(a + b) + c = a + (b + c)" *)
val lemma_concat_assoc (#a:eqtype) (s t u:seq a)
  : Lemma (concat (concat s t) u == concat s (concat t u))

val lemma_concat_empty_r (#a:eqtype) (s:seq a)
  : Lemma (concat s empty == s)

val lemma_concat_empty_l (#a:eqtype) (s:seq a)
  : Lemma (concat empty s == s)

val lemma_len_concat (#a:eqtype) (s t:seq a)
  : Lemma (len (concat s t) == len s + len t)

val lemma_len_unit (#a:eqtype) (x:a)
  : Lemma (len (unit x) == 1)

val lemma_len_empty (#a:eqtype)
  : Lemma (len (empty #a) == 0)

val lemma_len_power_nat (#a:eqtype) (s:seq a) (n:nat)
  : Lemma (len (power_nat s n) == n * len s)

val lemma_len_power (#a:eqtype) (s:seq a) (n:int)
  : Lemma (requires n >= 0) (ensures len (power s n) == n * len s)

val lemma_power_nonpos (#a:eqtype) (s:seq a) (n:int)
  : Lemma (requires n <= 0) (ensures power s n == empty)

val lemma_power_one (#a:eqtype) (s:seq a)
  : Lemma (power s 1 == s)

val lemma_power_nat_add (#a:eqtype) (s:seq a) (k1 k2:nat)
  : Lemma (power_nat s (k1 + k2) == concat (power_nat s k1) (power_nat s k2))

val lemma_power_mul (#a:eqtype) (s:seq a) (k n:nat)
  : Lemma (power_nat (power_nat s k) n == power_nat s (k * n))

val lemma_extract_neg_or_nonpos_len (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires pos < 0 || ln <= 0) (ensures extract s pos ln == empty)

val lemma_extract_pos_ge_len (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires pos >= len s) (ensures extract s pos ln == empty)

val lemma_extract_full (#a:eqtype) (s:seq a)
  : Lemma (extract_nat s 0 (len s) == s)

val lemma_extract_len1_is_at (#a:eqtype) (s:seq a) (pos:int)
  : Lemma (requires 0 <= pos /\ pos < len s)
          (ensures extract s pos 1 == at s pos)

val lemma_extract_nat_zero_len (#a:eqtype) (s:seq a) (pos:nat)
  : Lemma (extract_nat s pos 0 == empty)

val lemma_extract_nat_eq_take_drop (#a:eqtype) (s:seq a) (pos ln:nat)
  : Lemma (extract_nat s pos ln == take (drop s pos) ln)

val lemma_drop_drop (#a:eqtype) (s:seq a) (m n:nat)
  : Lemma (drop (drop s m) n == drop s (m + n))

val lemma_take_take (#a:eqtype) (s:seq a) (m n:nat)
  : Lemma (take (take s m) n == take s (if m < n then m else n))

val lemma_drop_take_comm (#a:eqtype) (s:seq a) (n m:nat)
  : Lemma (requires m <= n) (ensures drop (take s n) m == take (drop s m) (n - m))

val lemma_extract_compose_nat
    (#a:eqtype) (s:seq a) (p1:nat) (l1:nat) (p2:nat) (l2:nat)
  : Lemma (requires p2 <= l1)
          (ensures
            extract_nat (extract_nat s p1 l1) p2 l2
            == extract_nat s (p1 + p2) (if l1 - p2 < l2 then l1 - p2 else l2))

val lemma_extract_compose
    (#a:eqtype) (s:seq a) (p1 l1 p2 l2:int)
  : Lemma (requires p1 >= 0 /\ l1 > 0 /\ p2 >= 0 /\ p2 <= l1 /\ l2 > 0)
          (ensures
            extract (extract s p1 l1) p2 l2
            == extract s (p1 + p2) (if l1 - p2 < l2 then l1 - p2 else l2))

val lemma_len_extract_nat (#a:eqtype) (s:seq a) (pos:nat) (ln:nat)
  : Lemma (requires pos <= len s)
          (ensures len (extract_nat s pos ln) == (if ln < len s - pos then ln else len s - pos))

val lemma_len_extract_from_zero (#a:eqtype) (s:seq a) (z:int)
  : Lemma (requires z >= 0)
          (ensures len (extract s 0 z) == (if z < len s then z else len s))

val lemma_nth_extract_nat (#a:eqtype) (s:seq a) (pos:nat) (ln:nat) (i:nat{i < len (extract_nat s pos ln)})
  : Lemma (requires pos + i < len s)
          (ensures nth (extract_nat s pos ln) i == nth s (pos + i))

val lemma_extract_nat_nonempty (#a:eqtype) (s:seq a) (pos:nat) (ln:nat)
  : Lemma (requires pos < len s /\ ln > 0) (ensures len (extract_nat s pos ln) > 0)

val lemma_at_oob (#a:eqtype) (s:seq a) (i:int)
  : Lemma (requires i < 0 \/ i >= len s) (ensures at s i == empty)

val lemma_at_in_range (#a:eqtype) (s:seq a) (i:int)
  : Lemma (requires 0 <= i /\ i < len s) (ensures at s i == unit (nth s i))

val lemma_nth_unit (#a:eqtype) (x:a)
  : Lemma (nth (unit x) 0 == x)

val lemma_first_of_extract (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires 0 <= pos /\ pos < len s /\ ln > 0)
          (ensures at (extract s pos ln) 0 == at s pos)

val lemma_rest_of_extract (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires pos >= 0 /\ ln > 0)
          (ensures extract (extract s pos ln) 1 (ln - 1) == extract s (pos + 1) (ln - 1))

val lemma_last_of_extract (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires 0 <= pos /\ pos < len s /\ ln == len s - pos)
          (ensures at (extract s pos ln) (ln - 1) == at s (len s - 1))

val lemma_butlast_of_extract (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires pos >= 0 /\ ln > 1)
          (ensures extract (extract s pos ln) 0 (ln - 1) == extract s pos (ln - 1))

val lemma_reverse_unit (#a:eqtype) (x:a)
  : Lemma (reverse (unit x) == unit x)

val lemma_reverse_concat (#a:eqtype) (s t:seq a)
  : Lemma (reverse (concat s t) == concat (reverse t) (reverse s))

val lemma_reverse_reverse (#a:eqtype) (s:seq a)
  : Lemma (reverse (reverse s) == s)

val lemma_prefix_empty (#a:eqtype) (s:seq a)
  : Lemma (is_prefix empty s == true)

val lemma_prefix_of_empty (#a:eqtype) (p:seq a)
  : Lemma (is_prefix p empty == (p = empty))

val lemma_prefix_reflexive (#a:eqtype) (s:seq a)
  : Lemma (is_prefix s s == true)

val lemma_prefix_concat_intro (#a:eqtype) (s t:seq a)
  : Lemma (is_prefix s (concat s t) == true)

val lemma_prefix_extract_reconstruct (#a:eqtype) (p s:seq a)
  : Lemma (requires is_prefix p s) (ensures s == concat p (drop s (len p)))

val lemma_suffix_empty (#a:eqtype) (s:seq a)
  : Lemma (is_suffix empty s == true)

val lemma_suffix_concat_intro (#a:eqtype) (s t:seq a)
  : Lemma (is_suffix t (concat s t) == true)

val lemma_contains_empty_needle (#a:eqtype) (s:seq a)
  : Lemma (contains s empty == true)

val lemma_contains_empty_haystack (#a:eqtype) (t:seq a)
  : Lemma (contains empty t == (t = empty))

val lemma_drop_prefix_contains (#a:eqtype) (s t:seq a) (i:nat)
  : Lemma (requires i <= len s /\ is_prefix t (drop s i))
          (ensures contains s t)

val lemma_take_is_prefix (#a:eqtype) (s:seq a) (n:nat)
  : Lemma (is_prefix (take s n) s == true)

val lemma_contains_extract (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (contains s (extract s pos ln) == true)

val lemma_replace_empty_pat (#a:eqtype) (s rep:seq a)
  : Lemma (replace s empty rep == concat rep s)

val lemma_replace_eq (#a:eqtype) (s pat:seq a)
  : Lemma (replace s pat pat == s)

val lemma_replace_not_contains (#a:eqtype) (s pat rep:seq a)
  : Lemma (requires (~ (contains s pat == true)))
          (ensures replace s pat rep == s)

val lemma_prefix_concat_intro_contains_absurd (#a:eqtype) (s pat:seq a)
  : Lemma (requires is_prefix pat s /\ (~ (contains s pat == true)))
          (ensures False)

val lemma_map_empty (#a #b:eqtype) (f:a -> b)
  : Lemma (ensures map f empty == (empty <: seq b))

val lemma_map_unit (#a #b:eqtype) (f:a -> b) (x:a)
  : Lemma (ensures map f (unit x) == unit (f x))

val lemma_map_concat (#a #b:eqtype) (f:a -> b) (s t:seq a)
  : Lemma (ensures map f (concat s t) == concat (map f s) (map f t))


val lemma_len_map (#a #b:eqtype) (f:a -> b) (s:seq a)
  : Lemma (ensures len (map f s) = len s)

val lemma_nth_map (#a #b:eqtype) (f:a -> b) (s:seq a) (i:nat{i < len s})
  : Lemma (requires True)
          (ensures len (map f s) = len s /\ nth (map f s) i == f (nth s i))

val lemma_mapi_empty (#a #b:eqtype) (f:int -> a -> b) (i:int)
  : Lemma (ensures mapi f i empty == (empty <: seq b))

val lemma_mapi_unit (#a #b:eqtype) (f:int -> a -> b) (i:int) (x:a)
  : Lemma (ensures mapi f i (unit x) == unit (f i x))

val lemma_mapi_concat (#a #b:eqtype) (f:int -> a -> b) (i:int) (s t:seq a)
  : Lemma (ensures mapi f i (concat s t) == concat (mapi f i s) (mapi f (i + len s) t))


val lemma_fold_left_empty (#a #b:eqtype) (f:b -> a -> b) (b0:b)
  : Lemma (ensures fold_left f b0 empty == b0)

val lemma_fold_left_unit (#a #b:eqtype) (f:b -> a -> b) (b0:b) (x:a)
  : Lemma (ensures fold_left f b0 (unit x) == f b0 x)

val lemma_fold_left_concat (#a #b:eqtype) (f:b -> a -> b) (b0:b) (s t:seq a)
  : Lemma (ensures fold_left f b0 (concat s t) == fold_left f (fold_left f b0 s) t)


val lemma_fold_lefti_empty (#a #b:eqtype) (f:int -> b -> a -> b) (i:int) (b0:b)
  : Lemma (ensures fold_lefti f i b0 empty == b0)

val lemma_fold_lefti_unit (#a #b:eqtype) (f:int -> b -> a -> b) (i:int) (b0:b) (x:a)
  : Lemma (ensures fold_lefti f i b0 (unit x) == f i b0 x)

val lemma_fold_lefti_concat (#a #b:eqtype) (f:int -> b -> a -> b) (i:int) (b0:b) (s t:seq a)
  : Lemma (ensures fold_lefti f i b0 (concat s t) == fold_lefti f (i + len s) (fold_lefti f i b0 s) t)
