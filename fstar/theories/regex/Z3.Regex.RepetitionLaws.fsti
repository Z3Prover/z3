module Z3.Regex.RepetitionLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics

let within (lo:nat) (hi:option nat) (n:nat) : GTot prop =
  lo <= n /\ (match hi with Some upper -> n <= upper | None -> True)
let valid (lo:nat) (hi:option nat) : GTot prop =
  match hi with Some upper -> lo <= upper | None -> True
let upper_sum (left right:option nat) : option nat =
  match left, right with Some x, Some y -> Some (x + y) | _, _ -> None
let counted (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat) : GTot (R.lang a) =
  fun w -> exists (n:nat). within lo hi n /\ R.mem w (R.re_pow l n)
let empty (#a:eqtype) (l:R.lang a) = R.equiv l R.re_empty

val lemma_loop_counted (#a:eqtype) (l:R.lang a) (lo hi:nat)
  : Lemma (R.equiv (R.re_loop l lo hi) (counted l lo (Some hi)))
val lemma_unbounded_counted (#a:eqtype) (l:R.lang a) (lo:nat)
  : Lemma (R.equiv (R.re_loop_lo l lo) (counted l lo None))
val lemma_star_counted (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_star l) (counted l 0 None))
val lemma_body_counted (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv l (counted l 1 (Some 1)))
val lemma_counted_congr (#a:eqtype) (l k:R.lang a) (lo:nat) (hi:option nat)
  : Lemma (requires R.equiv l k)
          (ensures R.equiv (counted l lo hi) (counted k lo hi))
val lemma_counted_concat (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (lower:nat) (upper:option nat)
  : Lemma (requires valid lo hi /\ valid lower upper)
          (ensures R.equiv (R.re_concat (counted l lo hi) (counted l lower upper))
                     (counted l (lo + lower) (upper_sum hi upper)))
val lemma_bounded_plus (#a:eqtype) (l:R.lang a) (lo hi:nat)
  : Lemma (requires 0 < lo /\ lo <= hi)
          (ensures R.equiv (R.re_loop (R.re_plus l) lo hi) (R.re_loop_lo l lo))
val lemma_nested_unbounded (#a:eqtype) (l:R.lang a) (inner outer:nat)
  : Lemma (requires 0 < outer)
          (ensures R.equiv (R.re_loop_lo (R.re_loop_lo l inner) outer)
                     (R.re_loop_lo l (inner * outer)))
val lemma_zero_nonempty (#a:eqtype) (l:R.lang a) (hi:option nat)
  : Lemma (not (empty (counted l 0 hi)))
val lemma_positive_empty (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat)
  : Lemma (requires 0 < lo /\ valid lo hi)
          (ensures (empty (counted l lo hi) <==> empty l))
