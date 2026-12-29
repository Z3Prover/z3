module Z3.Regex.LoopLaws

module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics

val lemma_power_congr (#a:eqtype) (l k:R.lang a) (n:nat)
  : Lemma (requires R.equiv l k)
          (ensures R.equiv (R.re_pow l n) (R.re_pow k n))
val lemma_power_product (#a:eqtype) (l:R.lang a) (m n:nat)
  : Lemma (R.equiv (R.re_pow (R.re_pow l m) n) (R.re_pow l (m * n)))
val lemma_exact_product (#a:eqtype) (l:R.lang a) (m n:nat)
  : Lemma (R.equiv (R.re_loop (R.re_loop l m m) n n)
                  (R.re_loop l (m * n) (m * n)))
val lemma_power_empty (#a:eqtype) (n:nat) (w:Q.seq a)
  : Lemma (R.mem w (R.re_pow R.re_empty n) <==> (n = 0 /\ w == []))
val lemma_loop_empty (#a:eqtype) (lo hi:nat)
  : Lemma (R.equiv (R.re_loop (R.re_empty #a) lo hi)
                  (if lo = 0 then R.re_to_re [] else R.re_empty))
