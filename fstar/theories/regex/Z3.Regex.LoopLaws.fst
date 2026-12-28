module Z3.Regex.LoopLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module Q = Z3.Seq.Semantics
module C = FStar.Classical

let rec lemma_power_congr (#a:eqtype) (l k:R.lang a) (n:nat)
  : Lemma (requires R.equiv l k)
          (ensures R.equiv (R.re_pow l n) (R.re_pow k n)) (decreases n) =
  if n > 0 then (
    lemma_power_congr l k (n - 1);
    W.lemma_concat_congr l (R.re_pow l (n - 1)) k (R.re_pow k (n - 1)))

let rec lemma_power_product (#a:eqtype) (l:R.lang a) (m n:nat)
  : Lemma (R.equiv (R.re_pow (R.re_pow l m) n) (R.re_pow l (m * n))) (decreases n) =
  if n > 0 then (
    lemma_power_product l m (n - 1);
    W.lemma_concat_congr (R.re_pow l m) (R.re_pow (R.re_pow l m) (n - 1))
      (R.re_pow l m) (R.re_pow l (m * (n - 1)));
    W.lemma_pow_add l m (m * (n - 1)))

let lemma_exact_product l m n =
  R.lemma_loop_exact (R.re_loop l m m) n;
  R.lemma_loop_exact l m;
  lemma_power_congr (R.re_loop l m m) (R.re_pow l m) n;
  lemma_power_product l m n;
  R.lemma_loop_exact l (m * n)

let lemma_power_empty (#a:eqtype) (n:nat) (w:Q.seq a) = ()

let lemma_loop_empty (#a:eqtype) (lo hi:nat) =
  let forward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_loop R.re_empty lo hi))
            (ensures R.mem w (if lo = 0 then R.re_to_re [] else R.re_empty)) =
    C.exists_elim (R.mem w (if lo = 0 then R.re_to_re [] else R.re_empty))
      #(n:nat{lo <= n /\ n <= hi}) #(fun n -> R.mem w (R.re_pow R.re_empty n)) ()
      (fun n -> lemma_power_empty n w)
  in
  let backward (w:Q.seq a)
    : Lemma (requires R.mem w (if lo = 0 then R.re_to_re [] else R.re_empty))
            (ensures R.mem w (R.re_loop R.re_empty lo hi)) =
    lemma_power_empty 0 w;
    C.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) -> R.mem w (R.re_pow R.re_empty n)) 0
  in
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_loop R.re_empty lo hi) <==>
             R.mem w (if lo = 0 then R.re_to_re [] else R.re_empty)) =
    C.move_requires forward w;
    C.move_requires backward w
  in C.forall_intro proof
