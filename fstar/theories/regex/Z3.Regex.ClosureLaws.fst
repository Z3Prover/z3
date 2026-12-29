module Z3.Regex.ClosureLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module Q = Z3.Seq.Semantics
module C = FStar.Classical

let lemma_star_congr (#a:eqtype) (l k:R.lang a) =
  let forward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_star l)) (ensures R.mem w (R.re_star k)) =
    W.lemma_star_mono l k w
  in
  let backward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_star k)) (ensures R.mem w (R.re_star l)) =
    W.lemma_star_mono k l w
  in
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_star l) <==> R.mem w (R.re_star k)) =
    C.move_requires forward w;
    C.move_requires backward w
  in C.forall_intro proof

let lemma_star_union_plus (#a:eqtype) (l k:R.lang a) =
  let upper (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_union (R.re_plus l) k))
            (ensures R.mem w (R.re_union (R.re_star l) k)) =
    C.move_requires (W.lemma_plus_subset_star l) w
  in
  let lower (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_union l k))
            (ensures R.mem w (R.re_union (R.re_plus l) k)) =
    C.move_requires (W.lemma_l_subset_plus l) w
  in
  C.forall_intro (fun w -> C.move_requires upper w);
  C.forall_intro (fun w -> C.move_requires lower w);
  W.lemma_re_star_union_star_absorb l k;
  let forward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_star (R.re_union (R.re_plus l) k)))
            (ensures R.mem w (R.re_star (R.re_union l k))) =
    W.lemma_star_mono (R.re_union (R.re_plus l) k) (R.re_union (R.re_star l) k) w
  in
  let backward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_star (R.re_union l k)))
            (ensures R.mem w (R.re_star (R.re_union (R.re_plus l) k))) =
    W.lemma_star_mono (R.re_union l k) (R.re_union (R.re_plus l) k) w
  in
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_star (R.re_union (R.re_plus l) k)) <==>
             R.mem w (R.re_star (R.re_union l k))) =
    C.move_requires forward w;
    C.move_requires backward w
  in C.forall_intro proof

let lemma_full_prefix (#a:eqtype) (l:R.lang a) (prefix w:Q.seq a)
  : Lemma (requires R.mem w (R.re_concat R.re_full l))
          (ensures R.mem (Q.concat prefix w) (R.re_concat R.re_full l)) =
  R.elim_concat R.re_full l w
    (R.mem (Q.concat prefix w) (R.re_concat R.re_full l))
    (fun first last ->
      R.lemma_concat_assoc prefix first last;
      R.intro_concat R.re_full l (Q.concat prefix w) (Q.concat prefix first) last)

let rec lemma_power_full_prefix (#a:eqtype) (l:R.lang a) (n:nat{n > 0}) (w:Q.seq a)
  : Lemma (requires R.mem w (R.re_pow (R.re_concat R.re_full l) n))
          (ensures R.mem w (R.re_concat R.re_full l)) (decreases n) =
  let k = R.re_concat R.re_full l in
  R.elim_concat k (R.re_pow k (n - 1)) w (R.mem w k)
    (fun first last ->
      if n = 1 then R.lemma_concat_empty_r first
      else (
        lemma_power_full_prefix l (n - 1) last;
        lemma_full_prefix l first last))

let lemma_star_full_prefix (#a:eqtype) (l:R.lang a) =
  let k = R.re_concat R.re_full l in
  let goal = R.re_union (R.re_to_re []) k in
  let forward (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_star k)) (ensures R.mem w goal) =
    C.exists_elim (R.mem w goal) #nat #(fun n -> R.mem w (R.re_pow k n)) ()
      (fun n -> if n = 0 then () else lemma_power_full_prefix l n w)
  in
  let backward (w:Q.seq a)
    : Lemma (requires R.mem w goal) (ensures R.mem w (R.re_star k)) =
    if w = [] then C.exists_intro (fun n -> R.mem w (R.re_pow k n)) 0
    else (
      W.lemma_l_subset_plus k w;
      W.lemma_plus_subset_star k w)
  in
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_star k) <==> R.mem w goal) =
    C.move_requires forward w;
    C.move_requires backward w
  in C.forall_intro proof
