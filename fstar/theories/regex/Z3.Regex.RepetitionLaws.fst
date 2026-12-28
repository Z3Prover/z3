module Z3.Regex.RepetitionLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module P = Z3.Regex.LoopLaws
module Q = Z3.Seq.Semantics
module C = FStar.Classical

let intro_counted (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat)
    (w:list a) (n:nat)
  : Lemma (requires within lo hi n /\ R.mem w (R.re_pow l n))
          (ensures R.mem w (counted l lo hi)) =
  C.exists_intro (fun n -> within lo hi n /\ R.mem w (R.re_pow l n)) n

let lemma_loop_counted (#a:eqtype) (l:R.lang a) (lo hi:nat) = ()

let unbounded_forward (#a:eqtype) (l:R.lang a) (lo:nat) (w:list a)
  : Lemma (requires R.mem w (R.re_loop_lo l lo))
          (ensures R.mem w (counted l lo None)) =
  let goal = R.mem w (counted l lo None) in
  R.elim_concat (R.re_pow l lo) (R.re_star l) w goal
    (fun x y ->
      C.exists_elim goal #nat #(fun n -> R.mem y (R.re_pow l n)) ()
        (fun n ->
          W.lemma_pow_concat_intro l lo n x y;
          intro_counted l lo None w (lo + n)))

let unbounded_backward (#a:eqtype) (l:R.lang a) (lo:nat) (w:list a)
  : Lemma (requires R.mem w (counted l lo None))
          (ensures R.mem w (R.re_loop_lo l lo)) =
  let goal = R.mem w (R.re_loop_lo l lo) in
  C.exists_elim goal #nat #(fun n -> within lo None n /\ R.mem w (R.re_pow l n)) ()
    (fun n ->
      let rest : nat = n - lo in
      W.lemma_pow_add l lo rest;
      R.elim_concat (R.re_pow l lo) (R.re_pow l rest) w goal
        (fun x y ->
          C.exists_intro (fun k -> R.mem y (R.re_pow l k)) rest;
          R.intro_concat (R.re_pow l lo) (R.re_star l) w x y))

let lemma_unbounded_counted (#a:eqtype) (l:R.lang a) (lo:nat) =
  let pointwise (w:list a)
    : Lemma (R.mem w (R.re_loop_lo l lo) <==> R.mem w (counted l lo None)) =
    if R.mem w (R.re_loop_lo l lo) then unbounded_forward l lo w
    else if R.mem w (counted l lo None) then unbounded_backward l lo w in
  C.forall_intro pointwise

let lemma_star_counted (#a:eqtype) (l:R.lang a) = ()

let lemma_body_counted (#a:eqtype) (l:R.lang a) =
  W.lemma_loop_1_1 l;
  lemma_loop_counted l 1 1

let lemma_counted_congr (#a:eqtype) (l k:R.lang a) (lo:nat) (hi:option nat) =
  let powers (n:nat) : Lemma (R.equiv (R.re_pow l n) (R.re_pow k n)) =
    P.lemma_power_congr l k n in
  C.forall_intro powers

let add_counts (lo:nat) (hi:option nat) (lower:nat) (upper:option nat) (i j:nat)
  : Lemma (requires within lo hi i /\ within lower upper j)
          (ensures within (lo + lower) (upper_sum hi upper) (i + j)) =
  match hi, upper with Some _, Some _ -> () | _, _ -> ()

let split_counts (lo:nat) (hi:option nat) (lower:nat) (upper:option nat) (n:nat)
  : Lemma (requires valid lo hi /\ valid lower upper /\
      within (lo + lower) (upper_sum hi upper) n)
    (ensures exists (p:(nat & nat)).
      within lo hi (fst p) /\ within lower upper (snd p) /\ n == fst p + snd p) =
  let i : nat =
    match hi, upper with
    | None, _ -> n - lower
    | Some _, None -> lo
    | Some bound, Some _ -> if n <= bound + lower then n - lower else bound in
  let j : nat = n - i in
  C.exists_intro
    (fun (p:(nat & nat)) ->
      within lo hi (fst p) /\ within lower upper (snd p) /\ n == fst p + snd p)
    (i, j)

let concat_forward (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (lower:nat) (upper:option nat) (w:list a)
  : Lemma (requires R.mem w (R.re_concat (counted l lo hi) (counted l lower upper)))
    (ensures R.mem w (counted l (lo + lower) (upper_sum hi upper))) =
  let goal = R.mem w (counted l (lo + lower) (upper_sum hi upper)) in
  R.elim_concat (counted l lo hi) (counted l lower upper) w goal
    (fun x y ->
      C.exists_elim goal #nat #(fun i -> within lo hi i /\ R.mem x (R.re_pow l i)) ()
        (fun i ->
          C.exists_elim goal #nat #(fun j -> within lower upper j /\ R.mem y (R.re_pow l j)) ()
            (fun j ->
              add_counts lo hi lower upper i j;
              W.lemma_pow_concat_intro l i j x y;
              intro_counted l (lo + lower) (upper_sum hi upper) w (i + j))))

let concat_backward (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (lower:nat) (upper:option nat) (w:list a)
  : Lemma (requires valid lo hi /\ valid lower upper /\
      R.mem w (counted l (lo + lower) (upper_sum hi upper)))
    (ensures R.mem w (R.re_concat (counted l lo hi) (counted l lower upper))) =
  let goal = R.mem w (R.re_concat (counted l lo hi) (counted l lower upper)) in
  C.exists_elim goal #nat
    #(fun n -> within (lo + lower) (upper_sum hi upper) n /\ R.mem w (R.re_pow l n)) ()
    (fun n ->
      split_counts lo hi lower upper n;
      C.exists_elim goal #(nat & nat)
        #(fun p -> within lo hi (fst p) /\ within lower upper (snd p) /\ n == fst p + snd p) ()
        (fun (i, j) ->
          W.lemma_pow_add l i j;
          R.elim_concat (R.re_pow l i) (R.re_pow l j) w goal
            (fun x y ->
              intro_counted l lo hi x i;
              intro_counted l lower upper y j;
              R.intro_concat (counted l lo hi) (counted l lower upper) w x y)))

let lemma_counted_concat (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (lower:nat) (upper:option nat) =
  let pointwise (w:list a)
    : Lemma (R.mem w (R.re_concat (counted l lo hi) (counted l lower upper)) <==>
        R.mem w (counted l (lo + lower) (upper_sum hi upper))) =
    if R.mem w (R.re_concat (counted l lo hi) (counted l lower upper)) then
      concat_forward l lo hi lower upper w
    else if R.mem w (counted l (lo + lower) (upper_sum hi upper)) then
      concat_backward l lo hi lower upper w in
  C.forall_intro pointwise

let rec power_unbounded (#a:eqtype) (l:R.lang a) (lower:nat) (n:pos)
  : Lemma (R.equiv (R.re_pow (R.re_loop_lo l lower) n)
      (counted l (lower * n) None)) (decreases n) =
  lemma_unbounded_counted l lower;
  if n = 1 then R.lemma_concat_unit_r (R.re_loop_lo l lower)
  else (
    power_unbounded l lower (n - 1);
    W.lemma_concat_congr (R.re_loop_lo l lower)
      (R.re_pow (R.re_loop_lo l lower) (n - 1))
      (counted l lower None) (counted l (lower * (n - 1)) None);
    lemma_counted_concat l lower None (lower * (n - 1)) None)

let lemma_plus_unbounded (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_plus l) (R.re_loop_lo l 1)) =
  R.lemma_plus_is_concat_star l;
  R.lemma_concat_unit_r l

let bounded_unbounded (#a:eqtype) (l:R.lang a) (lower:nat) (lo hi:nat)
  : Lemma (requires 0 < lo /\ lo <= hi)
    (ensures R.equiv (R.re_loop (R.re_loop_lo l lower) lo hi)
      (counted l (lower * lo) None)) =
  let pointwise (w:list a)
    : Lemma (R.mem w (R.re_loop (R.re_loop_lo l lower) lo hi) <==>
        R.mem w (counted l (lower * lo) None)) =
    let goal = R.mem w (counted l (lower * lo) None) in
    if R.mem w (R.re_loop (R.re_loop_lo l lower) lo hi) then
      C.exists_elim goal #(n:nat{lo <= n /\ n <= hi})
        #(fun n -> R.mem w (R.re_pow (R.re_loop_lo l lower) n)) ()
        (fun n ->
          power_unbounded l lower n;
          C.exists_elim goal #nat
            #(fun k -> within (lower * n) None k /\ R.mem w (R.re_pow l k)) ()
            (fun k -> intro_counted l (lower * lo) None w k))
    else if goal then (
      power_unbounded l lower lo;
      C.exists_intro
        (fun (n:nat{lo <= n /\ n <= hi}) ->
          R.mem w (R.re_pow (R.re_loop_lo l lower) n)) lo) in
  C.forall_intro pointwise

let lemma_bounded_plus (#a:eqtype) (l:R.lang a) (lo hi:nat) =
  lemma_plus_unbounded l;
  let powers (n:nat) : Lemma (R.equiv (R.re_pow (R.re_plus l) n)
      (R.re_pow (R.re_loop_lo l 1) n)) =
    P.lemma_power_congr (R.re_plus l) (R.re_loop_lo l 1) n in
  C.forall_intro powers;
  bounded_unbounded l 1 lo hi;
  lemma_unbounded_counted l lo

let lemma_nested_unbounded (#a:eqtype) (l:R.lang a) (inner outer:nat) =
  lemma_unbounded_counted (R.re_loop_lo l inner) outer;
  lemma_unbounded_counted l (inner * outer);
  let pointwise (w:list a)
    : Lemma (R.mem w (counted (R.re_loop_lo l inner) outer None) <==>
        R.mem w (counted l (inner * outer) None)) =
    let goal = R.mem w (counted l (inner * outer) None) in
    if R.mem w (counted (R.re_loop_lo l inner) outer None) then
      C.exists_elim goal #nat
        #(fun n -> within outer None n /\ R.mem w (R.re_pow (R.re_loop_lo l inner) n)) ()
        (fun n ->
          power_unbounded l inner n;
          C.exists_elim goal #nat
            #(fun k -> within (inner * n) None k /\ R.mem w (R.re_pow l k)) ()
            (fun k -> intro_counted l (inner * outer) None w k))
    else if goal then (
      power_unbounded l inner outer;
      intro_counted (R.re_loop_lo l inner) outer None w outer) in
  C.forall_intro pointwise

let lemma_zero_nonempty (#a:eqtype) (l:R.lang a) (hi:option nat) =
  intro_counted l 0 hi [] 0;
  assert (R.mem [] (counted l 0 hi))

let rec power_has_word (#a:eqtype) (l:R.lang a) (n:nat) (w:list a)
  : Lemma (requires R.mem w l)
    (ensures exists (v:list a). R.mem v (R.re_pow l n)) (decreases n) =
  if n = 0 then C.exists_intro (fun v -> R.mem v (R.re_pow l n)) []
  else (
    power_has_word l (n - 1) w;
    C.exists_elim (exists (v:list a). R.mem v (R.re_pow l n)) #(list a)
      #(fun v -> R.mem v (R.re_pow l (n - 1))) ()
      (fun v ->
        R.intro_concat l (R.re_pow l (n - 1)) (Q.concat w v) w v;
        C.exists_intro (fun u -> R.mem u (R.re_pow l n)) (Q.concat w v)))

let lemma_positive_empty (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat) =
  if empty (counted l lo hi) then (
    let pointwise (w:list a) : Lemma (R.mem w l <==> R.mem w R.re_empty) =
      if R.mem w l then (
        power_has_word l lo w;
        C.exists_elim False #(list a) #(fun v -> R.mem v (R.re_pow l lo)) ()
          (fun v -> intro_counted l lo hi v lo)) in
    C.forall_intro pointwise)
  else if empty l then (
    let pointwise (w:list a)
      : Lemma (R.mem w (counted l lo hi) <==> R.mem w R.re_empty) =
      if R.mem w (counted l lo hi) then
        C.exists_elim False #nat #(fun n -> within lo hi n /\ R.mem w (R.re_pow l n)) ()
          (fun n ->
            P.lemma_power_congr l R.re_empty n;
            P.lemma_power_empty n w) in
    C.forall_intro pointwise)
