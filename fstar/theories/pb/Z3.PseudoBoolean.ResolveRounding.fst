module Z3.PseudoBoolean.ResolveRounding

module L = FStar.List.Tot
module M = FStar.Math.Lemmas

let abs (i:int) : nat = if i < 0 then -i else i

let lit (e:entry) : bool = if e.c < 0 then not e.x else e.x

let weight (e:entry) : nat = if lit e then abs e.c else 0

let rec lhs (es:list entry) : nat =
  match es with
  | [] -> 0
  | e :: tl -> weight e + lhs tl

let rec nonfalse (es:list entry) : nat =
  match es with
  | [] -> 0
  | e :: tl -> (if e.f then 0 else abs e.c) + nonfalse tl

(* `unsigned q = coeff % c; if (q != 0 && !is_false(l)) ...` *)
let rem_of (m:pos) (e:entry) : nat =
  let q = abs e.c % m in
  if q <> 0 && not e.f then q else 0

let rec qsum (m:pos) (es:list entry) : nat =
  match es with
  | [] -> 0
  | e :: tl -> rem_of m e + qsum m tl

let ceil_div (a:nat) (m:pos) : nat = (a + m - 1) / m

(* Before the fix: `m_coeffs[v] = coeff - q;` with `coeff` the magnitude. *)
let weaken_pre_entry (m:pos) (e:entry) : entry =
  let q = rem_of m e in
  if q = 0 then e else { e with c = abs e.c - q }

(* After the fix: `m_coeffs[v] = l.sign() ? -rounded : rounded;`. *)
let weaken_post_entry (m:pos) (e:entry) : entry =
  let q = rem_of m e in
  if q = 0 then e
  else let r = abs e.c - q in { e with c = if e.c < 0 then -r else r }

let weaken_pre (m:pos) (es:list entry) : list entry = L.map (weaken_pre_entry m) es

let weaken_post (m:pos) (es:list entry) : list entry = L.map (weaken_post_entry m) es

(* `divide(c)`: positive `(ci + c - 1) / c`, negative `-((-ci + c - 1) / c)`. *)
let divide_entry (m:pos) (e:entry) : entry =
  if e.c > 0 then { e with c = ceil_div e.c m }
  else if e.c < 0 then { e with c = - (ceil_div (- e.c) m) }
  else e

let divide (m:pos) (es:list entry) : list entry = L.map (divide_entry m) es

let round_pre (m:pos) (es:list entry) (k:nat{qsum m es <= k}) : list entry & nat =
  (divide m (weaken_pre m es), ceil_div (k - qsum m es) m)

let round_post (m:pos) (es:list entry) (k:nat{qsum m es <= k}) : list entry & nat =
  (divide m (weaken_post m es), ceil_div (k - qsum m es) m)

(* ----------------------------------------------------------------- *)
(* Arithmetic                                                         *)
(* ----------------------------------------------------------------- *)

let lemma_mod_le (a:nat) (m:pos) : Lemma (a % m <= a) =
  M.euclidean_division_definition a m;
  M.nat_over_pos_is_nat a m

(* m * ceil_div a m >= a *)
let lemma_ceil_div_mul (a:nat) (m:pos) : Lemma (m * ceil_div a m >= a) =
  M.euclidean_division_definition (a + m - 1) m;
  M.lemma_mod_lt (a + m - 1) m

(* m * n >= k ==> n >= ceil_div k m *)
let lemma_ceil_div_le (k:nat) (m:pos) (n:nat)
  : Lemma (requires m * n >= k) (ensures n >= ceil_div k m)
  = M.lemma_div_le (k + m - 1) (n * m + (m - 1)) m;
    M.lemma_div_plus (m - 1) n m;
    M.small_div (m - 1) m

let lemma_ceil_div_pos (a:pos) (m:pos) : Lemma (ceil_div a m >= 1) =
  M.lemma_div_le m (a + m - 1) m;
  M.cancel_mul_div 1 m

(* ----------------------------------------------------------------- *)
(* Bound stays positive                                               *)
(* ----------------------------------------------------------------- *)

let rec lemma_qsum_le_nonfalse (m:pos) (es:list entry)
  : Lemma (qsum m es <= nonfalse es)
  = match es with
    | [] -> ()
    | e :: tl -> lemma_mod_le (abs e.c) m; lemma_qsum_le_nonfalse m tl

let lemma_bound_positive (m:pos) (es:list entry) (k:nat)
  : Lemma (requires nonfalse es < k) (ensures qsum m es < k)
  = lemma_qsum_le_nonfalse m es

(* ----------------------------------------------------------------- *)
(* Post-state soundness                                               *)
(* ----------------------------------------------------------------- *)

let lemma_weaken_post_entry (m:pos) (e:entry)
  : Lemma (weight (weaken_post_entry m e) + rem_of m e >= weight e)
  = lemma_mod_le (abs e.c) m

let rec lemma_weaken_post (m:pos) (es:list entry)
  : Lemma (lhs (weaken_post m es) + qsum m es >= lhs es)
  = match es with
    | [] -> ()
    | e :: tl -> lemma_weaken_post_entry m e; lemma_weaken_post m tl

let lemma_divide_entry (m:pos) (e:entry)
  : Lemma (m * weight (divide_entry m e) >= weight e)
  = if e.c > 0 then begin lemma_ceil_div_mul e.c m; lemma_ceil_div_pos e.c m end
    else if e.c < 0 then begin lemma_ceil_div_mul (- e.c) m; lemma_ceil_div_pos (- e.c) m end

let rec lemma_divide_mul (m:pos) (es:list entry)
  : Lemma (m * lhs (divide m es) >= lhs es)
  = match es with
    | [] -> ()
    | e :: tl ->
      lemma_divide_entry m e;
      lemma_divide_mul m tl;
      M.distributivity_add_right m (weight (divide_entry m e)) (lhs (divide m tl))

let lemma_divide (m:pos) (es:list entry) (k:nat)
  : Lemma (requires lhs es >= k) (ensures lhs (divide m es) >= ceil_div k m)
  = lemma_divide_mul m es;
    lemma_ceil_div_le k m (lhs (divide m es))

let lemma_round_post_sound (m:pos) (es:list entry) (k:nat{qsum m es <= k})
  : Lemma (requires lhs es >= k)
          (ensures (let (es', k') = round_post m es k in lhs es' >= k'))
  = lemma_weaken_post m es;
    lemma_divide m (weaken_post m es) (k - qsum m es)

(* ----------------------------------------------------------------- *)
(* Pre-state                                                          *)
(* ----------------------------------------------------------------- *)

let rec lemma_pre_agrees (m:pos) (es:list entry)
  : Lemma (requires forall e. L.memP e es ==> rem_of m e = 0 \/ e.c >= 0 \/ rem_of m e = abs e.c)
          (ensures weaken_pre m es == weaken_post m es)
  = match es with
    | [] -> ()
    | _ :: tl -> lemma_pre_agrees m tl

(* ----------------------------------------------------------------- *)
(* Issue #12345                                                       *)
(* ----------------------------------------------------------------- *)

let issue_entries : list entry = [
  { c = 2;  x = true;  f = true  };  (* b2:     model true,  trail false *)
  { c = -3; x = false; f = false };  (* not b1: model true,  trail true  *)
  { c = -2; x = true;  f = true  };  (* not b3: model false, trail false *)
  { c = -1; x = false; f = true  }   (* not b0: model true,  trail false *)
]

let lemma_issue_falsified () : Lemma (nonfalse issue_entries < 6 /\ qsum 2 issue_entries <= 6) =
  assert_norm (nonfalse issue_entries = 3);
  assert_norm (qsum 2 issue_entries = 1)

let lemma_issue ()
  : Lemma (requires qsum 2 issue_entries <= 6)
          (ensures lhs issue_entries >= 6 /\
                   (let (es, k) = round_pre 2 issue_entries 6 in lhs es < k) /\
                   (let (es, k) = round_post 2 issue_entries 6 in lhs es >= k))
  = assert_norm (qsum 2 issue_entries = 1);
    assert_norm (lhs issue_entries = 6);
    assert_norm (lhs (fst (round_pre 2 issue_entries 6)) = 2);
    assert_norm (snd (round_pre 2 issue_entries 6) = 3);
    assert_norm (lhs (fst (round_post 2 issue_entries 6)) = 3);
    assert_norm (snd (round_post 2 issue_entries 6) = 3)
