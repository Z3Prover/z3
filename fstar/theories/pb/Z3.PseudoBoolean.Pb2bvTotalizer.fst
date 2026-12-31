module Z3.PseudoBoolean.Pb2bvTotalizer

open FStar.List.Tot

(* ----------------------------------------------------------------- *)
(* Pseudo-Boolean terms                                                *)
(* ----------------------------------------------------------------- *)

let lit_val (l:lit) : nat = if l.value then l.coeff else 0

let rec lsum (ls:list lit) : nat =
  match ls with
  | [] -> 0
  | l :: tl -> lit_val l + lsum tl

let rec csum (ls:list lit) : nat =
  match ls with
  | [] -> 0
  | l :: tl -> l.coeff + csum tl

let rec has_true (ls:list lit) : bool =
  match ls with
  | [] -> false
  | l :: tl -> l.value || has_true tl

let rec neg_all (ls:list lit) : Tot (r:list lit{length r = length ls}) =
  match ls with
  | [] -> []
  | l :: tl -> { l with value = not l.value } :: neg_all tl

let rec lemma_lsum_le_csum (ls:list lit)
  : Lemma (lsum ls <= csum ls)
  = match ls with [] -> () | _ :: tl -> lemma_lsum_le_csum tl

let rec lemma_neg_all (ls:list lit)
  : Lemma (csum (neg_all ls) = csum ls /\ lsum (neg_all ls) = csum ls - lsum ls)
  = match ls with
    | [] -> ()
    | _ :: tl -> lemma_neg_all tl; lemma_lsum_le_csum tl

let rec lemma_no_true_sum (ls:list lit)
  : Lemma (not (has_true ls) ==> lsum ls = 0)
  = match ls with [] -> () | _ :: tl -> lemma_no_true_sum tl

let rec lemma_append (a b:list lit)
  : Lemma (lsum (a @ b) = lsum a + lsum b /\ has_true (a @ b) = (has_true a || has_true b))
  = match a with [] -> () | _ :: tl -> lemma_append tl b

(* ----------------------------------------------------------------- *)
(* Totalizer: tot_adder and bounded_addition                           *)
(* ----------------------------------------------------------------- *)

let min_nat (a b:nat) : nat = if a <= b then a else b

let leaf (k:nat) (l:lit) : node = [(min_nat l.coeff k, l.value)]

/// j = 0 in tot_adder: the left operand alone.
let rec lefts (k:nat) (l:node) : list entry =
  match l with
  | [] -> []
  | (a, la) :: tl -> (min_nat a k, la, true) :: lefts k tl

/// One row (fixed left output) of tot_adder's i, j >= 1 pairs.
let rec row (k:nat) (a:nat) (la:bool) (r:node) : list entry =
  match r with
  | [] -> []
  | (b, rb) :: tl -> (min_nat (a + b) k, la && rb, not (a >= k || b >= k)) :: row k a la tl

let rec grid (k:nat) (l r:node) : list entry =
  match l with
  | [] -> []
  | (a, la) :: tl -> row k a la r @ grid k tl r

let entries (k:nat) (l r:node) : list entry =
  lefts k l @ lefts k r @ grid k l r

let rec levels (es:list entry) : list nat =
  match es with
  | [] -> []
  | (s, _, _) :: tl -> s :: levels tl

let rec or_at (s:nat) (es:list entry) : bool =
  match es with
  | [] -> false
  | (t, v, u) :: tl -> (t = s && v && u) || or_at s tl

let rec dedup (l:list nat) : list nat =
  match l with
  | [] -> []
  | x :: tl -> let d = dedup tl in if mem x d then d else x :: d

let rec outs (ss:list nat) (es:list entry) : node =
  match ss with
  | [] -> []
  | s :: tl -> (s, or_at s es) :: outs tl es

let tot_adder (k:nat) (l r:node) : node =
  let es = entries k l r in
  outs (dedup (levels es)) es

let rec round (k:nat) (ns:list node) : list node =
  match ns with
  | a :: b :: tl -> tot_adder k a b :: round k tl
  | _ -> ns

let rec lemma_round_length (k:nat) (ns:list node)
  : Lemma (ensures length (round k ns) <= length ns /\
                   (length ns >= 2 ==> length (round k ns) < length ns) /\
                   (Cons? ns ==> Cons? (round k ns)))
          (decreases length ns)
  = match ns with
    | _ :: _ :: tl -> lemma_round_length k tl
    | _ -> ()

let rec reduce (k:nat) (ns:list node{Cons? ns}) : Tot node (decreases length ns) =
  match ns with
  | [n] -> n
  | _ -> lemma_round_length k ns; reduce k (round k ns)

let rec level_val (k:nat) (n:node) : option bool =
  match n with
  | [] -> None
  | (s, v) :: tl -> if s = k then Some v else level_val k tl

let bounded_addition (k:nat) (ls:list lit{Cons? ls}) : bool =
  match level_val k (reduce k (map (leaf k) ls)) with
  | Some v -> v
  | None -> false

(* ----------------------------------------------------------------- *)
(* Membership lemmas                                                   *)
(* ----------------------------------------------------------------- *)

let rec lemma_mem_append (#a:eqtype) (x:a) (l1 l2:list a)
  : Lemma (mem x (l1 @ l2) = (mem x l1 || mem x l2))
  = match l1 with [] -> () | _ :: tl -> lemma_mem_append x tl l2

let rec lemma_mem_dedup (x:nat) (l:list nat)
  : Lemma (mem x (dedup l) = mem x l)
  = match l with [] -> () | _ :: tl -> lemma_mem_dedup x tl

let rec lemma_dedup_distinct (l:list nat)
  : Lemma (noRepeats (dedup l))
  = match l with
    | [] -> ()
    | x :: tl -> lemma_dedup_distinct tl

let rec lemma_mem_outs (s:nat) (v:bool) (ss:list nat) (es:list entry)
  : Lemma (mem (s, v) (outs ss es) <==> (mem s ss /\ v = or_at s es))
  = match ss with [] -> () | _ :: tl -> lemma_mem_outs s v tl es

let rec lemma_outs_levels (ss:list nat) (es:list entry)
  : Lemma (map fst (outs ss es) == ss)
  = match ss with [] -> () | _ :: tl -> lemma_outs_levels tl es

let rec lemma_or_at (s:nat) (es:list entry)
  : Lemma (or_at s es <==> mem (s, true, true) es)
  = match es with [] -> () | _ :: tl -> lemma_or_at s tl

let rec lemma_mem_levels (s:nat) (v u:bool) (es:list entry)
  : Lemma (mem (s, v, u) es ==> mem s (levels es))
  = match es with [] -> () | _ :: tl -> lemma_mem_levels s v u tl

let rec lemma_levels_le (k:nat) (es:list entry)
  : Lemma (requires forall s v u. mem (s, v, u) es ==> s <= k)
          (ensures forall s. mem s (levels es) ==> s <= k)
  = match es with [] -> () | _ :: tl -> lemma_levels_le k tl

let rec lemma_lefts (k:nat) (l:node) (s:nat) (v u:bool)
  : Lemma (mem (s, v, u) (lefts k l) <==> (exists a. mem (a, v) l /\ s = min_nat a k /\ u = true))
  = match l with [] -> () | _ :: tl -> lemma_lefts k tl s v u

let rec lemma_row (k a:nat) (la:bool) (r:node) (s:nat) (v u:bool)
  : Lemma (mem (s, v, u) (row k a la r) <==>
           (exists b rb. mem (b, rb) r /\ s = min_nat (a + b) k /\ v = (la && rb) /\
                         u = not (a >= k || b >= k)))
  = match r with [] -> () | _ :: tl -> lemma_row k a la tl s v u

let rec lemma_grid (k:nat) (l r:node) (s:nat) (v u:bool)
  : Lemma (mem (s, v, u) (grid k l r) <==>
           (exists a la b rb. mem (a, la) l /\ mem (b, rb) r /\ s = min_nat (a + b) k /\
                              v = (la && rb) /\ u = not (a >= k || b >= k)))
  = match l with
    | [] -> ()
    | (a, la) :: tl ->
      lemma_mem_append (s, v, u) (row k a la r) (grid k tl r);
      lemma_row k a la r s v u;
      lemma_grid k tl r s v u

let lemma_entries (k:nat) (l r:node) (s:nat) (v u:bool)
  : Lemma (mem (s, v, u) (entries k l r) <==>
           (mem (s, v, u) (lefts k l) \/ mem (s, v, u) (lefts k r) \/ mem (s, v, u) (grid k l r)))
  = lemma_mem_append (s, v, u) (lefts k l) (lefts k r @ grid k l r);
    lemma_mem_append (s, v, u) (lefts k r) (grid k l r)

(* ----------------------------------------------------------------- *)
(* Totalizer invariant                                                 *)
(* ----------------------------------------------------------------- *)

/// A node built from the leaves `ls`:
/// - every level is at most k;
/// - an output that is true certifies a true leaf and a capped sum of
///   at least its level;
/// - when some leaf is true, the output at the capped sum is true;
/// - levels are distinct; nonempty leaves give a nonempty node.
let inv (k:nat) (n:node) (ls:list lit) : prop =
  (forall s v. mem (s, v) n ==> s <= k) /\
  (forall s. mem (s, true) n ==> s <= min_nat (lsum ls) k /\ has_true ls) /\
  (has_true ls ==> mem (min_nat (lsum ls) k, true) n) /\
  noRepeats (map fst n) /\
  (Cons? ls ==> Cons? n)

let lemma_leaf_inv (k:nat) (l:lit)
  : Lemma (inv k (leaf k l) [l])
  = ()

#push-options "--z3rlimit 40 --fuel 1 --ifuel 1"
let lemma_tot_adder_inv (k:nat) (l r:node) (ll lr:list lit)
  : Lemma (requires inv k l ll /\ inv k r lr)
          (ensures inv k (tot_adder k l r) (ll @ lr))
  = let es = entries k l r in
    let ss = dedup (levels es) in
    let n = tot_adder k l r in
    lemma_append ll lr;
    let aux_entry (s:nat) (v u:bool)
      : Lemma (mem (s, v, u) es ==>
               s <= k /\ (v && u ==> s <= min_nat (lsum (ll @ lr)) k /\ has_true (ll @ lr)))
      = lemma_entries k l r s v u;
        lemma_lefts k l s v u;
        lemma_lefts k r s v u;
        lemma_grid k l r s v u
    in
    FStar.Classical.forall_intro_3 aux_entry;
    lemma_levels_le k es;
    let aux_out (s:nat) (v:bool)
      : Lemma (mem (s, v) n ==> s <= k /\ (v ==> s <= min_nat (lsum (ll @ lr)) k /\ has_true (ll @ lr)))
      = lemma_mem_outs s v ss es;
        lemma_mem_dedup s (levels es);
        lemma_or_at s es;
        aux_entry s true true
    in
    FStar.Classical.forall_intro_2 aux_out;
    (* the output at the capped sum *)
    let t = min_nat (lsum (ll @ lr)) k in
    let produce (a:nat) (b:nat)
      : Lemma (requires mem (t, true, true) es)
              (ensures mem (t, true) n)
      = lemma_mem_levels t true true es;
        lemma_mem_dedup t (levels es);
        lemma_or_at t es;
        lemma_mem_outs t true ss es
    in
    if has_true ll || has_true lr then begin
      lemma_no_true_sum ll;
      lemma_no_true_sum lr;
      let tl = min_nat (lsum ll) k in
      let tr = min_nat (lsum lr) k in
      if has_true ll && (tl = k || not (has_true lr)) then begin
        lemma_lefts k l t true true;
        lemma_entries k l r t true true;
        produce 0 0
      end
      else if has_true lr && (tr = k || not (has_true ll)) then begin
        lemma_lefts k r t true true;
        lemma_entries k l r t true true;
        produce 0 0
      end
      else begin
        lemma_grid k l r t true true;
        lemma_entries k l r t true true;
        produce 0 0
      end
    end;
    lemma_dedup_distinct (levels es);
    lemma_outs_levels ss es;
    if Cons? (ll @ lr) then begin
      match l, r with
      | (a, la) :: _, _ ->
        lemma_lefts k l (min_nat a k) la true;
        lemma_entries k l r (min_nat a k) la true;
        lemma_mem_levels (min_nat a k) la true es;
        lemma_mem_dedup (min_nat a k) (levels es)
      | _, (b, rb) :: _ ->
        lemma_lefts k r (min_nat b k) rb true;
        lemma_entries k l r (min_nat b k) rb true;
        lemma_mem_levels (min_nat b k) rb true es;
        lemma_mem_dedup (min_nat b k) (levels es)
      | _ -> ()
    end
#pop-options

(* Lists of nodes paired with the leaves they were built from. *)

let rec flatten (ps:list (list lit)) : list lit =
  match ps with
  | [] -> []
  | p :: tl -> p @ flatten tl

let rec inv_list (k:nat) (ns:list node) (ps:list (list lit)) : prop =
  match ns, ps with
  | [], [] -> True
  | n :: ntl, p :: ptl -> inv k n p /\ inv_list k ntl ptl
  | _ -> False

let rec round_ps (ps:list (list lit)) : list (list lit) =
  match ps with
  | a :: b :: tl -> (a @ b) :: round_ps tl
  | _ -> ps

let rec lemma_round_inv (k:nat) (ns:list node) (ps:list (list lit))
  : Lemma (requires inv_list k ns ps)
          (ensures inv_list k (round k ns) (round_ps ps) /\ flatten (round_ps ps) == flatten ps)
          (decreases length ns)
  = match ns, ps with
    | a :: b :: ntl, pa :: pb :: ptl ->
      lemma_tot_adder_inv k a b pa pb;
      lemma_round_inv k ntl ptl;
      append_assoc pa pb (flatten ptl)
    | _ -> ()

let rec lemma_reduce_inv (k:nat) (ns:list node{Cons? ns}) (ps:list (list lit))
  : Lemma (requires inv_list k ns ps)
          (ensures inv k (reduce k ns) (flatten ps))
          (decreases length ns)
  = match ns, ps with
    | [n], [p] -> append_l_nil p
    | _ ->
      lemma_round_length k ns;
      lemma_round_inv k ns ps;
      lemma_reduce_inv k (round k ns) (round_ps ps)

let rec lemma_leaves_inv (k:nat) (ls:list lit)
  : Lemma (inv_list k (map (leaf k) ls) (map (fun l -> [l]) ls) /\
           flatten (map (fun l -> [l]) ls) == ls)
  = match ls with
    | [] -> ()
    | l :: tl -> lemma_leaf_inv k l; lemma_leaves_inv k tl

let rec lemma_level_val (k:nat) (v:bool) (n:node)
  : Lemma (requires noRepeats (map fst n))
          (ensures level_val k n = Some v <==> mem (k, v) n)
  = match n with
    | [] -> ()
    | (s, w) :: tl ->
      lemma_level_val k v tl;
      if s = k then begin
        let aux (x:bool) : Lemma (mem (k, x) tl ==> mem k (map fst tl)) =
          FStar.List.Tot.Properties.mem_memP (k, x) tl;
          FStar.List.Tot.Properties.memP_map_intro fst (k, x) tl;
          FStar.List.Tot.Properties.mem_memP k (map fst tl)
        in
        aux v
      end

let lemma_bounded_addition (k:nat) (ls:list lit{Cons? ls})
  : Lemma ((k >= 1 ==> (bounded_addition k ls <==> lsum ls >= k)) /\
           (k = 0 ==> bounded_addition k ls = has_true ls))
  = let ns = map (leaf k) ls in
    let ps = map (fun l -> [l]) ls in
    lemma_leaves_inv k ls;
    lemma_reduce_inv k ns ps;
    let n = reduce k ns in
    lemma_level_val k true n;
    lemma_level_val k false n;
    lemma_no_true_sum ls

(* ----------------------------------------------------------------- *)
(* mk_le_tot / mk_ge_tot dispatch                                      *)
(* ----------------------------------------------------------------- *)

let is_unsigned (r:int) : bool = 0 <= r && r < 4294967296

let measure (r:int) : nat = if is_unsigned r then r + 1 else 0

let rec le_tot_pre (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Tot (option bool) (decreases measure kk)
  = if not (is_unsigned kk) then None
    else
      let bound = csum ls - kk in
      if gu bound < kk then ge_tot_pre gu (neg_all ls) bound
      else if kk > 20 then None
      else Some (not (bounded_addition (kk + 1) ls))

and ge_tot_pre (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Tot (option bool) (decreases measure kk)
  = if not (is_unsigned kk) then None
    else
      let bound = csum ls - kk in
      if gu bound < kk then le_tot_pre gu (neg_all ls) bound
      else if kk > 20 then None
      else Some (bounded_addition kk ls)

let rec le_tot_post (ls:list lit{Cons? ls}) (kk:int)
  : Tot (option bool) (decreases measure kk)
  = if not (is_unsigned kk) then None
    else
      let bound = csum ls - kk in
      if bound <= 0 then Some true
      else if bound < kk then ge_tot_post (neg_all ls) bound
      else if kk > 20 then None
      else Some (not (bounded_addition (kk + 1) ls))

and ge_tot_post (ls:list lit{Cons? ls}) (kk:int)
  : Tot (option bool) (decreases measure kk)
  = if not (is_unsigned kk) then None
    else
      let bound = csum ls - kk in
      if bound < 0 then Some false
      else if bound < kk then le_tot_post (neg_all ls) bound
      else if kk > 20 then None
      else Some (bounded_addition kk ls)

(* ----------------------------------------------------------------- *)
(* Post-state: the fixed dispatch is correct                           *)
(* ----------------------------------------------------------------- *)

let lemma_post_ge_direct (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0 /\ csum ls - kk >= kk)
          (ensures (match ge_tot_post ls kk with
                    | Some b -> b <==> lsum ls >= kk
                    | None -> True))
  = if is_unsigned kk && kk <= 20 then lemma_bounded_addition kk ls

let lemma_post_le_direct (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires csum ls - kk >= kk /\ csum ls - kk > 0)
          (ensures (match le_tot_post ls kk with
                    | Some b -> b <==> lsum ls <= kk
                    | None -> True))
  = if is_unsigned kk && kk <= 20 then lemma_bounded_addition (kk + 1) ls

#push-options "--z3rlimit 20"
let lemma_post_le (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (match le_tot_post ls kk with
           | Some b -> b <==> lsum ls <= kk
           | None -> True)
  = lemma_lsum_le_csum ls;
    lemma_neg_all ls;
    let bound = csum ls - kk in
    if is_unsigned kk && bound > 0 then begin
      if bound < kk then lemma_post_ge_direct (neg_all ls) bound
      else lemma_post_le_direct ls kk
    end

let lemma_post_ge (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0)
          (ensures (match ge_tot_post ls kk with
                    | Some b -> b <==> lsum ls >= kk
                    | None -> True))
  = lemma_lsum_le_csum ls;
    lemma_neg_all ls;
    let bound = csum ls - kk in
    if is_unsigned kk && bound >= 0 then begin
      if bound < kk then begin
        if bound = 0 then begin
          if is_unsigned bound then lemma_bounded_addition 1 (neg_all ls)
        end
        else lemma_post_le_direct (neg_all ls) bound
      end
      else lemma_post_ge_direct ls kk
    end
#pop-options

(* ----------------------------------------------------------------- *)
(* Pre-state                                                            *)
(* ----------------------------------------------------------------- *)

#push-options "--z3rlimit 20"
let lemma_pre_ge (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0)
          (ensures (match ge_tot_pre gu ls kk with
                    | Some b -> b <==> lsum ls >= kk
                    | None -> True))
  = lemma_lsum_le_csum ls;
    lemma_neg_all ls;
    let bound = csum ls - kk in
    if is_unsigned kk then begin
      if gu bound < kk then begin
        if is_unsigned bound then begin
          (* the dual at-most constraint never flips back: its bound is kk >= bound *)
          if bound <= 20 then lemma_bounded_addition (bound + 1) (neg_all ls)
        end
      end
      else if kk <= 20 then lemma_bounded_addition kk ls
    end

let lemma_pre_le_not_tight (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires csum ls <> kk)
          (ensures (match le_tot_pre gu ls kk with
                    | Some b -> b <==> lsum ls <= kk
                    | None -> True))
  = lemma_lsum_le_csum ls;
    lemma_neg_all ls;
    let bound = csum ls - kk in
    if is_unsigned kk then begin
      if gu bound < kk then begin
        if is_unsigned bound then begin
          (* bound > 0, so the dual at-least constraint is the exact complement *)
          if bound <= 20 then lemma_bounded_addition bound (neg_all ls)
        end
      end
      else if kk <= 20 then lemma_bounded_addition (kk + 1) ls
    end

let lemma_pre_le_tight (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0 /\ csum ls = kk /\ is_unsigned kk)
          (ensures le_tot_pre gu ls kk == Some (has_true (neg_all ls)))
  = lemma_neg_all ls;
    lemma_bounded_addition 0 (neg_all ls)
#pop-options

let rec lemma_all_true_neg (ls:list lit)
  : Lemma (requires forall l. memP l ls ==> l.value)
          (ensures not (has_true (neg_all ls)) /\ lsum ls = csum ls)
  = match ls with [] -> () | _ :: tl -> lemma_all_true_neg tl

let lemma_pre_le_wrong (gu:get_unsigned_t) (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires kk > 0 /\ csum ls = kk /\ is_unsigned kk /\ (forall l. memP l ls ==> l.value))
          (ensures le_tot_pre gu ls kk == Some false /\ lsum ls <= kk)
  = lemma_all_true_neg ls;
    lemma_pre_le_tight gu ls kk

(* ----------------------------------------------------------------- *)
(* Issue #12483 and the PR's regression inputs                          *)
(* ----------------------------------------------------------------- *)

let issue_lits : l:list lit{Cons? l} = [{ coeff = 1; value = true }; { coeff = 2; value = true }]

let lemma_issue_pre (gu:get_unsigned_t)
  : Lemma (le_tot_pre gu issue_lits 3 == Some false /\ lsum issue_lits = 3)
  = lemma_pre_le_wrong gu issue_lits 3

let lemma_issue_post ()
  : Lemma (le_tot_post issue_lits 3 == Some true /\ ge_tot_post issue_lits 4 == Some false /\
           ge_tot_post issue_lits 3 == Some true)
  = lemma_post_ge issue_lits 3;
    assert_norm (csum issue_lits = 3)

(* The fixed dispatch decides the bounds at or beyond the coefficient sum itself. *)
let lemma_post_le_at_sum (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires is_unsigned kk /\ csum ls <= kk)
          (ensures le_tot_post ls kk == Some true /\ lsum ls <= kk)
  = lemma_lsum_le_csum ls

let lemma_post_ge_above_sum (ls:list lit{Cons? ls}) (kk:int)
  : Lemma (requires is_unsigned kk /\ csum ls < kk)
          (ensures ge_tot_post ls kk == Some false /\ ~(lsum ls >= kk))
  = lemma_lsum_le_csum ls

(* A get_unsigned behaviour that maps every out-of-range value to 0. *)
let gu_zero (b:int) : n:nat{0 <= b /\ b < 4294967296 ==> n = b} =
  if 0 <= b && b < 4294967296 then b else 0

let one_true : l:list lit{Cons? l} = [{ coeff = 1; value = true }]

(* With bound = 1 - 2 = -1 and get_unsigned(-1) = 0, the old mk_le_tot recurses into
   mk_ge_tot with a negative bound, whose is_unsigned guard declines. *)
let lemma_pre_le_negative_bound_declines ()
  : Lemma (le_tot_pre gu_zero one_true 2 == None /\ lsum one_true <= 2 /\
           le_tot_post one_true 2 == Some true)
  = assert_norm (csum one_true = 1);
    assert_norm (lsum one_true = 1);
    assert_norm (le_tot_pre gu_zero one_true 2 == None)

(* The k = 0 at-least case of mk_ge_tot stays wrong after the fix, but is unreachable. *)
let lemma_post_ge_zero (ls:list lit{Cons? ls})
  : Lemma (requires not (has_true ls))
          (ensures ge_tot_post ls 0 == Some false)
  = lemma_bounded_addition 0 ls
