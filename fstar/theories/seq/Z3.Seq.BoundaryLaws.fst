module Z3.Seq.BoundaryLaws

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites

let lemma_length_zero (#a:eqtype) (s:list a)
  : Lemma ((Q.len s = 0) == (s = [])) =
  match s with [] -> () | _ :: _ -> ()

let lemma_extract_representation (#a:eqtype) (s:list a) (i n:nat)
  : Lemma (Q.extract s i n == Q.take (Q.drop s i) n) =
  W.lemma_extract_nat_eq_take_drop s i n;
  if n = 0 then W.lemma_extract_nat_zero_len s i

let rec lemma_suffix (#a:eqtype) (s:list a) (i:nat)
  : Lemma (Q.extract s i (Q.len s - i) == Q.drop s i)
          (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i = 0 then W.lemma_extract_full s
    else lemma_suffix rest (i - 1)

let lemma_suffix_suffix (#a:eqtype) (s:list a) (p i:nat)
  : Lemma (Q.extract (Q.extract s p (Q.len s - p)) i
             (Q.len (Q.extract s p (Q.len s - p)) - i) ==
           Q.extract s (p + i) ((Q.len s - p) - i)) =
  lemma_suffix s p;
  lemma_suffix (Q.extract s p (Q.len s - p)) i;
  W.lemma_drop_drop s p i;
  lemma_suffix s (p + i)

let lemma_prefix_prefix (#a:eqtype) (s:list a) (k j:nat)
  : Lemma (Q.extract (Q.extract s 0 (Q.len s - k)) 0
             (Q.len (Q.extract s 0 (Q.len s - k)) - j) ==
           Q.extract s 0 ((Q.len s - k) - j)) =
  let m = Q.len s - k in
  if m <= 0 then (
    W.lemma_extract_neg_or_nonpos_len s 0 m;
    W.lemma_extract_neg_or_nonpos_len s 0 (m - j))
  else (
    W.lemma_len_extract_from_zero s m;
    if j >= m then (
      W.lemma_extract_neg_or_nonpos_len (Q.extract s 0 m) 0 (m - j);
      W.lemma_extract_neg_or_nonpos_len s 0 (m - j))
    else W.lemma_extract_compose s 0 m 0 (m - j))

let lemma_prefix_suffix (#a:eqtype) (s:list a) (p j:nat)
  : Lemma (Q.extract (Q.extract s p (Q.len s - p)) 0
             (Q.len (Q.extract s p (Q.len s - p)) - j) ==
           Q.extract s p ((Q.len s - p) - j)) =
  let m = Q.len s - p in
  if m <= 0 then (
    W.lemma_extract_pos_ge_len s p m;
    W.lemma_extract_neg_or_nonpos_len s p (m - j))
  else (
    W.lemma_len_extract_nat s p m;
    if j >= m then (
      W.lemma_extract_neg_or_nonpos_len (Q.extract s p m) 0 (m - j);
      W.lemma_extract_neg_or_nonpos_len s p (m - j))
    else W.lemma_extract_compose s p m 0 (m - j))

let lemma_suffix_window (#a:eqtype) (s:list a) (p m i:nat)
  : Lemma (requires i <= m)
          (ensures Q.extract (Q.extract s p m) i
             (Q.len (Q.extract s p m) - i) ==
           Q.extract s (i + p) (m - i)) =
  lemma_suffix (Q.extract s p m) i;
  lemma_extract_representation s p m;
  W.lemma_drop_take_comm (Q.drop s p) m i;
  W.lemma_drop_drop s p i;
  lemma_extract_representation s (i + p) (m - i)

let lemma_prefix_two (#a:eqtype) (x y:a) (n:int)
  : Lemma (Q.extract [x; y] 0 n ==
      (if n >= 2 then [x; y] else if n >= 1 then [x] else [])) =
  if n >= 2 then ()
  else if n >= 1 then ()
  else ()

let lemma_extract_empty (#a:eqtype) (s:list a) (i n:int)
  : Lemma ((Q.extract s i n = []) ==
      (i < 0 || s = [] || n <= 0 || Q.len s <= i)) =
  if i < 0 || n <= 0 then W.lemma_extract_neg_or_nonpos_len s i n
  else if i >= Q.len s then W.lemma_extract_pos_ge_len s i n
  else (
    W.lemma_extract_nat_nonempty s i n;
    lemma_length_zero (Q.extract s i n);
    lemma_length_zero s)

let lemma_at_empty (#a:eqtype) (s:list a) (i:int)
  : Lemma ((Q.at s i = []) == (Q.len s <= i || i < 0)) =
  if i < 0 || i >= Q.len s then W.lemma_at_oob s i
  else W.lemma_at_in_range s i

let lemma_power_empty (#a:eqtype) (s:list a) (n:int)
  : Lemma ((Q.power s n = []) == (n <= 0 || s = [])) =
  if n <= 0 then W.lemma_power_nonpos s n
  else (
    W.lemma_len_power s n;
    lemma_length_zero s;
    lemma_length_zero (Q.power s n))

let lemma_power_equal (#a:eqtype) (s:list a) (n m:int)
  : Lemma ((Q.power s n = Q.power s m) ==
      (s = [] || (n <= 0 && m <= 0) || (n > 0 && m > 0 && n = m))) =
  lemma_power_empty s n;
  lemma_power_empty s m;
  lemma_length_zero s;
  if s <> [] && n > 0 && m > 0 then (
    W.lemma_len_power s n;
    W.lemma_len_power s m;
    if Q.power s n = Q.power s m then
      assert (n = m))
