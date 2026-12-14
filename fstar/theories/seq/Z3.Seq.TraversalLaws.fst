module Z3.Seq.TraversalLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites

let rec lemma_extract_skip (#a:Type) (s t:list a) (i:nat) (n:int)
  : Lemma (Q.extract (Q.concat s t) (Q.len s + i) n == Q.extract t i n) =
  match s with
  | [] -> ()
  | _ :: rest -> if n > 0 then lemma_extract_skip rest t i n

let rec lemma_extract_cover (#a:Type) (s:list a) (n:int)
  : Lemma (requires n >= Q.len s) (ensures Q.extract s 0 n == s) =
  match s with
  | [] -> ()
  | _ :: rest -> lemma_extract_cover rest (n - 1)

let rec lemma_nat_bounds (#a:Type) (s:list a) (i n:nat)
  : Lemma (Q.len (Q.extract_nat s i n) <= Q.len s /\
           Q.len (Q.extract_nat s i n) <= n) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_nat_bounds rest (i - 1) n
    else if n > 0 then lemma_nat_bounds rest 0 (n - 1)

let lemma_extract_bounds (#a:Type) (s:list a) (i n:int)
  : Lemma (Q.len (Q.extract s i n) <= Q.len s /\
      (n > 0 ==> Q.len (Q.extract s i n) <= n)) =
  if i >= 0 && n > 0 then lemma_nat_bounds s i n

let lemma_extract_outer (#a:Type) (s:list a) (i n k:int)
  : Lemma (requires k >= Q.len s \/ k == n)
          (ensures Q.extract (Q.extract s i n) 0 k == Q.extract s i n) =
  lemma_extract_bounds s i n;
  if i < 0 || n <= 0 then ()
  else lemma_extract_cover (Q.extract s i n) k

let lemma_extract_one (#a:eqtype) (s:list a) (i:int)
  : Lemma (Q.extract s i 1 == Q.at s i) =
  if i < 0 then ()
  else if i >= Q.len s then W.lemma_extract_pos_ge_len s i 1
  else W.lemma_extract_len1_is_at s i

let lemma_at_skip (#a:eqtype) (s t:list a) (i:nat)
  : Lemma (Q.at (Q.concat s t) (Q.len s + i) == Q.at t i) =
  lemma_extract_skip s t i 1;
  lemma_extract_one (Q.concat s t) (Q.len s + i);
  lemma_extract_one t i

let lemma_at_head (#a:Type) (x:a) (s:list a)
  : Lemma (Q.at (Q.concat [x] s) 0 == [x]) = ()
