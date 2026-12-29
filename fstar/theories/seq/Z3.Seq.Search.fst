module Z3.Seq.Search

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

let rec lemma_prefix_length (#a:Type) (s t:list a)
  : Lemma (requires Q.semantic_prefix t s == true) (ensures Q.len t <= Q.len s) =
  match s, t with
  | _ :: rest, _ :: tail -> lemma_prefix_length rest tail
  | _, _ -> ()

let rec lemma_short (#a:Type) (s t:list a)
  : Lemma (requires Q.len s < Q.len t)
          (ensures semantic_first s t == -1 /\ semantic_last s t == -1) =
  if Q.semantic_prefix t s then lemma_prefix_length s t;
  match s with [] -> () | _ :: rest -> lemma_short rest t

let rec lemma_drop_length (#a:Type) (s:list a) (n:nat)
  : Lemma (Q.len (Q.drop s n) == (if n < Q.len s then Q.len s - n else 0)) =
  match s with [] -> () | _ :: rest -> if n > 0 then lemma_drop_length rest (n - 1)

let rec lemma_extract_nat_bound (#a:Type) (s:list a) (i n:nat)
  : Lemma (Q.len (Q.extract_nat s i n) <= n) (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_extract_nat_bound rest (i - 1) n
    else if n > 0 then lemma_extract_nat_bound rest 0 (n - 1)

let lemma_extract_bound (#a:Type) (s:list a) (i n:int) =
  if i >= 0 && n > 0 then lemma_extract_nat_bound s i n

let rec lemma_prefix_self (#a:Type) (s:list a)
  : Lemma (Q.semantic_prefix s s == true) =
  match s with [] -> () | _ :: rest -> lemma_prefix_self rest

let lemma_drop_zero (#a:Type) (s:list a)
  : Lemma (Q.drop s 0 == s) =
  match s with [] -> () | _ :: _ -> ()

let lemma_index_self (#a:Type) (s:list a) (i:int) =
  if i = 0 then (lemma_drop_zero s; lemma_prefix_self s)
  else if i > 0 && i <= Q.len s then (
    lemma_drop_length s i;
    lemma_short (Q.drop s i) s)

let lemma_index_empty (#a:Type) (s:list a) = ()

let lemma_index_short (#a:Type) (s t:list a) (i:int) =
  if i >= 0 && i <= Q.len s then (
    lemma_drop_length s i;
    lemma_short (Q.drop s i) t)

let lemma_index_past (#a:Type) (s t:list a) (i:int) = ()

let lemma_last_self (#a:Type) (s:list a) =
  lemma_prefix_self s;
  match s with [] -> () | _ :: rest -> lemma_short rest s

let rec lemma_last_empty (#a:Type) (s:list a)
  : Lemma (semantic_last s [] == Q.len s) =
  match s with [] -> () | _ :: rest -> lemma_last_empty rest
