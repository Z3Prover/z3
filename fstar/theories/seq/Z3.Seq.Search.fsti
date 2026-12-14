module Z3.Seq.Search

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

let rec first (#a:eqtype) (s t:list a) : Tot int (decreases s) =
  if Q.is_prefix t s then 0 else
  match s with
  | [] -> -1
  | _ :: rest -> let n = first rest t in if n < 0 then -1 else n + 1
let rec last (#a:eqtype) (s t:list a) : Tot int (decreases s) =
  match s with
  | [] -> if Q.is_prefix t [] then 0 else -1
  | _ :: rest ->
    let n = last rest t in
    if n >= 0 then n + 1 else if Q.is_prefix t s then 0 else -1
let index (#a:eqtype) (s t:list a) (i:int) : Tot int =
  if i < 0 || i > Q.len s then -1 else
  let n = first (Q.drop s i) t in if n < 0 then -1 else i + n

let rec semantic_first (#a:Type) (s t:list a) : GTot int (decreases s) =
  if Q.semantic_prefix t s then 0 else
  match s with
  | [] -> -1
  | _ :: rest -> let n = semantic_first rest t in if n < 0 then -1 else n + 1
let rec semantic_last (#a:Type) (s t:list a) : GTot int (decreases s) =
  match s with
  | [] -> if Q.semantic_prefix t [] then 0 else -1
  | _ :: rest ->
    let n = semantic_last rest t in
    if n >= 0 then n + 1 else if Q.semantic_prefix t s then 0 else -1
let semantic_index (#a:Type) (s t:list a) (i:int) : GTot int =
  if i < 0 || i > Q.len s then -1 else
  let n = semantic_first (Q.drop s i) t in if n < 0 then -1 else i + n

val lemma_prefix_length (#a:Type) (s t:list a)
  : Lemma (requires Q.semantic_prefix t s == true) (ensures Q.len t <= Q.len s)
val lemma_short (#a:Type) (s t:list a)
  : Lemma (requires Q.len s < Q.len t)
          (ensures semantic_first s t == -1 /\ semantic_last s t == -1)
val lemma_drop_length (#a:Type) (s:list a) (n:nat)
  : Lemma (Q.len (Q.drop s n) == (if n < Q.len s then Q.len s - n else 0))
val lemma_extract_bound (#a:Type) (s:list a) (i n:int)
  : Lemma (Q.len (Q.extract s i n) <= (if n > 0 then n else 0))
val lemma_index_self (#a:Type) (s:list a) (i:int)
  : Lemma (semantic_index s s i == (if i = 0 then 0 else -1))
val lemma_index_empty (#a:Type) (s:list a)
  : Lemma (semantic_index s [] 0 == 0)
val lemma_index_short (#a:Type) (s t:list a) (i:int)
  : Lemma (requires Q.len s < Q.len t) (ensures semantic_index s t i == -1)
val lemma_index_past (#a:Type) (s t:list a) (i:int)
  : Lemma (requires i > Q.len s) (ensures semantic_index s t i == -1)
val lemma_last_self (#a:Type) (s:list a)
  : Lemma (semantic_last s s == 0)
val lemma_last_empty (#a:Type) (s:list a)
  : Lemma (semantic_last s [] == Q.len s)
