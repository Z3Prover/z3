module Z3.Seq.FoldSummaryLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_append_map (f:list int -> int -> list int) (g:int -> int)
    (init s:list int)
    (law:(acc:list int -> x:int -> Lemma (f acc x == Q.concat acc [g x])))
  : Lemma (Q.fold_left f init s == Q.concat init (Q.map g s))
val lemma_map_identity (g:int -> int) (s:list int)
    (law:(x:int -> Lemma (g x == x)))
  : Lemma (Q.map g s == s)
val lemma_add_constant (f:int -> int -> int) (c init:int) (s:list int)
    (law:(acc:int -> x:int -> Lemma (f acc x == acc + c)))
  : Lemma (Q.fold_left f init s == init + Q.len s * c)
val lemma_add_indices (f:int -> int -> int -> int) (k init:int) (s:list int)
    (law:(i:int -> acc:int -> x:int -> Lemma (f i acc x == acc + i)))
  : Lemma (Q.fold_lefti f k init s ==
            init + Q.len s * k + (Q.len s * (Q.len s - 1)) / 2)
val lemma_conjunction (f:bool -> int -> bool) (p init:bool) (s:list int)
    (law:(acc:bool -> x:int -> Lemma (f acc x == (acc && p))))
  : Lemma (Q.fold_left f init s == (if s = [] then init else init && p))
