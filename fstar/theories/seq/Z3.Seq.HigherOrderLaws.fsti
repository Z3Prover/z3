module Z3.Seq.HigherOrderLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_len_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a)
  : Lemma (Q.len (Q.mapi f k s) == Q.len s)
val lemma_extract_nat_map (#a #b:eqtype) (f:a -> b) (s:list a) (i n:nat)
  : Lemma (Q.extract_nat (Q.map f s) i n ==
           Q.map f (Q.extract_nat s i n))
val lemma_extract_map (#a #b:eqtype) (f:a -> b) (s:list a) (i n:int)
  : Lemma (Q.extract (Q.map f s) i n == Q.map f (Q.extract s i n))
val lemma_extract_nat_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a) (i n:nat)
  : Lemma (Q.extract_nat (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract_nat s i n))
val lemma_extract_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a) (i n:int)
  : Lemma (Q.extract (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract s i n))
