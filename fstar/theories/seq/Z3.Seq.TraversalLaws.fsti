module Z3.Seq.TraversalLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_extract_skip (#a:Type) (s t:list a) (i:nat) (n:int)
  : Lemma (Q.extract (Q.concat s t) (Q.len s + i) n == Q.extract t i n)
val lemma_extract_cover (#a:Type) (s:list a) (n:int)
  : Lemma (requires n >= Q.len s) (ensures Q.extract s 0 n == s)
val lemma_extract_bounds (#a:Type) (s:list a) (i n:int)
  : Lemma (Q.len (Q.extract s i n) <= Q.len s /\
      (n > 0 ==> Q.len (Q.extract s i n) <= n))
val lemma_extract_outer (#a:Type) (s:list a) (i n k:int)
  : Lemma (requires k >= Q.len s \/ k == n)
          (ensures Q.extract (Q.extract s i n) 0 k == Q.extract s i n)
val lemma_at_skip (#a:eqtype) (s t:list a) (i:nat)
  : Lemma (Q.at (Q.concat s t) (Q.len s + i) == Q.at t i)
val lemma_at_head (#a:Type) (x:a) (s:list a)
  : Lemma (Q.at (Q.concat [x] s) 0 == [x])
