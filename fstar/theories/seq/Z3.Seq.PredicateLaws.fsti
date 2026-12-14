module Z3.Seq.PredicateLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_prefix_common (#a:Type) (p s t:list a)
  : Lemma (Q.semantic_prefix (Q.concat p s) (Q.concat p t) == Q.semantic_prefix s t)
val lemma_prefix_append (#a:Type) (p s:list a)
  : Lemma (Q.semantic_prefix p (Q.concat p s))
val lemma_prefix_exhausted (#a:eqtype) (p s:list a)
  : Lemma (Q.semantic_prefix (Q.concat p s) p == (s = []))
val lemma_suffix_common (#a:Type) (s t p:list a)
  : Lemma (Q.semantic_suffix (Q.concat s p) (Q.concat t p) == Q.semantic_suffix s t)
val lemma_contains_front_pair (#a:Type) (s t u:list a)
  : Lemma (Q.semantic_contains (Q.concat s (Q.concat t u)) (Q.concat s t))
val lemma_contains_singleton_source (#a:eqtype) (x:a) (p:list a)
  : Lemma (Q.semantic_contains [x] p == (p = [] || p = [x]))
val lemma_contains_singleton_concat (#a:Type) (s t:list a) (x:a)
  : Lemma (Q.semantic_contains (Q.concat s t) [x] ==
           (Q.semantic_contains s [x] || Q.semantic_contains t [x]))
