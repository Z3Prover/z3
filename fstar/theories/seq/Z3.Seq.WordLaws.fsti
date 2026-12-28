module Z3.Seq.WordLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_cancel_prefix (#a:eqtype) (p s t:list a)
  : Lemma ((Q.concat p s = Q.concat p t) == (s = t))
val lemma_cancel_suffix (#a:eqtype) (s t p:list a)
  : Lemma ((Q.concat s p = Q.concat t p) == (s = t))
val lemma_prefix_cons (#a:eqtype) (x y:a) (s t:list a)
  : Lemma (Q.semantic_prefix (x :: s) (y :: t) ==
      (x = y && Q.semantic_prefix s t))
