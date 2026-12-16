module Z3.Seq.SelfReplacementLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_boundaries (#a:Type) (s pat:list a)
  : Lemma (
      Q.semantic_prefix (Q.semantic_replace s pat s) pat == Q.semantic_prefix s pat /\
      Q.semantic_suffix (Q.semantic_replace s pat s) pat == Q.semantic_suffix s pat)
