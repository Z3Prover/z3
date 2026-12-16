module Z3.Seq.WordLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites

let rec lemma_cancel_prefix (#a:eqtype) (p s t:list a) =
  match p with [] -> () | _ :: rest -> lemma_cancel_prefix rest s t

let lemma_cancel_suffix (#a:eqtype) (s t p:list a) =
  W.lemma_reverse_concat s p;
  W.lemma_reverse_concat t p;
  W.lemma_reverse_reverse (Q.concat s p);
  W.lemma_reverse_reverse (Q.concat t p);
  W.lemma_reverse_reverse s;
  W.lemma_reverse_reverse t;
  lemma_cancel_prefix (Q.reverse p) (Q.reverse s) (Q.reverse t)

let lemma_prefix_cons (#a:eqtype) (x y:a) (s t:list a) =
  Q.lemma_semantic_prefix (x :: s) (y :: t);
  Q.lemma_semantic_prefix s t
