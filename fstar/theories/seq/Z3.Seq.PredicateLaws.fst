module Z3.Seq.PredicateLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

let rec lemma_empty_right (#a:Type) (s:list a)
  : Lemma (Q.concat s [] == s) =
  match s with [] -> () | _ :: rest -> lemma_empty_right rest

let rec lemma_assoc (#a:Type) (s t u:list a)
  : Lemma (Q.concat (Q.concat s t) u == Q.concat s (Q.concat t u)) =
  match s with [] -> () | _ :: rest -> lemma_assoc rest t u

let rec lemma_reverse_concat (#a:Type) (s t:list a)
  : Lemma (Q.reverse (Q.concat s t) == Q.concat (Q.reverse t) (Q.reverse s)) =
  match s with
  | [] -> lemma_empty_right (Q.reverse t)
  | x :: rest ->
    lemma_reverse_concat rest t;
    lemma_assoc (Q.reverse t) (Q.reverse rest) [x]

let rec lemma_prefix_common (#a:Type) (p s t:list a)
  : Lemma (Q.semantic_prefix (Q.concat p s) (Q.concat p t) == Q.semantic_prefix s t) =
  match p with [] -> () | _ :: rest -> lemma_prefix_common rest s t

let rec lemma_prefix_append (#a:Type) (p s:list a)
  : Lemma (Q.semantic_prefix p (Q.concat p s)) =
  match p with [] -> () | _ :: rest -> lemma_prefix_append rest s

let lemma_prefix_exhausted (#a:eqtype) (p s:list a)
  : Lemma (Q.semantic_prefix (Q.concat p s) p == (s = [])) =
  lemma_empty_right p;
  lemma_prefix_common p s []

let lemma_suffix_common (#a:Type) (s t p:list a)
  : Lemma (Q.semantic_suffix (Q.concat s p) (Q.concat t p) == Q.semantic_suffix s t) =
  lemma_reverse_concat s p;
  lemma_reverse_concat t p;
  lemma_prefix_common (Q.reverse p) (Q.reverse s) (Q.reverse t)

let lemma_contains_front_pair (#a:Type) (s t u:list a)
  : Lemma (Q.semantic_contains (Q.concat s (Q.concat t u)) (Q.concat s t)) =
  lemma_assoc s t u;
  lemma_prefix_append (Q.concat s t) u

let lemma_contains_singleton_source (#a:eqtype) (x:a) (p:list a)
  : Lemma (Q.semantic_contains [x] p == (p = [] || p = [x])) =
  match p with [] -> () | _ :: rest -> (match rest with [] -> () | _ :: _ -> ())

let rec lemma_contains_singleton_concat (#a:Type) (s t:list a) (x:a)
  : Lemma (Q.semantic_contains (Q.concat s t) [x] ==
           (Q.semantic_contains s [x] || Q.semantic_contains t [x])) =
  match s with [] -> () | _ :: rest -> lemma_contains_singleton_concat rest t x
