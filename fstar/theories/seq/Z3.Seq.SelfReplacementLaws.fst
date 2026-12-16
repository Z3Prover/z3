module Z3.Seq.SelfReplacementLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module S = Z3.Seq.Search

let rec lemma_concat_length (#a:Type) (s t:list a)
  : Lemma (Q.len (Q.concat s t) == Q.len s + Q.len t) =
  match s with [] -> () | _::rest -> lemma_concat_length rest t

let rec lemma_reverse_length (#a:Type) (s:list a)
  : Lemma (Q.len (Q.reverse s) == Q.len s) =
  match s with
  | [] -> ()
  | x::rest -> lemma_reverse_length rest; lemma_concat_length (Q.reverse rest) [x]

let rec lemma_contains_length (#a:Type) (s pat:list a)
  : Lemma (requires Q.semantic_contains s pat)
          (ensures Q.len pat <= Q.len s) =
  if Q.semantic_prefix pat s then S.lemma_prefix_length s pat
  else match s with [] -> () | _::rest -> lemma_contains_length rest pat

let rec lemma_prefix_equal (#a:Type) (s pat:list a)
  : Lemma (requires Q.semantic_prefix pat s /\ Q.len s == Q.len pat)
          (ensures s == pat) =
  match s, pat with
  | _::rest, _::tail -> lemma_prefix_equal rest tail
  | _, _ -> ()

let lemma_contains_equal (#a:Type) (s pat:list a)
  : Lemma (requires Q.semantic_contains s pat /\ Q.len s == Q.len pat)
          (ensures s == pat) =
  if Q.semantic_prefix pat s then lemma_prefix_equal s pat
  else match s with [] -> () | _::rest -> lemma_contains_length rest pat

let rec lemma_unchanged (#a:Type) (s pat rep:list a)
  : Lemma (requires not (Q.semantic_contains s pat))
          (ensures Q.semantic_replace s pat rep == s) =
  match s with [] -> () | _::rest -> lemma_unchanged rest pat rep

let rec lemma_length (#a:Type) (s pat rep:list a)
  : Lemma (Q.len (Q.semantic_replace s pat rep) ==
      (if Q.semantic_contains s pat then Q.len s - Q.len pat + Q.len rep else Q.len s)) =
  if Q.semantic_prefix pat s then (
    S.lemma_prefix_length s pat;
    S.lemma_drop_length s (Q.len pat);
    lemma_concat_length rep (Q.drop s (Q.len pat)))
  else match s with [] -> () | _::rest -> lemma_length rest pat rep

let rec lemma_self (#a:Type) (s:list a)
  : Lemma (Q.semantic_prefix s s /\ Q.drop s (Q.len s) == [] /\
           Q.concat s [] == s /\ Q.semantic_replace s s s == s) =
  match s with [] -> () | _::rest -> lemma_self rest

let lemma_too_long (#a:Type) (s pat:list a)
  : Lemma (requires Q.len pat < Q.len s)
          (ensures not (Q.semantic_prefix s pat) /\ not (Q.semantic_suffix s pat)) =
  if Q.semantic_prefix s pat then S.lemma_prefix_length pat s;
  lemma_reverse_length s;
  lemma_reverse_length pat;
  if Q.semantic_suffix s pat then S.lemma_prefix_length (Q.reverse pat) (Q.reverse s)

let lemma_boundaries (#a:Type) (s pat:list a)
  : Lemma (
      Q.semantic_prefix (Q.semantic_replace s pat s) pat == Q.semantic_prefix s pat /\
      Q.semantic_suffix (Q.semantic_replace s pat s) pat == Q.semantic_suffix s pat) =
  if Q.semantic_contains s pat then (
    lemma_contains_length s pat;
    if Q.len s = Q.len pat then (
      lemma_contains_equal s pat;
      lemma_self s)
    else (
      lemma_length s pat s;
      lemma_too_long s pat;
      lemma_too_long (Q.semantic_replace s pat s) pat))
  else lemma_unchanged s pat s
