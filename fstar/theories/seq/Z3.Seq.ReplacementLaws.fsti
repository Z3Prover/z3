module Z3.Seq.ReplacementLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_drop_length (#a:eqtype) (s:list a) (n:nat)
  : Lemma (Q.len (Q.drop s n) <= Q.len s /\
      (n > 0 /\ s <> [] ==> Q.len (Q.drop s n) < Q.len s))

let rec replace_all (#a:eqtype) (s pat rep:list a)
  : Tot (list a) (decreases Q.len s) =
  match pat, s with
  | [], _ -> s
  | _, [] -> []
  | _ :: _, x :: rest ->
    if Q.is_prefix pat s then (
      lemma_drop_length s (Q.len pat);
      Q.concat rep (replace_all (Q.drop s (Q.len pat)) pat rep))
    else x :: replace_all rest pat rep

let rec replace_all_char (#a:eqtype) (s:list a) (c:a) (rep:list a) : list a =
  match s with
  | [] -> []
  | x :: rest ->
    Q.concat (if x = c then rep else [x]) (replace_all_char rest c rep)

val lemma_drop_prefix (#a:eqtype) (p s:list a)
  : Lemma (Q.drop (Q.concat p s) (Q.len p) == s)
val lemma_replace_prefix (#a:eqtype) (p s rep:list a)
  : Lemma (Q.replace (Q.concat p s) p rep == Q.concat rep s)
val lemma_all_empty_pattern (#a:eqtype) (s rep:list a)
  : Lemma (replace_all s [] rep == s)
val lemma_all_empty_source (#a:eqtype) (pat rep:list a)
  : Lemma (replace_all [] pat rep == [])
val lemma_all_identity (#a:eqtype) (s pat:list a)
  : Lemma (replace_all s pat pat == s)
val lemma_all_prefix (#a:eqtype) (pat s rep:list a)
  : Lemma (requires pat <> [])
    (ensures replace_all (Q.concat pat s) pat rep == Q.concat rep (replace_all s pat rep))
val lemma_all_character (#a:eqtype) (s:list a) (c:a) (rep:list a)
  : Lemma (replace_all s [c] rep == replace_all_char s c rep)
