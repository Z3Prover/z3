module Z3.Seq.ReplacementLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module R = Z3.Seq.Rewrites

let rec lemma_drop_length (#a:eqtype) (s:list a) (n:nat) =
  match s with
  | [] -> ()
  | _ :: rest -> if n > 0 then lemma_drop_length rest (n - 1)

let lemma_drop_zero (#a:eqtype) (s:list a)
  : Lemma (Q.drop s 0 == s) =
  match s with [] -> () | _ :: _ -> ()

let rec lemma_drop_prefix (#a:eqtype) (p s:list a) =
  match p with
  | [] -> lemma_drop_zero s
  | _ :: rest -> lemma_drop_prefix rest s

let lemma_replace_prefix (#a:eqtype) (p s rep:list a) =
  R.lemma_prefix_concat_intro p s;
  lemma_drop_prefix p s

let lemma_all_empty_pattern (#a:eqtype) (s rep:list a) = ()
let lemma_all_empty_source (#a:eqtype) (pat rep:list a) =
  match pat with [] -> () | _ :: _ -> ()

let rec lemma_all_identity (#a:eqtype) (s pat:list a)
  : Lemma (replace_all s pat pat == s) (decreases Q.len s) =
  match pat, s with
  | [], _ | _, [] -> ()
  | _ :: _, _ :: rest ->
    if Q.is_prefix pat s then (
      lemma_drop_length s (Q.len pat);
      lemma_all_identity (Q.drop s (Q.len pat)) pat;
      R.lemma_prefix_extract_reconstruct pat s)
    else lemma_all_identity rest pat

let lemma_all_prefix (#a:eqtype) (pat s rep:list a) =
  match pat with
  | [] -> ()
  | _ :: _ ->
    R.lemma_prefix_concat_intro pat s;
    lemma_drop_prefix pat s

let rec lemma_all_character (#a:eqtype) (s:list a) (c:a) (rep:list a) =
  match s with
  | [] -> ()
  | x :: rest -> lemma_all_character rest c rep
