module Z3.Arena.Seq.Replacements

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Seq.ReplacementLaws

let lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a)) =
  if empty p.right then R.lemma_all_empty_pattern (word p.left.id) (word p.third.id)
  else if p.right.id = p.third.id then R.lemma_all_identity (word p.left.id) (word p.right.id)
  else R.lemma_all_empty_source (word p.right.id) (word p.third.id)
