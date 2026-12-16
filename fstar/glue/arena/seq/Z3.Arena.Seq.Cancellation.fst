module Z3.Arena.Seq.Cancellation

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module W = Z3.Seq.WordLaws

let lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a)) =
  if p.factor.id = p.right0.id then
    W.lemma_cancel_prefix (word p.factor.id) (word p.atom.id) (word p.right1.id)
  else W.lemma_cancel_suffix (word p.factor.id) (word p.right0.id) (word p.atom.id)
