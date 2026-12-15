module Z3.Arena.Seq.MapLength

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module W = Z3.Seq.Rewrites
module H = Z3.Seq.HigherOrderLaws

let lemma_sound p r input output f fi index =
  if p.left.op = 117ul then W.lemma_len_map f (input p.atom.id)
  else H.lemma_len_mapi fi index (input p.bound.id)
