module Z3.Arena.Seq.Loops

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32
module W = Z3.Regex.Rewrites
module N = Z3.Regex.LoopLaws

let lemma_sound (#a:eqtype) p r v =
  if U.gt p.source.high p.source.low then
    W.lemma_loop_empty_inverted (v p.left.id) (U.v p.source.high) (U.v p.source.low)
  else if p.source.high = 0ul && p.source.low = 0ul then W.lemma_loop_0_0 (v p.left.id)
  else if p.source.high = 1ul && p.source.low = 1ul then W.lemma_loop_1_1 (v p.left.id)
  else N.lemma_loop_empty #a (U.v p.source.high) (U.v p.source.low)
