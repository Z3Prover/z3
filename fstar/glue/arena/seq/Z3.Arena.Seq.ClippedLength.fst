module Z3.Arena.Seq.ClippedLength

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module I = FStar.Int32
module W = Z3.Seq.Rewrites

let lemma_sound p r v integer =
  W.lemma_len_extract_from_zero (v p.factor.id) (I.v p.bound.number)
