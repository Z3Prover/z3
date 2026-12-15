module Z3.Arena.Seq.StarClosures

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module W = Z3.Regex.Rewrites

let lemma_sound (#a:eqtype) p r v =
  if p.source.op = 109ul then W.lemma_re_star_allchar #a
  else W.lemma_re_plus_plus_idem (v p.factor.id)
