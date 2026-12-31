module Z3.Arena.Seq.Closures

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites

let lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (source p v) (target r v)) =
  if p.source.op = 98ul then
    if empty p.left then W.lemma_concat_empty_lang_l (v p.right.id)
    else if empty p.right then W.lemma_concat_empty_lang_r (v p.left.id)
    else if epsilon p.left p.factor then R.lemma_concat_unit_l (v p.right.id)
    else R.lemma_concat_unit_r (v p.left.id)
  else if p.source.op = 109ul then
    if empty p.left then W.lemma_re_star_empty #a
    else if full p.left then W.lemma_re_star_full #a
    else if epsilon p.left p.factor then W.lemma_re_star_epsilon #a
    else W.lemma_re_star_star_idem (v p.factor.id)
  else if p.source.op = 110ul then
    if empty p.left then W.lemma_re_plus_empty #a
    else if full p.left then W.lemma_re_plus_full #a
    else if epsilon p.left p.factor then W.lemma_re_plus_epsilon #a
    else W.lemma_re_plus_star_idem (v p.factor.id)
  else if star_left p then W.lemma_re_union_star_epsilon (v p.factor.id)
  else ()
