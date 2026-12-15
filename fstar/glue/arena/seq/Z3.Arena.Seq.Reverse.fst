module Z3.Arena.Seq.Reverse

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module R = Z3.Regex.Semantics

let lemma_sound p r v =
  if unary p.left 119ul then R.lemma_reverse_reverse_lang (v p.factor.id)
