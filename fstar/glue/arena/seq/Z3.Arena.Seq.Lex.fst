module Z3.Arena.Seq.Lex

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module K = Z3.Seq.Character

let lemma_sound p r v =
  if p.source.op = 115ul then
    if p.left.id = p.right.id then K.lemma_less_self (v p.left.id)
    else K.lemma_less_empty (v p.left.id)
  else (
    K.lemma_less_self (v p.left.id);
    K.lemma_less_equal_dual (v p.left.id) (v p.left.id))
