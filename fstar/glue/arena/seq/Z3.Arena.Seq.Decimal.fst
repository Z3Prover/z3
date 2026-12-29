module Z3.Arena.Seq.Decimal

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Seq.DecimalLaws

let lemma_sound (p:request) (r:plan)
    (word:U.t -> GTot (list int)) (integer:U.t -> GTot int) =
  if from_negative p then R.lemma_empty (integer p.left.id) else ()
