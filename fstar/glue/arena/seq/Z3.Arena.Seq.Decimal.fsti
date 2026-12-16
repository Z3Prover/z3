module Z3.Arena.Seq.Decimal

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module B = Z3.Arena.Seq.Bounds
module R = Z3.Seq.DecimalLaws

let snapshot (p:request) =
  valid_id p.source && valid_id p.left &&
  p.source.arity = 1ul && p.source.parameters = 0ul && p.source.arg0 = p.left.id
let from_negative (p:request) =
  p.source.op = 130ul && p.source.sort_tag = 5ul &&
  p.left.sort_tag = 1ul && p.left.width = 0ul &&
  ((literal p.left && I.lt p.left.number I.zero) ||
   (B.negated p.left p.factor && p.factor.width = 0ul && I.gt p.factor.number I.zero))
let to_empty (p:request) =
  p.source.op = 131ul && p.source.sort_tag = 1ul && p.source.width = 0ul &&
  p.left.sort_tag = 5ul && B.empty_seq p.left && U.lte p.left.parameters 1ul
let checked (p:request) (r:plan) =
  r.rule = 400ul && snapshot p &&
  ((from_negative p && r.kind = 309ul) ||
   (to_empty p && r.kind = 302ul && r.number = -1l))
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = { (failed ()) with rule=400ul; kind=(if p.source.op = 130ul then 309ul else 302ul);
    number= -1l } in
  if checked p r then r else failed ()

let faithful (p:request) (word:U.t -> GTot (list int)) (integer:U.t -> GTot int) : GTot prop =
  (p.source.op = 130ul ==> word p.source.id == R.from_int (integer p.left.id)) /\
  (p.source.op = 131ul ==> integer p.source.id == R.to_int (word p.left.id)) /\
  (B.empty_seq p.left ==> word p.left.id == []) /\
  (literal p.left ==> integer p.left.id == I.v p.left.number) /\
  (B.negated p.left p.factor ==> integer p.left.id == - (I.v p.factor.number))
val lemma_sound (p:request) (r:plan)
    (word:U.t -> GTot (list int)) (integer:U.t -> GTot int)
  : Lemma (requires checked p r /\ faithful p word integer)
    (ensures (r.kind = 309ul ==> word p.source.id == []) /\
      (r.kind = 302ul ==> integer p.source.id == I.v r.number))
