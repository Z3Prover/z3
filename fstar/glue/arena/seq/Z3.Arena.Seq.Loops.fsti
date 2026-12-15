module Z3.Arena.Seq.Loops

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32
module R = Z3.Regex.Semantics

let empty (n:node) = n.op = 92ul && n.arity = 0ul && n.parameters = 0ul
let epsilon_plan (r:plan) = r.kind = 311ul
let empty_plan (r:plan) = r.kind = 304ul && r.number = I.zero
let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && p.source.sort_tag = 6ul &&
  p.source.op = 127ul && p.source.arity = 1ul && p.source.parameters = 2ul &&
  valid_id p.left && p.left.sort_tag = 6ul && p.left.width = p.source.width &&
  p.source.arg0 = p.left.id &&
  (if U.gt p.source.high p.source.low then empty_plan r
   else if p.source.high = 0ul && p.source.low = 0ul then epsilon_plan r
   else if p.source.high = 1ul && p.source.low = 1ul then r.kind = 1ul && r.result = p.left.id
   else empty p.left &&
        (if p.source.high = 0ul then epsilon_plan r else empty_plan r))
let candidate (p:request) : plan =
  if U.gt p.source.high p.source.low then { (failed ()) with rule = 400ul; kind = 304ul }
  else if p.source.high = 1ul && p.source.low = 1ul then existing 400ul p.left.id
  else { (failed ()) with rule = 400ul; kind = (if p.source.high = 0ul then 311ul else 304ul) }
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot prop =
  empty p.left ==> v p.left.id == R.re_empty
let source (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  R.re_loop (v p.left.id) (U.v p.source.high) (U.v p.source.low)
let target (#a:eqtype) (r:plan) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if r.kind = 1ul then v r.result else if r.kind = 311ul then R.re_to_re [] else R.re_empty

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (source p v) (target r v))
