module Z3.Arena.Seq.Derivatives

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics

let sequence (n s:node) =
  valid_id n && n.sort_tag = 5ul && n.width = s.high
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 316ul &&
  valid_id p.source && p.source.sort_tag = 6ul && binary p.source 133ul &&
  valid_id p.left && p.source.arg0 = p.left.id &&
  valid_id p.right && p.right.sort_tag = 6ul &&
  p.right.width = p.source.width && p.right.high = p.source.high &&
  p.source.arg1 = p.right.id && unary p.right 105ul &&
  sequence p.right0 p.source && p.right.arg0 = p.right0.id &&
  binary p.right0 90ul && sequence p.factor p.source &&
  sequence p.atom p.source && p.right0.arg0 = p.factor.id &&
  p.right0.arg1 = p.atom.id && unary p.factor 89ul &&
  p.factor.arg0 = p.left.id && r.operand = p.atom.id
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = { (failed ()) with rule=400ul; kind=316ul; operand=p.atom.id } in
  if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a) : GTot prop =
  language p.right.id == R.re_to_re (word p.right0.id) /\
  word p.right0.id == Q.concat (word p.factor.id) (word p.atom.id) /\
  word p.factor.id == [element p.left.id]
let source (#a:eqtype) (p:request) (language:U.t -> GTot (R.lang a))
    (element:U.t -> GTot a) : GTot (R.lang a) =
  fun w -> R.mem (element p.left.id::w) (language p.right.id)
let target (#a:eqtype) (r:plan) (word:U.t -> GTot (list a)) =
  R.re_to_re (word r.operand)

val lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ faithful p word language element)
    (ensures R.equiv (source p language element) (target r word))
