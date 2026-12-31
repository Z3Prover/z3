module Z3.Arena.Seq.Cancellation

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let same_sort (n s:node) =
  valid_id n && n.sort_tag = 5ul && n.width = s.width
let snapshot (p:request) =
  valid_id p.source && p.source.sort_tag = 0ul && p.source.width = 0ul &&
  binary p.source 51ul && p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  same_sort p.left p.left && same_sort p.right p.left &&
  binary p.left 90ul && binary p.right 90ul &&
  same_sort p.factor p.left && same_sort p.atom p.left &&
  same_sort p.right0 p.left && same_sort p.right1 p.left &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
  p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 310ul && snapshot p &&
  (if p.factor.id = p.right0.id then r.operand = p.atom.id && r.second = p.right1.id
   else p.atom.id = p.right1.id && r.operand = p.factor.id && r.second = p.right0.id)
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = { (failed ()) with rule=400ul; kind=310ul;
    operand=(if p.factor.id = p.right0.id then p.atom.id else p.factor.id);
    second=(if p.factor.id = p.right0.id then p.right1.id else p.right0.id) } in
  if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (word:U.t -> GTot (list a)) : GTot prop =
  word p.left.id == Q.concat (word p.factor.id) (word p.atom.id) /\
  word p.right.id == Q.concat (word p.right0.id) (word p.right1.id)
val lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ faithful p word)
    (ensures (word p.left.id = word p.right.id) == (word r.operand = word r.second))
