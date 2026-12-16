module Z3.Arena.Seq.Replacements

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Seq.ReplacementLaws

let same_sort (n s:node) =
  valid_id n && n.sort_tag = 5ul && n.width = s.width
let empty (n:node) = n.op = 88ul && n.arity = 0ul && U.lte n.parameters 1ul
let snapshot (p:request) =
  valid_id p.source && p.source.sort_tag = 5ul &&
  p.source.op = 129ul && p.source.arity = 3ul && p.source.parameters = 0ul &&
  same_sort p.left p.source && same_sort p.right p.source && same_sort p.third p.source &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id && p.source.arg2 = p.third.id
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 1ul && r.result = p.left.id && snapshot p &&
  (empty p.right || p.right.id = p.third.id || (empty p.left && empty p.third))
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = existing 400ul p.left.id in if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (word:U.t -> GTot (list a)) : GTot prop =
  word p.source.id == R.replace_all (word p.left.id) (word p.right.id) (word p.third.id) /\
  (empty p.left ==> word p.left.id == []) /\
  (empty p.right ==> word p.right.id == [])
val lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ faithful p word)
    (ensures word p.source.id == word r.result)
