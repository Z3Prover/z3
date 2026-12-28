module Z3.Arena.Seq.Reverse

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics

let same_sort (n s:node) =
  valid_id n && n.sort_tag = 6ul && n.width = s.width
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 1ul &&
  valid_id p.source && p.source.sort_tag = 6ul &&
  unary p.source 119ul && same_sort p.left p.source &&
  p.source.arg0 = p.left.id &&
  (if unary p.left 119ul then
     same_sort p.factor p.source && p.left.arg0 = p.factor.id && r.result = p.factor.id
   else
     p.left.arity = 0ul && p.left.parameters = 0ul &&
     (p.left.op = 92ul || p.left.op = 93ul) && r.result = p.left.id)
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = existing 400ul (if unary p.left 119ul then p.factor.id else p.left.id) in
  if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot prop =
  v p.source.id == R.re_reverse (v p.left.id) /\
  (if unary p.left 119ul then v p.left.id == R.re_reverse (v p.factor.id)
   else if p.left.op = 92ul then v p.left.id == R.re_empty
   else v p.left.id == R.re_full)

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (v p.source.id) (v r.result))
