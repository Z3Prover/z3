module Z3.Arena.Seq.StarClosures

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32
module R = Z3.Regex.Semantics

let same_sort (n s:node) =
  valid_id n && n.sort_tag = s.sort_tag && n.width = s.width
let allchar (n:node) = n.op = 128ul && n.arity = 0ul && n.parameters = 0ul
let plus_left (p:request) =
  unary p.left 110ul && same_sort p.factor p.source && p.left.arg0 = p.factor.id
let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && p.source.sort_tag = 6ul &&
  same_sort p.left p.source && p.source.arg0 = p.left.id &&
  ((unary p.source 109ul && allchar p.left && r.kind = 304ul && r.number = I.one) ||
   (unary p.source 110ul && plus_left p && r.kind = 1ul && r.result = p.left.id))
let candidate (p:request) : plan =
  if p.source.op = 109ul then
    { (failed ()) with rule = 400ul; kind = 304ul; number = I.one }
  else existing 400ul p.left.id
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot prop =
  (allchar p.left ==> v p.left.id == R.re_allchar) /\
  (plus_left p ==> v p.left.id == R.re_plus (v p.factor.id))
let source (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if p.source.op = 109ul then R.re_star (v p.left.id) else R.re_plus (v p.left.id)
let target (#a:eqtype) (r:plan) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if r.kind = 1ul then v r.result else R.re_full

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (source p v) (target r v))
