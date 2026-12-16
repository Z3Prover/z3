module Z3.Arena.Seq.Singletons

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics

let regex (n s:node) =
  valid_id n && n.sort_tag = 6ul && n.width = s.width && n.high = s.high
let singleton (n word s:node) =
  unary n 105ul && regex n s && valid_id word && word.sort_tag = 5ul &&
  word.width = n.high && n.arg0 = word.id
let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && p.source.sort_tag = 6ul &&
  p.source.arg0 = p.left.id && singleton p.left p.factor p.source &&
  (if binary p.source 98ul then
     p.source.arg1 = p.right.id && singleton p.right p.right0 p.source &&
     r.kind = 314ul && r.operand = p.factor.id && r.second = p.right0.id
   else
     unary p.source 119ul && unary p.factor 89ul &&
     p.factor.arg0 <> 4294967295ul && r.kind = 1ul && r.result = p.left.id)
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = if p.source.op = 98ul then
    { (failed ()) with rule=400ul; kind=314ul; operand=p.factor.id; second=p.right0.id }
    else existing 400ul p.left.id in
  if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a) : GTot prop =
  language p.left.id == R.re_to_re (word p.factor.id) /\
  (if p.source.op = 98ul then language p.right.id == R.re_to_re (word p.right0.id)
   else word p.factor.id == [element p.factor.arg0])
let source (#a:eqtype) (p:request) (language:U.t -> GTot (R.lang a)) =
  if p.source.op = 98ul then R.re_concat (language p.left.id) (language p.right.id)
  else R.re_reverse (language p.left.id)
let target (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) =
  if r.kind = 314ul then R.re_to_re (Q.concat (word r.operand) (word r.second))
  else language r.result

val lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ faithful p word language element)
    (ensures R.equiv (source p language) (target p r word language))
