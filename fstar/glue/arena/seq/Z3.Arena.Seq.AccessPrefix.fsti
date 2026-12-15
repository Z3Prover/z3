module Z3.Arena.Seq.AccessPrefix

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module B = Z3.Arena.Seq.Bounds
module Q = Z3.Seq.Semantics

let same_sort (n s:node) =
  valid_id n && n.sort_tag = s.sort_tag && n.width = s.width
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 1ul && r.result = p.bound.id &&
  valid_id p.source && valid_id p.left && valid_id p.right &&
  (binary p.source 102ul || binary p.source 103ul) &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  p.left.sort_tag = 5ul && p.left.op = 90ul && p.left.parameters = 0ul &&
  same_sort p.factor p.left && same_sort p.atom p.left &&
  unary p.factor 89ul &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
  same_sort p.bound p.source &&
  literal p.right && p.right.width = 0ul && p.right.number = I.one &&
  ((unary p.atom 89ul && p.atom.arg0 = p.bound.id &&
    (p.left.arity = 2ul ||
     (p.left.arity = 3ul && same_sort p.third p.left && p.left.arg2 = p.third.id))) ||
   (p.left.arity = 2ul && binary p.atom 90ul &&
    same_sort p.third p.left && unary p.third 89ul &&
    p.atom.arg0 = p.third.id && p.third.arg0 = p.bound.id &&
    same_sort p.right0 p.left && p.atom.arg1 = p.right0.id))

let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = existing 400ul p.bound.id in
  if checked p r then r else failed ()

let faithful (#a:Type) (p:request)
    (v:FStar.UInt32.t -> GTot (Q.seq a)) (element:FStar.UInt32.t -> GTot a)
  : GTot prop =
  v p.factor.id == [element p.factor.arg0] /\
  (if p.atom.op = 90ul then
     v p.third.id == [element p.bound.id] /\
     v p.atom.id == Q.concat (v p.third.id) (v p.right0.id) /\
     v p.left.id == Q.concat (v p.factor.id) (v p.atom.id)
   else
     v p.atom.id == [element p.bound.id] /\
     v p.left.id == Q.concat (v p.factor.id)
       (if p.left.arity = 2ul then v p.atom.id
        else Q.concat (v p.atom.id) (v p.third.id)))

val lemma_sound (#a:Type) (p:request) (r:plan)
    (v:FStar.UInt32.t -> GTot (Q.seq a)) (element:FStar.UInt32.t -> GTot a)
  : Lemma (requires checked p r /\ faithful p v element)
          (ensures B.access (v p.left.id) (I.v p.right.number) == Some (element r.result))
