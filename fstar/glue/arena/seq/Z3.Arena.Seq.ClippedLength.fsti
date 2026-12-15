module Z3.Arena.Seq.ClippedLength

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 312ul &&
  valid_id p.source && valid_id p.left && valid_id p.factor &&
  valid_id p.atom && valid_id p.bound &&
  unary p.source 91ul && p.source.sort_tag = 1ul && p.source.width = 0ul &&
  p.source.arg0 = p.left.id &&
  p.left.op = 100ul && p.left.arity = 3ul && p.left.parameters = 0ul &&
  p.left.sort_tag = 5ul && p.factor.sort_tag = 5ul && p.factor.width = p.left.width &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id && p.left.arg2 = p.bound.id &&
  literal p.atom && p.atom.width = 0ul && p.atom.number = I.zero &&
  literal p.bound && p.bound.width = 0ul && I.lte I.zero p.bound.number &&
  r.operand = p.factor.id && r.second = p.bound.id
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 312ul;
      operand = p.factor.id; second = p.bound.id } in
  if checked p r then r else failed ()
let faithful (#a:Type) (p:request) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int) : GTot prop =
  (literal p.atom ==> integer p.atom.id == I.v p.atom.number) /\
  (literal p.bound ==> integer p.bound.id == I.v p.bound.number) /\
  v p.left.id == Q.extract (v p.factor.id) (integer p.atom.id) (integer p.bound.id)
let source (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot int =
  Q.len (v p.left.id)
let plan_value (#a:Type) (r:plan) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int) : GTot int =
  let length = Q.len (v r.operand) in
  if length <= integer r.second then length else integer r.second

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int)
  : Lemma (requires checked p r /\ faithful p v integer)
          (ensures source p v == plan_value r v integer)
