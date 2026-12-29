module Z3.Arena.Seq.MapLength

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 313ul &&
  valid_id p.source && valid_id p.left && valid_id p.factor &&
  unary p.source 91ul && p.source.sort_tag = 1ul && p.source.width = 0ul &&
  p.source.arg0 = p.left.id && p.left.sort_tag = 5ul &&
  p.left.arg0 = p.factor.id && p.factor.sort_tag = 4ul &&
  (if binary p.left 117ul then
     valid_id p.atom && p.atom.sort_tag = 5ul &&
     p.left.arg1 = p.atom.id && r.operand = p.atom.id
   else
     p.left.op = 118ul && p.left.arity = 3ul && p.left.parameters = 0ul &&
     valid_id p.atom && valid_id p.bound &&
     p.atom.sort_tag = 1ul && p.atom.width = 0ul && p.bound.sort_tag = 5ul &&
     p.left.arg1 = p.atom.id && p.left.arg2 = p.bound.id && r.operand = p.bound.id)
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 313ul;
      operand = (if p.left.op = 117ul then p.atom.id else p.bound.id) } in
  if checked p r then r else failed ()
let faithful (#a #b:Type) (p:request)
    (input:U.t -> GTot (list a)) (output:U.t -> GTot (list b))
    (f:a -> b) (fi:int -> a -> b) (index:int) : GTot prop =
  if p.left.op = 117ul then
    output p.left.id == Q.map f (input p.atom.id)
  else output p.left.id == Q.mapi fi index (input p.bound.id)
let source (#b:Type) (p:request) (output:U.t -> GTot (list b)) : GTot int =
  Q.len (output p.left.id)
let plan_value (#a:Type) (r:plan) (input:U.t -> GTot (list a)) : GTot int =
  Q.len (input r.operand)

val lemma_sound (#a #b:eqtype) (p:request) (r:plan)
    (input:U.t -> GTot (list a)) (output:U.t -> GTot (list b))
    (f:a -> b) (fi:int -> a -> b) (index:int)
  : Lemma (requires checked p r /\ faithful p input output f fi index)
          (ensures source p output == plan_value r input)
