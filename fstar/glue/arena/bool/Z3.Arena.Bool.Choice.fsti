module Z3.Arena.Bool.Choice

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module U = FStar.UInt32
module B = Z3.Arena.Pb.Rewriter

type node = {
  id:U.t; sort:U.t; kind:U.t; op:U.t; arity:U.t; parameters:U.t;
  arg0:U.t; arg1:U.t; arg2:U.t; input_kind:U.t;
  literal:bool; magnitude:U.t; negative:bool;
}
type packet = {
  source:node; target:node; left:node; right:node; inner:node;
  first:B.packet; second:B.packet; third:B.packet; fourth:B.packet;
  leaf0:U.t; leaf1:U.t; leaf2:U.t; leaf3:U.t;
}
let valid_id (id:U.t) = U.lt id 3758096384ul
let valid (n:node) = valid_id n.id
let constant (n:node) (value:bool) =
  valid n && n.kind=0ul && n.parameters=0ul && n.arity=0ul &&
  n.op=(if value then 4ul else 5ul)
let integer_arguments (p:packet) =
  valid p.left && valid p.right && p.left.kind=1ul && p.right.kind=1ul &&
  p.left.sort=p.right.sort && p.source.input_kind=1ul &&
  p.source.arg0=p.left.id && p.source.arg1=p.right.id
let literal_equal (a b:node) =
  a.magnitude=b.magnitude && (a.magnitude=0ul || a.negative=b.negative)
let duplicate (n:node) =
  n.arg0=n.arg1 || n.arg0=n.arg2 || n.arg1=n.arg2
let reversed_equality (p:packet) =
  valid p.inner && p.inner.kind=0ul && p.inner.sort=p.source.sort &&
  p.inner.op=2ul && p.inner.arity=2ul && p.inner.parameters=0ul &&
  p.inner.input_kind=1ul && p.target.op=6ul && p.target.arity=1ul &&
  p.target.arg0=p.inner.id &&
  ((p.inner.arg0=p.source.arg0 && p.inner.arg1=p.source.arg1) ||
   (p.inner.arg0=p.source.arg1 && p.inner.arg1=p.source.arg0))
let check (p:packet) =
  valid p.source && valid p.target && p.source.parameters=0ul &&
  p.target.parameters=0ul && p.source.sort=p.target.sort &&
  p.source.kind=p.target.kind &&
  (if p.source.kind=1ul || p.source.kind=2ul then
     p.source.op=1ul && p.source.arity=3ul &&
     valid_id p.leaf0 && valid_id p.leaf1 && valid_id p.leaf2 && valid_id p.leaf3 &&
     B.check p.first && B.check p.second && B.check p.third && B.check p.fourth
   else p.source.kind=0ul &&
     (if p.source.op=2ul then
        p.source.arity=2ul && integer_arguments p &&
        (if p.source.arg0=p.source.arg1 then constant p.target true
         else p.left.literal && p.right.literal &&
           constant p.target (literal_equal p.left p.right))
      else p.source.op=3ul &&
        (if p.source.arity=3ul then
           (p.source.input_kind=0ul || (p.source.input_kind=1ul && duplicate p.source)) &&
           constant p.target false
         else p.source.arity=2ul && integer_arguments p && reversed_equality p)))

noeq type interpretation (a:Type0) = {
  integer:U.t -> GTot int; boolean:U.t -> GTot bool; scalar:U.t -> GTot a
}
noeq type observation (a:Type0) =
  | Integer : int -> observation a
  | Boolean : bool -> observation a
  | Scalar : a -> observation a
let literal_value (n:node) : GTot int = if n.negative then -(U.v n.magnitude) else U.v n.magnitude
let integer (#a:Type0) (m:interpretation a) (p:packet) (id:U.t) : GTot int =
  if id=p.left.id && p.left.literal then literal_value p.left
  else if id=p.right.id && p.right.literal then literal_value p.right
  else m.integer id
let selector (p:B.packet) (target:bool) (x y z:bool) : GTot bool =
  (B.meaning p (if target then p.target else p.source) x y z).holds
let selected (p:packet) (target:bool) (x y z:bool) : GTot U.t =
  if selector p.first target x y z then p.leaf0
  else if selector p.second target x y z then p.leaf1
  else if selector p.third target x y z then p.leaf2 else p.leaf3
let choice (#a:Type0) (m:interpretation a) (p:packet) (target:bool) (x y z:bool) : GTot int =
  m.integer (selected p target x y z)
let distinct (a b c:int) = a<>b && a<>c && b<>c
let source_value (#a:Type0) (m:interpretation a) (p:packet) (x y z:bool) : GTot (observation a) =
  if p.source.kind=1ul then Integer (choice m p false x y z)
  else if p.source.kind=2ul then Scalar (m.scalar (selected p false x y z))
  else let a, b, c = p.source.arg0, p.source.arg1, p.source.arg2 in
    Boolean (
      if p.source.op=2ul then integer m p a=integer m p b
      else if p.source.input_kind=0ul then
        let a, b, c = m.boolean a, m.boolean b, m.boolean c in
        a<>b && a<>c && b<>c
      else if p.source.arity=2ul then integer m p a<>integer m p b
      else distinct (integer m p a) (integer m p b) (integer m p c))
let target_value (#a:Type0) (m:interpretation a) (p:packet) (x y z:bool) : GTot (observation a) =
  if p.target.kind=1ul then Integer (choice m p true x y z)
  else if p.target.kind=2ul then Scalar (m.scalar (selected p true x y z))
  else Boolean (
    if p.target.op=6ul then
      not (integer m p p.inner.arg0=integer m p p.inner.arg1)
    else p.target.op=4ul)
val lemma_check (#a:Type0) (m:interpretation a) (p:packet) (x y z:bool)
  : Lemma (requires check p) (ensures source_value m p x y z == target_value m p x y z)
