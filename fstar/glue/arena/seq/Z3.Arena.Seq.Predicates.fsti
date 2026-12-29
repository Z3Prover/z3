module Z3.Arena.Seq.Predicates

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let same_sort (x y:node) =
  valid_id x && x.sort_tag = y.sort_tag && x.width = y.width
let empty (n:node) = n.op = 88ul && n.arity = 0ul
let boolean (r:plan) (b:bool) =
  r.kind = 4ul && r.number = (if b then I.one else I.zero)
let equality (r:plan) (x y:node) =
  r.kind = 310ul && r.operand = x.id && r.second = y.id
let extracted (p:request) =
  p.right.op = 100ul && p.right.arity = 3ul && p.right.parameters = 0ul &&
  p.right.arg0 = p.left.id
let front_pair (p:request) =
  binary p.left 90ul && binary p.atom 90ul && binary p.right 90ul &&
  same_sort p.atom p.left && p.atom.id = p.left.arg1 &&
  p.left.arg0 = p.right.arg0 && p.atom.arg0 = p.right.arg1

let self_replaced (p:request) =
  p.left.op = 132ul && p.left.arity = 3ul && p.left.parameters = 0ul &&
  same_sort p.factor p.left &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.right.id && p.left.arg2 = p.factor.id
let boundary (r:plan) (op:U.t) (x y:node) =
  r.kind = 315ul && r.opcode = op && r.operand = x.id && r.second = y.id

let checked (p:request) (r:plan) =
  r.rule = 400ul && binary p.source p.source.op && p.source.sort_tag = 0ul &&
  valid_id p.source && valid_id p.left && valid_id p.right &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id && p.left.sort_tag = 5ul &&
  (if p.source.op = 104ul then
     p.right.sort_tag = 6ul && p.right.high = p.left.width &&
     (((p.right.op = 92ul || p.right.op = 93ul) && p.right.arity = 0ul &&
       p.right.parameters = 0ul && boolean r (p.right.op = 93ul)) ||
      (unary p.right 105ul && same_sort p.right0 p.left &&
       p.right.arg0 = p.right0.id && equality r p.left p.right0))
   else if same_sort p.right p.left then
     if p.source.op = 106ul then
       ((empty p.right || p.left.id = p.right.id || extracted p || front_pair p) && boolean r true) ||
       (empty p.left && equality r p.right p.left)
     else if p.source.op = 107ul || p.source.op = 108ul then
       ((empty p.left || p.left.id = p.right.id) && boolean r true) ||
       (empty p.right && equality r p.left p.right) ||
       (self_replaced p && boundary r p.source.op p.factor p.right)
     else false
   else false)

let constant (b:bool) : plan =
  { (failed ()) with rule = 400ul; kind = 4ul; number = (if b then I.one else I.zero) }
let equal (x y:node) : plan =
  { (failed ()) with rule = 400ul; kind = 310ul; operand = x.id; second = y.id }
let candidate (p:request) : plan =
  if (p.source.op = 107ul || p.source.op = 108ul) && self_replaced p then
    { (failed ()) with rule = 400ul; kind = 315ul; opcode = p.source.op;
      operand = p.factor.id; second = p.right.id }
  else if p.source.op = 104ul then
    if p.right.op = 92ul || p.right.op = 93ul then constant (p.right.op = 93ul)
    else equal p.left p.right0
  else if p.left.id = p.right.id ||
          (p.source.op = 106ul && (extracted p || front_pair p)) ||
          (p.source.op = 106ul && empty p.right) ||
          ((p.source.op = 107ul || p.source.op = 108ul) && empty p.left)
  then constant true
  else if p.source.op = 106ul then equal p.right p.left else equal p.left p.right
let reduce (p:request) : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()

let faithful (#a:Type) (p:request) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int) : GTot prop =
  (empty p.left ==> v p.left.id == []) /\ (empty p.right ==> v p.right.id == []) /\
  (extracted p ==> v p.right.id ==
    Q.extract (v p.left.id) (integer p.right.arg1) (integer p.right.arg2)) /\
  (binary p.left 90ul ==> v p.left.id == Q.concat (v p.left.arg0) (v p.left.arg1)) /\
  (binary p.atom 90ul ==> v p.atom.id == Q.concat (v p.atom.arg0) (v p.atom.arg1)) /\
  (binary p.right 90ul ==> v p.right.id == Q.concat (v p.right.arg0) (v p.right.arg1)) /\
  (self_replaced p ==> v p.left.id ==
    Q.semantic_replace (v p.factor.id) (v p.right.id) (v p.factor.id))
let source (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot prop =
  if p.source.op = 104ul then
    if p.right.op = 92ul then False else if p.right.op = 93ul then True
    else v p.left.id == v p.right0.id
  else if p.source.op = 106ul then Q.semantic_contains (v p.left.id) (v p.right.id) = true
  else if p.source.op = 107ul then Q.semantic_prefix (v p.left.id) (v p.right.id) = true
  else Q.semantic_suffix (v p.left.id) (v p.right.id) = true
let target (#a:Type) (r:plan) (v:U.t -> GTot (list a)) : GTot prop =
  if r.kind = 4ul then r.number = I.one
  else if r.kind = 315ul then
    if r.opcode = 107ul then Q.semantic_prefix (v r.operand) (v r.second) = true
    else Q.semantic_suffix (v r.operand) (v r.second) = true
  else v r.operand == v r.second

val lemma_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int)
  : Lemma (requires checked p r /\ faithful p v integer)
          (ensures source p v <==> target r v)
