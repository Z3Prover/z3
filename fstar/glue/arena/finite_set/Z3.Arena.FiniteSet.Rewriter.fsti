module Z3.Arena.FiniteSet.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32

type node = {
  id: U.t; op: U.t; sort_tag: U.t; sort_id: U.t; width: U.t;
  arity: U.t; parameters: U.t; arg0: U.t; arg1: U.t;
}
type request = {
  source: node; left: node; right: node; factor: node; atom: node;
  right0: node; right1: node;
}
let valid_id (n:node) = U.lt n.id 3758096384ul
let unary (n:node) (op:U.t) = n.op = op && n.arity = 1ul && n.parameters = 0ul
let binary (n:node) (op:U.t) = n.op = op && n.arity = 2ul && n.parameters = 0ul

(* FiniteSet tag 7; width is the element sort identity, not a cardinality. *)
let same_set (n s:node) =
  valid_id n && n.sort_tag = 7ul && s.sort_tag = 7ul &&
  n.sort_id = s.sort_id && n.width = s.width
let empty_set (n:node) = n.op = 120ul && n.arity = 0ul && n.parameters = 1ul
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id
let boolean (r:plan) (b:bool) = r.kind = 4ul && r.number = (if b then I.one else I.zero)
let equality (r:plan) (x y:node) =
  r.kind = 310ul && r.operand = x.id && r.second = y.id
let opposite (outer inner:U.t) =
  (outer = 122ul && inner = 123ul) || (outer = 123ul && inner = 122ul)
let left_absorption (p:request) =
  binary p.left p.left.op && opposite p.source.op p.left.op &&
  same_set p.factor p.left && same_set p.atom p.left &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
  (p.right.id = p.factor.id || p.right.id = p.atom.id)
let right_absorption (p:request) =
  binary p.right p.right.op && opposite p.source.op p.right.op &&
  same_set p.right0 p.right && same_set p.right1 p.right &&
  p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id &&
  (p.left.id = p.right0.id || p.left.id = p.right1.id)

let checked (p:request) (r:plan) =
  r.rule = 500ul && valid_id p.source && valid_id p.left && valid_id p.right &&
  p.source.arity = 2ul && p.source.parameters = 0ul &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  (if p.source.sort_tag = 7ul then
     same_set p.left p.source && same_set p.right p.source &&
     (if p.source.op = 122ul || p.source.op = 123ul then
        (p.left.id = p.right.id && selects r p.left) ||
        (empty_set p.left && selects r (if p.source.op = 122ul then p.right else p.left)) ||
        (empty_set p.right && selects r (if p.source.op = 122ul then p.left else p.right)) ||
        (left_absorption p && selects r p.right) ||
        (right_absorption p && selects r p.left)
      else if p.source.op = 124ul then
        (p.left.id = p.right.id && r.kind = 400ul) ||
        ((empty_set p.left || empty_set p.right) && selects r p.left)
      else false)
   else if p.source.sort_tag = 0ul && p.source.op = 125ul then
     same_set p.right p.left &&
     (((p.left.id = p.right.id || empty_set p.left) && boolean r true) ||
      (empty_set p.right && equality r p.left p.right) ||
      (r.kind = 402ul && r.operand = p.left.id && r.second = p.right.id))
   else if p.source.sort_tag = 0ul && p.source.op = 126ul then
     p.right.sort_tag = 7ul && p.right.width = p.left.sort_id &&
     ((empty_set p.right && boolean r false) ||
      (unary p.right 121ul && valid_id p.right0 &&
       p.right.arg0 = p.right0.id && p.right0.sort_id = p.left.sort_id &&
       equality r p.left p.right0) ||
      ((p.right.op = 122ul || p.right.op = 123ul || p.right.op = 124ul) &&
       binary p.right p.right.op && same_set p.right0 p.right && same_set p.right1 p.right &&
       p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id &&
       r.kind = 403ul && r.opcode = p.right.op && r.operand = p.right0.id &&
       r.second = p.right1.id && r.third = p.left.id))
   else false)

let constant (kind:U.t) (one:bool) : plan =
  { (failed ()) with rule = 500ul; kind = kind; number = (if one then I.one else I.zero) }

let candidate (p:request) : plan =
  if p.source.op = 122ul || p.source.op = 123ul then
    if p.left.id = p.right.id then existing 500ul p.left.id
    else if empty_set p.left then existing 500ul (if p.source.op = 122ul then p.right.id else p.left.id)
    else if empty_set p.right then existing 500ul (if p.source.op = 122ul then p.left.id else p.right.id)
    else existing 500ul (if left_absorption p then p.right.id else p.left.id)
  else if p.source.op = 124ul then
    if p.left.id = p.right.id then constant 400ul false else existing 500ul p.left.id
  else if p.source.op = 125ul then
    if p.left.id = p.right.id || empty_set p.left then constant 4ul true
    else { (failed ()) with rule = 500ul; kind = (if empty_set p.right then 310ul else 402ul);
                           operand = p.left.id; second = p.right.id }
  else if p.source.op = 126ul then
    if empty_set p.right then constant 4ul false
    else if unary p.right 121ul then
      { (failed ()) with rule = 500ul; kind = 310ul; operand = p.left.id; second = p.right0.id }
    else { (failed ()) with rule = 500ul; kind = 403ul; opcode = p.right.op;
                           operand = p.right0.id; second = p.right1.id; third = p.left.id }
  else failed ()

let reduce (p:request) : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()

type sort_ids = {
  source_sort: U.t; left_sort: U.t; right_sort: U.t; factor_sort: U.t;
  atom_sort: U.t; right0_sort: U.t; right1_sort: U.t;
}
let typed_node (n:Z3.Arena.Protocol.node) (sort_id:U.t) : node = {
  id = n.id; op = n.op; sort_tag = n.sort_tag; sort_id = sort_id; width = n.width;
  arity = n.arity; parameters = n.parameters; arg0 = n.arg0; arg1 = n.arg1;
}
let typed_request (p:Z3.Arena.Protocol.request) (ids:sort_ids) : request = {
    source = typed_node p.source ids.source_sort; left = typed_node p.left ids.left_sort;
    right = typed_node p.right ids.right_sort; factor = typed_node p.factor ids.factor_sort;
    atom = typed_node p.atom ids.atom_sort; right0 = typed_node p.right0 ids.right0_sort;
    right1 = typed_node p.right1 ids.right1_sort;
}
let transport (p:Z3.Arena.Protocol.request) (ids:sort_ids)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked (typed_request p ids) r} =
  reduce (typed_request p ids)

let faithful (#a:Type0) (p:request) (v:U.t -> a -> GTot bool)
             (eq:a -> a -> GTot bool) (element:U.t -> GTot a) : GTot prop =
  (forall x. (empty_set p.left ==> not (v p.left.id x)) /\
             (empty_set p.right ==> not (v p.right.id x)) /\
             (binary p.left 122ul ==> v p.left.id x = (v p.factor.id x || v p.atom.id x)) /\
             (binary p.left 123ul ==> v p.left.id x = (v p.factor.id x && v p.atom.id x)) /\
             (binary p.right 122ul ==> v p.right.id x = (v p.right0.id x || v p.right1.id x)) /\
             (binary p.right 123ul ==> v p.right.id x = (v p.right0.id x && v p.right1.id x)) /\
             (binary p.right 124ul ==> v p.right.id x = (v p.right0.id x && not (v p.right1.id x))) /\
             (unary p.right 121ul ==> v p.right.id x = eq x (element p.right0.id)))

let source_set (#a:Type0) (p:request) (v:U.t -> a -> GTot bool) (x:a) : GTot bool =
  if p.source.op = 122ul then v p.left.id x || v p.right.id x
  else if p.source.op = 123ul then v p.left.id x && v p.right.id x
  else v p.left.id x && not (v p.right.id x)

let target_set (#a:Type0) (r:plan) (v:U.t -> a -> GTot bool) (x:a) : GTot bool =
  if r.kind = 1ul then v r.result x else false

val lemma_set_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                    (eq:a -> a -> GTot bool) (element:U.t -> GTot a) (x:a)
  : Lemma (requires checked p r /\ p.source.sort_tag = 7ul /\ faithful p v eq element)
          (ensures source_set p v x = target_set r v x)

let target_subset (#a:Type0) (r:plan) (v:U.t -> a -> GTot bool) : GTot prop =
  if r.kind = 4ul then r.number = I.one
  else if r.kind = 310ul then forall x. v r.operand x = v r.second x
  else forall x. (v r.operand x && v r.second x) = v r.operand x

val lemma_subset_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                       (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 125ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures (forall x. v p.left.id x ==> v p.right.id x) <==> target_subset r v)

let target_membership (#a:Type0) (r:plan) (v:U.t -> a -> GTot bool)
                      (eq:a -> a -> GTot bool) (element:U.t -> GTot a) : GTot bool =
  if r.kind = 4ul then false
  else if r.kind = 310ul then eq (element r.operand) (element r.second)
  else if r.opcode = 122ul then v r.operand (element r.third) || v r.second (element r.third)
  else if r.opcode = 123ul then v r.operand (element r.third) && v r.second (element r.third)
  else v r.operand (element r.third) && not (v r.second (element r.third))

val lemma_membership_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                           (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 126ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures v p.right.id (element p.left.id) = target_membership r v eq element)
