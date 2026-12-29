module Z3.Arena.FiniteSet.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base
module E = Z3.FiniteSet.EqualityDispatch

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

type extension = {
  packet: request;
  integer_sort: U.t; boolean_sort: U.t;
  function_dims: U.t; function_domain: U.t; function_range: U.t;
}

let int_node (p:extension) (n:node) =
  valid_id n && n.sort_tag = 1ul && n.sort_id = p.integer_sort
let int_set (p:extension) (n:node) =
  valid_id n && n.sort_tag = 7ul && n.width = p.integer_sort
let range_node (p:extension) (n lo hi:node) =
  int_set p n && binary n 127ul && int_node p lo && int_node p hi &&
  n.arg0 = lo.id && n.arg1 = hi.id
let singleton_node (p:extension) (n x:node) =
  int_set p n && unary n 121ul && int_node p x && n.arg0 = x.id
let extended_root (p:extension) =
  let q = p.packet in
  valid_id q.source && valid_id q.left && q.source.parameters = 0ul &&
  q.source.arg0 = q.left.id &&
  (q.source.arity = 1ul ||
   (q.source.arity = 2ul && valid_id q.right && q.source.arg1 = q.right.id))
let function_node (p:extension) (filter:bool) =
  let q = p.packet in
  q.left.sort_tag = 8ul && p.function_dims = 1ul &&
  p.function_domain = p.integer_sort &&
  p.function_range = (if filter then p.boolean_sort else p.integer_sort)
let input_set (p:extension) =
  let q = p.packet in
  int_set p q.right && same_set q.right q.source
let distributed_set (p:extension) =
  let q = p.packet in
  binary q.right q.right.op &&
  int_set p q.right0 && same_set q.right0 q.right &&
  int_set p q.right1 && same_set q.right1 q.right &&
  q.right.arg0 = q.right0.id && q.right.arg1 = q.right1.id

let classify_extension (p:extension) : U.t =
  let q = p.packet in
  if not (extended_root p) then 0ul
  else if q.source.op = 123ul && q.source.arity = 2ul &&
          same_set q.left q.source && same_set q.right q.source &&
          range_node p q.left q.factor q.atom && range_node p q.right q.right0 q.right1
  then 1ul
  else if q.source.op = 126ul && q.source.arity = 2ul &&
          q.source.sort_tag = 0ul && q.source.sort_id = p.boolean_sort &&
          int_node p q.left && range_node p q.right q.right0 q.right1
  then 2ul
  else if q.source.op = 128ul && q.source.arity = 1ul &&
          int_node p q.source && int_set p q.left
  then
    if empty_set q.left || singleton_node p q.left q.factor then 3ul
    else if range_node p q.left q.factor q.atom then 4ul else 0ul
  else if q.source.op = 129ul && q.source.arity = 2ul &&
          function_node p false && input_set p
  then
    if empty_set q.right || singleton_node p q.right q.right0 then 5ul
    else if q.right.op = 122ul && distributed_set p then 6ul else 0ul
  else if q.source.op = 130ul && q.source.arity = 2ul &&
          function_node p true && input_set p
  then
    if empty_set q.right then 7ul
    else if singleton_node p q.right q.right0 then 8ul
    else if (q.right.op = 122ul || q.right.op = 123ul || q.right.op = 124ul) &&
            distributed_set p then 9ul else 0ul
  else if q.source.op = 131ul && q.source.arity = 2ul &&
          q.source.sort_tag = 0ul && q.source.sort_id = p.boolean_sort &&
          same_set q.left q.right &&
          singleton_node p q.left q.factor && singleton_node p q.right q.right0
  then 10ul else 0ul

let faithful_extension (p:extension) (sets:U.t -> GTot (F.fset int))
                       (element:U.t -> GTot int) : GTot prop =
  let q = p.packet in
  (empty_set q.left ==> sets q.left.id == F.empty_set) /\
  (empty_set q.right ==> sets q.right.id == F.empty_set) /\
  (unary q.left 121ul ==> sets q.left.id == F.singleton (element q.factor.id)) /\
  (unary q.right 121ul ==> sets q.right.id == F.singleton (element q.right0.id)) /\
  (binary q.left 127ul ==>
     sets q.left.id == F.range_set (element q.factor.id) (element q.atom.id)) /\
  (binary q.right 127ul ==>
     sets q.right.id == F.range_set (element q.right0.id) (element q.right1.id)) /\
  (binary q.right 122ul ==> sets q.right.id == F.union (sets q.right0.id) (sets q.right1.id)) /\
  (binary q.right 123ul ==> sets q.right.id == F.intersect (sets q.right0.id) (sets q.right1.id)) /\
  (binary q.right 124ul ==> sets q.right.id == F.difference (sets q.right0.id) (sets q.right1.id))

let extension_source (p:extension) (sets:U.t -> GTot (F.fset int))
                     (f:int -> int) (predicate:int -> bool) : GTot (F.fset int) =
  let q = p.packet in
  if q.source.op = 123ul then F.intersect (sets q.left.id) (sets q.right.id)
  else if q.source.op = 129ul then F.map_set f (sets q.right.id)
  else F.filter_set predicate (sets q.right.id)

let extension_target_for (code:U.t) (p:extension) (sets:U.t -> GTot (F.fset int))
                     (element:U.t -> GTot int) (f:int -> int) (predicate:int -> bool)
  : GTot (F.fset int) =
  let q = p.packet in
  if code = 1ul then
    let l1, u1, l2, u2 = element q.factor.id, element q.atom.id,
                          element q.right0.id, element q.right1.id in
    F.range_set (if l1 <= l2 then l2 else l1) (if u1 <= u2 then u1 else u2)
  else if code = 5ul then
    if empty_set q.right then F.empty_set else F.singleton (f (element q.right0.id))
  else if code = 6ul then F.union (F.map_set f (sets q.right0.id)) (F.map_set f (sets q.right1.id))
  else if code = 7ul then F.empty_set
  else if code = 8ul then
    if predicate (element q.right0.id) then F.singleton (element q.right0.id) else F.empty_set
  else
    let a, b = F.filter_set predicate (sets q.right0.id), F.filter_set predicate (sets q.right1.id) in
    if q.right.op = 122ul then F.union a b
    else if q.right.op = 123ul then F.intersect a b else F.difference a b

let extension_target (p:extension) (sets:U.t -> GTot (F.fset int))
                     (element:U.t -> GTot int) (f:int -> int) (predicate:int -> bool)
  : GTot (F.fset int) =
  extension_target_for (classify_extension p) p sets element f predicate

let set_case (p:extension) (code:U.t) =
  let q = p.packet in
  if code = 1ul then q.source.op = 123ul && binary q.left 127ul && binary q.right 127ul
  else if code = 5ul then q.source.op = 129ul && (empty_set q.right || unary q.right 121ul)
  else if code = 6ul then q.source.op = 129ul && binary q.right 122ul
  else if code = 7ul then q.source.op = 130ul && empty_set q.right
  else if code = 8ul then q.source.op = 130ul && unary q.right 121ul
  else if code = 9ul then q.source.op = 130ul &&
    (binary q.right 122ul || binary q.right 123ul || binary q.right 124ul)
  else false

val lemma_extension_set (p:extension) (sets:U.t -> GTot (F.fset int))
                        (element:U.t -> GTot int) (f:int -> int) (predicate:int -> bool)
  : Lemma (requires faithful_extension p sets element /\
                    (classify_extension p = 1ul || classify_extension p = 5ul ||
                     classify_extension p = 6ul || classify_extension p = 7ul ||
                     classify_extension p = 8ul || classify_extension p = 9ul))
          (ensures extension_source p sets f predicate ==
                   extension_target p sets element f predicate)

val lemma_extension_member (p:extension) (sets:U.t -> GTot (F.fset int))
                           (element:U.t -> GTot int)
  : Lemma (requires faithful_extension p sets element /\ classify_extension p = 2ul)
          (ensures (F.mem (sets p.packet.right.id) (element p.packet.left.id) <==>
                    (element p.packet.right0.id <= element p.packet.left.id /\
                     element p.packet.left.id <= element p.packet.right1.id)))

val lemma_extension_equality (p:extension) (sets:U.t -> GTot (F.fset int))
                             (element:U.t -> GTot int)
  : Lemma (requires faithful_extension p sets element /\ classify_extension p = 10ul)
          (ensures ((sets p.packet.left.id == sets p.packet.right.id) <==>
                    (element p.packet.factor.id == element p.packet.right0.id)))

let rec finite_range (lo:int) (count:nat) : GTot (C.set int) (decreases count) =
  if count = 0 then C.emptyset else C.insert lo (finite_range (lo + 1) (count - 1))

let finite_interval (lo hi:int) : GTot (C.set int) =
  finite_range lo (if lo <= hi then hi - lo + 1 else 0)

let extension_size_model (p:extension) (element:U.t -> GTot int) : GTot (C.set int) =
  let q = p.packet in
  if empty_set q.left then C.emptyset
  else if unary q.left 121ul then C.singleton (element q.factor.id)
  else finite_interval (element q.factor.id) (element q.atom.id)

let extension_size_target (p:extension) (element:U.t -> GTot int) : GTot int =
  let q = p.packet in
  if empty_set q.left then 0 else if unary q.left 121ul then 1
  else let lo, hi = element q.factor.id, element q.atom.id in
       if lo <= hi then hi - lo + 1 else 0

val lemma_extension_size (p:extension) (sets:U.t -> GTot (F.fset int))
                         (element:U.t -> GTot int)
  : Lemma (requires faithful_extension p sets element /\
                    (classify_extension p = 3ul || classify_extension p = 4ul))
          (ensures C.cardinality (extension_size_model p element) == extension_size_target p element /\
                   (forall x. C.mem x (extension_size_model p element) <==> F.mem (sets p.packet.left.id) x))

type equality_node = {
  operation:U.t; carrier:U.t; left:U.t; right:U.t; identity:U.t; literal:I.t
}
type equality_packet = {
  n0:equality_node; n1:equality_node; n2:equality_node; n3:equality_node;
  n4:equality_node; n5:equality_node; n6:equality_node; n7:equality_node;
  n8:equality_node; n9:equality_node; n10:equality_node; n11:equality_node;
  n12:equality_node; n13:equality_node; n14:equality_node; n15:equality_node;
  n16:equality_node; n17:equality_node; n18:equality_node; n19:equality_node;
  n20:equality_node; n21:equality_node; n22:equality_node; n23:equality_node;
  n24:equality_node; n25:equality_node; n26:equality_node; n27:equality_node;
  n28:equality_node; n29:equality_node; n30:equality_node; n31:equality_node;
  source:U.t; target:U.t; value0:I.t; value1:I.t; value2:I.t
}

[@@"opaque_to_smt"]
let equality_get (p:equality_packet) (i:U.t) : equality_node =
  if i = 0ul then p.n0 else if i = 1ul then p.n1
  else if i = 2ul then p.n2 else if i = 3ul then p.n3
  else if i = 4ul then p.n4 else if i = 5ul then p.n5
  else if i = 6ul then p.n6 else if i = 7ul then p.n7
  else if i = 8ul then p.n8 else if i = 9ul then p.n9
  else if i = 10ul then p.n10 else if i = 11ul then p.n11
  else if i = 12ul then p.n12 else if i = 13ul then p.n13
  else if i = 14ul then p.n14 else if i = 15ul then p.n15
  else if i = 16ul then p.n16 else if i = 17ul then p.n17
  else if i = 18ul then p.n18 else if i = 19ul then p.n19
  else if i = 20ul then p.n20 else if i = 21ul then p.n21
  else if i = 22ul then p.n22 else if i = 23ul then p.n23
  else if i = 24ul then p.n24 else if i = 25ul then p.n25
  else if i = 26ul then p.n26 else if i = 27ul then p.n27
  else if i = 28ul then p.n28 else if i = 29ul then p.n29
  else if i = 30ul then p.n30 else p.n31

let equality_set_carrier (s:U.t) = s = 3ul || s = 5ul
let equality_element_carrier (s:U.t) = if s = 3ul then 1ul else 4ul
let equality_child (p:equality_packet) (i j carrier:U.t) =
  U.lt j i && (equality_get p j).carrier = carrier
let equality_valid_node (p:equality_packet) (i:U.t) =
  let n = equality_get p i in
  if n.operation = 0ul then n.carrier = 0ul
  else if n.operation = 1ul then equality_set_carrier n.carrier
  else if n.operation = 2ul then n.carrier = 1ul
  else if n.operation = 3ul || n.operation = 42ul || n.operation = 43ul then n.carrier = 2ul
  else if n.operation = 4ul then
    (n.carrier = 1ul || n.carrier = 4ul) && U.lte n.identity 1ul
  else if n.operation = 5ul then n.carrier = 1ul
  else if n.operation = 10ul then equality_set_carrier n.carrier
  else if n.operation = 11ul then equality_set_carrier n.carrier &&
    equality_child p i n.left (equality_element_carrier n.carrier)
  else if n.operation = 12ul || n.operation = 13ul || n.operation = 14ul then
    equality_set_carrier n.carrier &&
    equality_child p i n.left n.carrier && equality_child p i n.right n.carrier
  else if n.operation = 15ul then equality_set_carrier n.carrier &&
    equality_child p i n.left (if n.carrier = 3ul then 6ul else 7ul) &&
    (equality_get p n.left).operation = 20ul &&
    equality_child p i n.right n.carrier
  else if n.operation = 20ul then
    (n.carrier = 6ul || n.carrier = 7ul) && equality_child p i n.left 2ul
  else if n.operation = 30ul then n.carrier = 2ul && U.lt n.left i &&
    equality_set_carrier (equality_get p n.left).carrier &&
    equality_child p i n.right (equality_get p n.left).carrier
  else if n.operation = 31ul then n.carrier = 2ul && U.lt n.left i &&
    ((equality_get p n.left).carrier = 1ul || (equality_get p n.left).carrier = 4ul) &&
    equality_child p i n.right (equality_get p n.left).carrier
  else if n.operation = 32ul || n.operation = 33ul ||
          n.operation = 34ul || n.operation = 35ul then
    n.carrier = 2ul && equality_child p i n.left 1ul && equality_child p i n.right 1ul
  else if n.operation = 36ul || n.operation = 37ul || n.operation = 38ul then
    n.carrier = 2ul && equality_child p i n.left 2ul && equality_child p i n.right 2ul
  else if n.operation = 39ul then n.carrier = 2ul && equality_child p i n.left 2ul
  else if n.operation = 40ul then n.carrier = 1ul && equality_child p i n.left 4ul
  else n.operation = 41ul && n.carrier = 4ul && equality_child p i n.left 1ul

let rec equality_valid_nodes (p:equality_packet) (i:U.t{U.v i <= 32}) : Tot bool
  (decreases (32 - U.v i)) =
  if i = 32ul then true
  else equality_valid_node p i && equality_valid_nodes p (U.add i 1ul)

type equality_ground = { supported:bool; member0:bool; member1:bool; member2:bool }
let equality_no_ground () : equality_ground =
  { supported=false; member0=false; member1=false; member2=false }

let rec equality_evaluate_ground (p:equality_packet) (i:U.t) : Tot equality_ground
  (decreases (U.v i)) =
  if U.lte 32ul i then equality_no_ground () else
  let n = equality_get p i in
  if n.carrier <> 3ul then equality_no_ground ()
  else if n.operation = 10ul then { (equality_no_ground ()) with supported=true }
  else if n.operation = 11ul && U.lt n.left i then
    let x = equality_get p n.left in
    if x.operation <> 5ul then equality_no_ground () else
    let a, b, c = x.literal = p.value0, x.literal = p.value1, x.literal = p.value2 in
    { supported=a || b || c; member0=a; member1=b; member2=c }
  else if (n.operation = 12ul || n.operation = 13ul || n.operation = 14ul) &&
          U.lt n.left i && U.lt n.right i then
    let a, b = equality_evaluate_ground p n.left, equality_evaluate_ground p n.right in
    { supported=a.supported && b.supported;
      member0=(if n.operation = 12ul then a.member0 || b.member0
               else if n.operation = 13ul then a.member0 && b.member0
               else a.member0 && not b.member0);
      member1=(if n.operation = 12ul then a.member1 || b.member1
               else if n.operation = 13ul then a.member1 && b.member1
               else a.member1 && not b.member1);
      member2=(if n.operation = 12ul then a.member2 || b.member2
               else if n.operation = 13ul then a.member2 && b.member2
               else a.member2 && not b.member2) }
  else equality_no_ground ()

let equality_same_ground (a b:equality_ground) =
  a.member0 = b.member0 && a.member1 = b.member1 && a.member2 = b.member2
let equality_distinct_values (p:equality_packet) =
  p.value0 <> p.value1 && p.value0 <> p.value2 && p.value1 <> p.value2

let equality_bound (p:equality_packet) (i index:U.t) =
  U.lt i 32ul && (equality_get p i).operation = 4ul &&
  (equality_get p i).identity = index
let equality_independent (p:equality_packet) (i:U.t) =
  U.lt i 32ul &&
  ((equality_get p i).operation = 2ul || (equality_get p i).operation = 5ul)
let equality_bound_zero (p:equality_packet) (i:U.t) =
  equality_bound p i 0ul ||
  (U.lt i 32ul && (equality_get p i).operation = 40ul &&
   equality_bound p (equality_get p i).left 0ul)
let equality_lower (p:equality_packet) (i:U.t) =
  let n = equality_get p i in
  if n.operation = 32ul && equality_bound_zero p n.right && equality_independent p n.left
  then n.left
  else if n.operation = 33ul && equality_bound_zero p n.left && equality_independent p n.right
  then n.right else 32ul
let equality_upper (p:equality_packet) (i:U.t) =
  let n = equality_get p i in
  if n.operation = 32ul && equality_bound_zero p n.left && equality_independent p n.right
  then n.right
  else if n.operation = 33ul && equality_bound_zero p n.right && equality_independent p n.left
  then n.left else 32ul
let equality_point (p:equality_packet) (i:U.t) =
  let n = equality_get p i in
  if n.operation = 31ul && equality_bound_zero p n.left && equality_independent p n.right
  then n.right
  else if n.operation = 31ul && equality_bound_zero p n.right && equality_independent p n.left
  then n.left
  else if n.operation = 36ul then
    let a, b = equality_lower p n.left, equality_upper p n.right in
    let c, d = equality_upper p n.left, equality_lower p n.right in
    if a = b && U.lt a 32ul then a
    else if c = d && U.lt c 32ul then c else 32ul
  else 32ul

type equality_decision = {
  kind:U.t; operand:U.t; domain:U.t; guard:U.t; tail:U.t; binder:U.t
}
let equality_refuse () : equality_decision =
  { kind=0ul; operand=32ul; domain=32ul; guard=32ul; tail=32ul; binder=32ul }

let equality_maximum (p:equality_packet) (body domain:U.t) =
  let q = equality_get p body in
  let inner = equality_get p q.left in
  let binder = equality_get p inner.left in
  let bound = equality_get p binder.left in
  q.operation = 30ul && q.right = domain &&
  inner.operation = 15ul && inner.carrier = 3ul && inner.right = domain &&
  binder.operation = 20ul && binder.carrier = 6ul &&
  bound.operation = 32ul && equality_bound p bound.left 0ul &&
  equality_bound p bound.right 1ul && (equality_get p domain).operation = 1ul

let equality_candidate (p:equality_packet) : equality_decision =
  let a, b = equality_get p p.source, equality_get p p.target in
  let failure = equality_refuse () in
  if (a.operation = 10ul && b.operation = 11ul) ||
     (a.operation = 11ul && b.operation = 10ul)
  then { failure with kind=1ul }
  else if a.operation = 15ul then
    let binder = equality_get p a.left in
    let body = equality_get p binder.left in
    let common = { failure with domain=a.right; binder=a.left } in
    if b.operation = 10ul && (equality_get p a.right).operation = 10ul
    then { common with kind=4ul }
    else if p.target = a.right && body.operation = 3ul
    then { common with kind=5ul; guard=binder.left }
    else if b.operation = 10ul && U.lt (equality_point p binder.left) 32ul
    then { common with kind=(if a.carrier = 3ul then 6ul else 7ul);
                       operand=equality_point p binder.left }
    else if b.operation = 10ul && a.carrier = 3ul &&
            equality_maximum p binder.left a.right
    then { common with kind=8ul }
    else if p.target = a.right && (body.operation = 37ul || body.operation = 38ul) &&
            (equality_get p body.left).operation = 3ul
    then { common with kind=(if body.operation = 38ul then 9ul else 10ul);
                       guard=body.left; tail=body.right }
    else failure
  else
    let x, y = equality_evaluate_ground p p.source, equality_evaluate_ground p p.target in
    if x.supported && y.supported && equality_distinct_values p
    then { failure with kind=(if equality_same_ground x y then 2ul else 3ul) }
    else failure

let classify_equality (p:equality_packet) : equality_decision =
  if U.lt p.source 32ul && U.lt p.target 32ul &&
     equality_set_carrier (equality_get p p.source).carrier &&
     (equality_get p p.source).carrier = (equality_get p p.target).carrier &&
     equality_valid_nodes p 0ul
  then equality_candidate p else equality_refuse ()

(* Native identities are model keys, not de Bruijn binders. *)
let equality_key (p:equality_packet) (i:U.t) : GTot Z3.Ast.Syntax.expr =
  let n = equality_get p i in
  let s = if n.carrier = 2ul then Z3.Ast.Syntax.bool_sort
          else if equality_set_carrier n.carrier then
            Z3.Ast.Syntax.SortApp Z3.Ast.Syntax.FiniteSetSymbol [E.integer_sort]
          else E.integer_sort in
  Z3.Ast.Syntax.Var (U.v n.identity) s

let rec equality_integer (p:equality_packet) (i:U.t) : GTot E.integer
  (decreases (U.v i)) =
  if U.lte 32ul i then E.Number 0 else
  let n = equality_get p i in
  if n.operation = 2ul then E.Parameter (equality_key p i)
  else if n.operation = 4ul then E.Bound (U.v n.identity)
  else if n.operation = 5ul then E.Number (I.v n.literal)
  else if (n.operation = 40ul || n.operation = 41ul) && U.lt n.left i
  then equality_integer p n.left
  else E.Number 0

let rec equality_set (p:equality_packet) (i:U.t) : GTot E.set_term
  (decreases (U.v i)) =
  if U.lte 32ul i then E.Empty else
  let n = equality_get p i in
  if n.operation = 1ul then E.SetAtom (equality_key p i)
  else if n.operation = 11ul && U.lt n.left i then E.Singleton (equality_integer p n.left)
  else if (n.operation = 12ul || n.operation = 13ul || n.operation = 14ul) &&
          U.lt n.left i && U.lt n.right i then
    let a, b = equality_set p n.left, equality_set p n.right in
    if n.operation = 12ul then E.Union a b
    else if n.operation = 13ul then E.Intersect a b else E.Difference a b
  else if n.operation = 15ul && U.lt n.left i && U.lt n.right i &&
          U.lt (equality_get p n.left).left n.left
  then E.Filter (equality_formula p (equality_get p n.left).left) (equality_set p n.right)
  else E.Empty
and equality_formula (p:equality_packet) (i:U.t) : GTot E.formula
  (decreases (U.v i)) =
  if U.lte 32ul i then E.Boolean false else
  let n = equality_get p i in
  if n.operation = 3ul then E.BooleanAtom (equality_key p i)
  else if n.operation = 42ul then E.Boolean true
  else if n.operation = 43ul then E.Boolean false
  else if n.operation = 39ul && U.lt n.left i then E.Not (equality_formula p n.left)
  else if U.lt n.left i && U.lt n.right i then
    if n.operation = 30ul then E.SetEqual (equality_set p n.left) (equality_set p n.right)
    else if n.operation = 31ul then E.IntegerEqual (equality_integer p n.left) (equality_integer p n.right)
    else if n.operation = 32ul then E.LessEqual (equality_integer p n.left) (equality_integer p n.right)
    else if n.operation = 33ul then E.LessEqual (equality_integer p n.right) (equality_integer p n.left)
    else if n.operation = 34ul then E.Not (E.LessEqual (equality_integer p n.right) (equality_integer p n.left))
    else if n.operation = 35ul then E.Not (E.LessEqual (equality_integer p n.left) (equality_integer p n.right))
    else if n.operation = 36ul then E.And [equality_formula p n.left; equality_formula p n.right]
    else if n.operation = 37ul then E.Or [equality_formula p n.left; equality_formula p n.right]
    else if n.operation = 38ul then E.Implies (equality_formula p n.left) (equality_formula p n.right)
    else E.Boolean false
  else E.Boolean false

let equality_source (p:equality_packet) : GTot E.formula =
  E.SetEqual (equality_set p p.source) (equality_set p p.target)

let equality_target (p:equality_packet) (r:equality_decision) : GTot E.formula =
  if r.kind = 1ul || r.kind = 3ul then E.Boolean false
  else if r.kind = 2ul || r.kind = 4ul then E.Boolean true
  else if r.kind = 5ul then
    E.Or [equality_formula p r.guard; E.SetEqual (equality_set p r.domain) E.Empty]
  else if r.kind = 6ul || r.kind = 7ul then
    E.Not (E.Member (equality_integer p r.operand) (equality_set p r.domain))
  else if r.kind = 8ul then E.SetEqual (equality_set p r.domain) E.Empty
  else
    let guard = equality_formula p r.guard in
    E.Or [(if r.kind = 9ul then E.Not guard else guard);
          E.SetEqual (E.Filter (equality_formula p r.tail) (equality_set p r.domain))
                     (equality_set p r.domain)]

val lemma_equality (p:equality_packet) (m:E.model)
  : Lemma (requires (classify_equality p).kind <> 0ul)
          (ensures E.meaning m [] (equality_source p) <==>
                   E.meaning m [] (equality_target p (classify_equality p)))
