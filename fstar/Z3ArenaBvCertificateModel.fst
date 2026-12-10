module Z3ArenaBvCertificateModel

// Fail-closed semantic certificates. No dependency on the runtime producer.
// The caller supplies a faithful semantic snapshot of the native AST views.
// In particular operands contains ALL children, not just arg0/arg1/arg2.
// The snapshot and native plan interpretation are trusted boundaries; no
// semantic equation about an external division-by-zero function is assumed.
// Typed source/plan projections enlarge the SMT context beyond the scalar
// semantic library; keep its resource limit local to this certificate module.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 200"

open Z3ArenaPilot
module N = FStar.UInt32
module J = FStar.Int32
module U = FStar.UInt
module L = FStar.List.Tot.Base
module M = FStar.Math.Lemmas
module E = Z3ArenaBvSemantics
module V = FStar.BitVector
module S = FStar.Seq.Base

noeq type semantic_snapshot = {
  value: N.t -> GTot int;
  operands: N.t -> GTot (list int);
  top_operands: list int;
  children: N.t -> GTot (list N.t);
  top_children: list N.t;
  width_of: N.t -> GTot nat;
  sort_of: N.t -> GTot nat;
  external0: w:pos -> opcode:N.t -> U.uint_t w -> GTot (U.uint_t w)
}


let bv_node (n:node) : Tot bool = valid_id n && n.sort_tag=3ul && N.gt n.width 0ul
let same_width (a b:node) : Tot bool = bv_node a && bv_node b && a.width=b.width
let unary_shape (p:request) : Tot bool = bv_node p.source && bv_node p.left &&
  p.source.arity=1ul && p.source.parameters=0ul && p.source.arg0=p.left.id && p.source.width=p.left.width
let binary_shape (p:request) : Tot bool = bv_node p.source && same_width p.left p.right &&
  p.source.width=p.left.width && p.source.arity=2ul && p.source.parameters=0ul &&
  p.source.arg0=p.left.id && p.source.arg1=p.right.id
let numeral_flag (n:node) (mask:N.t) : Tot bool = n.op=76ul && n.arity=0ul && n.parameters=2ul && N.logand n.constant mask<>0ul
let zero_flag (n:node) : Tot bool = numeral_flag n 1ul
let one_flag (n:node) : Tot bool = numeral_flag n 2ul
let ones_flag (n:node) : Tot bool = numeral_flag n 4ul

let rec at (xs:list int) (i:nat) : GTot int (decreases xs) = match xs with
  | [] -> 0 | x::tail -> if i=0 then x else at tail (i-1)
let suffix (xs:list int) : GTot (list int) = match xs with | [] -> [] | _::tail -> tail
let child_suffix (xs:list N.t) : GTot (list N.t) = match xs with | [] -> [] | _::tail -> tail
let rec child_at (xs:list N.t) (i:nat) : GTot N.t (decreases xs) = match xs with
  | [] -> 0ul | x::tail -> if i=0 then x else child_at tail (i-1)
let rec child_values (m:semantic_snapshot) (ids:list N.t) : GTot (list int) (decreases ids) =
  match ids with | [] -> [] | id::tail -> m.value id :: child_values m tail
let rec children_width (m:semantic_snapshot) (ids:list N.t) : GTot nat (decreases ids) =
  match ids with | [] -> 0 | id::tail -> m.width_of id + children_width m tail
let rec concat_value (m:semantic_snapshot) (ids:list N.t) : GTot int (decreases ids) =
  match ids with | [] -> 0 | id::tail -> m.value id * pow2 (children_width m tail) + concat_value m tail
let rec repeated_ids (id:N.t) (count:nat) : GTot (list N.t) (decreases count) =
  if count=0 then [] else id::repeated_ids id (count-1)
let rec boolean_inputs (xs:list int)
  : GTot (bs:list bool{L.length bs=L.length xs}) (decreases xs) =
  match xs with | [] -> [] | x::tail -> (x=1)::boolean_inputs tail
// Native chunk operands retain their own widths, not the enclosing BV width.
// Zero-width fallback is unreachable under faithful positive BV children.
let rec native_chunks (m:semantic_snapshot) (ids:list N.t)
  : GTot (list (s:S.seq bool{S.length s>0})) (decreases ids) =
  match ids with | [] -> [] | id::tail ->
    (if m.width_of id=0 then S.create 1 false
     else U.to_vec #(m.width_of id) (E.int2bv_value (m.width_of id) (m.value id))) :: native_chunks m tail
let rec native_complement_width (pieces:list (s:S.seq bool{S.length s>0}))
  : Lemma (E.positive_pieces_width (E.nary_concat_complement pieces)==E.positive_pieces_width pieces)
    (decreases pieces) = match pieces with | [] -> () | _::tail -> native_complement_width tail
let truth_value (b:bool) : GTot int = if b then 1 else 0
let comparison_value (w:pos) (op:N.t) (x y:U.uint_t w) : GTot bool =
  let a = if N.gte op 32ul then E.signed_value w x else x in
  let b = if N.gte op 32ul then E.signed_value w y else y in
  if op=28ul || op=32ul then a<b else if op=29ul || op=33ul then a<=b
  else if op=30ul || op=34ul then b<a else b<=a
let bv_bit (w:pos) (x:U.uint_t w) (i:nat{i<w}) : GTot bool = U.nth #w x (w-1-i)
let sign_bit_value (w:pos) (x:U.uint_t w)
  : Lemma ((E.signed_value w x<0)==bv_bit w x (w-1)) = U.lemma_msb_pow2 #w x
let op_algebra (op:N.t) : GTot E.associative_operator =
  if op=11ul then E.Add else if op=13ul then E.Multiply else
  if op=14ul then E.And else if op=15ul then E.Or else E.Xor
let associative_opcode (op:N.t) : Tot bool = op=11ul || op=13ul || op=14ul || op=15ul || op=16ul
let division_opcode (op:N.t) : Tot bool = N.gte op 36ul && N.lte op 45ul
let internal_division (w:pos) (op:N.t) (x y:U.uint_t w) : GTot (U.uint_t w) =
  if op=36ul || op=41ul then E.udiv_value w x y else
  if op=37ul || op=42ul then E.urem_value w x y else
  if op=38ul || op=43ul then E.sdiv_value w x y else
  if op=39ul || op=44ul then E.srem_value w x y else E.smod_value w x y
let division_value (w:pos) (hardware:bool) (m:semantic_snapshot) (op:N.t) (x y:U.uint_t w)
  : GTot (U.uint_t w) =
  if N.lte op 40ul then E.regular_division_value w hardware (internal_division w op) (m.external0 w op) x y
  else internal_division w op x y
let internal_division_opcode_shift (w:pos) (op:N.t{36<=N.v op /\ N.v op<=40}) (x y:U.uint_t w)
  : Lemma (internal_division w op x y==internal_division w (N.add op 5ul) x y) = ()
let modeled_opcode (op:N.t) : Tot bool = associative_opcode op || op=9ul || op=10ul || op=12ul || division_opcode op
let application_value (w:pos) (hardware:bool) (m:semantic_snapshot) (op:N.t) (xs:list int)
  : GTot (U.uint_t w) =
  let x = E.int2bv_value w (at xs 0) in
  let y = E.int2bv_value w (at xs 1) in
  if associative_opcode op then E.fold_values w (op_algebra op) (E.convert_values w xs)
  else if op=9ul then U.lognot #w x
  else if op=10ul then E.neg_value w x
  else if op=12ul then U.sub_mod #w x y
  else division_value w hardware m op x y
let node_operation_value (w:pos) (hardware:bool) (m:semantic_snapshot) (n:node)
  : GTot (U.uint_t w) = application_value w hardware m n.op (m.operands n.id)

// Sort-aware application semantics. Bool and Int are mathematical 0/1 truth
// values and unbounded integers, respectively, regardless of node.width=0.
// Only recognized, well-typed branches are admitted by checked.
let additional_operation_value (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int) : GTot int =
  let raw_x = at xs 0 in
  let raw_y = at xs 1 in
  let cw = m.width_of n.arg0 in
  if n.sort_tag=1ul then
    if n.op=2ul then E.int_fold xs else if n.op=3ul then E.int_product xs
    else if n.op=80ul then raw_x-raw_y else if n.op=81ul then -raw_x
    else if n.op=5ul then 0
    else if n.op=6ul then (if n.number_valid then J.v n.number else m.value n.id)
    else if n.op=49ul then raw_x
    else if n.op=50ul && cw>0 then E.signed_value cw (E.int2bv_value cw raw_x) else 0
  else if n.sort_tag=0ul then
    if n.op=1ul then truth_value (raw_x=0)
    else if n.op=51ul then truth_value (raw_x=raw_y)
    else if n.op=74ul then truth_value (raw_x+raw_y+at xs 2>=2)
    else if n.op=75ul then truth_value ((raw_x+raw_y+at xs 2)%2=1)
    else if cw=0 then 0 else
    let x = E.int2bv_value cw raw_x in
    let y = E.int2bv_value cw raw_y in
    if N.gte n.op 28ul && N.lte n.op 35ul then truth_value (comparison_value cw n.op x y)
    else if n.op=46ul && N.v n.high<cw then truth_value (bv_bit cw x (N.v n.high))
    else if n.op=58ul then truth_value (E.neg_overflow cw x)
    else if n.op=59ul then truth_value (E.div_overflow cw x y)
    else if n.op=60ul then truth_value (E.unsigned_add_overflow cw x y)
    else if n.op=61ul then truth_value (x<y)
    else if n.op=62ul then truth_value (E.signed_add_overflow cw x y)
    else if n.op=63ul then truth_value (E.signed_sub_overflow cw x y)
    else if n.op=64ul then truth_value (~(E.unsigned_mul_overflow cw x y))
    else if n.op=65ul then truth_value (E.unsigned_mul_overflow cw x y)
    else if n.op=66ul then truth_value (E.signed_value cw x * E.signed_value cw y <= pow2 (cw-1)-1)
    else if n.op=67ul then truth_value (-pow2 (cw-1) <= E.signed_value cw x * E.signed_value cw y)
    else if n.op=68ul then truth_value (E.signed_mul_overflow cw x y) else 0
  else if n.sort_tag<>3ul || N.v n.width=0 then 0 else
    let w = N.v n.width in
    let x = E.int2bv_value w raw_x in
    let y = E.int2bv_value w raw_y in
    if n.op=8ul then E.int2bv_value w (raw_x / pow2 (N.v n.low))
    else if n.op=17ul then concat_value m ids
    else if n.op=47ul then
      let bs=boolean_inputs xs in if L.length bs=w then
        U.from_vec #w (E.mkbv_bits w (S.seq_of_list bs)) else 0
    else if n.op=48ul then E.int2bv_value w raw_x
    else if n.op=52ul then (if raw_x=1 then raw_y else at xs 2)
    else if n.op=20ul then U.shift_left #w x y
    else if n.op=21ul then U.shift_right #w x y
    else if n.op=22ul then U.from_vec #w (V.shift_arithmetic_right_vec #w (U.to_vec #w x) y)
    else if n.op=23ul || n.op=25ul then U.rotate_left #w x (if n.op=23ul then N.v n.high else y)
    else if n.op=24ul || n.op=26ul then U.rotate_right #w x (if n.op=24ul then N.v n.high else y)
    else if n.op=77ul then U.lognot #w (U.logand #w x y)
    else if n.op=78ul then U.lognot #w (U.logor #w x y)
    else if n.op=79ul then U.lognot #w (U.logxor #w x y)
    else if n.op=55ul then truth_value (raw_x=raw_y)
    else if n.op=56ul then truth_value (raw_x<>0)
    else if cw=0 then 0 else
    let child = E.int2bv_value cw raw_x in
    if n.op=18ul then E.int2bv_value w child
    else if n.op=19ul then E.int2bv_value w (E.signed_value cw child)
    else if n.op=27ul then U.from_vec #(cw*N.v n.high) (E.repeat_bits cw (U.to_vec #cw child) (N.v n.high))
    else if n.op=57ul then truth_value (child=pow2 cw-1) else 0

let additional_opcode (n:node) : Tot bool =
  if n.sort_tag=1ul then n.op=2ul || n.op=3ul || n.op=5ul || (n.op=6ul && n.number_valid) || n.op=49ul || n.op=50ul || n.op=80ul || n.op=81ul
  else if n.sort_tag=0ul then n.op=1ul || n.op=51ul || n.op=46ul || n.op=74ul || n.op=75ul || (N.gte n.op 28ul && N.lte n.op 35ul) || (N.gte n.op 58ul && N.lte n.op 68ul)
  else n.op=8ul || n.op=17ul || n.op=18ul || n.op=19ul || n.op=47ul || n.op=48ul || n.op=52ul ||
    (N.gte n.op 20ul && N.lte n.op 27ul) || (N.gte n.op 55ul && N.lte n.op 57ul) || (N.gte n.op 77ul && N.lte n.op 79ul)
let typed_value (m:semantic_snapshot) (id:N.t) : GTot prop =
  if m.sort_of id=3 then m.width_of id>0 /\ 0<=m.value id /\ m.value id<pow2 (m.width_of id)
  else if m.sort_of id=0 then m.value id=0 \/ m.value id=1 else True
let faithful_ids (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int) : GTot prop =
  L.length ids==N.v n.arity /\ xs==child_values m ids /\
  (N.v n.arity>0 ==> child_at ids 0==n.arg0) /\
  (N.v n.arity>1 ==> child_at ids 1==n.arg1) /\
  (N.v n.arity>2 ==> child_at ids 2==n.arg2) /\
  (forall (id:N.t). L.mem id ids ==> typed_value m id) /\
  (n.op=17ul /\ n.sort_tag=3ul ==>
    children_width m ids==N.v n.width /\
    (forall (id:N.t). L.mem id ids ==> m.sort_of id=3 /\ m.width_of id>0)) /\
  (n.sort_tag=3ul /\ n.op=52ul ==> n.arity=3ul /\ m.sort_of n.arg0=0 /\
    m.sort_of n.arg1=3 /\ m.sort_of n.arg2=3 /\
    m.width_of n.arg1=N.v n.width /\ m.width_of n.arg2=N.v n.width) /\
  (n.sort_tag=3ul /\ n.op=47ul ==> N.v n.arity=N.v n.width /\
    (forall (id:N.t). L.mem id ids ==> m.sort_of id=0)) /\
  (n.sort_tag=3ul /\ (associative_opcode n.op \/ n.op=9ul \/ n.op=10ul \/ n.op=12ul \/ division_opcode n.op) ==>
    (forall (id:N.t). L.mem id ids ==> m.sort_of id=3 /\ m.width_of id==N.v n.width))

let faithful_operands (m:semantic_snapshot) (n:node) (xs:list int) : GTot prop =
  L.length xs == N.v n.arity /\
  (N.v n.arity>0 ==> at xs 0 == m.value n.arg0) /\
  (N.v n.arity>1 ==> at xs 1 == m.value n.arg1) /\
  (N.v n.arity>2 ==> at xs 2 == m.value n.arg2)

let faithful_view (hardware:bool) (m:semantic_snapshot) (n:node) : GTot prop =
  let xs = m.operands n.id in
  faithful_operands m n xs /\
  (if bv_node n then
    let w = N.v n.width in
    0 <= m.value n.id /\ m.value n.id < pow2 w /\
    (n.op=76ul /\ n.arity=0ul /\ n.parameters=2ul ==> (zero_flag n <==> m.value n.id=0)) /\
    (n.op=76ul /\ n.value_valid ==> m.value n.id==N.v n.value) /\
    (zero_flag n ==> m.value n.id == 0) /\
    (one_flag n ==> m.value n.id == 1) /\
    (ones_flag n ==> m.value n.id == pow2 w-1) /\
    (numeral_flag n 8ul ==> m.value n.id == pow2 (w-1)) /\
    (numeral_flag n 16ul ==> m.value n.id == pow2 (w-1)-1) /\
    (numeral_flag n 32ul /\ N.v n.power<w ==> m.value n.id == pow2 (N.v n.power)) /\
    (n.value_valid ==> m.value n.id == N.v n.value) /\
    (modeled_opcode n.op ==> m.value n.id == node_operation_value w hardware m n)
   else True)
let basic_faithful (p:request) (m:semantic_snapshot) : GTot prop =
  faithful_operands m p.source m.top_operands /\ faithful_view p.hi_div0 m p.left /\
  faithful_view p.hi_div0 m p.right /\ faithful_view p.hi_div0 m p.factor /\
  faithful_view p.hi_div0 m p.third /\ faithful_view p.hi_div0 m p.right0
let typed_view_core (m:semantic_snapshot) (n:node) : GTot prop =
  m.width_of n.id==N.v n.width /\ m.sort_of n.id==N.v n.sort_tag /\ typed_value m n.id /\
  (additional_opcode n ==> m.value n.id==additional_operation_value m n (m.children n.id) (m.operands n.id))
let extra_faithful (p:request) (m:semantic_snapshot) : GTot prop =
  basic_faithful p m /\ typed_view_core m p.left /\ typed_view_core m p.right /\
  typed_view_core m p.factor /\ typed_view_core m p.third /\ typed_view_core m p.right0 /\
  (N.v p.left.arity>0 ==> child_at (m.children p.left.id) 0==p.left.arg0)
let faithful (p:request) (m:semantic_snapshot) : GTot prop =
  extra_faithful p m /\ faithful_ids m p.source m.top_children m.top_operands /\
  faithful_ids m p.left (m.children p.left.id) (m.operands p.left.id) /\
  faithful_ids m p.right (m.children p.right.id) (m.operands p.right.id) /\
  faithful_ids m p.factor (m.children p.factor.id) (m.operands p.factor.id) /\
  faithful_ids m p.third (m.children p.third.id) (m.operands p.third.id) /\
  faithful_ids m p.right0 (m.children p.right0.id) (m.operands p.right0.id) /\
  // BV roots are actual arena applications. Only this guarded case may use
  // source.id to retrieve top children; virtual Bool equality tops may alias
  // a BV operand ID and must never be subjected to source-ID coherence.
  (p.source.sort_tag=3ul ==> m.children p.source.id==m.top_children /\
    m.operands p.source.id==m.top_operands)

// The top descriptor may be virtual and may alias an operand ID. Never read
// its meaning from value(source.id), or its children from operands(source.id).
let source_value (p:request) (m:semantic_snapshot) : GTot int =
  if p.source.sort_tag=3ul && N.v p.source.width>0 && modeled_opcode p.source.op then
    application_value (N.v p.source.width) p.hi_div0 m p.source.op m.top_operands
  else additional_operation_value m p.source m.top_children m.top_operands
let declaration_parameter (x:N.t) : Tot bool = N.lte x 2147483647ul

// Every binding emitted by emit is checked, including unused zero fields.
let emitted (r:plan) (kind:N.t{N.v kind<=148}) (operand second opcode high low width:N.t) (number:J.t) (result third:N.t)
  : Tot bool = r.kind=kind && r.rule=N.add 100ul kind && r.operand=operand &&
    r.second=second && r.opcode=opcode && r.high=high && r.low=low && r.width=width &&
    r.number=number && r.result=result && r.third=third
let selected_binding (r:plan) (id:N.t) : Tot bool = emitted r 1ul id 0ul 0ul 0ul 0ul 0ul J.zero id 0ul
let constant_binding (p:request) (r:plan) (v:J.t) : Tot bool = emitted r 3ul 0ul 0ul 0ul 0ul 0ul p.source.width v 0ul 0ul
let unary_binding (r:plan) (op id:N.t) : Tot bool = emitted r 5ul id 0ul op 0ul 0ul 0ul J.zero 0ul 0ul
let recipe_binding (p:request) (r:plan) (kind:N.t{N.v kind<=147}) : Tot bool =
  emitted r kind p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width J.zero 0ul 0ul

let division_units (p:request) : Tot bool = binary_shape p && division_opcode p.source.op
let unsigned_division (op:N.t) : Tot bool = op=36ul || op=37ul || op=41ul || op=42ul
let quotient (op:N.t) : Tot bool = op=36ul || op=38ul || op=41ul || op=43ul
let hardware_or_nonzero (p:request) : Tot bool = N.gte p.source.op 41ul || p.hi_div0 || not (zero_flag p.right)
let hardware_division (p:request) : Tot bool = N.gte p.source.op 41ul || p.hi_div0

let select_left_applicable (p:request) : Tot bool =
  (unary_shape p && associative_opcode p.source.op) ||
  (binary_shape p &&
    (((p.source.op=11ul || p.source.op=12ul) && zero_flag p.right) ||
     (p.source.op=13ul && one_flag p.right) ||
     ((p.source.op=14ul || p.source.op=15ul) && p.left.id=p.right.id) ||
     (p.source.op=14ul && ones_flag p.right) ||
     ((p.source.op=15ul || p.source.op=16ul) && zero_flag p.right))) ||
  (division_units p &&
    ((hardware_division p && zero_flag p.right && not (quotient p.source.op)) ||
     (one_flag p.right && (unsigned_division p.source.op || N.gt p.source.width 1ul) && quotient p.source.op)))
let select_right_applicable (p:request) : Tot bool = binary_shape p &&
  ((p.source.op=11ul && zero_flag p.left) || (p.source.op=13ul && one_flag p.left) ||
   (p.source.op=14ul && ones_flag p.left) || ((p.source.op=15ul || p.source.op=16ul) && zero_flag p.left))
let select_factor_applicable (p:request) : Tot bool = unary_shape p &&
  (p.source.op=9ul || p.source.op=10ul) && unary p.left p.source.op &&
  p.left.arg0=p.factor.id && same_width p.factor p.source
let zero_constant_applicable (p:request) : Tot bool =
  (binary_shape p &&
    ((p.source.op=13ul && (zero_flag p.left || zero_flag p.right)) ||
     ((p.source.op=12ul || p.source.op=16ul) && p.left.id=p.right.id) ||
     (p.source.op=14ul && (zero_flag p.left || zero_flag p.right)))) ||
  (unary_shape p && p.source.op=9ul && ones_flag p.left) ||
  (division_units p && not (quotient p.source.op) &&
    ((one_flag p.right && (unsigned_division p.source.op || N.gt p.source.width 1ul)) ||
     (not (unsigned_division p.source.op) && ones_flag p.right)))
let ones_constant_applicable (p:request) : Tot bool =
  (unary_shape p && p.source.op=9ul && zero_flag p.left) ||
  (binary_shape p && p.source.op=15ul && (ones_flag p.left || ones_flag p.right)) ||
  (division_units p && hardware_division p && zero_flag p.right && unsigned_division p.source.op && quotient p.source.op)

let opposite (p:request) : Tot bool = binary_shape p &&
  ((unary p.left 9ul && p.left.arg0=p.right.id) || (unary p.right 9ul && p.right.arg0=p.left.id))
let flatten_applicable (p:request) : Tot bool = bv_node p.source && same_width p.source p.left &&
  N.gte p.source.arity 2ul && p.source.parameters=0ul && p.source.arg0=p.left.id &&
  associative_opcode p.source.op && p.left.op=p.source.op && N.gte p.left.arity 2ul && p.left.parameters=0ul &&
  (p.source.op=11ul || p.source.op=13ul || p.flat)

let bool_binary_shape (p:request) : Tot bool = valid_id p.source && p.source.sort_tag=0ul && p.source.width=0ul &&
  p.source.arity=2ul && p.source.parameters=0ul && same_width p.left p.right &&
  p.source.arg0=p.left.id && p.source.arg1=p.right.id
let converted_unary_shape (p:request) : Tot bool = valid_id p.source && p.source.width=0ul &&
  p.source.sort_tag=1ul && p.source.arity=1ul && p.source.parameters=0ul && bv_node p.left && p.source.arg0=p.left.id
let extra_checked (p:request) (r:plan) : Tot bool =
  if r.kind=108ul then bv_node p.source && bv_node p.left && p.source.op=18ul &&
    p.source.arity=1ul && p.source.parameters=1ul && p.source.arg0=p.left.id &&
    N.gt p.source.high 0ul && declaration_parameter p.source.high &&
    N.lte p.left.width (N.sub 4294967295ul p.source.high) &&
    p.source.width=N.add p.left.width p.source.high && recipe_binding p r 108ul
  else if r.kind=112ul then bool_binary_shape p &&
    (p.source.op=28ul || p.source.op=30ul || p.source.op=32ul || p.source.op=34ul) &&
    emitted r 112ul (if p.source.op=30ul || p.source.op=34ul then p.left.id else p.right.id)
      (if p.source.op=30ul || p.source.op=34ul then p.right.id else p.left.id)
      (if N.gte p.source.op 32ul then 33ul else 29ul) 0ul 0ul 0ul J.zero 0ul 0ul
  else if r.kind=113ul then bool_binary_shape p && p.source.op=51ul && unary p.left 10ul && unary p.right 10ul &&
    same_width p.factor p.left && same_width p.right0 p.right && p.left.arg0=p.factor.id && p.right.arg0=p.right0.id &&
    emitted r 113ul p.factor.id p.right0.id 51ul 0ul 0ul 0ul J.zero 0ul 0ul
  else if r.kind=114ul || r.kind=115ul || r.kind=148ul then binary_shape p &&
    p.source.op=(if r.kind=114ul then 20ul else if r.kind=115ul then 21ul else 22ul) && p.right.op=76ul &&
    p.right.value_valid && p.right.arity=0ul && p.right.parameters=2ul &&
    N.gt p.right.value 0ul && N.lt p.right.value p.source.width && declaration_parameter p.source.width &&
    emitted r r.kind p.left.id p.right.id p.source.op p.right.value p.source.low p.source.width J.zero 0ul 0ul
  else if r.kind=117ul || r.kind=119ul then bv_node p.source && same_width p.source p.left &&
    p.source.arity=1ul && p.source.parameters=1ul && p.source.arg0=p.left.id && declaration_parameter p.source.width &&
    p.source.op=(if r.kind=117ul then 23ul else 24ul) && N.rem p.source.high p.source.width<>0ul &&
    emitted r r.kind p.left.id p.right.id p.source.op (N.rem p.source.high p.source.width) p.source.low p.source.width J.zero 0ul 0ul
  else if r.kind=122ul then valid_id p.source && p.source.sort_tag=0ul && p.source.width=0ul && p.source.op=46ul &&
    p.source.arity=1ul && p.source.parameters=1ul && p.source.arg0=p.left.id && bv_node p.left &&
    declaration_parameter p.left.width && N.lt p.source.high p.left.width && unary p.left 9ul &&
    same_width p.factor p.left && p.left.arg0=p.factor.id && recipe_binding p r 122ul
  else if r.kind=130ul then bv_node p.source && p.source.op=48ul && p.source.arity=1ul && p.source.parameters=1ul &&
    declaration_parameter p.source.width && p.source.arg0=p.left.id && valid_id p.left && p.left.sort_tag=1ul && p.left.parameters=0ul &&
    (((p.left.op=2ul || p.left.op=3ul) && N.gt p.left.arity 0ul) || (p.left.op=80ul && p.left.arity=2ul) || (p.left.op=81ul && p.left.arity=1ul)) && recipe_binding p r 130ul
  else if r.kind=131ul then converted_unary_shape p && p.source.op=50ul && declaration_parameter p.left.width && recipe_binding p r 131ul
  else if r.kind=132ul then converted_unary_shape p && p.source.op=49ul && p.left.op=17ul &&
    p.left.parameters=0ul && N.gte p.left.arity 2ul && recipe_binding p r 132ul
  else if r.kind=138ul then valid_id p.source && p.source.sort_tag=0ul && p.source.width=0ul && p.source.op=58ul &&
    p.source.arity=1ul && p.source.parameters=0ul && bv_node p.left && p.source.arg0=p.left.id && recipe_binding p r 138ul
  else if r.kind=139ul || r.kind=140ul then bool_binary_shape p &&
    p.source.op=(if r.kind=139ul then 59ul else 60ul) && recipe_binding p r r.kind
  else false

let basic_checked (p:request) (r:plan) : Tot bool =
  if r.kind=0ul then r.rule=0ul else
  if not (bv_node p.source) then false else
  if r.kind=1ul then
    (selected_binding r p.left.id && select_left_applicable p) ||
    (selected_binding r p.right.id && select_right_applicable p) ||
    (selected_binding r p.factor.id && select_factor_applicable p)
  else if r.kind=3ul then
    (constant_binding p r J.zero && zero_constant_applicable p) ||
    (constant_binding p r (J.int_to_t (-1)) && ones_constant_applicable p)
  else if r.kind=5ul then
    (binary_shape p && p.source.op=16ul &&
      ((ones_flag p.right && unary_binding r 9ul p.left.id) || (ones_flag p.left && unary_binding r 9ul p.right.id))) ||
    (binary_shape p && p.source.op=13ul && N.gt p.source.width 1ul &&
      ((ones_flag p.right && unary_binding r 10ul p.left.id) || (ones_flag p.left && unary_binding r 10ul p.right.id))) ||
    (division_units p && not (unsigned_division p.source.op) && quotient p.source.op && ones_flag p.right && unary_binding r 10ul p.left.id)
  else if r.kind=100ul then flatten_applicable p &&
    emitted r 100ul p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width J.zero p.source.id 0ul
  else if r.kind=101ul then binary_shape p && p.source.op=12ul && recipe_binding p r 101ul
  else if r.kind=102ul then unary_shape p && p.source.op=10ul && p.left.op=11ul &&
    N.gte p.left.arity 2ul && p.left.parameters=0ul && recipe_binding p r 102ul
  else if r.kind=133ul then division_units p && N.lte p.source.op 40ul && recipe_binding p r 133ul
  else if r.kind=134ul then division_units p && N.lte p.source.op 40ul && not p.hi_div0 && zero_flag p.right && recipe_binding p r 134ul
  else if r.kind=137ul then division_units p && not (unsigned_division p.source.op) && quotient p.source.op &&
    hardware_division p && zero_flag p.right && declaration_parameter p.source.width && recipe_binding p r 137ul
  else if r.kind=6ul then division_units p && N.lte p.source.op 40ul && p.hi_div0 &&
    emitted r 6ul p.left.id p.right.id (N.add p.source.op 5ul) 0ul 0ul 0ul J.zero 0ul 0ul
  else false

let comparison_shape (p:request) : Tot bool = bool_binary_shape p && N.gte p.source.op 28ul && N.lte p.source.op 35ul
let comparison_strict (op:N.t) : Tot bool = op=28ul || op=30ul || op=32ul || op=34ul
let comparison_greater (op:N.t) : Tot bool = op=30ul || op=31ul || op=34ul || op=35ul
let comparison_a (p:request) : Tot node = if comparison_greater p.source.op then p.right else p.left
let comparison_b (p:request) : Tot node = if comparison_greater p.source.op then p.left else p.right
let minimum_flag (p:request) (n:node) : Tot bool = if N.gte p.source.op 32ul then numeral_flag n 8ul else zero_flag n
let maximum_flag (p:request) (n:node) : Tot bool = if N.gte p.source.op 32ul then numeral_flag n 16ul else ones_flag n
let boolean_binding (r:plan) (v:bool) : Tot bool = emitted r 4ul 0ul 0ul 0ul 0ul 0ul 0ul (if v then J.one else J.zero) 0ul 0ul
let bool_ternary_shape (p:request) : Tot bool = valid_id p.source && p.source.sort_tag=0ul && p.source.width=0ul &&
  p.source.arity=3ul && p.source.parameters=0ul && valid_id p.left && valid_id p.right && valid_id p.third &&
  p.left.sort_tag=0ul && p.right.sort_tag=0ul && p.third.sort_tag=0ul &&
  p.source.arg0=p.left.id && p.source.arg1=p.right.id && p.source.arg2=p.third.id
let power_division_applicable (p:request) : Tot bool = division_units p && unsigned_division p.source.op &&
  numeral_flag p.right 32ul && N.gt p.right.power 0ul && N.lt p.right.power p.source.width

let structural_unary (p:request) : Tot bool = bv_node p.source && bv_node p.left &&
  p.source.arity=1ul && p.source.arg0=p.left.id
let slice_shape (n child:node) : Tot bool = bv_node n && bv_node child && n.op=8ul &&
  n.arity=1ul && n.parameters=2ul && n.arg0=child.id && declaration_parameter child.width &&
  N.lte n.low n.high && N.lt n.high child.width &&
  n.width=N.add (N.sub n.high n.low) 1ul
let extension_shape (n child:node) : Tot bool = bv_node n && bv_node child &&
  (n.op=18ul || n.op=19ul) && n.arity=1ul && n.parameters=1ul && n.arg0=child.id &&
  declaration_parameter n.high && declaration_parameter n.width &&
  N.lte child.width (N.sub 2147483647ul n.high) && n.width=N.add child.width n.high
let roundtrip_shape (p:request) : Tot bool = bv_node p.source && p.source.op=48ul &&
  p.source.arity=1ul && p.source.parameters=1ul && p.source.arg0=p.left.id &&
  valid_id p.left && p.left.sort_tag=1ul && p.left.width=0ul && p.left.parameters=0ul &&
  p.left.arity=1ul && (p.left.op=49ul || p.left.op=50ul) && p.left.arg0=p.factor.id &&
  bv_node p.factor && declaration_parameter p.factor.width && declaration_parameter p.source.width
let structural_selected (p:request) : Tot bool =
  (structural_unary p && same_width p.source p.left && p.source.parameters=1ul &&
    (((p.source.op=18ul || p.source.op=19ul) && p.source.high=0ul) ||
     (p.source.op=27ul && p.source.high=1ul) ||
     ((p.source.op=23ul || p.source.op=24ul) && N.rem p.source.high p.source.width=0ul))) ||
  (binary_shape p &&
    (((p.source.op=20ul || p.source.op=21ul || p.source.op=22ul) && (zero_flag p.right || zero_flag p.left)) ||
     ((p.source.op=25ul || p.source.op=26ul) && p.right.op=76ul && p.right.arity=0ul &&
       p.right.parameters=2ul && p.right.value_valid && N.rem p.right.value p.source.width=0ul)))
let nested_extraction (p:request) (r:plan) : Tot bool =
  slice_shape p.source p.left && slice_shape p.left p.factor &&
  r.high=N.add p.source.high p.left.low && r.low=N.add p.source.low p.left.low
let extension_extraction (p:request) (r:plan) : Tot bool =
  slice_shape p.source p.left && extension_shape p.left p.factor && N.lt p.source.high p.factor.width &&
  r.high=p.source.high && r.low=p.source.low
let narrow_roundtrip (p:request) (r:plan) : Tot bool =
  roundtrip_shape p && N.lte p.source.width p.factor.width && r.low=0ul &&
  r.high=N.sub p.source.width 1ul
let adjacent_extraction (p:request) (r:plan) : Tot bool =
  bv_node p.source && p.source.op=17ul && p.source.arity=2ul && p.source.parameters=0ul &&
  p.source.arg0=p.left.id && p.source.arg1=p.right.id &&
  slice_shape p.left p.factor && slice_shape p.right p.factor && N.gt p.left.low 0ul &&
  N.add p.right.high 1ul=p.left.low && p.source.width=N.add p.left.width p.right.width &&
  r.high=p.left.high && r.low=p.right.low
let extraction_checked (p:request) (r:plan) : Tot bool = bv_node p.source && bv_node p.factor &&
  declaration_parameter p.factor.width && N.lte r.low r.high && N.lt r.high p.factor.width &&
  p.source.width=N.add (N.sub r.high r.low) 1ul &&
  emitted r 7ul p.factor.id 0ul 8ul r.high r.low 0ul J.zero 0ul 0ul &&
  (nested_extraction p r || extension_extraction p r || narrow_roundtrip p r || adjacent_extraction p r)
let extension_checked (p:request) (r:plan) : Tot bool = bv_node p.source && bv_node p.factor &&
  declaration_parameter p.source.width && declaration_parameter r.high &&
  N.lte p.factor.width (N.sub 2147483647ul r.high) && p.source.width=N.add p.factor.width r.high &&
  emitted r 8ul p.factor.id 0ul r.opcode r.high 0ul 0ul J.zero 0ul 0ul &&
  ((extension_shape p.source p.left && extension_shape p.left p.factor &&
    p.source.op=p.left.op && r.opcode=p.source.op && r.high=N.add p.left.high p.source.high) ||
   (extension_shape p.source p.left && p.source.op=19ul && extension_shape p.left p.factor &&
    p.left.op=18ul && N.gt p.left.high 0ul && r.opcode=18ul && r.high=N.add p.left.high p.source.high) ||
   (roundtrip_shape p && N.gt p.source.width p.factor.width &&
    r.opcode=(if p.left.op=50ul then 19ul else 18ul)))

let concat_flatten_checked (p:request) (r:plan) : Tot bool =
  bv_node p.source && bv_node p.left && p.source.op=17ul && p.left.op=17ul &&
  declaration_parameter p.source.width && N.lt p.left.width p.source.width &&
  N.gte p.source.arity 2ul && N.gte p.left.arity 2ul &&
  p.source.parameters=0ul && p.left.parameters=0ul && p.source.arg0=p.left.id &&
  emitted r 100ul p.left.id p.right.id 17ul p.source.high p.source.low p.source.width J.zero p.source.id 0ul
let repeat_checked (p:request) (r:plan) : Tot bool =
  bv_node p.source && bv_node p.left && p.source.op=27ul && p.source.arity=1ul &&
  p.source.parameters=1ul && p.source.arg0=p.left.id && declaration_parameter p.source.high &&
  (if p.source.high=0ul then false else N.lte p.left.width (N.div 2147483647ul p.source.high)) &&
  p.source.width=N.mul p.left.width p.source.high &&
  emitted r 118ul p.left.id p.right.id 27ul p.source.high p.source.low p.source.width J.zero 0ul 0ul

let extended_checked (p:request) (r:plan) : Tot bool =
  if r.kind=1ul then structural_selected p && selected_binding r p.left.id
  else if r.kind=5ul then unary_shape p && p.source.op=79ul && unary_binding r 9ul p.left.id
  else if r.kind=100ul then concat_flatten_checked p r
  else if r.kind=118ul then repeat_checked p r
  else if r.kind=7ul then extraction_checked p r
  else if r.kind=8ul then extension_checked p r
  else if r.kind=3ul then binary_shape p && opposite p && (p.source.op=14ul || p.source.op=15ul || p.source.op=16ul) &&
    constant_binding p r (if p.source.op=14ul then J.zero else J.int_to_t (-1))
  else if r.kind=4ul then
    (bool_binary_shape p && p.source.op=51ul && p.left.id=p.right.id && boolean_binding r true) ||
    (comparison_shape p &&
      ((p.left.id=p.right.id && boolean_binding r (not (comparison_strict p.source.op))) ||
       (not (comparison_strict p.source.op) && (minimum_flag p (comparison_a p) || maximum_flag p (comparison_b p)) && boolean_binding r true) ||
       (comparison_strict p.source.op && (minimum_flag p (comparison_b p) || maximum_flag p (comparison_a p)) && boolean_binding r false)))
  else if r.kind=6ul then
    (comparison_shape p && (p.source.op=31ul || p.source.op=35ul) &&
      emitted r 6ul p.right.id p.left.id (if p.source.op=35ul then 33ul else 29ul) 0ul 0ul 0ul J.zero 0ul 0ul) ||
    (bool_binary_shape p && p.source.op=61ul && emitted r 6ul p.left.id p.right.id 28ul 0ul 0ul 0ul J.zero 0ul 0ul) ||
    (division_units p && N.lte p.source.op 40ul && p.right.op=76ul && p.right.arity=0ul && p.right.parameters=2ul &&
      not (zero_flag p.right) && emitted r 6ul p.left.id p.right.id (N.add p.source.op 5ul) 0ul 0ul 0ul J.zero 0ul 0ul)
  else if r.kind=113ul then comparison_shape p && not (comparison_strict p.source.op) &&
    (minimum_flag p (comparison_b p) || maximum_flag p (comparison_a p)) &&
    emitted r 113ul (comparison_a p).id (comparison_b p).id 51ul 0ul 0ul 0ul J.zero 0ul 0ul
  else if r.kind=115ul || r.kind=135ul then power_division_applicable p &&
    (if r.kind=115ul then quotient p.source.op && declaration_parameter p.source.width else not (quotient p.source.op)) &&
    emitted r r.kind p.left.id p.right.id p.source.op p.right.power p.source.low p.source.width J.zero 0ul 0ul
  else if r.kind=142ul then bool_binary_shape p && (p.source.op=62ul || p.source.op=63ul) &&
    declaration_parameter p.left.width && recipe_binding p r 142ul
  else if r.kind=143ul then bool_binary_shape p && (p.source.op=64ul || p.source.op=65ul || p.source.op=66ul || p.source.op=67ul || p.source.op=68ul) &&
    N.lte p.left.width 1073741823ul && recipe_binding p r 143ul
  else if r.kind=144ul || r.kind=145ul then bool_ternary_shape p && p.source.op=(if r.kind=144ul then 74ul else 75ul) &&
    emitted r r.kind p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width J.zero 0ul p.third.id
  else if r.kind=147ul then binary_shape p && (p.source.op=77ul || p.source.op=78ul || p.source.op=79ul) && recipe_binding p r 147ul
  else false

let bit_source_shape (p:request) : Tot bool = valid_id p.source && p.source.sort_tag=0ul &&
  p.source.width=0ul && p.source.op=46ul && p.source.arity=1ul && p.source.parameters=1ul &&
  p.source.arg0=p.left.id && bv_node p.left && declaration_parameter p.left.width && N.lt p.source.high p.left.width

let final_checked (p:request) (r:plan) : Tot bool =
  if r.kind=120ul then bit_source_shape p && p.left.op=47ul && p.left.parameters=0ul &&
    p.left.arity=p.left.width &&
    emitted r 120ul p.left.id 0ul 46ul p.source.high 0ul 0ul J.zero 0ul 0ul
  else if r.kind=121ul then bit_source_shape p && slice_shape p.left p.factor &&
    N.lte p.source.high (N.sub 2147483647ul p.left.low) &&
    N.lt (N.add p.source.high p.left.low) p.factor.width &&
    emitted r 121ul p.factor.id 0ul 46ul (N.add p.source.high p.left.low) 0ul 0ul J.zero 0ul 0ul
  else if r.kind=123ul then bit_source_shape p && p.left.op=17ul && p.left.parameters=0ul &&
    N.gte p.left.arity 2ul && recipe_binding p r 123ul
  else if r.kind=124ul then bit_source_shape p && p.left.op=52ul && p.left.parameters=0ul &&
    p.left.arity=3ul && recipe_binding p r 124ul
  else if r.kind=125ul then bit_source_shape p && p.left.parameters=0ul &&
    (p.left.op=14ul || p.left.op=15ul || p.left.op=16ul) && N.gte p.left.arity 2ul && recipe_binding p r 125ul
  else if r.kind=126ul then bv_node p.source && p.source.op=47ul && p.source.parameters=0ul &&
    p.source.arity=p.source.width && declaration_parameter p.source.width && p.source.arg0=p.left.id &&
    valid_id p.left && p.left.sort_tag=0ul && p.left.width=0ul && recipe_binding p r 126ul
  else if r.kind=111ul then slice_shape p.source p.left && p.extract_prop && p.left.parameters=0ul &&
    p.source.low=0ul &&
    ((p.left.op=10ul && p.left.arity=1ul) ||
     ((p.left.op=11ul || p.left.op=13ul) && N.gte p.left.arity 2ul)) && recipe_binding p r 111ul
  else false

let remaining_checked (p:request) (r:plan) : Tot bool =
  if r.kind=3ul then binary_shape p && (p.source.op=20ul || p.source.op=21ul) &&
    p.right.op=76ul && p.right.arity=0ul && p.right.parameters=2ul && p.right.value_valid &&
    N.gte p.right.value p.source.width && constant_binding p r J.zero
  else if r.kind=108ul then extension_shape p.source p.left && p.source.op=19ul &&
    N.gt p.source.high 0ul && p.elim_sign_ext && recipe_binding p r 108ul
  else if r.kind=105ul then slice_shape p.source p.left && p.left.op=17ul &&
    p.left.parameters=0ul && N.gte p.left.arity 2ul && recipe_binding p r 105ul
  else if r.kind=109ul then slice_shape p.source p.left && extension_shape p.left p.factor &&
    N.gte p.source.high p.factor.width && recipe_binding p r 109ul
  else if r.kind=146ul then unary_shape p && p.source.op=9ul && p.left.op=17ul &&
    p.left.parameters=0ul && N.gte p.left.arity 2ul && p.not_simpl &&
    declaration_parameter p.source.width && recipe_binding p r 146ul
  else if r.kind=110ul then slice_shape p.source p.left && p.left.op=52ul && p.left.arity=3ul &&
    p.left.parameters=0ul && recipe_binding p r 110ul
  else if r.kind=111ul then slice_shape p.source p.left && p.extract_prop && p.left.parameters=0ul &&
    ((p.left.op=9ul && p.left.arity=1ul) ||
     ((p.left.op=14ul || p.left.op=15ul || p.left.op=16ul) && N.gte p.left.arity 2ul)) && recipe_binding p r 111ul
  else if r.kind=127ul then bool_binary_shape p && p.source.op=51ul && p.split_concat_eq &&
    declaration_parameter p.left.width &&
    ((p.left.op=17ul && p.left.parameters=0ul && N.gte p.left.arity 2ul) ||
     (p.right.op=17ul && p.right.parameters=0ul && N.gte p.right.arity 2ul)) && recipe_binding p r 127ul
  else if r.kind=128ul then bool_binary_shape p && p.source.op=51ul && p.left.width=1ul && p.bit2bool &&
    ((zero_flag p.right || one_flag p.right) && recipe_binding p r 128ul ||
     (zero_flag p.left || one_flag p.left) &&
      emitted r 128ul p.right.id p.left.id p.source.op p.source.high p.source.low p.source.width J.zero 0ul 0ul)
  else if r.kind=129ul then bv_node p.source && p.source.width=1ul && p.source.parameters=0ul &&
    bv_node p.left && p.source.arg0=p.left.id &&
    ((p.source.op=55ul && p.source.arity=2ul && same_width p.left p.right && p.source.arg1=p.right.id) ||
     ((p.source.op=56ul || p.source.op=57ul) && p.source.arity=1ul)) && recipe_binding p r 129ul
  else if r.kind=116ul then binary_shape p && p.source.op=22ul && declaration_parameter p.source.width &&
    p.right.op=76ul && p.right.arity=0ul && p.right.parameters=2ul && p.right.value_valid &&
    N.gte p.right.value p.source.width && recipe_binding p r 116ul
  else if r.kind=117ul || r.kind=119ul then binary_shape p &&
    p.source.op=(if r.kind=117ul then 25ul else 26ul) && declaration_parameter p.source.width &&
    p.right.op=76ul && p.right.arity=0ul && p.right.parameters=2ul && p.right.value_valid &&
    N.rem p.right.value p.source.width<>0ul &&
    emitted r r.kind p.left.id p.right.id p.source.op (N.rem p.right.value p.source.width)
      p.source.low p.source.width J.zero 0ul 0ul
  else false

let checked (p:request) (r:plan) : Tot bool = basic_checked p r || extra_checked p r || extended_checked p r || remaining_checked p r || final_checked p r

let slice_plan_bits (kind:N.t) (w:pos) (s:pos{s<w}) (a:V.bv_t w) : GTot (V.bv_t w) =
  if kind=114ul then E.concat_bits (w-s) s (E.extract_bits w a (w-s-1) 0) (S.create s false)
  else if kind=115ul then E.concat_bits s (w-s) (S.create s false) (E.extract_bits w a (w-1) s)
  else if kind=117ul then E.concat_bits (w-s) s (E.extract_bits w a (w-s-1) 0) (E.extract_bits w a (w-1) (w-s))
  else if kind=119ul then E.concat_bits s (w-s) (E.extract_bits w a (s-1) 0) (E.extract_bits w a (w-1) s)
  else S.create w false

let extra_plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  let raw_x=m.value r.operand in
  let raw_y=m.value r.second in
  let cw=m.width_of r.operand in
  if r.kind=108ul then
    (if r.opcode=19ul && cw>0 && N.v r.high>0 then
      let k:pos=N.v r.high in let x=E.int2bv_value cw raw_x in
      U.from_vec #(k+cw) (E.concat_bits k cw
        (E.repeat_bits 1 (E.extract_bits cw (U.to_vec #cw x) (cw-1) (cw-1)) k) (U.to_vec #cw x))
     else 0*pow2 cw+raw_x)
  else if r.kind=113ul then truth_value (raw_x=raw_y)
  else if r.kind=130ul && N.v r.width>0 then
    let w=N.v r.width in let xs=m.operands r.operand in
    if p.left.op=2ul then E.fold_values w E.Add (E.convert_values w xs)
    else if p.left.op=3ul then E.fold_values w E.Multiply (E.convert_values w xs)
    else if p.left.op=80ul then U.sub_mod #w (E.int2bv_value w (at xs 0)) (E.int2bv_value w (at xs 1))
    else E.neg_value w (E.int2bv_value w (at xs 0))
  else if r.kind=132ul then concat_value m (m.children r.operand)
  else if cw=0 then 0 else
  let x=E.int2bv_value cw raw_x in let y=E.int2bv_value cw raw_y in
  if r.kind=112ul then truth_value (not (comparison_value cw r.opcode x y))
  else if r.kind=122ul then
    let id=child_at (m.children r.operand) 0 in
    if N.v r.high<cw then truth_value (not (bv_bit cw (E.int2bv_value cw (m.value id)) (N.v r.high))) else 0
  else if r.kind=131ul then (if bv_bit cw x (cw-1) then raw_x-pow2 cw else raw_x)
  else if r.kind=138ul then truth_value (raw_x=pow2 (cw-1))
  else if r.kind=139ul then truth_value (raw_x=pow2 (cw-1) && raw_y=pow2 cw-1)
  else if r.kind=140ul then truth_value (U.add_mod #cw x y<x)
  else if N.v r.width=0 then 0 else
    let w:pos=N.v r.width in
    if N.v r.high=0 then 0 else
    let s:pos=N.v r.high in
    if s>=w then 0 else
    let a=U.to_vec #w (E.int2bv_value w raw_x) in
    U.from_vec #w (if r.kind=148ul then
      E.concat_bits s (w-s) (S.create s (S.index a 0)) (E.extract_bits w a (w-1) s)
      else slice_plan_bits r.kind w s a)

let basic_plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  if N.v p.source.width=0 then 0 else
  let w = N.v p.source.width in
  let x = E.int2bv_value w (m.value r.operand) in
  let y = E.int2bv_value w (m.value r.second) in
  if r.kind=1ul then m.value r.result else
  if r.kind=3ul then E.int2bv_value w (J.v r.number) else
  if r.kind=5ul then (if r.opcode=9ul then U.lognot #w x else E.neg_value w x) else
  if r.kind=6ul then internal_division w r.opcode x y else
  if r.kind=7ul then
    (if N.v r.low<=N.v r.high then E.int2bv_value (N.v r.high-N.v r.low+1)
      (m.value r.operand / pow2 (N.v r.low)) else 0) else
  if r.kind=8ul then
    (let cw=m.width_of r.operand in if cw=0 then 0 else
      E.int2bv_value (cw+N.v r.high)
        (if r.opcode=19ul then E.signed_value cw (E.int2bv_value cw (m.value r.operand))
         else E.int2bv_value cw (m.value r.operand))) else
  if r.kind=100ul then
    (if r.opcode=17ul then concat_value m
      (L.append (m.children r.operand) (child_suffix (m.children r.result)))
     else E.fold_values w (op_algebra r.opcode)
      (E.convert_values w (L.append (m.operands r.operand) (suffix m.top_operands)))) else
  if r.kind=101ul then U.add_mod #w x (E.neg_value w y) else
  if r.kind=102ul then E.fold_values w E.Add (E.negate_values w (E.convert_values w (m.operands r.operand))) else
  if r.kind=133ul then (if p.hi_div0 then internal_division w r.opcode x y else if y=0 then m.external0 w r.opcode x else internal_division w r.opcode x y) else
  if r.kind=134ul then m.external0 w r.opcode x else
  if r.kind=137ul then (if bv_bit w x (w-1) then 1 else pow2 w-1) else 0

let signed_overflow_plan (w:pos) (op:N.t) (x y:U.uint_t w) : GTot bool =
  let sx=bv_bit w x (w-1) in let sy=bv_bit w y (w-1) in
  let sr=bv_bit w (if op=62ul then U.add_mod #w x y else U.sub_mod #w x y) (w-1) in
  (if op=62ul then sx=sy else sx<>sy) && sx<>sr
let multiplication_source (w:pos) (op:N.t) (x y:U.uint_t w) : GTot bool =
  if op=64ul then not (E.unsigned_mul_overflow w x y)
  else if op=65ul then E.unsigned_mul_overflow w x y
  else if op=66ul then E.signed_value w x*E.signed_value w y<=pow2 (w-1)-1
  else if op=67ul then -pow2 (w-1)<=E.signed_value w x*E.signed_value w y
  else E.signed_mul_overflow w x y
let multiplication_plan (w:pos) (op:N.t) (x y:U.uint_t w) : GTot bool =
  let signed=op<>64ul && op<>65ul in
  let lhs=E.int2bv_value (w+w) (if signed then E.signed_value w x else x) in
  let rhs=E.int2bv_value (w+w) (if signed then E.signed_value w y else y) in
  let product=U.mul_mod #(w+w) lhs rhs in
  if not signed then
    let high=E.int2bv_value w (product / pow2 w) in
    if op=64ul then high=0 else high<>0
  else
    let lower=E.signed_value (w+w) (E.int2bv_value (w+w) (-pow2 (w-1))) in
    let upper=E.signed_value (w+w) (E.int2bv_value (w+w) (pow2 (w-1)-1)) in
    let value=E.signed_value (w+w) product in
    if op=66ul then value<=upper else if op=67ul then lower<=value else not (lower<=value && value<=upper)

let extended_plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  let a=m.value r.operand=1 in let b=m.value r.second=1 in let c=m.value r.third=1 in
  if r.kind=144ul then truth_value ((a && b) || (a && c) || (b && c))
  else if r.kind=145ul then truth_value ((a<>b)<>c)
  else if m.width_of r.operand=0 then 0 else
    let w=m.width_of r.operand in let x=E.int2bv_value w (m.value r.operand) in let y=E.int2bv_value w (m.value r.second) in
    if r.kind=6ul then truth_value (comparison_value w r.opcode x y)
    else if r.kind=142ul then truth_value (signed_overflow_plan w r.opcode x y)
    else if r.kind=143ul then truth_value (multiplication_plan w r.opcode x y)
    else if r.kind=135ul then U.logand #w x (E.int2bv_value w (pow2 (N.v r.high)-1))
    else if r.kind=147ul then U.lognot #w (if r.opcode=77ul then U.logand #w x y else if r.opcode=78ul then U.logor #w x y else U.logxor #w x y)
    else 0

let rec native_slice_values (m:semantic_snapshot) (ids:list N.t) (hi:nat) (lo:nat)
  : GTot (list int) (decreases ids) = match ids with | [] -> [] | id::tail ->
  (if lo<=hi && hi<m.width_of id then E.int2bv_value (hi-lo+1) (m.value id / pow2 lo) else 0)::
    native_slice_values m tail hi lo

let native_ite_extract (m:semantic_snapshot) (id:N.t) (hi:nat) (lo:nat) : GTot int =
  let ids=m.children id in
  let branch=child_at ids (if m.value (child_at ids 0)=1 then 1 else 2) in
  if lo<=hi && hi<m.width_of branch then E.int2bv_value (hi-lo+1) (m.value branch / pow2 lo) else 0

let native_concat_equality (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  let left=p.left.op=17ul in
  let ids=m.children (if left then r.operand else r.second) in
  let opposite=if left then r.second else r.operand in
  let pieces=native_chunks m ids in let w=E.positive_pieces_width pieces in
  if L.length pieces=0 || m.width_of opposite<>w then 0 else
  truth_value (E.nary_equality_plan pieces (U.to_vec #w (E.int2bv_value w (m.value opposite))))

let native_width_one_equality (r:plan) (m:semantic_snapshot) : GTot int =
  let x=E.int2bv_value 1 (m.value r.operand) in let bit=bv_bit 1 x 0 in
  truth_value (if m.value r.second=1 then bit else not bit)

let native_reduction (r:plan) (m:semantic_snapshot) : GTot int =
  let w=m.width_of r.operand in if w=0 then 0 else
  let x=m.value r.operand in let y=m.value r.second in
  let constant=E.int2bv_value w (if r.opcode=56ul then 0 else -1) in
  let equal=if r.opcode=55ul then x=y else x=constant in
  let condition=if r.opcode=56ul then not equal else equal in
  if condition then 1 else 0

let native_bit (m:semantic_snapshot) (id:N.t) (i:nat) : GTot bool =
  let w=m.width_of id in if i<w then bv_bit w (E.int2bv_value w (m.value id)) i else false
let rec native_operand_bits (m:semantic_snapshot) (ids:list N.t) (i:nat) : GTot (list bool) (decreases ids) =
  match ids with | [] -> [] | id::tail -> native_bit m id i::native_operand_bits m tail i
let rec native_left_xor (acc:bool) (xs:list bool) : GTot bool (decreases xs) =
  match xs with | [] -> acc | x::tail -> native_left_xor (acc<>x) tail
let native_bitwise_predicate (p:request) (r:plan) (m:semantic_snapshot) : GTot bool =
  let bits=native_operand_bits m (m.children r.operand) (N.v r.high) in
  if p.left.op=14ul then E.boolean_fold E.And bits
  else if p.left.op=15ul then E.boolean_fold E.Or bits else native_left_xor false bits

let final_plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  let ids=m.children r.operand in
  if r.kind=120ul then m.value (child_at ids (N.v r.high))
  else if r.kind=121ul then truth_value (native_bit m r.operand (N.v r.high))
  else if r.kind=123ul then
    let pieces=native_chunks m ids in let w=E.positive_pieces_width pieces in
    if L.length pieces>0 && N.v r.high<w then truth_value (E.nary_concat_bit_plan pieces (N.v r.high)) else 0
  else if r.kind=124ul then
    truth_value (if m.value (child_at ids 0)=1 then native_bit m (child_at ids 1) (N.v r.high)
      else native_bit m (child_at ids 2) (N.v r.high))
  else if r.kind=125ul then truth_value (native_bitwise_predicate p r m)
  else if r.kind=126ul then
    let bs=boolean_inputs (child_values m (m.children p.source.id)) in
    if L.length bs=0 then 0 else U.from_vec #(L.length bs) (E.concat_boolean_singletons bs)
  else 0

let structural_plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  let ids=m.children r.operand in
  if r.kind=105ul || r.kind=146ul then
    let pieces=native_chunks m ids in let w=E.positive_pieces_width pieces in
    if L.length pieces=0 then 0
    else if r.kind=146ul then (native_complement_width pieces;
      U.from_vec #w (E.concat_positive_pieces (E.nary_concat_complement pieces)))
    else if N.v r.low<=N.v r.high && N.v r.high<w then
      U.from_vec #(N.v r.high-N.v r.low+1) (E.nary_extract_plan_bits pieces (N.v r.high) (N.v r.low)) else 0
  else if r.kind=116ul then
    let w=m.width_of r.operand in if w=0 then 0 else
    if bv_bit w (E.int2bv_value w (m.value r.operand)) (w-1) then pow2 w-1 else 0
  else if r.kind=110ul then native_ite_extract m r.operand (N.v r.high) (N.v r.low)
  else if r.kind=111ul then
    if N.v r.low>N.v r.high then 0 else application_value (N.v r.high-N.v r.low+1) p.hi_div0 m p.left.op
      (native_slice_values m (m.children r.operand) (N.v r.high) (N.v r.low))
  else if r.kind=127ul then native_concat_equality p r m
  else if r.kind=128ul then native_width_one_equality r m
  else if r.kind=129ul then native_reduction r m
  else if r.kind=109ul then
    let id=child_at ids 0 in let w=m.width_of id in
    if w=0 || N.v r.high<w || N.v r.low>N.v r.high then 0 else
    let x=E.int2bv_value w (m.value id) in
    let lo=N.v r.low in let hi=N.v r.high in
    let k:pos=hi-(if lo>=w then lo else w)+1 in
    let bit=if p.left.op=19ul then E.bit_value w (U.to_vec #w x) (w-1) else false in
    let fill=E.repeat_bits 1 (S.create 1 bit) k in
    if lo>=w then U.from_vec #k fill else
    U.from_vec #(k+w-lo) (E.concat_bits k (w-lo) fill (E.extract_bits w (U.to_vec #w x) (w-1) lo))
  else 0

let plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int =
  if r.kind=4ul then truth_value (r.number<>J.zero)
  else if r.kind=120ul || r.kind=121ul || r.kind=123ul || r.kind=124ul || r.kind=125ul || r.kind=126ul then final_plan_value p r m
  else if r.kind=105ul || r.kind=109ul || r.kind=110ul || r.kind=111ul || r.kind=116ul ||
    r.kind=127ul || r.kind=128ul || r.kind=129ul || r.kind=146ul then structural_plan_value p r m
  else if r.kind=118ul then concat_value m (repeated_ids r.operand (N.v r.high))
  else if (r.kind=6ul && p.source.sort_tag=0ul) || r.kind=142ul || r.kind=143ul || r.kind=144ul || r.kind=145ul || r.kind=147ul || r.kind=135ul then extended_plan_value p r m else
  if r.kind=108ul || r.kind=112ul || r.kind=113ul || r.kind=114ul || r.kind=115ul || r.kind=117ul || r.kind=119ul ||
    r.kind=122ul || r.kind=130ul || r.kind=131ul || r.kind=132ul || r.kind=138ul || r.kind=139ul || r.kind=140ul || r.kind=148ul then extra_plan_value p r m
  else basic_plan_value p r m

// This is suitable for a producer return refinement. It is not a kind-range
// whitelist: it checks bindings AND quantifies the actual value identity.
let valid (p:request) (r:plan) : GTot prop =
  checked p r /\ (r.kind<>0ul ==> forall (m:semantic_snapshot). faithful p m ==> source_value p m == plan_value p r m)
