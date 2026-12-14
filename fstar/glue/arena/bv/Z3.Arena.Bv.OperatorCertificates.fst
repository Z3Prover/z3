module Z3.Arena.Bv.OperatorCertificates

// Fail-closed semantic certificates. No dependency on the runtime producer.
// The caller supplies a faithful semantic snapshot of the native AST views.
// In particular operands contains ALL children, not just arg0/arg1/arg2.
// The snapshot and native plan interpretation are trusted boundaries; no
// semantic equation about an external division-by-zero function is assumed.
// Typed source/plan projections enlarge the SMT context beyond the scalar
// semantic library; keep its resource limit local to this certificate module.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 200"

open Z3.Arena.Protocol
module N = FStar.UInt32
module J = FStar.Int32
module U = FStar.UInt
module L = FStar.List.Tot.Base
module M = FStar.Math.Lemmas
module E = Z3.Arena.Bv.Semantics
module V = FStar.BitVector
module S = FStar.Seq.Base

open Z3.Arena.Bv.CertificateModel
open Z3.Arena.Bv.CoreCertificates

let unmodeled_source_value (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ ~(p.source.sort_tag=3ul /\ N.v p.source.width>0 /\ modeled_opcode p.source.op))
    (ensures source_value p m==additional_operation_value m p.source m.top_children m.top_operands /\
      m.width_of p.left.id==N.v p.left.width /\
      (N.v p.source.arity>0 ==> at m.top_operands 0==m.value p.source.arg0) /\
      (N.v p.source.arity>1 ==> at m.top_operands 1==m.value p.source.arg1) /\
      (N.v p.source.arity>2 ==> at m.top_operands 2==m.value p.source.arg2)) = ()

// Normalize the application in a small context, independently of checker
// applicability and snapshot coherence. This is a real application equation.
let overflow_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (w:pos{w=m.width_of n.arg0})
  : Lemma (requires n.sort_tag=0ul /\ (n.op=62ul \/ n.op=63ul \/ n.op=64ul \/ n.op=65ul \/ n.op=66ul \/ n.op=67ul \/ n.op=68ul))
    (ensures additional_operation_value m n ids xs==
      truth_value (let x=E.int2bv_value w (at xs 0) in let y=E.int2bv_value w (at xs 1) in
        if n.op=62ul then E.signed_add_overflow w x y else if n.op=63ul then E.signed_sub_overflow w x y
        else multiplication_source w n.op x y)) =
  if n.op=62ul then () else if n.op=63ul then () else if n.op=64ul then () else
  if n.op=65ul then () else if n.op=66ul then () else if n.op=67ul then () else ()

let overflow_plan_projection (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=m.width_of r.operand})
  : Lemma (requires r.kind=142ul \/ r.kind=143ul)
    (ensures plan_value p r m==truth_value
      (let x=E.int2bv_value w (m.value r.operand) in let y=E.int2bv_value w (m.value r.second) in
        if r.kind=142ul then signed_overflow_plan w r.opcode x y else multiplication_plan w r.opcode x y)) = ()

let widened_limits (w:pos)
  : Lemma (E.signed_value (w+w) (E.int2bv_value (w+w) (-pow2 (w-1))) == -pow2 (w-1) /\
    E.signed_value (w+w) (E.int2bv_value (w+w) (pow2 (w-1)-1)) == pow2 (w-1)-1) =
  M.pow2_le_compat (w+w-1) (w-1);
  E.signed_integer_roundtrip (w+w) (-pow2 (w-1));
  E.signed_integer_roundtrip (w+w) (pow2 (w-1)-1)

let multiplication_plan_sound (w:pos) (op:N.t{64<=N.v op /\ N.v op<=68}) (x y:U.uint_t w)
  : Lemma (multiplication_source w op x y==multiplication_plan w op x y) =
  if op=64ul || op=65ul then (
    E.int2bv_mul (w+w) x y;
    E.unsigned_product_widened w x y;
    M.lemma_div_lt (x*y) (w+w) w;
    E.bounded_mod_identity w (x*y / pow2 w);
    E.unsigned_mul_overflow_high w x y)
  else (
    widened_limits w;
    E.int2bv_mul (w+w) (E.signed_value w x) (E.signed_value w y);
    E.signed_mul_upper_widened w x y;
    E.signed_mul_lower_widened w x y;
    E.signed_mul_overflow_widened w x y)

let signed_overflow_plan_sound (w:pos) (op:N.t{op=62ul \/ op=63ul}) (x y:U.uint_t w)
  : Lemma ((if op=62ul then E.signed_add_overflow w x y else E.signed_sub_overflow w x y)==signed_overflow_plan w op x y) =
  U.lemma_msb_pow2 #w x; U.lemma_msb_pow2 #w y;
  if op=62ul then (
    U.lemma_msb_pow2 #w (U.add_mod #w x y); E.signed_add_overflow_signs w x y)
  else (
    U.lemma_msb_pow2 #w (U.sub_mod #w x y); E.signed_sub_overflow_signs w x y)

#push-options "--fuel 3 --ifuel 0 --z3rlimit 20 --using_facts_from 'Prims FStar Z3.Arena.Protocol Z3.Arena.Bv.CertificateModel'"
let extended_overflow_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ (r.kind=142ul \/ r.kind=143ul))
    (ensures bool_binary_shape p /\ p.source.sort_tag=0ul /\ p.source.arity=2ul /\ p.source.arg0=p.left.id /\ p.source.arg1=p.right.id /\
      N.v p.left.width>0 /\ r.operand=p.left.id /\ r.second=p.right.id /\ r.opcode=p.source.op /\
      (r.kind=142ul ==> p.source.op=62ul \/ p.source.op=63ul) /\
      (r.kind=143ul ==> 64<=N.v p.source.op /\ N.v p.source.op<=68 /\
        (p.source.op=64ul \/ p.source.op=65ul \/ p.source.op=66ul \/ p.source.op=67ul \/ p.source.op=68ul))) =
  if r.kind=142ul then (
    assert_norm (extended_checked p {r with kind=142ul} ==
      (bool_binary_shape p && (p.source.op=62ul || p.source.op=63ul) &&
       declaration_parameter p.left.width && recipe_binding p {r with kind=142ul} 142ul));
    assert (r == {r with kind=142ul}))
  else (
    assert_norm (extended_checked p {r with kind=143ul} ==
      (bool_binary_shape p &&
       (p.source.op=64ul || p.source.op=65ul || p.source.op=66ul || p.source.op=67ul || p.source.op=68ul) &&
       N.lte p.left.width 1073741823ul && recipe_binding p {r with kind=143ul} 143ul));
    assert (r == {r with kind=143ul}))
#pop-options

#push-options "--fuel 0 --ifuel 0 --z3rlimit 200"
let extended_overflow_values (p:request) (r:plan) (m:semantic_snapshot) (w:pos{w=N.v p.left.width})
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=142ul \/ r.kind=143ul))
    (ensures
      (let x=E.int2bv_value w (m.value p.left.id) in let y=E.int2bv_value w (m.value p.right.id) in
       source_value p m==truth_value
         (if r.kind=142ul then (if p.source.op=62ul then E.signed_add_overflow w x y else E.signed_sub_overflow w x y)
          else multiplication_source w p.source.op x y) /\
       plan_value p r m==truth_value
         (if r.kind=142ul then signed_overflow_plan w p.source.op x y else multiplication_plan w p.source.op x y))) =
  extended_overflow_bindings p r;
  unmodeled_source_value p m;
  overflow_application m p.source m.top_children m.top_operands w;
  overflow_plan_projection p r m w;
  if r.kind=142ul then (if p.source.op=62ul then () else ())
  else if p.source.op=64ul then ()
  else if p.source.op=65ul then ()
  else if p.source.op=66ul then ()
  else if p.source.op=67ul then ()
  else ()
#pop-options

#push-options "--fuel 1 --ifuel 0"
let extended_overflow_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=142ul \/ r.kind=143ul))
    (ensures source_value p m==plan_value p r m) =
  extended_overflow_bindings p r;
  let w=N.v p.left.width in
  extended_overflow_values p r m w;
  if r.kind=142ul then signed_overflow_plan_sound w p.source.op (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id))
  else multiplication_plan_sound w p.source.op (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id))
#pop-options

#push-options "--using_facts_from 'Prims FStar Z3.Arena.Protocol Z3.Arena.Bv.CertificateModel Z3.Arena.Bv.Semantics Z3.Arena.Bv.OperatorCertificates.unmodeled_source_value'"
let extended_ternary_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=144ul \/ r.kind=145ul))
    (ensures source_value p m==plan_value p r m) =
  if r.kind=144ul then (
    assert_norm (extended_checked p {r with kind=144ul} ==
      (bool_ternary_shape p && p.source.op=74ul &&
       emitted {r with kind=144ul} 144ul p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width J.zero 0ul p.third.id));
    assert (r == {r with kind=144ul}))
  else (
    assert_norm (extended_checked p {r with kind=145ul} ==
      (bool_ternary_shape p && p.source.op=75ul &&
       emitted {r with kind=145ul} 145ul p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width J.zero 0ul p.third.id));
    assert (r == {r with kind=145ul}));
  assert (bool_ternary_shape p /\ r.operand=p.left.id /\ r.second=p.right.id /\ r.third=p.third.id /\
    (r.kind=144ul ==> p.source.op=74ul) /\ (r.kind=145ul ==> p.source.op=75ul)) by
    (FStar.Tactics.V2.smt_sync' 1 0);
  assert (p.source.sort_tag=0ul /\ p.source.arity=3ul /\
    p.source.arg0=p.left.id /\ p.source.arg1=p.right.id /\ p.source.arg2=p.third.id) by
    (FStar.Tactics.V2.smt_sync' 1 0);
  unmodeled_source_value p m;
  let a=m.value p.left.id=1 in let b=m.value p.right.id=1 in let c=m.value p.third.id=1 in
  assert (m.value p.left.id==(if a then 1 else 0));
  assert (m.value p.right.id==(if b then 1 else 0));
  assert (m.value p.third.id==(if c then 1 else 0));
  if r.kind=144ul then (
    E.carry_boolean a b c;
    assert_norm (additional_operation_value m {p.source with sort_tag=0ul; op=74ul} m.top_children m.top_operands ==
      truth_value (at m.top_operands 0 + at m.top_operands 1 + at m.top_operands 2 >= 2));
    assert (p.source == {p.source with sort_tag=0ul; op=74ul});
    assert_norm (plan_value p {r with kind=144ul} m ==
      truth_value (((m.value r.operand=1) && (m.value r.second=1)) ||
                   ((m.value r.operand=1) && (m.value r.third=1)) ||
                   ((m.value r.second=1) && (m.value r.third=1))));
    assert (r == {r with kind=144ul});
    assert (source_value p m==plan_value p r m) by (FStar.Tactics.V2.smt_sync' 0 0))
  else (
    E.xor3_boolean a b c;
    assert_norm (additional_operation_value m {p.source with sort_tag=0ul; op=75ul} m.top_children m.top_operands ==
      truth_value ((at m.top_operands 0 + at m.top_operands 1 + at m.top_operands 2) % 2 = 1));
    assert (p.source == {p.source with sort_tag=0ul; op=75ul});
    assert_norm (plan_value p {r with kind=145ul} m ==
      truth_value (((m.value r.operand=1) <> (m.value r.second=1)) <> (m.value r.third=1)));
    assert (r == {r with kind=145ul});
    assert (source_value p m==plan_value p r m) by (FStar.Tactics.V2.smt_sync' 0 0))
#pop-options

#push-options "--fuel 3 --ifuel 0 --z3rlimit 20 --using_facts_from 'Prims FStar Z3.Arena.Protocol Z3.Arena.Bv.CertificateModel'"
let nand_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ r.kind=147ul)
    (ensures binary_shape p /\ N.v p.source.width>0 /\ p.source.sort_tag=3ul /\
      p.source.width=p.left.width /\ ~(modeled_opcode p.source.op) /\
      p.source.arg0=p.left.id /\ p.source.arg1=p.right.id /\ p.source.arity=2ul /\
      r.operand=p.left.id /\ r.second=p.right.id /\ r.opcode=p.source.op /\
      (p.source.op=77ul \/ p.source.op=78ul \/ p.source.op=79ul)) =
  assert_norm (extended_checked p {r with kind=147ul} ==
    (binary_shape p && (p.source.op=77ul || p.source.op=78ul || p.source.op=79ul) &&
     recipe_binding p {r with kind=147ul} 147ul));
  assert (r == {r with kind=147ul})
#pop-options
let nand_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (w:pos{w=N.v n.width})
  : Lemma (requires n.sort_tag=3ul /\ (n.op=77ul \/ n.op=78ul \/ n.op=79ul))
    (ensures additional_operation_value m n ids xs==nand_value w n.op
      (E.int2bv_value w (at xs 0)) (E.int2bv_value w (at xs 1))) = ()
let nand_plan_projection (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=m.width_of r.operand})
  : Lemma (requires r.kind=147ul)
    (ensures plan_value p r m==nand_value w r.opcode
      (E.int2bv_value w (m.value r.operand)) (E.int2bv_value w (m.value r.second))) = ()

let unary_xnor_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ r.kind=5ul)
    (ensures unary_shape p /\ p.source.op=79ul /\ r.opcode=9ul /\ r.operand=p.left.id) = ()
let unary_xnor_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos{w=N.v p.source.width})
  : Lemma (requires r.kind=5ul /\ r.opcode=9ul /\ r.operand=p.left.id)
    (ensures plan_value p r m==U.lognot #w (E.int2bv_value w (m.value p.left.id))) = ()

let unary_xnor_application (m:semantic_snapshot) (n:node) (ids:list N.t) (x:int)
  (w:pos{w=N.v n.width})
  : Lemma (requires n.sort_tag=3ul /\ n.op=79ul)
    (ensures additional_operation_value m n ids [x]==U.lognot #w (E.int2bv_value w x)) =
  nand_application m n ids [x] w;
  E.bounded_mod_identity w 0;
  E.xor_zero w (E.int2bv_value w x)

let extended_unary_xnor_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=5ul)
    (ensures source_value p m==plan_value p r m) =
  unary_xnor_bindings p r;
  unmodeled_source_value p m;
  unary_operands p m;
  let w=N.v p.source.width in
  unary_xnor_application m p.source m.top_children (m.value p.left.id) w;
  unary_xnor_plan p r m w;
  assert (source_value p m==plan_value p r m) by (FStar.Tactics.V2.smt_sync' 0 0)

#push-options "--fuel 0 --ifuel 0"
let extended_nand_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=147ul)
    (ensures source_value p m==plan_value p r m) =
  nand_bindings p r;
  unmodeled_source_value p m;
  let w=N.v p.source.width in
  nand_application m p.source m.top_children m.top_operands w;
  nand_plan_projection p r m w
#pop-options

let extended_complement_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ r.kind=3ul)
    (ensures N.v p.source.width>0 /\ bv_node p.source /\ binary_shape p /\ opposite p /\
      (p.source.op=14ul \/ p.source.op=15ul \/ p.source.op=16ul) /\
      r.number==(if p.source.op=14ul then J.zero else J.int_to_t (-1))) = ()

let complement_binary_value (w:pos) (op:E.bitwise_operator) (x y:U.uint_t w)
  : Lemma (requires x=U.lognot #w y \/ y=U.lognot #w x)
    (ensures E.binary_value w op x y==(if op=E.And then 0 else pow2 w-1)) =
  E.binary_commutative w op x y;
  match op with
  | E.And -> E.and_complement w x; E.and_complement w y
  | E.Or -> E.or_complement w x; E.or_complement w y
  | _ -> E.xor_complement w x; E.xor_complement w y

// Each projection takes only the metadata and fidelity that it needs. In
// particular neither evaluator projection unfolds the extended checker.
let complement_fidelity_projection (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m) (ensures basic_faithful p m) = ()

let complement_source_projection (p:request) (m:semantic_snapshot)
  (w:pos{w=N.v p.source.width})
  : Lemma (requires basic_faithful p m /\ binary_shape p /\ opposite p /\
      (p.source.op=14ul \/ p.source.op=15ul \/ p.source.op=16ul))
    (ensures
      (op_algebra p.source.op=E.And \/ op_algebra p.source.op=E.Or \/ op_algebra p.source.op=E.Xor) /\
      source_value p m==E.binary_value w (op_algebra p.source.op)
        (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id)) /\
      (E.int2bv_value w (m.value p.left.id)=U.lognot #w (E.int2bv_value w (m.value p.right.id)) \/
       E.int2bv_value w (m.value p.right.id)=U.lognot #w (E.int2bv_value w (m.value p.left.id)))) =
  binary_source_value p m; normalize_views p m; opposite_values p m

let complement_basic_plan_projection (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=3ul)
    (ensures plan_value p r m==basic_plan_value p r m) = ()

let complement_constant_projection (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.source.width})
  : Lemma (requires bv_node p.source /\ r.kind=3ul /\
      (p.source.op=14ul \/ p.source.op=15ul \/ p.source.op=16ul) /\
      r.number==(if p.source.op=14ul then J.zero else J.int_to_t (-1)))
    (ensures plan_value p r m==(if op_algebra p.source.op=E.And then 0 else pow2 w-1)) =
  constants_distinct ();
  complement_basic_plan_projection p r m;
  constant_value p r m

#push-options "--fuel 0 --ifuel 0"
let extended_complement_values (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.source.width})
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=3ul)
    (ensures
      (op_algebra p.source.op=E.And \/ op_algebra p.source.op=E.Or \/ op_algebra p.source.op=E.Xor) /\
      source_value p m==E.binary_value w (op_algebra p.source.op)
        (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id)) /\
      plan_value p r m==(if op_algebra p.source.op=E.And then 0 else pow2 w-1) /\
      (E.int2bv_value w (m.value p.left.id)=U.lognot #w (E.int2bv_value w (m.value p.right.id)) \/
       E.int2bv_value w (m.value p.right.id)=U.lognot #w (E.int2bv_value w (m.value p.left.id)))) =
  extended_complement_bindings p r;
  complement_fidelity_projection p m;
  complement_source_projection p m w;
  complement_constant_projection p r m w
#pop-options

#push-options "--fuel 0 --ifuel 0"
let extended_complement_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=3ul)
    (ensures source_value p m==plan_value p r m) =
  extended_complement_bindings p r;
  let w=N.v p.source.width in
  extended_complement_values p r m w;
  complement_binary_value w (op_algebra p.source.op)
    (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id))
#pop-options

let extended_binary_six_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=6ul)
    (ensures source_value p m==plan_value p r m) =
  if p.source.sort_tag=0ul then (
    unmodeled_source_value p m;
    faithful_operand p m p.left; faithful_operand p m p.right)
  else (
    binary_source_value p m; normalize_views p m;
    assert (m.value p.right.id<>0);
    division_internal_when (N.v p.source.width) p.hi_div0 m p.source.op (m.value p.left.id) (m.value p.right.id);
    internal_division_opcode_shift (N.v p.source.width) p.source.op (m.value p.left.id) (m.value p.right.id))

let power_target_value (w:pos) (x:U.uint_t w) (k:pos{k<w})
  : Lemma (U.from_vec #w (slice_plan_bits 115ul w k (U.to_vec #w x))==U.shift_right #w x k) =
  E.shift_right_concat_decomposition w (U.to_vec #w x) k

let extended_power_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ (r.kind=115ul \/ r.kind=135ul))
    (ensures division_units p /\ unsigned_division p.source.op /\ N.v p.source.width>0 /\
      0<N.v p.right.power /\ N.v p.right.power<N.v p.source.width /\ numeral_flag p.right 32ul /\
      r.operand=p.left.id /\ r.second=p.right.id /\ r.opcode=p.source.op /\ r.high=p.right.power /\ r.width=p.source.width /\
      (quotient p.source.op==(r.kind=115ul))) = ()

let extended_power_values (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.source.width}) (k:pos{k<w /\ k=N.v p.right.power})
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=115ul \/ r.kind=135ul))
    (ensures
      (let x=E.int2bv_value w (m.value p.left.id) in
       source_value p m==(if r.kind=115ul then E.udiv_value w x (U.pow2_n #w k) else E.urem_value w x (U.pow2_n #w k)) /\
       plan_value p r m==(if r.kind=115ul then U.from_vec #w (slice_plan_bits 115ul w k (U.to_vec #w x))
         else U.logand #w x (U.pow2_n #w k-1)))) =
  extended_power_bindings p r;
  binary_source_value p m; normalize_views p m;
  assert (m.value p.right.id==pow2 k);
  assert (m.value p.right.id<>0);
  division_internal_when w p.hi_div0 m p.source.op (m.value p.left.id) (m.value p.right.id);
  if r.kind=135ul then E.bounded_mod_identity w (U.pow2_n #w k-1) else ()

#push-options "--fuel 1 --ifuel 0"
let extended_power_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=115ul \/ r.kind=135ul))
    (ensures source_value p m==plan_value p r m) =
  extended_power_bindings p r;
  let w=N.v p.source.width in let k=N.v p.right.power in
  extended_power_values p r m w k;
  let x=E.int2bv_value w (m.value p.left.id) in
  if r.kind=115ul then (power_target_value w x k; E.unsigned_division_power_two w x k)
  else E.unsigned_remainder_power_two_mask w x k
#pop-options

#push-options "--using_facts_from 'Prims FStar Z3.Arena.Protocol Z3.Arena.Bv.CertificateModel'"
let extended_comparison_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ (r.kind=4ul \/ r.kind=113ul))
    (ensures bool_binary_shape p /\ N.v p.left.width>0 /\
      p.source.arg0=p.left.id /\ p.source.arg1=p.right.id /\
      (p.source.op=51ul \/ comparison_shape p) /\
      (p.source.op=51ul ==> r.kind=4ul /\ p.left.id=p.right.id /\ r.number=J.one) /\
      (r.kind=4ul /\ p.source.op<>51ul /\ p.left.id=p.right.id ==>
        (r.number<>J.zero)==not (comparison_strict p.source.op)) /\
      (r.kind=4ul /\ p.source.op<>51ul /\ p.left.id<>p.right.id ==>
        (~(comparison_strict p.source.op) /\ (minimum_flag p (comparison_a p) \/ maximum_flag p (comparison_b p)) /\ r.number<>J.zero) \/
        (comparison_strict p.source.op /\ (minimum_flag p (comparison_b p) \/ maximum_flag p (comparison_a p)) /\ r.number=J.zero)) /\
      (r.kind=113ul ==> ~(comparison_strict p.source.op) /\
        (minimum_flag p (comparison_b p) \/ maximum_flag p (comparison_a p)) /\
        r.operand=(comparison_a p).id /\ r.second=(comparison_b p).id)) =
  if r.kind=113ul then () else ()
#pop-options

let comparison_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (w:pos{w=m.width_of n.arg0})
  : Lemma (requires n.sort_tag=0ul /\ (n.op=51ul \/ (N.gte n.op 28ul /\ N.lte n.op 35ul)))
    (ensures additional_operation_value m n ids xs==truth_value
      (if n.op=51ul then at xs 0=at xs 1
       else comparison_value w n.op (E.int2bv_value w (at xs 0)) (E.int2bv_value w (at xs 1)))) = ()

let comparison_order (w:pos) (op:N.t{28<=N.v op /\ N.v op<=35}) (x y:U.uint_t w)
  : Lemma (comparison_value w op x y==
    (let a=if comparison_greater op then y else x in let b=if comparison_greater op then x else y in
     let a=if N.gte op 32ul then E.signed_value w a else a in
     let b=if N.gte op 32ul then E.signed_value w b else b in
     if comparison_strict op then a<b else a<=b)) = ()

let extended_comparison_values (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.left.width})
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=4ul \/ r.kind=113ul))
    (ensures
      (let a=m.value (comparison_a p).id in let b=m.value (comparison_b p).id in
       0<=a /\ a<pow2 w /\ 0<=b /\ b<pow2 w /\
       source_value p m==truth_value
         (if p.source.op=51ul then a=b else
          let x=if N.gte p.source.op 32ul then E.signed_value w a else a in
          let y=if N.gte p.source.op 32ul then E.signed_value w b else b in
          if comparison_strict p.source.op then x<y else x<=y) /\
       plan_value p r m==truth_value (if r.kind=4ul then r.number<>J.zero else a=b) /\
       (minimum_flag p (comparison_a p) ==> a==(if N.gte p.source.op 32ul then pow2 (w-1) else 0)) /\
       (minimum_flag p (comparison_b p) ==> b==(if N.gte p.source.op 32ul then pow2 (w-1) else 0)) /\
       (maximum_flag p (comparison_a p) ==> a==(if N.gte p.source.op 32ul then pow2 (w-1)-1 else pow2 w-1)) /\
       (maximum_flag p (comparison_b p) ==> b==(if N.gte p.source.op 32ul then pow2 (w-1)-1 else pow2 w-1)))) =
  extended_comparison_bindings p r;
  unmodeled_source_value p m;
  faithful_operand p m p.left; faithful_operand p m p.right;
  comparison_application m p.source m.top_children m.top_operands w;
  if p.source.op<>51ul then comparison_order w p.source.op (m.value p.left.id) (m.value p.right.id) else ()

#push-options "--fuel 1 --ifuel 0"
let extended_comparison_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ (r.kind=4ul \/ r.kind=113ul))
    (ensures source_value p m==plan_value p r m) =
  extended_comparison_bindings p r;
  let w=N.v p.left.width in
  extended_comparison_values p r m w;
  let x=m.value (comparison_a p).id in let y=m.value (comparison_b p).id in
  E.unsigned_comparison_bounds w x; E.unsigned_comparison_bounds w y;
  E.signed_comparison_bounds w x; E.signed_comparison_bounds w y;
  E.unsigned_bounds_to_equality w x; E.unsigned_bounds_to_equality w y;
  E.signed_bounds_to_equality w x; E.signed_bounds_to_equality w y
#pop-options


let scalar_zero_vector (w:pos)
  : Lemma (U.to_vec #w 0==S.create w false) =
  E.fill_unsigned_value w false;
  E.unsigned_bits_inverse w (S.create w false)

let scalar_shift_identity (w:pos) (x y:U.uint_t w)
  : Lemma (requires x=0 \/ y=0)
    (ensures U.shift_left #w x y==x /\ U.shift_right #w x y==x /\
      U.from_vec #w (V.shift_arithmetic_right_vec #w (U.to_vec #w x) y)==x) =
  if y=0 then (E.shift_zero_bits w (U.to_vec #w x); U.inverse_num_lemma #w x)
  else (scalar_zero_vector w; E.shift_zero_operand_bits w y; E.fill_unsigned_value w false)

let unary_identity_algebra (w:pos) (op:N.t) (x:U.uint_t w) (s:nat)
  : Lemma (requires ((op=18ul \/ op=19ul) /\ s=0) \/ (op=27ul /\ s=1) \/
      ((op=23ul \/ op=24ul) /\ s%w=0))
    (ensures unary_identity_operation w op x s==x) =
  if op=18ul then E.bounded_mod_identity w x
  else if op=19ul then E.signed_roundtrip_same w x
  else if op=27ul then (E.repeat_one w (U.to_vec #w x); U.inverse_num_lemma #w x)
  else (E.rotation_multiple_of_width w (U.to_vec #w x) s; U.inverse_num_lemma #w x)

let binary_identity_algebra (w:pos) (op:N.t) (x y:U.uint_t w)
  : Lemma (requires ((op=20ul \/ op=21ul \/ op=22ul) /\ (x=0 \/ y=0)) \/
      ((op=25ul \/ op=26ul) /\ y%w=0))
    (ensures binary_identity_operation w op x y==x) =
  if op=20ul || op=21ul || op=22ul then scalar_shift_identity w x y
  else (E.rotation_multiple_of_width w (U.to_vec #w x) y; U.inverse_num_lemma #w x)

let structural_identity_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ r.kind=1ul)
    (ensures bv_node p.source /\ same_width p.source p.left /\ structural_selected p /\
      r.result=p.left.id /\ r.operand=p.left.id) = ()

let structural_unary_metadata (p:request)
  : Lemma (requires structural_selected p /\ p.source.arity=1ul)
    (ensures bv_node p.source /\ bv_node p.left /\ p.source.width=p.left.width /\
      p.source.arg0=p.left.id /\
      (((p.source.op=18ul \/ p.source.op=19ul) /\ N.v p.source.high=0) \/
       (p.source.op=27ul /\ N.v p.source.high=1) \/
       ((p.source.op=23ul \/ p.source.op=24ul) /\ N.v p.source.high%N.v p.source.width=0))) = ()

let unary_operand_projection (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bv_node p.left /\
      p.source.arity=1ul /\ p.source.arg0=p.left.id)
    (ensures m.width_of p.source.arg0==N.v p.left.width /\
      at m.top_operands 0==m.value p.left.id /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      E.int2bv_value (N.v p.left.width) (m.value p.left.id)==m.value p.left.id) =
  faithful_operand p m p.left

let unary_identity_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (w:pos) (raw:int)
  : Lemma (requires n.sort_tag=3ul /\ N.v n.width=w /\ m.width_of n.arg0=w /\
      at xs 0==raw /\ (n.op=18ul \/ n.op=19ul \/ n.op=27ul \/ n.op=23ul \/ n.op=24ul))
    (ensures additional_operation_value m n ids xs==
      unary_identity_operation w n.op (E.int2bv_value w raw) (N.v n.high)) =
  if n.op=18ul then () else if n.op=19ul then () else if n.op=27ul then ()
  else if n.op=23ul then () else ()

let unary_identity_source_projection (p:request) (m:semantic_snapshot) (w:pos) (raw:int)
  : Lemma (requires p.source.sort_tag=3ul /\ N.v p.source.width=w /\
      m.width_of p.source.arg0=w /\ at m.top_operands 0==raw /\
      (p.source.op=18ul \/ p.source.op=19ul \/ p.source.op=27ul \/ p.source.op=23ul \/ p.source.op=24ul))
    (ensures source_value p m==
      unary_identity_operation w p.source.op (E.int2bv_value w raw) (N.v p.source.high)) =
  unary_identity_application m p.source m.top_children m.top_operands w raw

#push-options "--fuel 0 --ifuel 0"
let structural_unary_identity_values (p:request) (m:semantic_snapshot) (w:pos{w=N.v p.source.width})
  : Lemma (requires extra_faithful p m /\ structural_selected p /\ p.source.arity=1ul)
    (ensures 0<=m.value p.left.id /\ m.value p.left.id<pow2 w /\
      (((p.source.op=18ul \/ p.source.op=19ul) /\ N.v p.source.high=0) \/
       (p.source.op=27ul /\ N.v p.source.high=1) \/
       ((p.source.op=23ul \/ p.source.op=24ul) /\ N.v p.source.high%w=0)) /\
      source_value p m==unary_identity_operation w p.source.op
        (E.int2bv_value w (m.value p.left.id)) (N.v p.source.high) /\
      E.int2bv_value w (m.value p.left.id)==m.value p.left.id) =
  structural_unary_metadata p;
  unary_operand_projection p m;
  unary_identity_source_projection p m w (m.value p.left.id)
#pop-options

let structural_binary_identity_values (p:request) (m:semantic_snapshot) (w:pos{w=N.v p.source.width})
  : Lemma (requires extra_faithful p m /\ structural_selected p /\ p.source.arity<>1ul)
    (ensures
      (((p.source.op=20ul \/ p.source.op=21ul \/ p.source.op=22ul) /\
          (E.int2bv_value w (m.value p.left.id)=0 \/ E.int2bv_value w (m.value p.right.id)=0)) \/
       ((p.source.op=25ul \/ p.source.op=26ul) /\ E.int2bv_value w (m.value p.right.id)%w=0)) /\
      source_value p m==binary_identity_operation w p.source.op
        (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id)) /\
      E.int2bv_value w (m.value p.left.id)==m.value p.left.id) =
  assert (binary_shape p);
  normalize_views p m;
  flag_values p.hi_div0 m p.left; flag_values p.hi_div0 m p.right;
  if p.source.op=25ul || p.source.op=26ul then (
    assert (p.right.value_valid /\ N.rem p.right.value p.source.width=0ul);
    let remainder = N.rem p.right.value p.source.width in
    assert (remainder=0ul);
    assert (N.v p.right.value%w=0);
    assert (m.value p.right.id==N.v p.right.value);
    assert (E.int2bv_value w (m.value p.right.id)%w=0)
  ) else (
    assert ((p.source.op=20ul \/ p.source.op=21ul \/ p.source.op=22ul) /\
      (zero_flag p.left \/ zero_flag p.right));
    assert (E.int2bv_value w (m.value p.left.id)=0 \/ E.int2bv_value w (m.value p.right.id)=0)
  );
  unmodeled_source_value p m;
  if p.source.op=20ul then () else if p.source.op=21ul then ()
  else if p.source.op=22ul then () else if p.source.op=25ul then () else ()

let structural_identity_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=1ul) (ensures plan_value p r m==basic_plan_value p r m) = ()

let existing_plan_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=1ul /\ N.v p.source.width>0)
    (ensures plan_value p r m==basic_plan_value p r m /\
      basic_plan_value p r m==m.value r.result) = ()

#push-options "--fuel 0 --ifuel 0"
let structural_identity_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ extra_faithful p m /\ r.kind=1ul)
    (ensures source_value p m==plan_value p r m) =
  structural_identity_bindings p r;
  let w=N.v p.source.width in
  existing_plan_value p r m;
  if p.source.arity=1ul then (
    structural_unary_identity_values p m w;
    unary_identity_algebra w p.source.op (E.int2bv_value w (m.value p.left.id)) (N.v p.source.high))
  else (
    structural_binary_identity_values p m w;
    binary_identity_algebra w p.source.op
      (E.int2bv_value w (m.value p.left.id)) (E.int2bv_value w (m.value p.right.id)))
#pop-options

let scalar_extract_vector (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.to_vec #(hi-lo+1) (scalar_extract w x hi lo)==E.extract_bits w (U.to_vec #w x) hi lo) =
  E.scalar_extract_bits w x hi lo;
  E.unsigned_bits_inverse (hi-lo+1) (E.extract_bits w (U.to_vec #w x) hi lo)

let scalar_extension_vector (w:pos) (x:U.uint_t w) (count:nat) (signed:bool)
  : Lemma (U.to_vec #(w+count) (scalar_extension w x count signed)==
      (if signed then E.sign_extend_bits w count (U.to_vec #w x)
       else E.zero_extend_bits w count (U.to_vec #w x))) =
  E.scalar_extension_bits w x count signed;
  E.unsigned_bits_inverse (w+count)
    (if signed then E.sign_extend_bits w count (U.to_vec #w x)
     else E.zero_extend_bits w count (U.to_vec #w x))

let scalar_nested_extract (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  (h:nat{h<hi-lo+1}) (l:nat{l<=h})
  : Lemma (scalar_extract (hi-lo+1) (scalar_extract w x hi lo) h l==
    scalar_extract w x (lo+h) (lo+l)) =
  scalar_extract_vector w x hi lo;
  E.scalar_extract_bits (hi-lo+1) (scalar_extract w x hi lo) h l;
  E.scalar_extract_bits w x (lo+h) (lo+l);
  E.extract_nested w (U.to_vec #w x) hi lo h l

let scalar_low_extension_extract (w:pos) (x:U.uint_t w) (count:nat) (signed:bool)
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (scalar_extract (w+count) (scalar_extension w x count signed) hi lo==
    scalar_extract w x hi lo) =
  scalar_extension_vector w x count signed;
  E.scalar_extract_bits (w+count) (scalar_extension w x count signed) hi lo;
  E.scalar_extract_bits w x hi lo;
  if signed then E.extract_sign_extension_low w count (U.to_vec #w x) hi lo
  else E.extract_zero_extension_low w count (U.to_vec #w x) hi lo

let scalar_extension_fusion (w:pos) (x:U.uint_t w) (k l:nat) (signed:bool)
  : Lemma (scalar_extension (w+k) (scalar_extension w x k signed) l signed==
    scalar_extension w x (k+l) signed) =
  scalar_extension_vector w x k signed;
  E.scalar_extension_bits (w+k) (scalar_extension w x k signed) l signed;
  E.scalar_extension_bits w x (k+l) signed;
  if signed then E.sign_extension_fusion w k l (U.to_vec #w x)
  else E.zero_extension_fusion w k l (U.to_vec #w x)

let scalar_sign_of_zero_extension (w:pos) (x:U.uint_t w) (k:pos) (l:nat)
  : Lemma (scalar_extension (w+k) (scalar_extension w x k false) l true==
    scalar_extension w x (k+l) false) =
  scalar_extension_vector w x k false;
  E.scalar_extension_bits (w+k) (scalar_extension w x k false) l true;
  E.scalar_extension_bits w x (k+l) false;
  E.sign_of_positive_zero_extension w k l (U.to_vec #w x)

let scalar_adjacent_extracts (w:pos) (x:U.uint_t w) (hi:nat{hi<w})
  (mid:nat{mid<hi}) (lo:nat{lo<=mid})
  : Lemma (scalar_extract w x hi (mid+1)*pow2 (mid-lo+1)+scalar_extract w x mid lo==
    scalar_extract w x hi lo) =
  E.scalar_extract_bits w x hi (mid+1);
  E.scalar_extract_bits w x mid lo;
  E.scalar_extract_bits w x hi lo;
  E.adjacent_extracts_merge w (U.to_vec #w x) hi mid lo;
  U.append_lemma #(hi-mid) #(mid-lo+1)
    (E.extract_bits w (U.to_vec #w x) hi (mid+1))
    (E.extract_bits w (U.to_vec #w x) mid lo)

let scalar_roundtrip_narrow (w:pos) (x:U.uint_t w) (k:pos{k<=w}) (signed:bool)
  : Lemma (E.int2bv_value k (if signed then E.signed_value w x else x)==
    scalar_extract w x (k-1) 0) =
  if signed then E.signed_roundtrip_narrow w k x else ()

let direct_view_projection (hardware:bool) (m:semantic_snapshot) (n child:node)
  : Lemma (requires faithful_view hardware m n /\ typed_view_core m n /\
      typed_view_core m child /\ bv_node child /\ n.arity=1ul /\ n.arg0=child.id /\ additional_opcode n)
    (ensures m.value n.id==additional_operation_value m n (m.children n.id) (m.operands n.id) /\
      at (m.operands n.id) 0==m.value child.id /\ m.width_of child.id==N.v child.width /\
      E.int2bv_value (N.v child.width) (m.value child.id)==m.value child.id) =
  E.bounded_mod_identity (N.v child.width) (m.value child.id)

let direct_top_projection (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bv_node p.source /\ p.source.arity=1ul /\
      p.source.arg0=p.left.id /\ (p.source.op=8ul \/ p.source.op=18ul \/ p.source.op=19ul \/ p.source.op=48ul))
    (ensures source_value p m==additional_operation_value m p.source m.top_children m.top_operands /\
      at m.top_operands 0==m.value p.left.id /\ m.width_of p.left.id==N.v p.left.width /\
      (bv_node p.left ==> E.int2bv_value (N.v p.left.width) (m.value p.left.id)==m.value p.left.id)) =
  if bv_node p.left then E.bounded_mod_identity (N.v p.left.width) (m.value p.left.id) else ()

let extract_operation_projection (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  : Lemma (requires n.sort_tag=3ul /\ N.v n.width>0 /\ n.op=8ul)
    (ensures additional_operation_value m n ids xs==
      E.int2bv_value (N.v n.width) (at xs 0 / pow2 (N.v n.low))) = ()

let extend_operation_projection (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (cw:pos{cw=m.width_of n.arg0})
  : Lemma (requires n.sort_tag=3ul /\ (n.op=18ul \/ n.op=19ul) /\ N.v n.width=cw+N.v n.high)
    (ensures additional_operation_value m n ids xs==
      scalar_extension cw (E.int2bv_value cw (at xs 0)) (N.v n.high) (n.op=19ul)) = ()

let int_operation_projection (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (cw:pos{cw=m.width_of n.arg0})
  : Lemma (requires n.sort_tag=1ul /\ (n.op=49ul \/ n.op=50ul))
    (ensures additional_operation_value m n ids xs==
      (if n.op=50ul then E.signed_value cw (E.int2bv_value cw (at xs 0)) else at xs 0)) = ()

let cast_operation_projection (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  : Lemma (requires n.sort_tag=3ul /\ N.v n.width>0 /\ n.op=48ul)
    (ensures additional_operation_value m n ids xs==E.int2bv_value (N.v n.width) (at xs 0)) = ()

let direct_extract_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ extra_faithful p m)
    (ensures plan_value p r m==scalar_extract (N.v p.factor.width)
      (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id)) (N.v r.high) (N.v r.low)) =
  E.bounded_mod_identity (N.v p.factor.width) (m.value p.factor.id)

let direct_extension_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extension_checked p r /\ extra_faithful p m)
    (ensures plan_value p r m==scalar_extension (N.v p.factor.width)
      (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id)) (N.v r.high) (r.opcode=19ul)) = ()

let nested_source_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ nested_extraction p r /\ extra_faithful p m)
    (ensures source_value p m==scalar_extract (N.v p.left.width)
      (scalar_extract (N.v p.factor.width) (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
        (N.v p.left.high) (N.v p.left.low)) (N.v p.source.high) (N.v p.source.low)) =
  direct_top_projection p m;
  direct_view_projection p.hi_div0 m p.left p.factor;
  extract_operation_projection m p.left (m.children p.left.id) (m.operands p.left.id);
  extract_operation_projection m p.source m.top_children m.top_operands

let low_extension_source_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ extension_extraction p r /\ extra_faithful p m)
    (ensures source_value p m==scalar_extract (N.v p.left.width)
      (scalar_extension (N.v p.factor.width) (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
        (N.v p.left.high) (p.left.op=19ul)) (N.v p.source.high) (N.v p.source.low)) =
  direct_top_projection p m;
  direct_view_projection p.hi_div0 m p.left p.factor;
  extend_operation_projection m p.left (m.children p.left.id) (m.operands p.left.id) (N.v p.factor.width);
  extract_operation_projection m p.source m.top_children m.top_operands

let roundtrip_source_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires (narrow_roundtrip p r \/ (extension_checked p r /\ p.source.op=48ul)) /\ extra_faithful p m)
    (ensures source_value p m==E.int2bv_value (N.v p.source.width)
      (if p.left.op=50ul then E.signed_value (N.v p.factor.width)
         (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
       else E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))) =
  direct_top_projection p m;
  direct_view_projection p.hi_div0 m p.left p.factor;
  int_operation_projection m p.left (m.children p.left.id) (m.operands p.left.id) (N.v p.factor.width);
  cast_operation_projection m p.source m.top_children m.top_operands

let fusion_source_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extension_checked p r /\ p.source.op<>48ul /\ extra_faithful p m)
    (ensures source_value p m==scalar_extension (N.v p.left.width)
      (scalar_extension (N.v p.factor.width) (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
        (N.v p.left.high) (p.left.op=19ul)) (N.v p.source.high) (p.source.op=19ul)) =
  direct_top_projection p m;
  direct_view_projection p.hi_div0 m p.left p.factor;
  extend_operation_projection m p.left (m.children p.left.id) (m.operands p.left.id) (N.v p.factor.width);
  extend_operation_projection m p.source m.top_children m.top_operands (N.v p.left.width)

let adjacent_top_children (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ adjacent_extraction p r)
    (ensures m.top_children==[p.left.id;p.right.id]) =
  match m.top_children with
  | [] -> ()
  | _::tail -> match tail with
    | [] -> ()
    | _::rest -> match rest with | [] -> () | _::_ -> ()

let concat_source_projection (p:request) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ p.source.op=17ul /\
      m.top_children==[p.left.id;p.right.id] /\ m.width_of p.right.id==N.v p.right.width)
    (ensures source_value p m==m.value p.left.id*pow2 (N.v p.right.width)+m.value p.right.id) = ()

let slice_view_projection (hardware:bool) (m:semantic_snapshot) (n child:node)
  : Lemma (requires faithful_view hardware m n /\ typed_view_core m n /\ typed_view_core m child /\ slice_shape n child)
    (ensures m.value n.id==scalar_extract (N.v child.width)
      (E.int2bv_value (N.v child.width) (m.value child.id)) (N.v n.high) (N.v n.low)) =
  direct_view_projection hardware m n child;
  extract_operation_projection m n (m.children n.id) (m.operands n.id)

let adjacent_source_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ adjacent_extraction p r /\ faithful p m)
    (ensures source_value p m==
      scalar_extract (N.v p.factor.width) (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
        (N.v p.left.high) (N.v p.left.low) * pow2 (N.v p.right.width) +
      scalar_extract (N.v p.factor.width) (E.int2bv_value (N.v p.factor.width) (m.value p.factor.id))
        (N.v p.right.high) (N.v p.right.low)) =
  adjacent_top_children p r m;
  slice_view_projection p.hi_div0 m p.left p.factor;
  slice_view_projection p.hi_div0 m p.right p.factor;
  concat_source_projection p m

let direct_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m) (ensures extra_faithful p m) = ()

let adjacent_geometry (p:request) (r:plan)
  : Lemma (requires extraction_checked p r /\ adjacent_extraction p r)
    (ensures N.v p.factor.width>0 /\ N.v p.left.high<N.v p.factor.width /\
      N.v p.right.high<N.v p.left.high /\ N.v p.right.low<=N.v p.right.high /\
      N.v p.left.low=N.v p.right.high+1 /\ N.v p.right.width=N.v p.right.high-N.v p.right.low+1 /\
      r.high=p.left.high /\ r.low=p.right.low) = ()

#push-options "--fuel 0 --ifuel 0"
let adjacent_extraction_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ adjacent_extraction p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  direct_fidelity p m;
  adjacent_geometry p r;
  direct_extract_plan p r m;
  adjacent_source_values p r m;
  let w=N.v p.factor.width in
  scalar_adjacent_extracts w (E.int2bv_value w (m.value p.factor.id))
    (N.v p.left.high) (N.v p.right.high) (N.v p.right.low)
#pop-options

let direct_extract_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extraction_checked p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  direct_extract_plan p r m;
  let w=N.v p.factor.width in
  let x=E.int2bv_value w (m.value p.factor.id) in
  if p.source.op=17ul then adjacent_extraction_sound p r m
  else if p.source.op=48ul then (
    roundtrip_source_values p r m;
    scalar_roundtrip_narrow w x (N.v p.source.width) (p.left.op=50ul))
  else if p.left.op=8ul then (
    nested_source_values p r m;
    scalar_nested_extract w x (N.v p.left.high) (N.v p.left.low) (N.v p.source.high) (N.v p.source.low))
  else (
    low_extension_source_values p r m;
    scalar_low_extension_extract w x (N.v p.left.high) (p.left.op=19ul) (N.v p.source.high) (N.v p.source.low))

let direct_extension_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extension_checked p r /\ extra_faithful p m)
    (ensures source_value p m==plan_value p r m) =
  direct_extension_plan p r m;
  let w=N.v p.factor.width in
  let x=E.int2bv_value w (m.value p.factor.id) in
  if p.source.op=48ul then roundtrip_source_values p r m
  else (
    fusion_source_values p r m;
    if p.source.op=p.left.op then scalar_extension_fusion w x (N.v p.left.high) (N.v p.source.high) (p.left.op=19ul)
    else scalar_sign_of_zero_extension w x (N.v p.left.high) (N.v p.source.high))

let direct_checked_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ (r.kind=7ul \/ r.kind=8ul))
    (ensures (if r.kind=7ul then extraction_checked p r else extension_checked p r)) = ()

#push-options "--using_facts_from 'Prims FStar Z3.Arena.Protocol Z3.Arena.Bv.CertificateModel'"
let rec joined_width (m:semantic_snapshot) (a b:list N.t)
  : Lemma (children_width m (L.append a b)==children_width m a+children_width m b)
    (decreases a) = match a with | [] -> () | _::tail -> joined_width m tail b

let rec joined_value (m:semantic_snapshot) (a b:list N.t)
  : Lemma (concat_value m (L.append a b)==
      concat_value m a*pow2 (children_width m b)+concat_value m b)
    (decreases a) = match a with
  | [] -> ()
  | id::tail -> joined_width m tail b; joined_value m tail b;
    M.pow2_plus (children_width m tail) (children_width m b);
    M.paren_mul_right (m.value id) (pow2 (children_width m tail)) (pow2 (children_width m b));
    M.distributivity_add_left (m.value id*pow2 (children_width m tail))
      (concat_value m tail) (pow2 (children_width m b))
#pop-options

let rec repeated_width (m:semantic_snapshot) (id:N.t) (count:nat)
  : Lemma (children_width m (repeated_ids id count)==m.width_of id*count)
    (decreases count) = if count=0 then () else repeated_width m id (count-1)

let rec repeated_value (m:semantic_snapshot) (id:N.t) (w:pos) (x:U.uint_t w) (count:nat)
  : Lemma (requires m.width_of id=w /\ m.value id=x)
    (ensures concat_value m (repeated_ids id count)==
      (if count=0 then 0 else U.from_vec #(w*count) (E.repeat_bits w (U.to_vec #w x) count)))
    (decreases count) =
  if count=0 then ()
  else if count=1 then (E.repeat_one w (U.to_vec #w x); U.inverse_num_lemma #w x)
  else (repeated_width m id (count-1); repeated_value m id w x (count-1);
    U.append_lemma #w #(w*(count-1)) (U.to_vec #w x) (E.repeat_bits w (U.to_vec #w x) (count-1));
    U.inverse_num_lemma #w x)

let concat_bindings (p:request) (r:plan)
  : Lemma (requires concat_flatten_checked p r)
    (ensures bv_node p.source /\ bv_node p.left /\ p.source.op=17ul /\ p.left.op=17ul /\
      p.source.arg0=p.left.id /\ N.v p.source.arity>=2 /\ N.v p.left.arity>=2 /\
      r.kind=100ul /\ r.opcode=17ul /\ r.result=p.source.id /\ r.operand=p.left.id) = ()

let concat_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  : Lemma (requires bv_node n /\ n.op=17ul)
    (ensures additional_operation_value m n ids xs==concat_value m ids) = ()

let concat_source (p:request) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ p.source.op=17ul)
    (ensures source_value p m==concat_value m m.top_children) =
  concat_application m p.source m.top_children m.top_operands

let concat_view (m:semantic_snapshot) (n:node)
  : Lemma (requires typed_view_core m n /\ bv_node n /\ n.op=17ul)
    (ensures m.value n.id==concat_value m (m.children n.id)) =
  concat_application m n (m.children n.id) (m.operands n.id)

let concat_head (m:semantic_snapshot) (id:N.t) (tail:list N.t)
  : Lemma (concat_value m (id::tail)==m.value id*pow2 (children_width m tail)+concat_value m tail) = ()

let concat_topology (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.source /\ bv_node p.left /\
      p.source.op=17ul /\ p.left.op=17ul /\ p.source.arg0=p.left.id /\ N.v p.source.arity>=2)
    (ensures m.top_children==p.left.id::child_suffix m.top_children /\
      m.children p.source.id==m.top_children /\
      children_width m m.top_children==N.v p.source.width /\
      children_width m (m.children p.left.id)==m.width_of p.left.id /\
      typed_view_core m p.left) =
  match m.top_children with | [] -> () | _::tail -> ()

let concat_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires N.v p.source.width>0 /\ r.kind=100ul /\ r.opcode=17ul)
    (ensures plan_value p r m==concat_value m
      (L.append (m.children r.operand) (child_suffix (m.children r.result)))) = ()

#push-options "--fuel 0 --ifuel 0"
let concat_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires concat_flatten_checked p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  concat_bindings p r; concat_topology p m; concat_source p m; concat_view m p.left;
  concat_plan p r m;
  concat_head m p.left.id (child_suffix m.top_children);
  joined_value m (m.children p.left.id) (child_suffix m.top_children)
#pop-options

let repeat_bindings (p:request) (r:plan)
  : Lemma (requires repeat_checked p r)
    (ensures bv_node p.source /\ bv_node p.left /\ p.source.op=27ul /\
      p.source.arity=1ul /\ p.source.arg0=p.left.id /\ N.v p.source.high>0 /\
      N.v p.source.width=N.v p.left.width*N.v p.source.high /\
      r.kind=118ul /\ r.operand=p.left.id /\ r.high=p.source.high) = ()

let repeat_operand (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bv_node p.left /\
      p.source.arity=1ul /\ p.source.arg0=p.left.id)
    (ensures m.width_of p.left.id==N.v p.left.width /\
      at m.top_operands 0==m.value p.left.id /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      E.int2bv_value (N.v p.left.width) (m.value p.left.id)==m.value p.left.id) =
  E.bounded_mod_identity (N.v p.left.width) (m.value p.left.id)

let repeat_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  (w:pos) (x:U.uint_t w)
  : Lemma (requires bv_node n /\ n.op=27ul /\ N.v n.high>0 /\
      m.width_of n.arg0=w /\ at xs 0=x)
    (ensures additional_operation_value m n ids xs==
      U.from_vec #(w*N.v n.high) (E.repeat_bits w (U.to_vec #w x) (N.v n.high))) =
  E.bounded_mod_identity w x

let repeat_source (p:request) (m:semantic_snapshot) (w:pos) (x:U.uint_t w)
  : Lemma (requires bv_node p.source /\ p.source.op=27ul /\ N.v p.source.high>0 /\
      m.width_of p.source.arg0=w /\ at m.top_operands 0=x)
    (ensures source_value p m==
      U.from_vec #(w*N.v p.source.high) (E.repeat_bits w (U.to_vec #w x) (N.v p.source.high))) =
  repeat_application m p.source m.top_children m.top_operands w x

let repeat_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=118ul)
    (ensures plan_value p r m==concat_value m (repeated_ids r.operand (N.v r.high))) = ()

let full_extra (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m) (ensures extra_faithful p m) = ()

#push-options "--fuel 0 --ifuel 0"
let repeat_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires repeat_checked p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  repeat_bindings p r; full_extra p m; repeat_operand p m;
  let w=N.v p.left.width in let x=m.value p.left.id in
  repeat_source p m w x; repeat_plan p r m;
  repeated_value m p.left.id w x (N.v p.source.high)
#pop-options

let joined_checked_bindings (p:request) (r:plan)
  : Lemma (requires extended_checked p r /\ (r.kind=100ul \/ r.kind=118ul))
    (ensures (if r.kind=100ul then concat_flatten_checked p r else repeat_checked p r)) = ()

let extended_checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extended_checked p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  direct_fidelity p m;
  if r.kind=100ul || r.kind=118ul then (
    joined_checked_bindings p r;
    if r.kind=100ul then concat_sound p r m else repeat_sound p r m)
  else if r.kind=7ul || r.kind=8ul then (
    direct_checked_bindings p r;
    if r.kind=7ul then direct_extract_sound p r m else direct_extension_sound p r m)
  else
  if r.kind=1ul then structural_identity_sound p r m
  else if r.kind=3ul then extended_complement_sound p r m
  else if r.kind=4ul || r.kind=113ul then extended_comparison_sound p r m
  else if r.kind=5ul then extended_unary_xnor_sound p r m
  else if r.kind=6ul then extended_binary_six_sound p r m
  else if r.kind=115ul || r.kind=135ul then extended_power_sound p r m
  else if r.kind=142ul || r.kind=143ul then extended_overflow_sound p r m
  else if r.kind=144ul || r.kind=145ul then extended_ternary_sound p r m
  else extended_nand_sound p r m


// Remaining native construction identities, with checker-independent cuts.
module A = FStar.Math.Lemmas

let remaining_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m) (ensures extra_faithful p m /\ basic_faithful p m) = ()

let shift_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ (r.kind=3ul \/ r.kind=116ul \/ r.kind=117ul \/ r.kind=119ul))
    (ensures binary_shape p /\ bv_node p.source /\ bv_node p.left /\ bv_node p.right /\
      p.source.arg0=p.left.id /\ p.source.arg1=p.right.id /\ p.source.width=p.left.width /\
      p.source.width=p.right.width /\ p.right.value_valid /\ p.right.op=76ul /\
      (if r.kind=3ul then (p.source.op=20ul \/ p.source.op=21ul) /\
        N.v p.right.value>=N.v p.source.width /\ r.number=J.zero
       else if r.kind=116ul then p.source.op=22ul /\ N.v p.right.value>=N.v p.source.width /\
        r.operand=p.left.id /\ r.width=p.source.width
       else p.source.op=(if r.kind=117ul then 25ul else 26ul) /\
        r.operand=p.left.id /\ r.second=p.right.id /\ r.width=p.source.width /\
        N.v r.high=N.v p.right.value % N.v p.source.width /\
        0<N.v r.high /\ N.v r.high<N.v p.source.width)) = ()

let shift_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ binary_shape p /\ p.right.value_valid /\ p.right.op=76ul)
    (ensures m.top_operands=[m.value p.left.id;N.v p.right.value] /\
      N.v p.right.value<pow2 (N.v p.source.width) /\
      m.width_of p.left.id=N.v p.source.width /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.source.width) /\
      E.int2bv_value (N.v p.source.width) (m.value p.left.id)==m.value p.left.id) =
  binary_operands p m; faithful_operand p m p.left

let shift_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int) (w:pos) (x:U.uint_t w) (s:U.uint_t w)
  : Lemma (requires bv_node n /\ N.v n.width=w /\ at xs 0=x /\ at xs 1=s /\
      (n.op=20ul \/ n.op=21ul \/ n.op=22ul \/ n.op=25ul \/ n.op=26ul))
    (ensures additional_operation_value m n ids xs==
      U.from_vec #w (if n.op=20ul then V.shift_left_vec #w (U.to_vec #w x) s
        else if n.op=21ul then V.shift_right_vec #w (U.to_vec #w x) s
        else if n.op=22ul then V.shift_arithmetic_right_vec #w (U.to_vec #w x) s
        else if n.op=25ul then V.rotate_left_vec #w (U.to_vec #w x) s
        else V.rotate_right_vec #w (U.to_vec #w x) s)) =
  E.bounded_mod_identity w x; E.bounded_mod_identity w s

let shift_source (p:request) (m:semantic_snapshot) (w:pos) (x:U.uint_t w) (s:U.uint_t w)
  : Lemma (requires bv_node p.source /\ N.v p.source.width=w /\ m.top_operands=[x;s] /\
      (p.source.op=20ul \/ p.source.op=21ul \/ p.source.op=22ul \/ p.source.op=25ul \/ p.source.op=26ul))
    (ensures source_value p m==
      U.from_vec #w (if p.source.op=20ul then V.shift_left_vec #w (U.to_vec #w x) s
        else if p.source.op=21ul then V.shift_right_vec #w (U.to_vec #w x) s
        else if p.source.op=22ul then V.shift_arithmetic_right_vec #w (U.to_vec #w x) s
        else if p.source.op=25ul then V.rotate_left_vec #w (U.to_vec #w x) s
        else V.rotate_right_vec #w (U.to_vec #w x) s)) =
  shift_application m p.source m.top_children m.top_operands w x s

let oversized_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (x:U.uint_t w)
  : Lemma (requires N.v p.source.width=w /\
      (if r.kind=3ul then r.number=J.zero else r.kind=116ul /\ m.width_of r.operand=w /\ m.value r.operand=x))
    (ensures plan_value p r m==
      (if r.kind=3ul then 0 else if S.index (U.to_vec #w x) 0 then pow2 w-1 else 0)) =
  E.bounded_mod_identity w x; E.bounded_mod_identity w 0

let rotated_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (x:U.uint_t w) (s:pos{s<w})
  : Lemma (requires (r.kind=117ul \/ r.kind=119ul) /\ N.v r.width=w /\ N.v r.high=s /\
      m.width_of r.operand=w /\ m.value r.operand=x)
    (ensures plan_value p r m==U.from_vec #w
      (if r.kind=117ul then E.concat_bits (w-s) s
        (E.extract_bits w (U.to_vec #w x) (w-s-1) 0) (E.extract_bits w (U.to_vec #w x) (w-1) (w-s))
       else E.concat_bits s (w-s)
        (E.extract_bits w (U.to_vec #w x) (s-1) 0) (E.extract_bits w (U.to_vec #w x) (w-1) s))) =
  E.bounded_mod_identity w x

let fill_value (w:pos) (b:bool)
  : Lemma (U.from_vec #w (S.create w b)==(if b then pow2 w-1 else 0)) = E.fill_unsigned_value w b

#push-options "--fuel 0 --ifuel 0"
let remaining_shift_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\
      (r.kind=3ul \/ r.kind=116ul \/ r.kind=117ul \/ r.kind=119ul))
    (ensures source_value p m==plan_value p r m) =
  shift_bindings p r; remaining_fidelity p m; shift_operands p m;
  let w=N.v p.source.width in let x=m.value p.left.id in let s=N.v p.right.value in
  shift_source p m w x s;
  if r.kind=3ul || r.kind=116ul then (
    oversized_plan p r m w x; E.shift_overlarge_bits w (U.to_vec #w x) s;
    fill_value w false; fill_value w (S.index (U.to_vec #w x) 0))
  else (
    rotated_plan p r m w x (N.v r.high);
    if r.kind=117ul then (
      E.rotate_left_modulo w (U.to_vec #w x) s;
      E.rotate_left_concat_decomposition w (U.to_vec #w x) (N.v r.high))
    else (
      E.rotate_right_modulo w (U.to_vec #w x) s;
      E.rotate_right_concat_decomposition w (U.to_vec #w x) (N.v r.high)))
#pop-options

let signfill_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=108ul)
    (ensures extension_shape p.source p.left /\ p.source.op=19ul /\
      r.operand=p.left.id /\ r.opcode=19ul /\ r.high=p.source.high /\
      N.v p.source.high>0 /\ N.v p.source.width=N.v p.left.width+N.v p.source.high) = ()

let signfill_operand (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ extension_shape p.source p.left)
    (ensures at m.top_operands 0==m.value p.left.id /\ m.width_of p.left.id=N.v p.left.width /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      E.int2bv_value (N.v p.left.width) (m.value p.left.id)==m.value p.left.id) =
  E.bounded_mod_identity (N.v p.left.width) (m.value p.left.id)

let signfill_source (p:request) (m:semantic_snapshot) (w:pos) (x:U.uint_t w) (k:pos)
  : Lemma (requires bv_node p.source /\ p.source.op=19ul /\ N.v p.source.width=w+k /\
      N.v p.source.high=k /\ m.width_of p.source.arg0=w /\ at m.top_operands 0=x)
    (ensures source_value p m==E.int2bv_value (w+k) (E.signed_value w x)) =
  E.bounded_mod_identity w x

let signfill_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (x:U.uint_t w) (k:pos)
  : Lemma (requires r.kind=108ul /\ r.opcode=19ul /\ N.v r.high=k /\
      m.width_of r.operand=w /\ m.value r.operand=x)
    (ensures plan_value p r m==U.from_vec #(k+w) (E.concat_bits k w
      (E.repeat_bits 1 (E.extract_bits w (U.to_vec #w x) (w-1) (w-1)) k) (U.to_vec #w x))) =
  E.bounded_mod_identity w x

let signfill_identity (w:pos) (x:U.uint_t w) (k:pos)
  : Lemma (E.int2bv_value (w+k) (E.signed_value w x)==
    U.from_vec #(k+w) (E.concat_bits k w
      (E.repeat_bits 1 (E.extract_bits w (U.to_vec #w x) (w-1) (w-1)) k) (U.to_vec #w x))) =
  E.singleton_extract w (U.to_vec #w x) (w-1);
  E.repeat_singleton_fill k (E.bit_value w (U.to_vec #w x) (w-1));
  E.sign_extension_value w k (U.to_vec #w x); U.inverse_num_lemma #w x

#push-options "--fuel 0 --ifuel 0"
let remaining_signfill_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=108ul)
    (ensures source_value p m==plan_value p r m) =
  signfill_bindings p r; remaining_fidelity p m; signfill_operand p m;
  let w=N.v p.left.width in let x=m.value p.left.id in let k=N.v p.source.high in
  signfill_source p m w x k; signfill_plan p r m w x k; signfill_identity w x k
#pop-options

let structural_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ (r.kind=105ul \/ r.kind=109ul \/ r.kind=146ul))
    (ensures bv_node p.source /\ bv_node p.left /\ p.source.arity=1ul /\ p.source.arg0=p.left.id /\
      r.operand=p.left.id /\ r.high=p.source.high /\ r.low=p.source.low /\ r.width=p.source.width /\
      (if r.kind=146ul then unary_shape p /\ p.source.op=9ul /\ p.left.op=17ul /\ N.v p.left.arity>=2
       else slice_shape p.source p.left /\ N.v p.source.low<=N.v p.source.high /\
        N.v p.source.high<N.v p.left.width /\ N.v p.source.width=N.v p.source.high-N.v p.source.low+1 /\
        (if r.kind=105ul then p.left.op=17ul /\ N.v p.left.arity>=2
         else extension_shape p.left p.factor /\ N.v p.source.high>=N.v p.factor.width /\
          N.v p.left.high>0 /\ N.v p.left.width=N.v p.factor.width+N.v p.left.high))) = ()

let structural_operand (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bv_node p.left /\ p.source.arity=1ul /\ p.source.arg0=p.left.id)
    (ensures at m.top_operands 0==m.value p.left.id /\ m.width_of p.left.id=N.v p.left.width /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      E.int2bv_value (N.v p.left.width) (m.value p.left.id)==m.value p.left.id) =
  E.bounded_mod_identity (N.v p.left.width) (m.value p.left.id)

let rec native_chunks_bridge (m:semantic_snapshot) (ids:list N.t{positive_handles m.width_of ids})
  : Lemma (native_chunks m ids==handles_chunks m.value m.width_of ids /\
    children_width m ids==handles_width m.width_of ids) (decreases ids) =
  match ids with | [] -> () | _::tail -> native_chunks_bridge m tail

let concat_fidelity (m:semantic_snapshot) (n:node)
  : Lemma (requires typed_view_core m n /\ faithful_ids m n (m.children n.id) (m.operands n.id) /\
      bv_node n /\ n.op=17ul)
    (ensures bounded_handles m.value m.width_of (m.children n.id) /\
      children_width m (m.children n.id)==N.v n.width /\
      m.width_of n.id==N.v n.width /\ L.length (m.children n.id)==N.v n.arity /\
      m.value n.id==concat_value m (m.children n.id)) = ()

let rec native_value_bridge (m:semantic_snapshot) (ids:list N.t)
  : Lemma (concat_value m ids==handles_value m.value m.width_of ids) (decreases ids) =
  match ids with | [] -> () | _::tail ->
    native_value_bridge m tail;
    // Width bridge does not need a positive-width premise.
    let rec width (xs:list N.t) : Lemma (children_width m xs==handles_width m.width_of xs)
      (decreases xs) = match xs with | [] -> () | _::rest -> width rest in width tail

let native_chunk_reconstruction (m:semantic_snapshot) (n:node)
  : Lemma (requires typed_view_core m n /\ faithful_ids m n (m.children n.id) (m.operands n.id) /\
      bv_node n /\ n.op=17ul)
    (ensures E.positive_pieces_width (native_chunks m (m.children n.id))==N.v n.width /\
      L.length (native_chunks m (m.children n.id))==N.v n.arity /\
      U.to_vec #(N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.id))==
        E.concat_positive_pieces (native_chunks m (m.children n.id))) =
  concat_fidelity m n;
  let ids=m.children n.id in native_chunks_bridge m ids;
  handles_chunks_width m.value m.width_of ids; native_value_bridge m ids;
  joined_handle_reconstruction m.value m.width_of ids

let extract_source_chunks (p:request) (m:semantic_snapshot) (w:pos) (x:U.uint_t w)
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (requires bv_node p.source /\ p.source.op=8ul /\ N.v p.source.width=hi-lo+1 /\
      N.v p.source.high=hi /\ N.v p.source.low=lo /\ at m.top_operands 0=x)
    (ensures source_value p m==U.from_vec #(hi-lo+1) (E.extract_bits w (U.to_vec #w x) hi lo)) =
  E.scalar_extract_bits w x hi lo

let extract_chunk_plan (p:request) (r:plan) (m:semantic_snapshot)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  (hi:nat{hi<E.positive_pieces_width pieces}) (lo:nat{lo<=hi})
  : Lemma (requires r.kind=105ul /\ native_chunks m (m.children r.operand)==pieces /\
      N.v r.high=hi /\ N.v r.low=lo)
    (ensures plan_value p r m==U.from_vec #(hi-lo+1) (E.nary_extract_plan_bits pieces hi lo)) = ()

let complement_chunk_plan (p:request) (r:plan) (m:semantic_snapshot)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0})
  : Lemma (requires r.kind=146ul /\ native_chunks m (m.children r.operand)==pieces)
    (ensures plan_value p r m==native_complement_number pieces) = native_complement_width pieces

let full_chunk_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m)
    (ensures extra_faithful p m /\ basic_faithful p m /\ typed_view_core m p.left /\
      faithful_ids m p.left (m.children p.left.id) (m.operands p.left.id)) = ()

let native_complement_identity (w:pos) (x:U.uint_t w)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0 /\ E.positive_pieces_width pieces=w})
  : Lemma (requires U.to_vec #w x==E.concat_positive_pieces pieces)
    (ensures U.lognot #w x==native_complement_number pieces) =
  native_complement_width pieces; E.nary_concat_not pieces

#push-options "--fuel 0 --ifuel 0"
let remaining_chunk_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ (r.kind=105ul \/ r.kind=146ul))
    (ensures source_value p m==plan_value p r m) =
  structural_bindings p r; full_chunk_fidelity p m; structural_operand p m;
  native_chunk_reconstruction m p.left;
  let pieces=native_chunks m (m.children p.left.id) in
  if r.kind=105ul then (
    extract_source_chunks p m (N.v p.left.width) (m.value p.left.id) (N.v p.source.high) (N.v p.source.low);
    extract_chunk_plan p r m pieces (N.v p.source.high) (N.v p.source.low);
    E.nary_extract_plan_sound pieces (N.v p.source.high) (N.v p.source.low))
  else (
    unary_source_value p m; complement_chunk_plan p r m pieces;
    native_complement_identity (N.v p.left.width) (m.value p.left.id) pieces)
#pop-options

let extension_vector (w:pos) (x:U.uint_t w) (k:pos) (signed:bool)
  : Lemma (U.to_vec #(w+k) (E.int2bv_value (w+k) (if signed then E.signed_value w x else x))==
    E.concat_bits k w (S.create k (if signed then S.index (U.to_vec #w x) 0 else false)) (U.to_vec #w x)) =
  E.scalar_extension_bits w x k signed;
  E.unsigned_bits_inverse (w+k)
    (if signed then E.sign_extend_bits w k (U.to_vec #w x) else E.zero_extend_bits w k (U.to_vec #w x))

let extension_slice_identity (w:pos) (x:U.uint_t w) (k:pos) (signed:bool)
  (hi:nat{w<=hi /\ hi<w+k}) (lo:nat{lo<=hi})
  : Lemma (E.int2bv_value (hi-lo+1)
      (E.int2bv_value (w+k) (if signed then E.signed_value w x else x) / pow2 lo)==
      native_extension_slice w x hi lo signed) =
  extension_vector w x k signed;
  let a=U.to_vec #w x in let bit=if signed then S.index a 0 else false in
  E.scalar_extract_bits (w+k) (E.int2bv_value (w+k) (if signed then E.signed_value w x else x)) hi lo;
  if lo>=w then (
    E.extract_extension_high w k a bit hi lo;
    E.repeat_singleton_fill (hi-lo+1) bit)
  else (
    E.extract_extension_crossing w k a bit hi lo;
    E.repeat_singleton_fill (hi-w+1) bit)

let extension_view_application (m:semantic_snapshot) (n:node) (xs:list int) (ids:list N.t)
  (w:pos) (k:pos) (x:U.uint_t w)
  : Lemma (requires bv_node n /\ (n.op=18ul \/ n.op=19ul) /\ N.v n.width=w+k /\
      N.v n.high=k /\ m.width_of n.arg0=w /\ at xs 0=x)
    (ensures additional_operation_value m n ids xs==
      E.int2bv_value (w+k) (if n.op=19ul then E.signed_value w x else x)) = E.bounded_mod_identity w x

let extension_view_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ extension_shape p.left p.factor /\ N.v p.left.high>0)
    (ensures m.width_of p.factor.id==N.v p.factor.width /\
      child_at (m.children p.left.id) 0==p.factor.id /\
      0<=m.value p.factor.id /\ m.value p.factor.id<pow2 (N.v p.factor.width) /\
      E.int2bv_value (N.v p.factor.width) (m.value p.factor.id)==m.value p.factor.id /\
      m.value p.left.id==E.int2bv_value (N.v p.factor.width+N.v p.left.high)
        (if p.left.op=19ul then E.signed_value (N.v p.factor.width) (m.value p.factor.id) else m.value p.factor.id)) =
  E.bounded_mod_identity (N.v p.factor.width) (m.value p.factor.id);
  extension_view_application m p.left (m.operands p.left.id) (m.children p.left.id)
    (N.v p.factor.width) (N.v p.left.high) (m.value p.factor.id)

let high_extract_source (p:request) (m:semantic_snapshot) (x:int)
  : Lemma (requires bv_node p.source /\ p.source.op=8ul /\ at m.top_operands 0=x)
    (ensures source_value p m==E.int2bv_value (N.v p.source.width) (x / pow2 (N.v p.source.low))) = ()

let extension_slice_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (x:U.uint_t w)
  (hi:nat{w<=hi}) (lo:nat{lo<=hi})
  : Lemma (requires r.kind=109ul /\ m.width_of (child_at (m.children r.operand) 0)=w /\
      m.value (child_at (m.children r.operand) 0)=x /\ N.v r.high=hi /\ N.v r.low=lo)
    (ensures plan_value p r m==native_extension_slice w x hi lo (p.left.op=19ul)) = E.bounded_mod_identity w x

#push-options "--fuel 0 --ifuel 0"
let remaining_extension_slice_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=109ul)
    (ensures source_value p m==plan_value p r m) =
  structural_bindings p r; full_chunk_fidelity p m; structural_operand p m;
  extension_view_fidelity p m;
  let w=N.v p.factor.width in let x=m.value p.factor.id in let k=N.v p.left.high in
  high_extract_source p m (m.value p.left.id);
  extension_slice_plan p r m w x (N.v p.source.high) (N.v p.source.low);
  extension_slice_identity w x k (p.left.op=19ul) (N.v p.source.high) (N.v p.source.low)
#pop-options

let scalar_slice_vector (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (U.to_vec #(hi-lo+1) (scalar_slice w x hi lo)==E.extract_bits w (U.to_vec #w x) hi lo) =
  E.scalar_extract_bits w x hi lo; E.unsigned_bits_inverse (hi-lo+1) (E.extract_bits w (U.to_vec #w x) hi lo)

let bitwise_vector (w:pos) (op:E.associative_operator{op=E.And \/ op=E.Or \/ op=E.Xor}) (x y:U.uint_t w)
  : Lemma (U.to_vec #w (E.binary_value w op x y)==
      (if op=E.And then V.logand_vec #w (U.to_vec #w x) (U.to_vec #w y)
       else if op=E.Or then V.logor_vec #w (U.to_vec #w x) (U.to_vec #w y)
       else V.logxor_vec #w (U.to_vec #w x) (U.to_vec #w y))) =
  E.unsigned_bits_inverse w
    (if op=E.And then V.logand_vec #w (U.to_vec #w x) (U.to_vec #w y)
     else if op=E.Or then V.logor_vec #w (U.to_vec #w x) (U.to_vec #w y)
     else V.logxor_vec #w (U.to_vec #w x) (U.to_vec #w y))

let scalar_slice_binary (w:pos) (op:E.associative_operator{op=E.And \/ op=E.Or \/ op=E.Xor})
  (x y:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (scalar_slice w (E.binary_value w op x y) hi lo==
    E.binary_value (hi-lo+1) op (scalar_slice w x hi lo) (scalar_slice w y hi lo)) =
  bitwise_vector w op x y; scalar_slice_vector w (E.binary_value w op x y) hi lo;
  scalar_slice_vector w x hi lo; scalar_slice_vector w y hi lo;
  bitwise_vector (hi-lo+1) op (scalar_slice w x hi lo) (scalar_slice w y hi lo);
  (if op=E.And then E.extract_and w (U.to_vec #w x) (U.to_vec #w y) hi lo
   else if op=E.Or then E.extract_or w (U.to_vec #w x) (U.to_vec #w y) hi lo
   else E.extract_xor w (U.to_vec #w x) (U.to_vec #w y) hi lo);
  U.inverse_num_lemma #(hi-lo+1) (scalar_slice w (E.binary_value w op x y) hi lo);
  U.inverse_num_lemma #(hi-lo+1) (E.binary_value (hi-lo+1) op (scalar_slice w x hi lo) (scalar_slice w y hi lo))

let scalar_slice_not (w:pos) (x:U.uint_t w) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (scalar_slice w (U.lognot #w x) hi lo==U.lognot #(hi-lo+1) (scalar_slice w x hi lo)) =
  E.unsigned_bits_inverse w (V.lognot_vec #w (U.to_vec #w x));
  scalar_slice_vector w (U.lognot #w x) hi lo; scalar_slice_vector w x hi lo;
  E.extract_not w (U.to_vec #w x) hi lo;
  U.inverse_num_lemma #(hi-lo+1) (scalar_slice w (U.lognot #w x) hi lo)

let scalar_slice_neutral (w:pos) (op:E.associative_operator{op=E.And \/ op=E.Or \/ op=E.Xor})
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (scalar_slice w (E.identity_value w op) hi lo==E.identity_value (hi-lo+1) op) =
  let b=op=E.And in
  E.fill_unsigned_value w b; E.fill_unsigned_value (hi-lo+1) b;
  E.unsigned_bits_inverse w (S.create w b);
  E.scalar_extract_bits w (U.from_vec #w (S.create w b)) hi lo; E.extract_fill w b hi lo

let rec scalar_slice_fold (w:pos) (op:E.associative_operator{op=E.And \/ op=E.Or \/ op=E.Xor})
  (xs:list (U.uint_t w)) (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (scalar_slice w (E.fold_values w op xs) hi lo==E.fold_values (hi-lo+1) op (sliced_values w hi lo xs))
    (decreases xs) = match xs with
  | [] -> scalar_slice_neutral w op hi lo
  | x::tail -> scalar_slice_fold w op tail hi lo;
    scalar_slice_binary w op x (E.fold_values w op tail) hi lo

let rec native_slice_bridge (m:semantic_snapshot)
  (ids:list N.t{bounded_handles m.value m.width_of ids}) (w:pos)
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (requires forall (id:N.t). L.mem id ids ==> m.width_of id=w)
    (ensures E.convert_values (hi-lo+1) (native_slice_values m ids hi lo)==
      sliced_values w hi lo (E.convert_values w (child_values m ids))) (decreases ids) =
  match ids with | [] -> () | id::tail ->
    E.bounded_mod_identity w (m.value id);
    E.bounded_mod_identity (hi-lo+1) (scalar_slice w (E.int2bv_value w (m.value id)) hi lo);
    native_slice_bridge m tail w hi lo

let operator_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=111ul)
    (ensures slice_shape p.source p.left /\ p.source.op=8ul /\
      r.operand=p.left.id /\ r.high=p.source.high /\ r.low=p.source.low /\
      (p.left.op=9ul \/ p.left.op=14ul \/ p.left.op=15ul \/ p.left.op=16ul) /\
      (p.left.op<>9ul ==> op_algebra p.left.op=E.And \/ op_algebra p.left.op=E.Or \/ op_algebra p.left.op=E.Xor) /\
      (p.left.op=9ul ==> p.left.arity=1ul) /\
      N.v p.source.low<=N.v p.source.high /\ N.v p.source.high<N.v p.left.width /\
      N.v p.source.width=N.v p.source.high-N.v p.source.low+1) = ()

let operator_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.left /\
      (p.left.op=9ul \/ p.left.op=10ul \/ p.left.op=11ul \/ p.left.op=13ul \/ p.left.op=14ul \/ p.left.op=15ul \/ p.left.op=16ul))
    (ensures extra_faithful p m /\ bounded_handles m.value m.width_of (m.children p.left.id) /\
      (forall (id:N.t). L.mem id (m.children p.left.id) ==> m.width_of id=N.v p.left.width) /\
      m.operands p.left.id==child_values m (m.children p.left.id) /\
      m.value p.left.id==application_value (N.v p.left.width) p.hi_div0 m p.left.op (m.operands p.left.id) /\
      (p.left.arity=1ul ==> m.operands p.left.id=[m.value p.left.arg0])) =
  if p.left.arity=1ul then unary_view_operands p.hi_div0 m p.left else ()

let bitwise_application (w:pos) (hardware:bool) (m:semantic_snapshot) (op:N.t{op=14ul \/ op=15ul \/ op=16ul}) (xs:list int)
  : Lemma (application_value w hardware m op xs==E.fold_values w (op_algebra op) (E.convert_values w xs)) = ()

let not_application (w:pos) (hardware:bool) (m:semantic_snapshot) (xs:list int)
  : Lemma (application_value w hardware m 9ul xs==U.lognot #w (E.int2bv_value w (at xs 0))) = ()

let extraction_operator_source (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ slice_shape p.source p.left)
    (ensures source_value p m==E.int2bv_value (N.v p.source.width)
      (m.value p.left.id / pow2 (N.v p.source.low))) = ()

let extraction_operator_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=111ul /\ N.v r.low<=N.v r.high)
    (ensures plan_value p r m==application_value (N.v r.high-N.v r.low+1) p.hi_div0 m p.left.op
      (native_slice_values m (m.children r.operand) (N.v r.high) (N.v r.low))) = ()

let unary_slice_head (m:semantic_snapshot) (id:N.t) (w:pos) (x:U.uint_t w)
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (requires m.width_of id=w /\ m.value id=x)
    (ensures E.int2bv_value (hi-lo+1) (at (native_slice_values m [id] hi lo) 0)==scalar_slice w x hi lo) =
  E.bounded_mod_identity (hi-lo+1) (scalar_slice w x hi lo)

let unary_operator_children (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.left /\ (p.left.op=9ul \/ p.left.op=10ul) /\ p.left.arity=1ul)
    (ensures m.children p.left.id=[p.left.arg0] /\ m.width_of p.left.arg0=N.v p.left.width /\
      0<=m.value p.left.arg0 /\ m.value p.left.arg0<pow2 (N.v p.left.width) /\
      E.int2bv_value (N.v p.left.width) (m.value p.left.arg0)==m.value p.left.arg0) =
  match m.children p.left.id with
  | [] -> () | _::tail -> match tail with
    | [] -> E.bounded_mod_identity (N.v p.left.width) (m.value p.left.arg0)
    | _::_ -> ()

#push-options "--fuel 0 --ifuel 0"
let remaining_operator_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=111ul)
    (ensures source_value p m==plan_value p r m) =
  operator_bindings p r; operator_fidelity p m;
  let w=N.v p.left.width in let hi=N.v p.source.high in let lo=N.v p.source.low in let k=hi-lo+1 in
  let ids=m.children p.left.id in let xs=m.operands p.left.id in
  extraction_operator_source p m; extraction_operator_plan p r m;
  native_slice_bridge m ids w hi lo;
  if p.left.op=9ul then (
    unary_operator_children p m;
    not_application w p.hi_div0 m xs;
    not_application k p.hi_div0 m (native_slice_values m ids hi lo);
    unary_slice_head m p.left.arg0 w (m.value p.left.arg0) hi lo;
    scalar_slice_not w (m.value p.left.arg0) hi lo)
  else (
    bitwise_application w p.hi_div0 m p.left.op xs;
    bitwise_application k p.hi_div0 m p.left.op (native_slice_values m ids hi lo);
    scalar_slice_fold w (op_algebra p.left.op) (E.convert_values w xs) hi lo)
#pop-options

let ite_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=110ul)
    (ensures slice_shape p.source p.left /\ p.left.op=52ul /\ p.left.arity=3ul /\
      r.operand=p.left.id /\ r.high=p.source.high /\ r.low=p.source.low /\
      N.v p.source.low<=N.v p.source.high /\ N.v p.source.high<N.v p.left.width /\
      N.v p.source.width=N.v p.source.high-N.v p.source.low+1) = ()

let ite_application (m:semantic_snapshot) (n:node) (ids:list N.t) (xs:list int)
  : Lemma (requires bv_node n /\ n.op=52ul)
    (ensures additional_operation_value m n ids xs==(if at xs 0=1 then at xs 1 else at xs 2)) = ()

let ite_view_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.left /\ p.left.op=52ul /\ p.left.arity=3ul)
    (ensures m.value p.left.id==(if m.value p.left.arg0=1 then m.value p.left.arg1 else m.value p.left.arg2) /\
      child_at (m.children p.left.id) 0=p.left.arg0 /\
      child_at (m.children p.left.id) 1=p.left.arg1 /\
      child_at (m.children p.left.id) 2=p.left.arg2 /\
      m.width_of p.left.arg1=N.v p.left.width /\ m.width_of p.left.arg2=N.v p.left.width /\
      extra_faithful p m) =
  ite_application m p.left (m.children p.left.id) (m.operands p.left.id)

let ite_extract_source (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ slice_shape p.source p.left)
    (ensures source_value p m==E.int2bv_value (N.v p.source.width)
      (m.value p.left.id / pow2 (N.v p.source.low))) = ()

let ite_extract_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos)
  (hi:nat{hi<w}) (lo:nat{lo<=hi})
  : Lemma (requires r.kind=110ul /\ r.operand=p.left.id /\ N.v r.high=hi /\ N.v r.low=lo /\
      child_at (m.children p.left.id) 0=p.left.arg0 /\
      child_at (m.children p.left.id) 1=p.left.arg1 /\
      child_at (m.children p.left.id) 2=p.left.arg2 /\
      m.width_of p.left.arg1=w /\ m.width_of p.left.arg2=w)
    (ensures plan_value p r m==
      (if m.value p.left.arg0=1 then E.int2bv_value (hi-lo+1) (m.value p.left.arg1 / pow2 lo)
       else E.int2bv_value (hi-lo+1) (m.value p.left.arg2 / pow2 lo))) = ()

#push-options "--fuel 0 --ifuel 0"
let remaining_ite_extract_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=110ul)
    (ensures source_value p m==plan_value p r m) =
  ite_bindings p r; ite_view_fidelity p m; ite_extract_source p m;
  ite_extract_plan p r m (N.v p.left.width) (N.v p.source.high) (N.v p.source.low);
  if m.value p.left.arg0=1 then () else ()
#pop-options

let reduction_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=129ul)
    (ensures bv_node p.source /\ bv_node p.left /\ p.source.width=1ul /\ p.source.arg0=p.left.id /\
      r.operand=p.left.id /\ r.second=p.right.id /\ r.opcode=p.source.op /\
      (if p.source.op=55ul then p.source.arity=2ul /\ p.source.arg1=p.right.id /\ same_width p.left p.right
       else (p.source.op=56ul \/ p.source.op=57ul) /\ p.source.arity=1ul)) = ()

let reduction_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bv_node p.left /\ p.source.arg0=p.left.id /\
      (if p.source.op=55ul then p.source.arity=2ul /\ p.source.arg1=p.right.id else p.source.arity=1ul))
    (ensures at m.top_operands 0==m.value p.left.id /\ m.width_of p.left.id=N.v p.left.width /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      (p.source.op=55ul ==> at m.top_operands 1==m.value p.right.id)) = ()

let reduction_source (p:request) (m:semantic_snapshot) (w:pos) (x:U.uint_t w) (y:int)
  : Lemma (requires bv_node p.source /\ p.source.width=1ul /\
      (p.source.op=55ul \/ p.source.op=56ul \/ p.source.op=57ul) /\
      m.width_of p.source.arg0=w /\ at m.top_operands 0=x /\
      (p.source.op=55ul ==> at m.top_operands 1=y))
    (ensures source_value p m==truth_value
      (if p.source.op=55ul then x=y else if p.source.op=56ul then x<>0 else x=pow2 w-1)) = E.bounded_mod_identity w x

let reduction_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (x:int) (y:int)
  : Lemma (requires r.kind=129ul /\ (r.opcode=55ul \/ r.opcode=56ul \/ r.opcode=57ul) /\
      m.width_of r.operand=w /\ m.value r.operand=x /\ m.value r.second=y)
    (ensures plan_value p r m==truth_value
      (if r.opcode=55ul then x=y else if r.opcode=56ul then x<>0 else x=pow2 w-1)) =
  E.bounded_mod_identity w 0; A.lemma_mod_sub_0 (pow2 w)

let predicate_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m) (ensures extra_faithful p m) = ()

#push-options "--fuel 0 --ifuel 0"
let remaining_reduction_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=129ul)
    (ensures source_value p m==plan_value p r m) =
  reduction_bindings p r; predicate_fidelity p m; reduction_operands p m;
  let w=N.v p.left.width in let x=m.value p.left.id in let y=m.value p.right.id in
  reduction_source p m w x y; reduction_plan p r m w x y
#pop-options

let equality_snapshot (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bool_binary_shape p /\ p.source.op=51ul)
    (ensures source_value p m==truth_value (m.value p.left.id=m.value p.right.id) /\
      m.width_of p.left.id=N.v p.left.width /\ m.width_of p.right.id=N.v p.right.width /\
      0<=m.value p.left.id /\ m.value p.left.id<pow2 (N.v p.left.width) /\
      0<=m.value p.right.id /\ m.value p.right.id<pow2 (N.v p.right.width) /\
      typed_view_core m p.left /\ typed_view_core m p.right /\
      faithful_ids m p.left (m.children p.left.id) (m.operands p.left.id) /\
      faithful_ids m p.right (m.children p.right.id) (m.operands p.right.id)) = ()

let width_one_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=128ul)
    (ensures bool_binary_shape p /\ p.source.op=51ul /\ p.left.width=1ul /\ p.right.width=1ul /\
      ((r.operand=p.left.id /\ r.second=p.right.id) \/ (r.operand=p.right.id /\ r.second=p.left.id))) = ()

let width_one_snapshot (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bool_binary_shape p /\ p.source.op=51ul /\ p.left.width=1ul /\ p.right.width=1ul /\
      ((r.operand=p.left.id /\ r.second=p.right.id) \/ (r.operand=p.right.id /\ r.second=p.left.id)))
    (ensures source_value p m==truth_value (m.value r.operand=m.value r.second) /\
      0<=m.value r.operand /\ m.value r.operand<pow2 1 /\
      0<=m.value r.second /\ m.value r.second<pow2 1) = equality_snapshot p m

let width_one_identity (x y:U.uint_t 1)
  : Lemma ((x=y) <==> (if y=1 then bv_bit 1 x 0 else not (bv_bit 1 x 0))) = U.lemma_msb_pow2 #1 x

let width_one_plan (p:request) (r:plan) (m:semantic_snapshot) (x:U.uint_t 1) (y:U.uint_t 1)
  : Lemma (requires r.kind=128ul /\ m.value r.operand=x /\ m.value r.second=y)
    (ensures plan_value p r m==truth_value (if y=1 then bv_bit 1 x 0 else not (bv_bit 1 x 0))) = E.bounded_mod_identity 1 x

#push-options "--fuel 0 --ifuel 0"
let remaining_width_one_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=128ul)
    (ensures source_value p m==plan_value p r m) =
  width_one_bindings p r; width_one_snapshot p r m;
  width_one_plan p r m (m.value r.operand) (m.value r.second);
  width_one_identity (m.value r.operand) (m.value r.second)
#pop-options

let concat_equality_bindings (p:request) (r:plan)
  : Lemma (requires remaining_checked p r /\ r.kind=127ul)
    (ensures bool_binary_shape p /\ p.source.op=51ul /\
      r.operand=p.left.id /\ r.second=p.right.id /\
      (if p.left.op=17ul then p.left.op=17ul else p.right.op=17ul)) = ()

let nonempty_chunks (pieces:list (s:S.seq bool{S.length s>0}))
  : Lemma (requires E.positive_pieces_width pieces>0) (ensures L.length pieces>0) = match pieces with | [] -> () | _::_ -> ()

let concat_equality_identity (w:pos) (x y:U.uint_t w)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0 /\ E.positive_pieces_width pieces=w})
  : Lemma (requires U.to_vec #w x==E.concat_positive_pieces pieces)
    (ensures (x=y) <==> E.nary_equality_plan pieces (U.to_vec #w y)) =
  E.nary_equality_plan_sound pieces (U.to_vec #w y);
  U.inverse_num_lemma #w x; U.inverse_num_lemma #w y

let concat_equality_plan (p:request) (r:plan) (m:semantic_snapshot) (n other:node)
  (w:pos) (y:U.uint_t w)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0 /\ E.positive_pieces_width pieces=w})
  : Lemma (requires r.kind=127ul /\ r.operand=p.left.id /\ r.second=p.right.id /\
      n=(if p.left.op=17ul then p.left else p.right) /\ other=(if p.left.op=17ul then p.right else p.left) /\
      pieces=native_chunks m (m.children n.id) /\ m.width_of other.id=w /\ m.value other.id=y)
    (ensures plan_value p r m==truth_value (E.nary_equality_plan pieces (U.to_vec #w y))) = E.bounded_mod_identity w y

#push-options "--fuel 0 --ifuel 0"
let remaining_concat_equality_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m /\ r.kind=127ul)
    (ensures source_value p m==plan_value p r m) =
  concat_equality_bindings p r; equality_snapshot p m;
  let n:node=if p.left.op=17ul then p.left else p.right in
  let other:node=if p.left.op=17ul then p.right else p.left in
  native_chunk_reconstruction m n;
  let pieces=native_chunks m (m.children n.id) in nonempty_chunks pieces;
  concat_equality_plan p r m n other (N.v n.width) (m.value other.id) pieces;
  concat_equality_identity (N.v n.width) (m.value n.id) (m.value other.id) pieces
#pop-options

let remaining_kinds (p:request) (r:plan)
  : Lemma (requires remaining_checked p r)
    (ensures r.kind=3ul \/ r.kind=105ul \/ r.kind=108ul \/ r.kind=109ul \/ r.kind=110ul \/
      r.kind=111ul \/ r.kind=116ul \/ r.kind=117ul \/ r.kind=119ul \/ r.kind=127ul \/
      r.kind=128ul \/ r.kind=129ul \/ r.kind=146ul) = ()

#push-options "--fuel 0 --ifuel 0"
let remaining_checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires remaining_checked p r /\ faithful p m)
    (ensures source_value p m==plan_value p r m) =
  remaining_kinds p r;
  if r.kind=105ul || r.kind=146ul then remaining_chunk_sound p r m
  else if r.kind=109ul then remaining_extension_slice_sound p r m
  else if r.kind=108ul then remaining_signfill_sound p r m
  else if r.kind=110ul then remaining_ite_extract_sound p r m
  else if r.kind=111ul then remaining_operator_sound p r m
  else if r.kind=127ul then remaining_concat_equality_sound p r m
  else if r.kind=128ul then remaining_width_one_sound p r m
  else if r.kind=129ul then remaining_reduction_sound p r m
  else remaining_shift_sound p r m
#pop-options

let final_low_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=111ul)
    (ensures slice_shape p.source p.left /\ p.source.low=0ul /\
      N.v p.source.width=N.v p.source.high+1 /\
      ((p.left.op=10ul /\ p.left.arity=1ul) \/
       ((p.left.op=11ul \/ p.left.op=13ul) /\ N.v p.left.arity>=2)) /\
      r.operand=p.left.id /\ r.high=p.source.high /\ r.low=0ul /\ r.width=p.source.width) = ()

let rec final_low_slices (w:pos) (k:pos{k<=w}) (xs:list (U.uint_t w))
  : Lemma (sliced_values w (k-1) 0 xs==E.truncate_values w k xs) (decreases xs) =
  match xs with | [] -> () | _::tail -> final_low_slices w k tail
let final_arithmetic_application (w:pos) (hardware:bool) (m:semantic_snapshot)
  (op:N.t{op=11ul \/ op=13ul}) (xs:list int)
  : Lemma (application_value w hardware m op xs==E.fold_values w (op_algebra op) (E.convert_values w xs)) = ()
let final_neg_application (w:pos) (hardware:bool) (m:semantic_snapshot) (xs:list int)
  : Lemma (application_value w hardware m 10ul xs==E.neg_value w (E.int2bv_value w (at xs 0))) = ()
let final_low_source (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ slice_shape p.source p.left /\ p.source.low=0ul)
    (ensures source_value p m==E.int2bv_value (N.v p.source.width) (m.value p.left.id)) =
  extraction_operator_source p m;
  assert_norm (pow2 0 == 1);
  assert (source_value p m==E.int2bv_value (N.v p.source.width) (m.value p.left.id))
    by (FStar.Tactics.V2.smt_sync' 0 0)

#push-options "--fuel 0 --ifuel 0"
let final_low_arithmetic_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=111ul)
    (ensures source_value p m==plan_value p r m) =
  final_low_bindings p r; operator_fidelity p m;
  let w=N.v p.left.width in let k=N.v p.source.width in let hi=k-1 in
  let ids=m.children p.left.id in let xs=m.operands p.left.id in
  final_low_source p m; extraction_operator_plan p r m;
  native_slice_bridge m ids w hi 0;
  if p.left.op=10ul then (
    unary_operator_children p m;
    final_neg_application w p.hi_div0 m xs;
    final_neg_application k p.hi_div0 m (native_slice_values m ids hi 0);
    unary_slice_head m p.left.arg0 w (m.value p.left.arg0) hi 0;
    E.low_extract_neg_value w k (m.value p.left.arg0))
  else (
    final_arithmetic_application w p.hi_div0 m p.left.op xs;
    final_arithmetic_application k p.hi_div0 m p.left.op (native_slice_values m ids hi 0);
    final_low_slices w k (E.convert_values w xs);
    if p.left.op=11ul then E.nary_low_extract_add w k (E.convert_values w xs)
    else E.nary_low_extract_mul w k (E.convert_values w xs))
#pop-options

let final_point_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind<>111ul /\ r.kind<>126ul)
    (ensures bit_source_shape p /\
      (r.kind=120ul \/ r.kind=121ul \/ r.kind=123ul \/ r.kind=124ul \/ r.kind=125ul) /\
      (if r.kind=121ul then slice_shape p.left p.factor /\ r.operand=p.factor.id /\
        N.v r.high=N.v p.source.high+N.v p.left.low
       else r.operand=p.left.id /\ r.high=p.source.high)) = ()
let final_point_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m)
    (ensures extra_faithful p m /\ typed_view_core m p.left /\
      faithful_ids m p.left (m.children p.left.id) (m.operands p.left.id)) = ()
let final_point_source (p:request) (m:semantic_snapshot)
  : Lemma (requires extra_faithful p m /\ bit_source_shape p)
    (ensures source_value p m==truth_value (native_bit m p.left.id (N.v p.source.high))) = ()
let final_native_bit (m:semantic_snapshot) (id:N.t) (w:pos) (x:U.uint_t w) (i:nat{i<w})
  : Lemma (requires m.width_of id=w /\ m.value id=x)
    (ensures native_bit m id i==E.bit_value w (U.to_vec #w x) i) =
  E.bounded_mod_identity w x

let rec final_child_values_length (m:semantic_snapshot) (ids:list N.t)
  : Lemma (L.length (child_values m ids)=L.length ids) (decreases ids) =
  match ids with | [] -> () | _::tail -> final_child_values_length m tail
let rec final_boolean_index (m:semantic_snapshot)
  (ids:list N.t{L.length (child_values m ids)=L.length ids}) (i:nat{i<L.length ids})
  : Lemma (L.mem (child_at ids i) ids /\
    S.index (S.seq_of_list (boolean_inputs (child_values m ids))) i==(m.value (child_at ids i)=1))
    (decreases ids) = match ids with | [] -> () | id::tail ->
      let bs=boolean_inputs (child_values m tail) in
      S.lemma_seq_of_list_cons (m.value id=1) bs;
      if i=0 then S.lemma_index_app1 (S.create 1 (m.value id=1)) (S.seq_of_list bs) i
      else (S.lemma_index_app2 (S.create 1 (m.value id=1)) (S.seq_of_list bs) i;
        final_boolean_index m tail (i-1))

let final_mkbv_view (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.left /\ p.left.op=47ul /\ p.left.width=p.left.arity)
    (ensures L.length (m.children p.left.id)=N.v p.left.width /\
      L.length (boolean_inputs (child_values m (m.children p.left.id)))=N.v p.left.width /\
      m.width_of p.left.id=N.v p.left.width /\
      m.value p.left.id==U.from_vec #(N.v p.left.width)
        (E.mkbv_bits (N.v p.left.width) (S.seq_of_list (boolean_inputs (child_values m (m.children p.left.id))))) /\
      (forall (id:N.t). L.mem id (m.children p.left.id) ==> m.value id=0 \/ m.value id=1)) = ()
let final_mkbv120_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=120ul)
    (ensures p.left.op=47ul /\ p.left.width=p.left.arity) = ()

let final_point_plan (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires r.kind=120ul \/ r.kind=121ul \/ r.kind=124ul \/ r.kind=125ul)
    (ensures plan_value p r m==
      (if r.kind=120ul then m.value (child_at (m.children r.operand) (N.v r.high))
       else if r.kind=121ul then truth_value (native_bit m r.operand (N.v r.high))
       else if r.kind=125ul then truth_value (native_bitwise_predicate p r m)
       else truth_value (if m.value (child_at (m.children r.operand) 0)=1 then
         native_bit m (child_at (m.children r.operand) 1) (N.v r.high)
         else native_bit m (child_at (m.children r.operand) 2) (N.v r.high)))) = ()

#push-options "--fuel 0 --ifuel 0"
let final_mkbv_bit_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=120ul)
    (ensures source_value p m==plan_value p r m) =
  final_point_bindings p r; final_point_fidelity p m; final_mkbv120_bindings p r;
  final_mkbv_view p m; final_point_source p m; final_point_plan p r m;
  let w=N.v p.left.width in let i=N.v p.source.high in
  let ids=m.children p.left.id in let bs=boolean_inputs (child_values m ids) in
  E.unsigned_bits_inverse w (E.mkbv_bits w (S.seq_of_list bs));
  final_native_bit m p.left.id w (m.value p.left.id) i;
  E.bit_through_mkbv w (S.seq_of_list bs) i;
  final_child_values_length m ids;
  final_boolean_index m ids i
#pop-options

let final_extract_view (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ slice_shape p.left p.factor)
    (ensures m.width_of p.left.id=N.v p.left.width /\ m.width_of p.factor.id=N.v p.factor.width /\
      0<=m.value p.factor.id /\ m.value p.factor.id<pow2 (N.v p.factor.width) /\
      m.value p.left.id==scalar_slice (N.v p.factor.width) (m.value p.factor.id) (N.v p.left.high) (N.v p.left.low)) =
  unary_view_operands p.hi_div0 m p.left
#push-options "--fuel 0 --ifuel 0"
let final_extract_bit_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=121ul)
    (ensures source_value p m==plan_value p r m) =
  final_point_bindings p r; final_point_fidelity p m; final_extract_view p m;
  final_point_source p m; final_point_plan p r m;
  let w=N.v p.factor.width in let hi=N.v p.left.high in let lo=N.v p.left.low in let k=hi-lo+1 in
  let i=N.v p.source.high in let x=m.value p.factor.id in
  scalar_slice_vector w x hi lo;
  final_native_bit m p.left.id k (m.value p.left.id) i;
  final_native_bit m p.factor.id w x (lo+i);
  E.bit_through_extract w (U.to_vec #w x) hi lo i
#pop-options

let rec final_xor_association (acc:bool) (xs:list bool)
  : Lemma (native_left_xor acc xs==(acc<>E.boolean_fold E.Xor xs)) (decreases xs) =
  match xs with | [] -> () | x::tail -> final_xor_association (acc<>x) tail
let rec final_operand_bit_bridge (m:semantic_snapshot) (ids:list N.t) (w:pos) (i:nat{i<w})
  : Lemma (requires forall (id:N.t). L.mem id ids ==> m.width_of id=w)
    (ensures native_operand_bits m ids i==E.operand_bits w (E.convert_values w (child_values m ids)) i)
    (decreases ids) = match ids with | [] -> () | _::tail -> final_operand_bit_bridge m tail w i
let final_bitwise125_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=125ul)
    (ensures p.left.op=14ul \/ p.left.op=15ul \/ p.left.op=16ul) = ()
let final_bitwise_plan (p:request) (r:plan) (m:semantic_snapshot) (w:pos) (i:nat{i<w})
  : Lemma (requires (p.left.op=14ul \/ p.left.op=15ul \/ p.left.op=16ul) /\
      N.v r.high=i /\ (forall (id:N.t). L.mem id (m.children r.operand) ==> m.width_of id=w))
    (ensures native_bitwise_predicate p r m==
      E.boolean_fold (op_algebra p.left.op) (E.operand_bits w (E.convert_values w (child_values m (m.children r.operand))) i)) =
  final_operand_bit_bridge m (m.children r.operand) w i;
  if p.left.op=16ul then final_xor_association false (native_operand_bits m (m.children r.operand) i) else ()
#push-options "--fuel 0 --ifuel 0"
let final_bitwise_bit_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=125ul)
    (ensures source_value p m==plan_value p r m) =
  final_point_bindings p r; final_point_fidelity p m; final_bitwise125_bindings p r;
  operator_fidelity p m; final_point_source p m; final_point_plan p r m;
  let w=N.v p.left.width in let i=N.v p.source.high in let xs=m.operands p.left.id in
  bitwise_application w p.hi_div0 m p.left.op xs;
  E.bounded_mod_identity w (m.value p.left.id);
  final_native_bit m p.left.id w (m.value p.left.id) i;
  E.bit_through_nary_bitwise w (op_algebra p.left.op) (E.convert_values w xs) i;
  final_bitwise_plan p r m w i
#pop-options

let final_ite124_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=124ul)
    (ensures p.left.op=52ul /\ p.left.arity=3ul) = ()
let final_ite_fidelity (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.left /\ p.left.op=52ul /\ p.left.arity=3ul)
    (ensures m.width_of p.left.id=N.v p.left.width /\
      m.value p.left.id==(if m.value p.left.arg0=1 then m.value p.left.arg1 else m.value p.left.arg2) /\
      child_at (m.children p.left.id) 0=p.left.arg0 /\
      child_at (m.children p.left.id) 1=p.left.arg1 /\ child_at (m.children p.left.id) 2=p.left.arg2 /\
      m.width_of p.left.arg1=N.v p.left.width /\ m.width_of p.left.arg2=N.v p.left.width) = ()
let final_ite_bit_identity (m:semantic_snapshot) (n:node) (i:nat{i<N.v n.width})
  : Lemma (requires bv_node n /\ m.width_of n.id=N.v n.width /\
      m.value n.id==(if m.value n.arg0=1 then m.value n.arg1 else m.value n.arg2) /\
      m.width_of n.arg1=N.v n.width /\ m.width_of n.arg2=N.v n.width)
    (ensures native_bit m n.id i==(if m.value n.arg0=1 then native_bit m n.arg1 i else native_bit m n.arg2 i)) = ()
#push-options "--fuel 0 --ifuel 0"
let final_ite_bit_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=124ul)
    (ensures source_value p m==plan_value p r m) =
  final_point_bindings p r; final_point_fidelity p m; final_ite124_bindings p r;
  final_ite_fidelity p m; final_point_source p m; final_point_plan p r m;
  final_ite_bit_identity m p.left (N.v p.source.high)
#pop-options

let final_mkbv126_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=126ul)
    (ensures bv_node p.source /\ p.source.op=47ul /\ p.source.width=p.source.arity) = ()
let final_mkbv_source (p:request) (m:semantic_snapshot)
  : Lemma (requires faithful p m /\ bv_node p.source /\ p.source.op=47ul /\ p.source.width=p.source.arity)
    (ensures L.length (boolean_inputs m.top_operands)=N.v p.source.width /\
      m.top_operands=child_values m (m.children p.source.id) /\
      source_value p m==U.from_vec #(N.v p.source.width)
        (E.mkbv_bits (N.v p.source.width) (S.seq_of_list (boolean_inputs m.top_operands)))) = ()
let final_mkbv_plan (p:request) (r:plan) (m:semantic_snapshot) (bs:list bool{L.length bs>0})
  : Lemma (requires r.kind=126ul /\ boolean_inputs (child_values m (m.children p.source.id))=bs)
    (ensures plan_value p r m==U.from_vec #(L.length bs) (E.concat_boolean_singletons bs)) = ()
#push-options "--fuel 0 --ifuel 0"
let final_mkbv_expansion_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=126ul)
    (ensures source_value p m==plan_value p r m) =
  final_mkbv126_bindings p r; final_mkbv_source p m;
  let bs=boolean_inputs m.top_operands in
  final_mkbv_plan p r m bs; E.boolean_singletons_sound bs
#pop-options

let rec final_chunks_bridge (m:semantic_snapshot) (ids:list N.t{positive_handles m.width_of ids})
  : Lemma (native_chunks m ids==handles_chunks m.value m.width_of ids /\
    children_width m ids==handles_width m.width_of ids) (decreases ids) =
  match ids with | [] -> () | _::tail -> final_chunks_bridge m tail
let rec final_concat_value_bridge (m:semantic_snapshot) (ids:list N.t)
  : Lemma (concat_value m ids==handles_value m.value m.width_of ids) (decreases ids) =
  match ids with | [] -> () | _::tail ->
    final_concat_value_bridge m tail;
    let rec width (xs:list N.t) : Lemma (children_width m xs==handles_width m.width_of xs)
      (decreases xs) = match xs with | [] -> () | _::rest -> width rest in width tail
let final_concat_fidelity (m:semantic_snapshot) (n:node)
  : Lemma (requires typed_view_core m n /\ faithful_ids m n (m.children n.id) (m.operands n.id) /\ bv_node n /\ n.op=17ul)
    (ensures bounded_handles m.value m.width_of (m.children n.id) /\ children_width m (m.children n.id)=N.v n.width /\
      m.width_of n.id=N.v n.width /\ L.length (m.children n.id)=N.v n.arity /\
      m.value n.id=concat_value m (m.children n.id)) = ()
let final_concat_reconstruction (m:semantic_snapshot) (n:node)
  : Lemma (requires typed_view_core m n /\ faithful_ids m n (m.children n.id) (m.operands n.id) /\ bv_node n /\ n.op=17ul)
    (ensures E.positive_pieces_width (native_chunks m (m.children n.id))=N.v n.width /\
      L.length (native_chunks m (m.children n.id))=N.v n.arity /\
      U.to_vec #(N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.id))=
        E.concat_positive_pieces (native_chunks m (m.children n.id))) =
  final_concat_fidelity m n;
  let ids=m.children n.id in final_chunks_bridge m ids;
  handles_chunks_width m.value m.width_of ids; final_concat_value_bridge m ids;
  joined_handle_reconstruction m.value m.width_of ids
let final_concat123_bindings (p:request) (r:plan)
  : Lemma (requires final_checked p r /\ r.kind=123ul)
    (ensures p.left.op=17ul /\ N.v p.left.arity>=2) = ()
let final_concat_point_plan (p:request) (r:plan) (m:semantic_snapshot)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0}) (i:nat{i<E.positive_pieces_width pieces})
  : Lemma (requires r.kind=123ul /\ native_chunks m (m.children r.operand)=pieces /\ N.v r.high=i)
    (ensures plan_value p r m=truth_value (E.nary_concat_bit_plan pieces i)) = ()
let final_concat_bit_identity (w:pos) (x:U.uint_t w)
  (pieces:list (s:S.seq bool{S.length s>0}){L.length pieces>0 /\ E.positive_pieces_width pieces=w}) (i:nat{i<w})
  : Lemma (requires U.to_vec #w x=E.concat_positive_pieces pieces)
    (ensures bv_bit w x i=E.nary_concat_bit_plan pieces i) = E.nary_concat_bit_sound pieces i
#push-options "--fuel 0 --ifuel 0"
let final_concat_bit_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m /\ r.kind=123ul)
    (ensures source_value p m=plan_value p r m) =
  final_point_bindings p r; final_point_fidelity p m; final_concat123_bindings p r;
  final_concat_reconstruction m p.left; final_point_source p m;
  let w=N.v p.left.width in let i=N.v p.source.high in
  let pieces=native_chunks m (m.children p.left.id) in
  final_concat_point_plan p r m pieces i;
  final_native_bit m p.left.id w (E.int2bv_value w (m.value p.left.id)) i;
  final_concat_bit_identity w (E.int2bv_value w (m.value p.left.id)) pieces i
#pop-options

let final_kinds (p:request) (r:plan)
  : Lemma (requires final_checked p r)
    (ensures r.kind=111ul \/ r.kind=120ul \/ r.kind=121ul \/ r.kind=123ul \/ r.kind=124ul \/ r.kind=125ul \/ r.kind=126ul) = ()
#push-options "--fuel 0 --ifuel 0"
let final_checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires final_checked p r /\ faithful p m) (ensures source_value p m=plan_value p r m) =
  final_kinds p r;
  if r.kind=111ul then final_low_arithmetic_sound p r m
  else if r.kind=120ul then final_mkbv_bit_sound p r m
  else if r.kind=121ul then final_extract_bit_sound p r m
  else if r.kind=123ul then final_concat_bit_sound p r m
  else if r.kind=124ul then final_ite_bit_sound p r m
  else if r.kind=125ul then final_bitwise_bit_sound p r m
  else final_mkbv_expansion_sound p r m
#pop-options
