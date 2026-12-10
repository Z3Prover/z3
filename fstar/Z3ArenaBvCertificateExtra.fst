module Z3ArenaBvCertificateExtra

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

open Z3ArenaBvCertificateModel
open Z3ArenaBvCertificateCommon

#push-options "--z3rlimit 200"
let extra_source_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m)
    (ensures source_value p m==additional_operation_value m p.source m.top_children m.top_operands /\
      at m.top_operands 0==m.value p.left.id /\ m.width_of p.left.id==N.v p.left.width /\
      (p.source.arity=2ul ==> at m.top_operands 1==m.value p.right.id)) = ()

let extra_structural_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=108ul)
    (ensures source_value p m==plan_value p r m) =
  extra_source_value p r m;
  faithful_operand p m p.left;
  E.unsigned_roundtrip_wider (N.v p.left.width) (N.v p.source.width) (m.value p.left.id)

let extra_comparison_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=112ul)
    (ensures source_value p m==plan_value p r m) =
  extra_source_value p r m;
  faithful_operand p m p.left; faithful_operand p m p.right

let extra_equality_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=113ul)
    (ensures source_value p m==plan_value p r m) =
  extra_source_value p r m;
  unary_view_value p.hi_div0 m p.left; unary_view_value p.hi_div0 m p.right;
  faithful_operand p m p.factor; faithful_operand p m p.right0;
  E.negation_equality (N.v p.left.width) (m.value p.factor.id) (m.value p.right0.id)

let extra_predicate_bindings (p:request) (r:plan)
  : Lemma (requires extra_checked p r /\ r.kind=122ul)
    (ensures same_width p.factor p.left /\ p.left.op=9ul /\ p.left.arity=1ul /\ p.left.arg0=p.factor.id /\
      N.v p.source.high<N.v p.left.width /\ r.operand=p.left.id /\ r.high=p.source.high) = ()

let extra_predicate_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=122ul)
    (ensures source_value p m==plan_value p r m) =
  extra_predicate_bindings p r;
  extra_source_value p r m;
  faithful_operand p m p.left; faithful_operand p m p.factor;
  assert (p.factor.width=p.left.width);
  unary_view_value p.hi_div0 m p.left;
  U.lognot_definition #(N.v p.left.width) (m.value p.factor.id) (N.v p.left.width-1-N.v p.source.high)

let extra_distribution_values (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=130ul)
    (ensures
      N.v p.source.width>0 /\
      source_value p m==E.int2bv_value (N.v p.source.width)
        (if p.left.op=2ul then E.int_fold (m.operands p.left.id)
         else if p.left.op=3ul then E.int_product (m.operands p.left.id)
         else if p.left.op=80ul then at (m.operands p.left.id) 0-at (m.operands p.left.id) 1
         else -(at (m.operands p.left.id) 0)) /\
      plan_value p r m==
        (if p.left.op=2ul then E.fold_values (N.v p.source.width) E.Add (E.convert_values (N.v p.source.width) (m.operands p.left.id))
         else if p.left.op=3ul then E.fold_values (N.v p.source.width) E.Multiply (E.convert_values (N.v p.source.width) (m.operands p.left.id))
         else if p.left.op=80ul then U.sub_mod #(N.v p.source.width)
           (E.int2bv_value (N.v p.source.width) (at (m.operands p.left.id) 0))
           (E.int2bv_value (N.v p.source.width) (at (m.operands p.left.id) 1))
         else E.neg_value (N.v p.source.width) (E.int2bv_value (N.v p.source.width) (at (m.operands p.left.id) 0)))) =
  extra_source_value p r m

#push-options "--fuel 1 --ifuel 0"
let extra_distribution_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=130ul)
    (ensures source_value p m==plan_value p r m) =
  extra_distribution_values p r m;
  let w=N.v p.source.width in let xs=m.operands p.left.id in
  if p.left.op=2ul then E.nary_int2bv_add w xs
  else if p.left.op=3ul then E.nary_int2bv_mul w xs
  else if p.left.op=80ul then E.int2bv_sub w (at xs 0) (at xs 1)
  else E.int2bv_neg w (at xs 0)
#pop-options

let extra_conversion_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ (r.kind=130ul \/ r.kind=131ul \/ r.kind=132ul))
    (ensures source_value p m==plan_value p r m) =
  extra_source_value p r m;
  if r.kind=130ul then extra_distribution_sound p r m
  else if r.kind=131ul then (
    faithful_operand p m p.left;
    U.lemma_msb_pow2 #(N.v p.left.width) (m.value p.left.id))
  else ()

let extra_overflow_bindings (p:request) (r:plan)
  : Lemma (requires extra_checked p r /\ (r.kind=138ul \/ r.kind=139ul \/ r.kind=140ul))
    (ensures bv_node p.left /\ r.operand=p.left.id /\ r.second=p.right.id /\
      (r.kind<>138ul ==> bool_binary_shape p) /\
      p.source.op=(if r.kind=138ul then 58ul else if r.kind=139ul then 59ul else 60ul)) = ()

let unsigned_add_overflow_values (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.left.width})
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ r.kind=140ul)
    (ensures
      (let x=E.int2bv_value w (m.value p.left.id) in
       let y=E.int2bv_value w (m.value p.right.id) in
       source_value p m==truth_value (E.unsigned_add_overflow w x y) /\
       plan_value p r m==truth_value (U.add_mod #w x y<x))) =
  extra_overflow_bindings p r; extra_source_value p r m

let extra_overflow_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ (r.kind=138ul \/ r.kind=139ul \/ r.kind=140ul))
    (ensures source_value p m==plan_value p r m) =
  extra_overflow_bindings p r;
  extra_source_value p r m; faithful_operand p m p.left;
  let w=N.v p.left.width in let x=m.value p.left.id in
  if r.kind=138ul then E.neg_overflow_minimum w x else (
    assert (p.right.width=p.left.width);
    faithful_operand p m p.right;
    assert (0<=m.value p.right.id /\ m.value p.right.id<pow2 w);
    if r.kind=139ul then E.div_overflow_minimum_minus_one w x (m.value p.right.id)
    else (
      unsigned_add_overflow_values p r m w;
      E.unsigned_add_overflow_wrap w x (m.value p.right.id)))

let extra_shift_bindings (p:request) (r:plan)
  : Lemma (requires extra_checked p r /\ (r.kind=114ul \/ r.kind=115ul \/ r.kind=117ul \/ r.kind=119ul \/ r.kind=148ul))
    (ensures bv_node p.source /\ same_width p.source p.left /\ r.width=p.source.width /\ r.operand=p.left.id /\
      0<N.v r.high /\ N.v r.high<N.v p.source.width /\
      (r.kind=114ul \/ r.kind=115ul \/ r.kind=148ul ==> binary_shape p /\ r.high=p.right.value) /\
      (r.kind=117ul \/ r.kind=119ul ==> N.v r.high=N.v p.source.high % N.v p.source.width)) = ()

let extra_shift_values (p:request) (r:plan) (m:semantic_snapshot)
  (w:pos{w=N.v p.source.width}) (s:pos{s<w /\ s=N.v r.high})
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ (r.kind=114ul \/ r.kind=115ul \/ r.kind=117ul \/ r.kind=119ul \/ r.kind=148ul))
    (ensures
      (let a=U.to_vec #w (E.int2bv_value w (m.value p.left.id)) in
       source_value p m==U.from_vec #w
         (if r.kind=114ul then V.shift_left_vec #w a s
          else if r.kind=115ul then V.shift_right_vec #w a s
          else if r.kind=148ul then V.shift_arithmetic_right_vec #w a s
          else if r.kind=117ul then V.rotate_left_vec #w a (N.v p.source.high)
          else V.rotate_right_vec #w a (N.v p.source.high)) /\
       plan_value p r m==U.from_vec #w
         (if r.kind=114ul then E.concat_bits (w-s) s (E.extract_bits w a (w-s-1) 0) (S.create s false)
          else if r.kind=115ul then E.concat_bits s (w-s) (S.create s false) (E.extract_bits w a (w-1) s)
          else if r.kind=148ul then E.concat_bits s (w-s) (S.create s (S.index a 0)) (E.extract_bits w a (w-1) s)
          else if r.kind=117ul then E.concat_bits (w-s) s (E.extract_bits w a (w-s-1) 0) (E.extract_bits w a (w-1) (w-s))
          else E.concat_bits s (w-s) (E.extract_bits w a (s-1) 0) (E.extract_bits w a (w-1) s)))) =
  extra_shift_bindings p r;
  extra_source_value p r m;
  faithful_operand p m p.left;
  if r.kind=114ul || r.kind=115ul || r.kind=148ul then (
    faithful_operand p m p.right;
    assert (m.value p.right.id==s)) else ()

#push-options "--fuel 1 --ifuel 0"
let extra_shift_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m /\ (r.kind=114ul \/ r.kind=115ul \/ r.kind=117ul \/ r.kind=119ul \/ r.kind=148ul))
    (ensures source_value p m==plan_value p r m) =
  extra_shift_bindings p r;
  let w=N.v p.source.width in let s=N.v r.high in
  extra_shift_values p r m w s;
  let a=U.to_vec #w (E.int2bv_value w (m.value p.left.id)) in
  if r.kind=114ul then E.shift_left_concat_decomposition w a s
  else if r.kind=115ul then E.shift_right_concat_decomposition w a s
  else if r.kind=148ul then E.arithmetic_shift_concat_decomposition w a s
  else if r.kind=117ul then (E.rotate_left_modulo w a (N.v p.source.high); E.rotate_left_concat_decomposition w a s)
  else (E.rotate_right_modulo w a (N.v p.source.high); E.rotate_right_concat_decomposition w a s)
#pop-options

let extra_checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires extra_checked p r /\ extra_faithful p m)
    (ensures source_value p m==plan_value p r m) =
  if r.kind=108ul then extra_structural_sound p r m
  else if r.kind=112ul then extra_comparison_sound p r m
  else if r.kind=113ul then extra_equality_sound p r m
  else if r.kind=122ul then extra_predicate_sound p r m
  else if r.kind=130ul || r.kind=131ul || r.kind=132ul then extra_conversion_sound p r m
  else if r.kind=138ul || r.kind=139ul || r.kind=140ul then extra_overflow_sound p r m
  else extra_shift_sound p r m
#pop-options
