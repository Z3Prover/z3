module Z3ArenaBvCertificateCommon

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

// Actual-handle heterogeneous concatenation bridges (ghost only).
type value_env = N.t -> GTot int
type width_env = N.t -> GTot nat
let positive_handles (width:width_env) (ids:list N.t) : GTot prop =
  forall (id:N.t). L.mem id ids ==> width id>0
let bounded_handles (value:value_env) (width:width_env) (ids:list N.t) : GTot prop =
  positive_handles width ids /\ (forall (id:N.t). L.mem id ids ==> 0<=value id /\ value id<pow2 (width id))

let rec handles_width (width:width_env) (ids:list N.t) : GTot nat (decreases ids) =
  match ids with | [] -> 0 | id::tail -> width id+handles_width width tail
let rec handles_value (value:value_env) (width:width_env) (ids:list N.t) : GTot int (decreases ids) =
  match ids with | [] -> 0 | id::tail -> value id*pow2 (handles_width width tail)+handles_value value width tail

let rec handles_chunks (value:value_env) (width:width_env) (ids:list N.t{positive_handles width ids})
  : GTot (list (s:S.seq bool{S.length s>0})) (decreases ids) =
  match ids with | [] -> []
  | id::tail -> U.to_vec #(width id) (E.int2bv_value (width id) (value id)) :: handles_chunks value width tail

let rec handles_chunks_width (value:value_env) (width:width_env) (ids:list N.t{positive_handles width ids})
  : Lemma (E.positive_pieces_width (handles_chunks value width ids)==handles_width width ids /\
    L.length (handles_chunks value width ids)==L.length ids) (decreases ids) =
  match ids with | [] -> () | id::tail -> handles_chunks_width value width tail

let rec handles_chunks_value (value:value_env) (width:width_env) (ids:list N.t{bounded_handles value width ids})
  : Lemma (E.positive_chunks_value (handles_chunks value width ids)==handles_value value width ids)
    (decreases ids) =
  match ids with | [] -> ()
  | id::tail ->
    handles_chunks_width value width tail;
    handles_chunks_value value width tail;
    E.bounded_mod_identity (width id) (value id);
    U.inverse_num_lemma #(width id) (E.int2bv_value (width id) (value id))

let joined_handle_bits (value:value_env) (width:width_env) (ids:list N.t{positive_handles width ids})
  : GTot (V.bv_t (handles_width width ids)) =
  handles_chunks_width value width ids;
  E.concat_positive_pieces (handles_chunks value width ids)

let joined_handle_value (value:value_env) (width:width_env) (ids:list N.t{bounded_handles value width ids})
  : Lemma (U.from_vec #(handles_width width ids) (joined_handle_bits value width ids)==handles_value value width ids) =
  handles_chunks_width value width ids; handles_chunks_value value width ids;
  E.positive_chunks_value_sound (handles_chunks value width ids)

let joined_handle_reconstruction (value:value_env) (width:width_env)
  (ids:list N.t{bounded_handles value width ids /\ handles_width width ids>0})
  : Lemma (U.to_vec #(handles_width width ids) (E.int2bv_value (handles_width width ids) (handles_value value width ids))==
    joined_handle_bits value width ids) =
  joined_handle_value value width ids;
  E.bounded_mod_identity (handles_width width ids) (U.from_vec #(handles_width width ids) (joined_handle_bits value width ids));
  E.unsigned_bits_inverse (handles_width width ids) (joined_handle_bits value width ids)


let faithful_operand (p:request) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view p.hi_div0 m n /\ bv_node n)
    (ensures E.int2bv_value (N.v n.width) (m.value n.id) == m.value n.id) =
  E.bounded_mod_identity (N.v n.width) (m.value n.id)
let binary_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p)
    (ensures m.top_operands == [m.value p.left.id; m.value p.right.id]) =
  match m.top_operands with
  | [] -> () | _::tail -> match tail with | [] -> () | _::rest -> match rest with | [] -> () | _::_ -> ()
let unary_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ unary_shape p)
    (ensures m.top_operands == [m.value p.left.id]) =
  match m.top_operands with | [] -> () | _::tail -> match tail with | [] -> () | _::_ -> ()
let fold_pair (w:pos) (op:E.associative_operator) (x y:U.uint_t w)
  : Lemma (E.fold_values w op [x;y] == E.binary_value w op x y) = E.binary_identity w op y

let modeled_source (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ bv_node p.source /\ modeled_opcode p.source.op)
    (ensures source_value p m == application_value (N.v p.source.width) p.hi_div0 m p.source.op m.top_operands) = ()

// Individual proof obligations and the universal checked_sound theorem are
// below; unsupported plans remain false rather than acquiring a certificate.

let binary_operation (w:pos) (hardware:bool) (m:semantic_snapshot) (op:N.t) (x y:U.uint_t w)
  : GTot (U.uint_t w) =
  if associative_opcode op then E.binary_value w (op_algebra op) x y
  else if op=12ul then U.sub_mod #w x y else division_value w hardware m op x y
let binary_source_value (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p /\ modeled_opcode p.source.op /\ p.source.op<>9ul /\ p.source.op<>10ul)
    (ensures source_value p m == binary_operation (N.v p.source.width) p.hi_div0 m p.source.op
      (E.int2bv_value (N.v p.source.width) (m.value p.left.id))
      (E.int2bv_value (N.v p.source.width) (m.value p.right.id))) =
  binary_operands p m; modeled_source p m;
  fold_pair (N.v p.source.width) (op_algebra p.source.op)
    (E.int2bv_value (N.v p.source.width) (m.value p.left.id))
    (E.int2bv_value (N.v p.source.width) (m.value p.right.id))
let unary_view_operands (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ n.arity=1ul)
    (ensures m.operands n.id == [m.value n.arg0]) =
  match m.operands n.id with | [] -> () | _::tail -> match tail with | [] -> () | _::_ -> ()
let unary_source_value (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ unary_shape p /\ (p.source.op=9ul \/ p.source.op=10ul))
    (ensures source_value p m ==
      (if p.source.op=9ul then U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id))
       else E.neg_value (N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id)))) =
  unary_operands p m; modeled_source p m
let unary_view_value (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ bv_node n /\ n.arity=1ul /\ (n.op=9ul \/ n.op=10ul))
    (ensures m.value n.id ==
      (if n.op=9ul then U.lognot #(N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.arg0))
       else E.neg_value (N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.arg0)))) =
  unary_view_operands hardware m n
let selected_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ r.kind=1ul)
    (ensures basic_plan_value p r m == m.value r.result) = ()
let normalize_views (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p)
    (ensures E.int2bv_value (N.v p.source.width) (m.value p.left.id) == m.value p.left.id /\
      E.int2bv_value (N.v p.source.width) (m.value p.right.id) == m.value p.right.id) =
  faithful_operand p m p.left; faithful_operand p m p.right

let internal_division_unit_facts (w:pos) (op:N.t{division_opcode op}) (x:U.uint_t w)
  : Lemma (
    (internal_division w op x 0 ==
      (if not (quotient op) then x else if unsigned_division op then pow2 w-1
       else if E.signed_value w x<0 then 1 else pow2 w-1)) /\
    ((unsigned_division op \/ w>1) ==>
      internal_division w op x 1 == (if quotient op then x else 0)) /\
    (~(unsigned_division op) ==>
      internal_division w op x (pow2 w-1) == (if quotient op then E.neg_value w x else 0))) =
  E.unsigned_division_zero w x; E.signed_division_zero w x;
  E.unsigned_division_one w x; E.signed_division_minus_one w x;
  if w>1 then E.signed_division_one w x else ()
let division_internal_when (w:pos) (hardware:bool) (m:semantic_snapshot)
    (op:N.t{division_opcode op}) (x y:U.uint_t w)
  : Lemma (requires N.v op>=41 \/ hardware \/ y<>0)
    (ensures division_value w hardware m op x y == internal_division w op x y) = ()

let selected_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=1ul)
    (ensures source_value p m == basic_plan_value p r m) =
  let w = N.v p.source.width in
  selected_value p r m;
  if select_factor_applicable p && selected_binding r p.factor.id then (
    unary_source_value p m; faithful_operand p m p.left; faithful_operand p m p.factor;
    unary_view_value p.hi_div0 m p.left;
    if p.source.op=9ul then E.double_complement w (m.value p.factor.id)
    else E.double_negation w (m.value p.factor.id))
  else if unary_shape p && associative_opcode p.source.op then (
    unary_operands p m; modeled_source p m; faithful_operand p m p.left;
    E.binary_identity w (op_algebra p.source.op) (E.int2bv_value w (m.value p.left.id)))
  else (
    binary_source_value p m; normalize_views p m;
    let x = m.value p.left.id in
    let y = m.value p.right.id in
    if associative_opcode p.source.op then (
      E.binary_commutative w (op_algebra p.source.op) x y;
      if p.source.op=11ul then (E.add_zero w x; E.add_zero w y)
      else if p.source.op=13ul then (E.mul_one w x; E.mul_one w y)
      else if p.source.op=14ul then (E.and_idempotent w x; E.and_ones w x; E.and_ones w y)
      else if p.source.op=15ul then (E.or_idempotent w x; E.or_zero w x; E.or_zero w y)
      else (E.xor_zero w x; E.xor_zero w y))
    else if p.source.op=12ul then E.sub_zero w x
    else internal_division_unit_facts w p.source.op x)

let opposite_values (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ opposite p)
    (ensures m.value p.left.id == U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.right.id)) \/
      m.value p.right.id == U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id))) =
  if unary p.left 9ul && p.left.arg0=p.right.id then unary_view_value p.hi_div0 m p.left
  else unary_view_value p.hi_div0 m p.right
let constant_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ r.kind=3ul /\ (r.number=J.zero \/ r.number=J.int_to_t (-1)))
    (ensures basic_plan_value p r m == (if r.number=J.zero then 0 else pow2 (N.v p.source.width)-1)) =
  M.lemma_mod_sub_0 (pow2 (N.v p.source.width))
let constant_checked_cases (p:request) (r:plan)
  : Lemma (requires basic_checked p r /\ r.kind=3ul)
    (ensures
      (r.number=J.zero /\ zero_constant_applicable p) \/
      (r.number=J.int_to_t (-1) /\ ones_constant_applicable p)) = ()
let flag_values (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ bv_node n)
    (ensures (zero_flag n ==> m.value n.id==0) /\ (one_flag n ==> m.value n.id==1) /\
      (ones_flag n ==> m.value n.id==pow2 (N.v n.width)-1)) = ()
let constants_distinct () : Lemma (J.zero <> J.int_to_t (-1)) =
  let minus_one = J.int_to_t (-1) in assert (J.v minus_one == -1)
let constant_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=3ul)
    (ensures source_value p m == basic_plan_value p r m) =
  let w = N.v p.source.width in
  constants_distinct ();
  constant_checked_cases p r; constant_value p r m;
  if unary_shape p then (
    assert (p.source.op=9ul /\ ((r.number=J.zero /\ ones_flag p.left) \/ (r.number=J.int_to_t (-1) /\ zero_flag p.left)));
    unary_source_value p m; faithful_operand p m p.left; flag_values p.hi_div0 m p.left;
    assert (N.v p.left.width == w);
    assert (E.int2bv_value w (m.value p.left.id) == m.value p.left.id);
    assert (m.value p.left.id == (if r.number=J.zero then pow2 w-1 else 0));
    E.complement_zero_ones w)
  else (
    binary_source_value p m; normalize_views p m;
    flag_values p.hi_div0 m p.left; flag_values p.hi_div0 m p.right;
    let x = m.value p.left.id in
    let y = m.value p.right.id in
    if associative_opcode p.source.op then (
      E.binary_commutative w (op_algebra p.source.op) x y;
      if p.source.op=13ul then (
        assert (r.number=J.zero /\ (x=0 \/ y=0)); E.mul_zero w x; E.mul_zero w y)
      else if p.source.op=14ul then (
        assert (r.number=J.zero /\ (x=0 \/ y=0)); E.and_zero w x; E.and_zero w y)
      else if p.source.op=15ul then (
        assert (r.number=J.int_to_t (-1) /\ (x=pow2 w-1 \/ y=pow2 w-1)); E.or_ones w x; E.or_ones w y)
      else (
        assert (p.source.op=16ul /\ r.number=J.zero /\ x=y); E.xor_self w x))
    else if p.source.op=12ul then (
      assert (r.number=J.zero /\ x=y); E.sub_self w x)
    else (
      assert (division_units p);
      assert ((r.number=J.zero /\ ~(quotient p.source.op) /\
        ((y=1 /\ (unsigned_division p.source.op \/ w>1)) \/ (~(unsigned_division p.source.op) /\ y=pow2 w-1))) \/
        (r.number=J.int_to_t (-1) /\ hardware_division p /\ unsigned_division p.source.op /\ quotient p.source.op /\ y=0));
      M.pow2_lt_compat w 0;
      assert (hardware_division p \/ y<>0);
      division_internal_when w p.hi_div0 m p.source.op x y;
      internal_division_unit_facts w p.source.op x))

let unary_plan_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=5ul)
    (ensures source_value p m == basic_plan_value p r m) =
  let w = N.v p.source.width in
  binary_source_value p m; normalize_views p m;
  if p.source.op=16ul then (
    E.binary_commutative w E.Xor (m.value p.left.id) (m.value p.right.id);
    E.xor_ones w (m.value p.left.id); E.xor_ones w (m.value p.right.id))
  else if p.source.op=13ul then (
    flag_values p.hi_div0 m p.left; flag_values p.hi_div0 m p.right;
    E.mul_ones_negation w (m.value p.left.id);
    E.mul_ones_negation w (m.value p.right.id))
  else internal_division_unit_facts w p.source.op (m.value p.left.id)

let rec convert_append (w:pos) (a b:list int)
  : Lemma (E.convert_values w (L.append a b) == L.append (E.convert_values w a) (E.convert_values w b))
    (decreases a) = match a with | [] -> () | _::tail -> convert_append w tail b
let operand_head (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ N.v p.source.arity>0 /\ p.source.arg0=p.left.id)
    (ensures m.top_operands == m.value p.left.id :: suffix m.top_operands) =
  match m.top_operands with | [] -> () | _::_ -> ()
let flatten_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=100ul)
    (ensures source_value p m == basic_plan_value p r m) =
  let w = N.v p.source.width in
  operand_head p m; modeled_source p m; faithful_operand p m p.left;
  convert_append w (m.operands p.left.id) (suffix m.top_operands);
  E.nary_flatten w (op_algebra p.source.op) (E.convert_values w (m.operands p.left.id)) (E.convert_values w (suffix m.top_operands))
let subtraction_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=101ul)
    (ensures source_value p m == basic_plan_value p r m) =
  binary_source_value p m; normalize_views p m;
  E.subtraction_as_add_neg (N.v p.source.width) (m.value p.left.id) (m.value p.right.id)
let distribute_negation_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=102ul)
    (ensures source_value p m == basic_plan_value p r m) =
  unary_source_value p m; faithful_operand p m p.left;
  E.nary_negation_distribution (N.v p.source.width) (E.convert_values (N.v p.source.width) (m.operands p.left.id))
#push-options "--z3rlimit 200"
let division_recipe_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ (r.kind=6ul \/ r.kind=133ul \/ r.kind=134ul \/ r.kind=137ul))
    (ensures source_value p m == basic_plan_value p r m) =
  let w = N.v p.source.width in
  binary_source_value p m; normalize_views p m;
  let x = m.value p.left.id in
  let y = m.value p.right.id in
  if r.kind=137ul then (sign_bit_value w x; internal_division_unit_facts w p.source.op x)
  else if r.kind=133ul then E.regular_to_internal_guarded w p.hi_div0 (internal_division w p.source.op) (m.external0 w p.source.op) x y
  else if r.kind=134ul then E.regular_external_zero w (internal_division w p.source.op) (m.external0 w p.source.op) x
  else (division_internal_when w p.hi_div0 m p.source.op x y;
    internal_division_opcode_shift w p.source.op x y)
#pop-options


let checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_checked p r /\ basic_faithful p m /\ r.kind<>0ul)
    (ensures source_value p m == plan_value p r m) =
  assert (plan_value p r m==basic_plan_value p r m);
  if r.kind=1ul then selected_sound p r m
  else if r.kind=3ul then constant_sound p r m
  else if r.kind=5ul then unary_plan_sound p r m
  else if r.kind=100ul then flatten_sound p r m
  else if r.kind=101ul then subtraction_sound p r m
  else if r.kind=102ul then distribute_negation_sound p r m
  else division_recipe_sound p r m
