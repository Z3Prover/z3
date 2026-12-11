module Z3.Arena.Bv.CoreCertificates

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

val handles_chunks_width (value:value_env) (width:width_env) (ids:list N.t{positive_handles width ids})
  : Lemma (E.positive_pieces_width (handles_chunks value width ids)==handles_width width ids /\
    L.length (handles_chunks value width ids)==L.length ids)

val handles_chunks_value (value:value_env) (width:width_env) (ids:list N.t{bounded_handles value width ids})
  : Lemma (E.positive_chunks_value (handles_chunks value width ids)==handles_value value width ids)


let joined_handle_bits (value:value_env) (width:width_env) (ids:list N.t{positive_handles width ids})
  : GTot (V.bv_t (handles_width width ids)) =
  handles_chunks_width value width ids;
  E.concat_positive_pieces (handles_chunks value width ids)

val joined_handle_value (value:value_env) (width:width_env) (ids:list N.t{bounded_handles value width ids})
  : Lemma (U.from_vec #(handles_width width ids) (joined_handle_bits value width ids)==handles_value value width ids)

val joined_handle_reconstruction (value:value_env) (width:width_env)
  (ids:list N.t{bounded_handles value width ids /\ handles_width width ids>0})
  : Lemma (U.to_vec #(handles_width width ids) (E.int2bv_value (handles_width width ids) (handles_value value width ids))==
    joined_handle_bits value width ids)

val faithful_operand (p:request) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view p.hi_div0 m n /\ bv_node n)
    (ensures E.int2bv_value (N.v n.width) (m.value n.id) == m.value n.id)

val binary_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p)
    (ensures m.top_operands == [m.value p.left.id; m.value p.right.id])

val unary_operands (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ unary_shape p)
    (ensures m.top_operands == [m.value p.left.id])

val fold_pair (w:pos) (op:E.associative_operator) (x y:U.uint_t w)
  : Lemma (E.fold_values w op [x;y] == E.binary_value w op x y)

val modeled_source (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ bv_node p.source /\ modeled_opcode p.source.op)
    (ensures source_value p m == application_value (N.v p.source.width) p.hi_div0 m p.source.op m.top_operands)

let binary_operation (w:pos) (hardware:bool) (m:semantic_snapshot) (op:N.t) (x y:U.uint_t w)
  : GTot (U.uint_t w) =
  if associative_opcode op then E.binary_value w (op_algebra op) x y
  else if op=12ul then U.sub_mod #w x y else division_value w hardware m op x y
val binary_source_value (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p /\ modeled_opcode p.source.op /\ p.source.op<>9ul /\ p.source.op<>10ul)
    (ensures source_value p m == binary_operation (N.v p.source.width) p.hi_div0 m p.source.op
      (E.int2bv_value (N.v p.source.width) (m.value p.left.id))
      (E.int2bv_value (N.v p.source.width) (m.value p.right.id)))

val unary_view_operands (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ n.arity=1ul)
    (ensures m.operands n.id == [m.value n.arg0])

val unary_source_value (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ unary_shape p /\ (p.source.op=9ul \/ p.source.op=10ul))
    (ensures source_value p m ==
      (if p.source.op=9ul then U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id))
       else E.neg_value (N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id))))

val unary_view_value (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ bv_node n /\ n.arity=1ul /\ (n.op=9ul \/ n.op=10ul))
    (ensures m.value n.id ==
      (if n.op=9ul then U.lognot #(N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.arg0))
       else E.neg_value (N.v n.width) (E.int2bv_value (N.v n.width) (m.value n.arg0))))

val selected_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ r.kind=1ul)
    (ensures basic_plan_value p r m == m.value r.result)

val normalize_views (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ binary_shape p)
    (ensures E.int2bv_value (N.v p.source.width) (m.value p.left.id) == m.value p.left.id /\
      E.int2bv_value (N.v p.source.width) (m.value p.right.id) == m.value p.right.id)

val internal_division_unit_facts (w:pos) (op:N.t{division_opcode op}) (x:U.uint_t w)
  : Lemma (
    (internal_division w op x 0 ==
      (if not (quotient op) then x else if unsigned_division op then pow2 w-1
       else if E.signed_value w x<0 then 1 else pow2 w-1)) /\
    ((unsigned_division op \/ w>1) ==>
      internal_division w op x 1 == (if quotient op then x else 0)) /\
    (~(unsigned_division op) ==>
      internal_division w op x (pow2 w-1) == (if quotient op then E.neg_value w x else 0)))

val division_internal_when (w:pos) (hardware:bool) (m:semantic_snapshot)
    (op:N.t{division_opcode op}) (x y:U.uint_t w)
  : Lemma (requires N.v op>=41 \/ hardware \/ y<>0)
    (ensures division_value w hardware m op x y == internal_division w op x y)

val selected_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=1ul)
    (ensures source_value p m == basic_plan_value p r m)

val opposite_values (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ opposite p)
    (ensures m.value p.left.id == U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.right.id)) \/
      m.value p.right.id == U.lognot #(N.v p.source.width) (E.int2bv_value (N.v p.source.width) (m.value p.left.id)))

val constant_value (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires bv_node p.source /\ r.kind=3ul /\ (r.number=J.zero \/ r.number=J.int_to_t (-1)))
    (ensures basic_plan_value p r m == (if r.number=J.zero then 0 else pow2 (N.v p.source.width)-1))

val constant_checked_cases (p:request) (r:plan)
  : Lemma (requires basic_checked p r /\ r.kind=3ul)
    (ensures
      (r.number=J.zero /\ zero_constant_applicable p) \/
      (r.number=J.int_to_t (-1) /\ ones_constant_applicable p))

val flag_values (hardware:bool) (m:semantic_snapshot) (n:node)
  : Lemma (requires faithful_view hardware m n /\ bv_node n)
    (ensures (zero_flag n ==> m.value n.id==0) /\ (one_flag n ==> m.value n.id==1) /\
      (ones_flag n ==> m.value n.id==pow2 (N.v n.width)-1))

val constants_distinct () : Lemma (J.zero <> J.int_to_t (-1))

val constant_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=3ul)
    (ensures source_value p m == basic_plan_value p r m)

val unary_plan_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=5ul)
    (ensures source_value p m == basic_plan_value p r m)

val convert_append (w:pos) (a b:list int)
  : Lemma (E.convert_values w (L.append a b) == L.append (E.convert_values w a) (E.convert_values w b))


val operand_head (p:request) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ N.v p.source.arity>0 /\ p.source.arg0=p.left.id)
    (ensures m.top_operands == m.value p.left.id :: suffix m.top_operands)

val flatten_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=100ul)
    (ensures source_value p m == basic_plan_value p r m)

val subtraction_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=101ul)
    (ensures source_value p m == basic_plan_value p r m)

val distribute_negation_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ r.kind=102ul)
    (ensures source_value p m == basic_plan_value p r m)

#push-options "--z3rlimit 200"
val division_recipe_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_faithful p m /\ basic_checked p r /\ (r.kind=6ul \/ r.kind=133ul \/ r.kind=134ul \/ r.kind=137ul))
    (ensures source_value p m == basic_plan_value p r m)

#pop-options


val checked_value_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires basic_checked p r /\ basic_faithful p m /\ r.kind<>0ul)
    (ensures source_value p m == plan_value p r m)
