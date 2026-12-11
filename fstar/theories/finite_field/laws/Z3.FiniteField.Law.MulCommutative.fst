module Z3.FiniteField.Law.MulCommutative

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3.Ast.Syntax
module F = Z3.FiniteField.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module SS = Z3.Semantics.Core
module M = FStar.Math.Lemmas

(* The product fold reduces its second argument first. Moving that
   reduction to the outside gives ordinary integer multiplication mod p. *)
private let lemma_calculate_mul_comm (p:pos{2 <= p}) (a b:int)
  : Lemma (F.calculate p F.op_ff_mul [b; a] ==
           F.calculate p F.op_ff_mul [a; b]) =
  M.small_mod 1 p;
  assert (F.product_mod p [a] == a % p);
  assert (F.product_mod p [b] == b % p);
  M.lemma_mod_mul_distr_r b a p;
  M.lemma_mod_mul_distr_r a b p;
  M.swap_mul b a

let lemma_ff_mul_commutative
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p})
    (mul:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p])
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [y; x]) (App mul [x; y]))) =
  let s = F.ff_sort p in
  let lhs = App mul [y; x] in
  let rhs = App mul [x; y] in
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort y) s;
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  let vx = F.evaluate_at schema p m scope rho x in
  let vy = F.evaluate_at schema p m scope rho y in
  let i = F.interpretation schema p m in
  let sigma = S.signature schema in
  assert (V.evaluate_args sigma i scope rho [y; x] mul.domain == [vy; vx]);
  assert (V.evaluate_args sigma i scope rho [x; y] mul.domain == [vx; vy]);
  let a = m.project vx in
  let b = m.project vy in
  assert (F.projections m.project [vy; vx] == [b; a]);
  assert (F.projections m.project [vx; vy] == [a; b]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [y; x] F.op_ff_mul;
  F.lemma_evaluate_operation_at schema p m scope rho mul [x; y] F.op_ff_mul;
  lemma_calculate_mul_comm p a b;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
