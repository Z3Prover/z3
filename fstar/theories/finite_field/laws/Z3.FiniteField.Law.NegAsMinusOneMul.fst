module Z3.FiniteField.Law.NegAsMinusOneMul

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3.Ast.Syntax
module F = Z3.FiniteField.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module SS = Z3.Semantics.Core
module M = FStar.Math.Lemmas

(* The fold for a binary product first reduces its right operand modulo p.
   Both that reduction and using p-1 in place of -1 preserve the product. *)
private let lemma_calculate_neg (p:pos{2 <= p}) (v:int)
  : Lemma (F.calculate p F.op_ff_neg [v] ==
           F.calculate p F.op_ff_mul [p - 1; v]) =
  M.small_mod 1 p;
  assert (F.product_mod p [v] == v % p);
  M.lemma_mod_plus (-1) 1 p;
  assert ((p - 1) % p == (-1) % p);
  M.lemma_mod_twice v p;
  F.lemma_mul_cong p (p - 1) (v % p) (-1) v;
  assert (F.calculate p F.op_ff_mul [p - 1; v] ==
          ((p - 1) * (v % p)) % p)

private let lemma_operation_sorts (p:pos) (f:func_decl) (op:decl_kind)
  : Lemma (requires F.operation_of f == Some (p, op))
          (ensures f.range == F.ff_sort p /\
                   (op == F.op_ff_neg ==> f.domain == [F.ff_sort p])) =
  match f.int_params, f.interp with
  | [q], Some _ ->
    assert (q == p);
    V.lemma_sort_eq f.range (F.ff_sort q);
    if op = F.op_ff_neg then V.lemma_sort_list_eq f.domain [F.ff_sort q]
  | _, _ -> ()

(* Declarations are identified by the checker's recognizers, not by their
   printed names. The domain selects the binary instance of variadic mul. *)
let lemma_ff_neg_as_minus_one_mul
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (neg mul coeff:func_decl)
  : Lemma (requires F.operation_of neg == Some (p, F.op_ff_neg) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App coeff []) == Some (p, p - 1))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App neg [x]) (App mul [App coeff []; x]))) =
  let s = F.ff_sort p in
  let c = App coeff [] in
  let lhs = App neg [x] in
  let rhs = App mul [c; x] in
  lemma_operation_sorts p neg F.op_ff_neg;
  lemma_operation_sorts p mul F.op_ff_mul;
  assert (coeff.range == s /\ coeff.domain == []);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort c) s;
  assert (D.scoped scope c);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  let vx = F.evaluate_at schema p m scope rho x in
  let vc = F.evaluate_at schema p m scope rho c in
  let i = F.interpretation schema p m in
  let sigma = S.signature schema in
  assert (V.evaluate_args sigma i scope rho [x] neg.domain == [vx]);
  assert (V.evaluate_args sigma i scope rho [c; x] mul.domain == [vc; vx]);
  F.lemma_evaluate_numeral_at schema p m scope rho coeff (p - 1);
  F.lemma_evaluate_operation_at schema p m scope rho neg [x] F.op_ff_neg;
  F.lemma_evaluate_operation_at schema p m scope rho mul [c; x] F.op_ff_mul;
  let v = m.project vx in
  assert (F.projections m.project [vx] == [v]);
  assert (F.projections m.project [vc; vx] == [p - 1; v]);
  lemma_calculate_neg p v;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
