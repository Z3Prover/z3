module Z3.FiniteField.Law.MulZeroLeft

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3.Ast.Syntax
module F = Z3.FiniteField.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module SS = Z3.Semantics.Core

(* A leading zero annihilates the remaining product before reduction. *)
private let lemma_calculate_zero_left (p:pos) (xs:list int)
  : Lemma (F.calculate p F.op_ff_mul (0 :: xs) == 0) =
  assert (F.product_mod p (0 :: xs) == (0 * F.product_mod p xs) % p);
  FStar.Math.Lemmas.small_mod 0 p

let lemma_ff_mul_zero_left
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (mul zero:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App zero []) == Some (p, 0))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [App zero []; x]) (App zero []))) =
  let s = F.ff_sort p in
  let z = App zero [] in
  let lhs = App mul [z; x] in
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  assert (zero.range == s /\ zero.domain == []);
  V.lemma_sort_eq (get_sort z) s;
  V.lemma_sort_eq (get_sort x) s;
  assert (D.scoped scope z);
  assert (D.scoped scope lhs);
  let vz = F.evaluate_at schema p m scope rho z in
  let vx = F.evaluate_at schema p m scope rho x in
  let vl = F.evaluate_at schema p m scope rho lhs in
  F.lemma_evaluate_numeral_at schema p m scope rho zero 0;
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [z; x] mul.domain == [vz; vx]);
  assert (F.projections m.project [vz; vx] == [0; m.project vx]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [z; x] F.op_ff_mul;
  lemma_calculate_zero_left p [m.project vx];
  assert (m.project vl == m.project vz);
  m.project_reflection vl vz;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs z
