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
private val lemma_calculate_zero_left (p:pos) (xs:list int)
  : Lemma (F.calculate p F.op_ff_mul (0 :: xs) == 0)

val lemma_ff_mul_zero_left
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (mul zero:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App zero []) == Some (p, 0))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [App zero []; x]) (App zero [])))
