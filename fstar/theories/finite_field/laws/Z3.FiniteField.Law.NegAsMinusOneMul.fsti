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
private val lemma_calculate_neg (p:pos{2 <= p}) (v:int)
  : Lemma (F.calculate p F.op_ff_neg [v] ==
           F.calculate p F.op_ff_mul [p - 1; v])

private val lemma_operation_sorts (p:pos) (f:func_decl) (op:decl_kind)
  : Lemma (requires F.operation_of f == Some (p, op))
          (ensures f.range == F.ff_sort p /\
                   (op == F.op_ff_neg ==> f.domain == [F.ff_sort p]))

val lemma_ff_neg_as_minus_one_mul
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
                     (R.mk_eq_expr (App neg [x]) (App mul [App coeff []; x])))
