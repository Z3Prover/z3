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
private val lemma_calculate_mul_comm (p:pos{2 <= p}) (a b:int)
  : Lemma (F.calculate p F.op_ff_mul [b; a] ==
           F.calculate p F.op_ff_mul [a; b])

val lemma_ff_mul_commutative
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p})
    (mul:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p])
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [y; x]) (App mul [x; y])))
