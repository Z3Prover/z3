module Z3.Array.EqualitySoundness

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module D = Z3.Ast.Scope
module A = Z3.Array.Syntax
module E = Z3.Array.EqualitySyntax
module K = Z3.Array.Soundness
module LA = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Syntax
module SA = Z3.Arith.Soundness
module R = Z3.Proof.Clause
module L = FStar.List.Tot
module BR = Z3.Bool.Soundness

let const_decl : func_decl = {
  decl_name = "const"; domain = [LA.int_s]; range = E.int_array;
  interp = Some Z3.Ast.Tags.op_const_array; int_params = [];
}

let const_model (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base) (core:T.scalar_model base)
                (other:V.interpretation base (S.signature s))
                (m:K.family base (S.signature s){m.supports LA.int_s LA.int_s}) : prop =
  forall (v:V.value base (S.signature s) LA.int_s).
    T.application s bc core other const_decl [v] ==
    (m.arrays LA.int_s LA.int_s).constant v

val lemma_default_scope (#base:sort -> Type0) (#sigma:V.signature)
                            (m:K.family base sigma) (scope:list sort)
                            (fuel:nat) (e d:expr)
  : Lemma (requires D.scoped scope e /\ K.supported m e /\ E.default_term fuel e == Some d)
          (ensures D.scoped scope d /\ K.supported m d /\
                   get_sort e == E.int_array /\ get_sort d == LA.int_s)


let rec upper_bound (#base:sort -> Type0) (s:S.checked_schema)
                    (bc:S.boolean_carrier base) (core:T.scalar_model base)
                    (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (e:expr) : GTot int (decreases e) =
  match e with
  | App _ [a; k; _] ->
    let b = upper_bound s bc core other scope rho a in
    let n = SA.integer s bc core other scope rho k in
    if n >= b then n + 1 else b
  | _ -> 0

val lemma_const_read (#base:sort -> Type0) (s:S.checked_schema)
                     (bc:S.boolean_carrier base) (core:T.scalar_model base)
                     (other:V.interpretation base (S.signature s))
                     (m:K.family base (S.signature s){m.supports LA.int_s LA.int_s})
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (f:func_decl) (v:expr) (n:int)
  : Lemma (requires const_model s bc core other m /\
                    D.scoped scope v /\ get_sort v == LA.int_s /\ f == const_decl)
          (ensures (m.arrays LA.int_s LA.int_s).read
                     (T.evaluate_at s bc core other scope rho (App f [v]))
                     (I.value s core.integers n) ==
                   T.evaluate_at s bc core other scope rho v)

val lemma_default_read (#base:sort -> Type0) (s:S.checked_schema)
                          (bc:S.boolean_carrier base) (core:T.scalar_model base)
                          (other:V.interpretation base (S.signature s))
                          (m:K.family base (S.signature s){m.supports LA.int_s LA.int_s})
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (fuel:nat)
                          (e:expr{D.scoped scope e /\ get_sort e == E.int_array})
                          (d:expr{D.scoped scope d /\ get_sort d == LA.int_s}) (n:int)
  : Lemma (requires K.model s bc core other m /\ const_model s bc core other m /\
                    K.supported m e /\ E.default_term fuel e == Some d /\
                    n >= upper_bound s bc core other scope rho e)
          (ensures (m.arrays LA.int_s LA.int_s).read
                     (T.evaluate_at s bc core other scope rho e)
                     (I.value s core.integers n) ==
                   T.evaluate_at s bc core other scope rho d)


val lemma_default_arithmetic (x y:expr)
  : Lemma (requires get_sort x == LA.int_s /\ get_sort y == LA.int_s /\
                    AR.equivalent (R.mk_eq_expr x y) R.false_expr)
          (ensures AR.constant_equation (R.mk_eq_expr x y) R.false_expr /\
                   SA.integer_formula 16 (R.mk_eq_expr x y))

val lemma_unequal_defaults (#base:sort -> Type0) (s:S.checked_schema)
                          (bc:S.boolean_carrier base) (core:T.scalar_model base)
                          (other:V.interpretation base (S.signature s))
                          (m:K.family base (S.signature s){m.supports LA.int_s LA.int_s})
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (e:expr)
  : Lemma (requires K.model s bc core other m /\ const_model s bc core other m /\
                    D.scoped scope e /\ K.supported m e /\ E.unequal_defaults e)
          (ensures not (T.truth_at s bc core other scope rho e))
