module Z3IndependentRealBounds

open Z3AstTheory
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module T = Z3SortedSemantics
module D = Z3ExprScope
module RL = Z3SortedReal
module B = Z3BoundedBoolEquiv
module LIN = Z3SortedRealLinear
module RO = Z3SortedRealOrder
module NR = Z3NnfReplay

let check_large_equations (a b:expr) : bool =
  (None? (expression_budget 256 a) || None? (expression_budget 256 b)) &&
  Some? (expression_budget 4096 a) && Some? (expression_budget 4096 b) &&
  LIN.real_equation_equivalent a b

val lemma_large_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\
                    D.scoped [] b /\ check_large_equations a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)

let check (equation bounds:expr) : bool =
  match LIN.real_equation equation, bounds with
  | Some (x, y), App f [a; b] ->
    NR.shallow equation && NR.shallow bounds && T.classify f = T.Nary B.And &&
    (match RO.real_bound x y a, RO.real_bound x y b with
     | Some upper_a, Some upper_b -> upper_a <> upper_b
     | _ -> false)
  | _ -> false

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (equation bounds:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] equation /\
                    D.scoped [] bounds /\ check equation bounds)
          (ensures T.truth s bc model other equation == T.truth s bc model other bounds)
