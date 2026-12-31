module Z3.Arith.Real.Bounds

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module RL = Z3.Arith.Real.Semantics
module B = Z3.Bool.TruthTable
module LIN = Z3.Arith.Real.Linear
module RO = Z3.Arith.Real.Order
module NR = Z3.Quantifier.NnfReplay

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
