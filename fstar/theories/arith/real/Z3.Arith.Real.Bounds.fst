module Z3.Arith.Real.Bounds

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.Real
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module B = Z3.Bool.TruthTable
module LA = Z3.Arith.Linear.Syntax
module RL = Z3.Arith.Real.Semantics
module LIN = Z3.Arith.Real.Linear
module RO = Z3.Arith.Real.Order
module NR = Z3.Quantifier.NnfReplay

let lemma_large_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\
                    D.scoped [] b /\ check_large_equations a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  LIN.lemma_real_equation_equivalent s bc model other reals [] (T.empty_environment (S.signature s)) a b

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (equation bounds:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] equation /\
                    D.scoped [] bounds /\ check equation bounds)
          (ensures T.truth s bc model other equation == T.truth s bc model other bounds) =
  match LIN.real_equation equation, bounds with
  | Some (x, y), App f [a; b] ->
    let rho = T.empty_environment (S.signature s) in
    LIN.lemma_comparison s bc model other reals [] rho equation x y LA.Eq;
    RO.lemma_numeric_at_real s bc model other reals [] rho x;
    RO.lemma_numeric_at_real s bc model other reals [] rho y;
    RO.lemma_real_bound_implied_by_equation x y a;
    RO.lemma_real_bound_implied_by_equation x y b;
    T.lemma_nary s bc model other f [a; b] B.And;
    T.lemma_truths s bc model other [a; b];
    if T.truth s bc model other equation then (
      RO.lemma_real_implied_by_equation s bc model other reals [] rho x y a;
      RO.lemma_real_implied_by_equation s bc model other reals [] rho x y b)
    else if T.truth s bc model other bounds then (
      RO.lemma_real_bound s bc model other reals [] rho x y a
        (Some?.v (RO.real_bound x y a));
      RO.lemma_real_bound s bc model other reals [] rho x y b
        (Some?.v (RO.real_bound x y b)))
  | _ -> ()
