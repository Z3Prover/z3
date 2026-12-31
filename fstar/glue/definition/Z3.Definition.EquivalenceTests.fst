module Z3.Definition.EquivalenceTests

open Z3.Ast.Syntax
module X = Z3.Definition.ModelTests
module I = Z3.Definition.InstanceTests
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module Root = Z3.Document.Soundness
module Model = Z3.Definition.Model
module Scope = Z3.Ast.Scope
module E = Z3.Definition.Equivalence

let named = App X.symbol [I.argument]
let wrap (e:expr) = Quantifier Forall_k [X.domain] bool_sort (R.mk_not_expr e)
let lhs : e:expr{Scope.scoped [X.domain] e} =
  assert_norm (Scope.scoped [X.domain] (wrap named));
  wrap named
let rhs : e:expr{Scope.scoped [X.domain] e} =
  assert_norm (Scope.scoped [X.domain] (wrap I.result));
  wrap I.result

let matcher_controls () : Lemma (
  E.equivalent 3 I.definition lhs rhs /\
  E.equivalent 3 I.definition rhs lhs /\
  not (E.equivalent 2 I.definition lhs rhs) /\
  not (E.equivalent 3 I.definition lhs (wrap I.captured)) /\
  not (E.equivalent 3 I.definition (wrap (App X.other_symbol [I.argument])) rhs) /\
  not (E.equivalent 3 I.definition (wrap (App X.symbol [Var 1 bool_sort])) rhs) /\
  not (E.equivalent 3 I.definition lhs (Quantifier Exists_k [X.domain] bool_sort (R.mk_not_expr I.result))) /\
  E.equivalent 0 I.definition lhs lhs) =
  assert_norm (E.equivalent 3 I.definition lhs rhs);
  assert_norm (E.equivalent 3 I.definition rhs lhs);
  assert_norm (not (E.equivalent 2 I.definition lhs rhs));
  assert_norm (not (E.equivalent 3 I.definition lhs (wrap I.captured)));
  assert_norm (not (E.equivalent 3 I.definition (wrap (App X.other_symbol [I.argument])) rhs));
  assert_norm (not (E.equivalent 3 I.definition (wrap (App X.symbol [Var 1 bool_sort])) rhs));
  assert_norm (not (E.equivalent 3 I.definition lhs (Quantifier Exists_k [X.domain] bool_sort (R.mk_not_expr I.result))));
  assert_norm (E.equivalent 0 I.definition lhs lhs)

let semantic_control
  (rho:V.environment (TR.carrier X.uninterpreted) (S.signature X.schema) [X.domain])
  : Lemma (
    let original = TR.standard X.uninterpreted X.schema X.symbols in
    let extended = Model.override X.schema (TR.booleans X.uninterpreted)
      (SR.root_scalars X.uninterpreted) original X.inputs I.formula I.definition in
    T.evaluate_at X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
      extended [X.domain] rho lhs ==
    T.evaluate_at X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
      extended [X.domain] rho rhs) =
  let original = TR.standard X.uninterpreted X.schema X.symbols in
  let extended = Model.override X.schema (TR.booleans X.uninterpreted)
    (SR.root_scalars X.uninterpreted) original X.inputs I.formula I.definition in
  matcher_controls ();
  assert_norm (Scope.scoped [X.domain] lhs /\ Scope.scoped [X.domain] rhs);
  TR.lemma_standard_root X.uninterpreted X.schema X.symbols;
  Root.lemma_forall_model X.uninterpreted X.schema original;
  Model.lemma_definition X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs I.formula I.definition;
  Model.lemma_quantification X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs I.formula I.definition;
  E.lemma_equivalent X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    extended X.inputs I.formula X.domain I.definition [X.domain] rho 3 lhs rhs
