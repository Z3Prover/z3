module Z3.Definition.InstanceTests

open Z3.Ast.Syntax
module X = Z3.Definition.ModelTests
module D = Z3.Definition.Syntax
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module Root = Z3.Document.Soundness
module Pair = Z3.Definition.Pair
module Model = Z3.Definition.Model
module Instance = Z3.Definition.Instance
module Sub = Z3.Ast.Substitution
module Scope = Z3.Ast.Scope
module Dependent = Z3.Quantifier.DependentSkolem

let body = Quantifier Exists_k [X.domain] bool_sort
  (R.mk_eq_expr (Var 1 X.domain) (Var 0 X.domain))
let raw : D.definition = { D.symbol = X.symbol; variables = [0]; body = body }
let formula =
  let name = App X.symbol [Var 0 X.domain] in
  let left = [R.mk_not_expr name; body] in
  let right = [name; R.mk_not_expr body] in
  let args = [
    Quantifier Forall_k [X.domain] bool_sort (App (R.or_decl left) left);
    Quantifier Forall_k [X.domain] bool_sort (App (R.or_decl right) right)
  ] in
  App (R.and_decl args) args
let definition : Model.definition X.schema X.inputs formula =
  assert_norm (Dependent.function_safe X.schema X.symbol);
  assert_norm (D.make_definition [X.domain] (App X.symbol [Var 0 X.domain]) body == Some raw);
  assert_norm (D.fresh [raw] body /\ D.fresh_args [raw] X.inputs);
  assert_norm (Scope.scoped [] formula);
  let paired = Pair.pair X.domain raw in
  assert (paired == formula);
  let accepted = Pair.valid X.schema X.inputs formula raw in
  assert (accepted);
  raw

let argument = Var 1 X.domain
let application : e:expr{Scope.scoped [X.domain; X.domain] e} =
  assert_norm (Scope.scoped [X.domain; X.domain] (App X.symbol [argument]));
  App X.symbol [argument]
let result : e:expr{Scope.scoped [X.domain; X.domain] e} =
  assert_norm (Scope.scoped [X.domain; X.domain]
    (Quantifier Exists_k [X.domain] bool_sort
      (R.mk_eq_expr (Var 2 X.domain) (Var 0 X.domain))));
  Quantifier Exists_k [X.domain] bool_sort
    (R.mk_eq_expr (Var 2 X.domain) (Var 0 X.domain))
let captured = Quantifier Exists_k [X.domain] bool_sort
  (R.mk_eq_expr (Var 1 X.domain) (Var 0 X.domain))

let instance_controls
  (rho:V.environment (TR.carrier X.uninterpreted) (S.signature X.schema) [X.domain; X.domain])
  : Lemma (
    let original = TR.standard X.uninterpreted X.schema X.symbols in
    let extended = Model.override X.schema (TR.booleans X.uninterpreted)
      (SR.root_scalars X.uninterpreted) original X.inputs formula definition in
    Sub.substitute [argument] body == Some result /\
    Sub.substitute [argument] body <> Some captured /\
    T.evaluate_at X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
      extended [X.domain; X.domain] rho application ==
    T.evaluate_at X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
      extended [X.domain; X.domain] rho result) =
  let original = TR.standard X.uninterpreted X.schema X.symbols in
  let extended = Model.override X.schema (TR.booleans X.uninterpreted)
    (SR.root_scalars X.uninterpreted) original X.inputs formula definition in
  assert_norm (Sub.substitute [argument] body == Some result);
  assert_norm (Sub.substitute [argument] body <> Some captured);
  assert_norm (Scope.scoped [X.domain; X.domain] argument);
  TR.lemma_standard_root X.uninterpreted X.schema X.symbols;
  Root.lemma_forall_model X.uninterpreted X.schema original;
  Model.lemma_definition X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs formula definition;
  Model.lemma_quantification X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs formula definition;
  Instance.lemma_instance X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    extended X.inputs formula X.domain definition [X.domain; X.domain] rho argument result
