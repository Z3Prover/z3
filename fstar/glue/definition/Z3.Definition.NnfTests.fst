module Z3.Definition.NnfTests

open Z3.Ast.Syntax
module X = Z3.Definition.ModelTests
module I = Z3.Definition.InstanceTests
module ET = Z3.Definition.EquivalenceTests
module CT = Z3.Definition.ContextEquivalenceTests
module R = Z3.Proof.Clause
module O = Z3.Proof.Observation.Syntax
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module Root = Z3.Document.Soundness
module Model = Z3.Definition.Model
module Context = Z3.Definition.Context
module P = Z3.Document.Syntax
module U = Z3.Proof.Syntax
module N = Z3.Definition.Nnf

let lhs = Quantifier Forall_k [X.domain] bool_sort ET.lhs
let rhs = Quantifier Forall_k [X.domain] bool_sort ET.rhs
let captured = Quantifier Forall_k [X.domain] bool_sort (ET.wrap I.captured)
let certificate (name:string) : U.binder_certificate = {
  U.binder_entries = [
    { U.binder_name = name; binder_formula = O.mk_oeq_expr lhs rhs;
      binder_premises = []; binder_sorts = None }
  ];
  binder_root = 0;
}
let entry (name:string) : P.entry = {
  P.rule = U.QuantifierIntroduction (certificate name);
  formula = O.mk_oeq_expr lhs rhs;
  premise_ids = [];
}
let eq_entry : P.entry = { entry "nnf-neg" with P.formula = R.mk_eq_expr lhs rhs }
let rec repeat (n:nat) : Tot (list (Context.item X.schema X.inputs)) (decreases n) =
  if n = 0 then [] else CT.item :: repeat (n - 1)
let rec oversized (n:nat) : Tot expr (decreases n) =
  if n = 0 then R.true_expr
  else let e = oversized (n - 1) in R.mk_eq_expr e e

let candidate_controls () : Lemma (
  N.candidate X.schema X.inputs [CT.item] (entry "nnf-pos") == Some (U.Observational lhs rhs) /\
  N.candidate X.schema X.inputs [CT.item] eq_entry == Some (U.Equal lhs rhs) /\
  N.candidate X.schema X.inputs [] (entry "nnf-pos") == None /\
  N.candidate X.schema X.inputs [CT.item] (entry "quant-intro") == None /\
  N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.premise_ids = [0] } == None /\
  N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = O.mk_oeq_expr lhs captured } == None /\
  N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = O.mk_oeq_expr ET.lhs ET.rhs } == None /\
  N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = oversized 10 } == None /\
  N.candidate X.schema X.inputs (repeat 17) (entry "nnf-pos") == None) =
  assert_norm (N.candidate X.schema X.inputs [CT.item] (entry "nnf-pos") == Some (U.Observational lhs rhs));
  assert_norm (N.candidate X.schema X.inputs [CT.item] eq_entry == Some (U.Equal lhs rhs));
  assert_norm (N.candidate X.schema X.inputs [] (entry "nnf-pos") == None);
  assert_norm (N.candidate X.schema X.inputs [CT.item] (entry "quant-intro") == None);
  assert_norm (N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.premise_ids = [0] } == None);
  assert_norm (N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = O.mk_oeq_expr lhs captured } == None);
  assert_norm (N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = O.mk_oeq_expr ET.lhs ET.rhs } == None);
  assert_norm (N.candidate X.schema X.inputs [CT.item] { entry "nnf-pos" with P.formula = oversized 10 } == None);
  assert_norm (N.candidate X.schema X.inputs (repeat 17) (entry "nnf-pos") == None)

let semantic_control () : Lemma (
  let original = TR.standard X.uninterpreted X.schema X.symbols in
  let extended = Model.override X.schema (TR.booleans X.uninterpreted)
    (SR.root_scalars X.uninterpreted) original X.inputs I.formula I.definition in
  T.truth X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    extended (R.mk_eq_expr lhs rhs)) =
  let original = TR.standard X.uninterpreted X.schema X.symbols in
  let extended = Model.override X.schema (TR.booleans X.uninterpreted)
    (SR.root_scalars X.uninterpreted) original X.inputs I.formula I.definition in
  candidate_controls ();
  TR.lemma_standard_root X.uninterpreted X.schema X.symbols;
  Root.lemma_forall_model X.uninterpreted X.schema original;
  Model.lemma_definition X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs I.formula I.definition;
  Model.lemma_quantification X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    original X.inputs I.formula I.definition;
  N.lemma_candidate X.schema (TR.booleans X.uninterpreted) (SR.root_scalars X.uninterpreted)
    extended X.inputs [CT.item] (entry "nnf-pos") (U.Observational lhs rhs)
