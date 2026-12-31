module Z3.Definition.NnfDocumentTests

open Z3.Ast.Syntax
module X = Z3.Definition.ModelTests
module CT = Z3.Definition.ContextEquivalenceTests
module NT = Z3.Definition.NnfTests
module R = Z3.Proof.Clause
module P = Z3.Document.Syntax
module U = Z3.Proof.Syntax
module N = Z3.Definition.NnfDocument

let accepted = NT.entry "nnf-pos"
let rejected = { NT.entry "nnf-neg" with P.premise_ids = [0] }
let asserted : P.entry = { P.rule = U.Asserted; formula = R.false_expr; premise_ids = [] }

let collection_controls () : Lemma (
  N.collect X.schema X.inputs [CT.item] [accepted; rejected; asserted] ==
    ([R.mk_eq_expr NT.lhs NT.rhs], [{ accepted with P.rule = U.Asserted }; rejected; asserted]) /\
  N.collect X.schema X.inputs [] [accepted; asserted] == ([], [accepted; asserted]) /\
  N.collect X.schema X.inputs [CT.item] [NT.eq_entry; accepted] ==
    ([R.mk_eq_expr NT.lhs NT.rhs; R.mk_eq_expr NT.lhs NT.rhs],
     [{ NT.eq_entry with P.rule = U.Asserted }; { accepted with P.rule = U.Asserted }])) =
  assert_norm (N.collect X.schema X.inputs [CT.item] [accepted; rejected; asserted] ==
    ([R.mk_eq_expr NT.lhs NT.rhs], [{ accepted with P.rule = U.Asserted }; rejected; asserted]));
  assert_norm (N.collect X.schema X.inputs [] [accepted; asserted] == ([], [accepted; asserted]));
  assert_norm (N.collect X.schema X.inputs [CT.item] [NT.eq_entry; accepted] ==
    ([R.mk_eq_expr NT.lhs NT.rhs; R.mk_eq_expr NT.lhs NT.rhs],
     [{ NT.eq_entry with P.rule = U.Asserted }; { accepted with P.rule = U.Asserted }]))
