module Z3.Proof.DistinctRootTests

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module A = Z3.Proof.Distinct
module R = Z3.Proof.Clause
module K = Z3.Proof.DistinctSoundness
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module DR = Z3.Proof.DistinctRoot

let int_sort = SortApp IntSymbol []
let x = Var 0 int_sort
let y = Var 1 int_sort
let duplicate = A.mk_distinct_expr int_sort [x; y; x]

let standard_duplicate (u:TR.uninterpreted) (sch:S.checked_schema)
                       (uf:TR.symbols u sch)
                       (rho:V.environment (TR.carrier u) (S.signature sch) [int_sort; int_sort])
  : Lemma (
      let i = TR.standard u sch (DR.standard_symbols u sch uf) in
      T.truth_at sch (TR.booleans u) (SR.root_scalars u) i [int_sort; int_sort] rho duplicate ==
      T.truth_at sch (TR.booleans u) (SR.root_scalars u) i [int_sort; int_sort] rho R.false_expr) =
  let i = TR.standard u sch (DR.standard_symbols u sch uf) in
  assert_norm (A.duplicate_rewrite duplicate R.false_expr);
  assert_norm (D.scoped [int_sort; int_sort] duplicate);
  DR.lemma_root_inhabited u sch uf;
  DR.lemma_distinct_model u sch uf;
  K.lemma_duplicate_rewrite sch (TR.booleans u) (SR.root_scalars u) i
    [int_sort; int_sort] rho duplicate R.false_expr

let standard_binary_duplicate (u:TR.uninterpreted) (sch:S.checked_schema)
                              (uf:TR.symbols u sch)
                              (rho:V.environment (TR.carrier u) (S.signature sch) [int_sort])
  : Lemma (
      let i = TR.standard u sch (DR.standard_symbols u sch uf) in
      T.truth_at sch (TR.booleans u) (SR.root_scalars u) i [int_sort] rho
        (A.mk_distinct_expr int_sort [x; x]) ==
      T.truth_at sch (TR.booleans u) (SR.root_scalars u) i [int_sort] rho R.false_expr) =
  let i = TR.standard u sch (DR.standard_symbols u sch uf) in
  let binary_duplicate = A.mk_distinct_expr int_sort [x; x] in
  assert_norm (A.duplicate_rewrite binary_duplicate R.false_expr);
  assert_norm (D.scoped [int_sort] binary_duplicate);
  DR.lemma_root_inhabited u sch uf;
  DR.lemma_distinct_model u sch uf;
  K.lemma_duplicate_rewrite sch (TR.booleans u) (SR.root_scalars u) i
    [int_sort] rho binary_duplicate R.false_expr

let lookalike_stays_free (u:TR.uninterpreted) (sch:S.checked_schema)
                         (uf:TR.symbols u sch)
                         (xs:TR.targuments u sch (A.distinct_decl int_sort 2).domain)
  : Lemma (
      let f = { A.distinct_decl int_sort 2 with int_params = [1] } in
      (DR.standard_symbols u sch uf).TR.apply f xs == uf.TR.apply f xs) =
  let f = { A.distinct_decl int_sort 2 with int_params = [1] } in
  assert_norm (not (A.distinct_declaration f));
  DR.lemma_preserves_other u sch uf f xs
