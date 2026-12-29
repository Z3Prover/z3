module Z3.Array.Law.ReadAfterWriteSameIndex

open Z3.Ast.Syntax
module A = Z3.Array.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

private let lemma_read_at_written_key (#index #element #array:Type0)
    (alg:A.algebra index element array) (a:array) (i:index) (v:element)
  : Lemma (alg.read (alg.write a i v) i == v) =
  assert (FStar.IndefiniteDescription.strong_excluded_middle (i == i))

let lemma_array_read_after_write_same_index
    (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (m:A.family base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (index:sort) (element:sort{m.supports index element})
    (a:expr{D.scoped scope a /\ get_sort a == ArraySort [index] element})
    (i:expr{D.scoped scope i /\ get_sort i == index})
    (v:expr{D.scoped scope v /\ get_sort v == element})
  : Lemma (requires A.model s bc core other m)
          (ensures T.truth_at s bc core other scope rho
                     (R.mk_eq_expr v (App (A.select_decl index element)
                       [App (A.store_decl index element) [a; i; v]; i]))) =
  let stored = App (A.store_decl index element) [a; i; v] in
  let selected = App (A.select_decl index element) [stored; i] in
  A.lemma_scope_store scope index element a i v;
  A.lemma_scope_select scope index element stored i;
  A.lemma_store s bc core other m scope rho index element a i v;
  A.lemma_select s bc core other m scope rho index element stored i;
  lemma_read_at_written_key (m.arrays index element)
    (T.evaluate_at s bc core other scope rho a)
    (T.evaluate_at s bc core other scope rho i)
    (T.evaluate_at s bc core other scope rho v);
  T.lemma_equality_at s bc core other scope rho v selected
