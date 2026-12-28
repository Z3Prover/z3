module Z3.Quantifier.DerRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module SB = Z3.Ast.Substitution
module Binding = Z3.Semantics.Binding
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module N = Z3.Quantifier.NnfReplay
module B = Z3.Bool.TruthTable
module L = FStar.List.Tot
module Shape = Z3.Quantifier.BooleanRewrite

let lemma_equality_shape (scope:list sort) (t:sort) (x y:expr)
  : Lemma (requires D.scoped scope x /\ D.scoped scope y /\ get_sort x == t /\ get_sort y == t)
          (ensures D.scoped scope (R.mk_eq_expr x y) /\ get_sort (R.mk_eq_expr x y) == bool_sort) =
  V.lemma_sort_eq t t;
  assert (sorts_match [y] [t]);
  assert (sorts_match [x; y] [t; t]);
  assert (D.scoped_args scope [y]);
  assert (D.scoped_args scope [x; y])

let lemma_closed_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (eta:V.environment base (S.signature s) scope) (term:expr)
  : Lemma (requires D.scoped [] term)
          (ensures D.scoped scope term /\
                   T.evaluate_at s bc model other scope eta term == T.evaluate s bc model other term) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  Q.lemma_closed_values sigma (T.interpretation s bc model other) rho [term];
  assert (L.mem term [term])

let lemma_replaced (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (ss:list sort) (args:list expr) (p b:expr)
                   (values:V.arguments base (S.signature s) ss)
  : Lemma
      (requires D.scoped_args [] args /\ sorts_match args ss /\
                D.scoped ss p /\ get_sort p == bool_sort /\
                SB.substitute args p == Some b /\
                values == V.evaluate_args (S.signature s) (T.interpretation s bc model other)
                  [] (T.empty_environment (S.signature s)) args ss)
      (ensures D.scoped [] b /\ get_sort b == bool_sort /\
        T.truth_at s bc model other ss
          (V.extend (S.signature s) [] ss values (T.empty_environment (S.signature s))) p ==
        T.truth s bc model other b) =
  Binding.lemma_substitute (S.signature s) (T.interpretation s bc model other)
    [] (T.empty_environment (S.signature s)) args ss p b

let lemma_single_point (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (kind:quantifier_kind) (t:sort) (term p b:expr)
                       (values:V.arguments base (S.signature s) [t])
  : Lemma
      (requires (kind == Exists_k \/ kind == Forall_k) /\
                D.scoped [] term /\ get_sort term == t /\
                D.scoped [t] p /\ get_sort p == bool_sort /\ SB.substitute [term] p == Some b)
      (ensures
        (let rho = T.empty_environment (S.signature s) in
         let eta = V.extend (S.signature s) [] [t] values rho in
         let equality = R.mk_eq_expr (Var 0 t) term in
         T.truth_at s bc model other [t] eta (single_body kind t term p) ==
           (if kind = Exists_k then
              T.truth_at s bc model other [t] eta equality && T.truth s bc model other b
            else not (T.truth_at s bc model other [t] eta equality) || T.truth s bc model other b)))
    =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let eta = V.extend sigma [] [t] values rho in
  let equality = R.mk_eq_expr (Var 0 t) term in
  Q.lemma_closed_values sigma (T.interpretation s bc model other) rho [term];
  Q.lemma_closed_syntax [] [t] 0 0 term;
  lemma_closed_at s bc model other [t] eta term;
  lemma_equality_shape [t] t (Var 0 t) term;
  Shape.lemma_binary_shape [t] equality p;
  Shape.lemma_not_shape [t] equality;
  Shape.lemma_binary_shape [t] (R.mk_not_expr equality) p;
  T.lemma_equality_at s bc model other [t] eta (Var 0 t) term;
  if T.truth_at s bc model other [t] eta equality then (
    match values with
    | [value] ->
      assert (eta 0 == value);
      assert (T.evaluate_at s bc model other [t] eta (Var 0 t) == value);
      V.lemma_sort_eq (get_sort term) t;
      assert (V.evaluate_args sigma (T.interpretation s bc model other) [] rho [term] [t] ==
                [T.evaluate s bc model other term]);
      assert (values == V.evaluate_args sigma (T.interpretation s bc model other) [] rho [term] [t]);
      lemma_replaced s bc model other [t] [term] p b values
    | _ -> ()
  );
  if kind = Exists_k then
    N.lemma_truth_or2 s bc model other [t] eta (R.and_decl [equality; p]) equality p B.And
  else (
    let inequality = R.mk_not_expr equality in
    N.lemma_truth_not s bc model other [t] eta R.not_decl equality;
    N.lemma_truth_or2 s bc model other [t] eta (R.or_decl [inequality; p]) inequality p B.Or
  )

let lemma_single (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (kind:quantifier_kind) (t:sort) (term p b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (kind == Exists_k \/ kind == Forall_k) /\
                    D.scoped [] term /\ get_sort term == t /\
                    D.scoped [t] p /\ get_sort p == bool_sort /\ SB.substitute [term] p == Some b /\
                    D.scoped [] (single kind t term p) /\ D.scoped [] b)
          (ensures T.evaluate s bc model other (single kind t term p) ==
                   T.evaluate s bc model other b) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let body = single_body kind t term p in
  let equality = R.mk_eq_expr (Var 0 t) term in
  V.lemma_sort_eq t t;
  assert (sorts_match [term] [t]);
  let values = V.evaluate_args sigma (T.interpretation s bc model other) [] rho [term] [t] in
  let eta = V.extend sigma [] [t] values rho in
  Q.lemma_closed_values sigma (T.interpretation s bc model other) rho [term];
  Q.lemma_closed_syntax [] [t] 0 0 term;
  lemma_equality_shape [t] t (Var 0 t) term;
  Shape.lemma_binary_shape [t] equality p;
  Shape.lemma_not_shape [t] equality;
  Shape.lemma_binary_shape [t] (R.mk_not_expr equality) p;
  lemma_replaced s bc model other [t] [term] p b values;
  let pointwise (vs:V.arguments base sigma [t])
    : Lemma
      (let env = V.extend sigma [] [t] vs rho in
       T.truth_at s bc model other [t] env body ==
         (if kind = Exists_k then
            T.truth_at s bc model other [t] env equality && T.truth s bc model other b
          else not (T.truth_at s bc model other [t] env equality) || T.truth s bc model other b)) =
    lemma_single_point s bc model other kind t term p b vs in
  FStar.Classical.forall_intro pointwise;
  pointwise values;
  T.lemma_equality_at s bc model other [t] eta (Var 0 t) term;
  lemma_closed_at s bc model other [t] eta term;
  V.lemma_sort_eq (get_sort term) t;
  assert (values == [T.evaluate s bc model other term]);
  assert (T.evaluate_at s bc model other [t] eta (Var 0 t) == T.evaluate s bc model other term);
  assert (T.truth_at s bc model other [t] eta equality);
  if kind = Exists_k then N.lemma_exists_truth s bc model other [] rho [t] body
  else Q.lemma_forall_truth s bc model other [] rho [t] body;
  N.lemma_same_truth s bc model other [] rho (single kind t term p) b;
  N.lemma_same_at s bc model other [] rho (single kind t term p) b

let lemma_dependent_point (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (t u:sort) (f:func_decl) (term p b:expr)
                          (values:V.arguments base (S.signature s) [t; u])
  : Lemma
      (requires f.domain == [t] /\ f.range == u /\ D.scoped [] term /\ get_sort term == t /\
                D.scoped [t; u] p /\ get_sort p == bool_sort /\
                SB.substitute [term; App f [term]] p == Some b)
      (ensures
        (let rho = T.empty_environment (S.signature s) in
         let eta = V.extend (S.signature s) [] [t; u] values rho in
         let first = R.mk_eq_expr (Var 1 u) (App f [Var 0 t]) in
         let second = R.mk_eq_expr (Var 0 t) term in
         T.truth_at s bc model other [t; u] eta (dependent_body t u f term p) ==
           (T.truth_at s bc model other [t; u] eta first &&
            T.truth_at s bc model other [t; u] eta second && T.truth s bc model other b))) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let eta = V.extend sigma [] [t; u] values rho in
  let first = R.mk_eq_expr (Var 1 u) (App f [Var 0 t]) in
  let second = R.mk_eq_expr (Var 0 t) term in
  Q.lemma_closed_values sigma (T.interpretation s bc model other) rho [term];
  Q.lemma_closed_syntax [] [t; u] 0 0 term;
  lemma_closed_at s bc model other [t; u] eta term;
  V.lemma_sort_eq t t;
  assert (sorts_match [Var 0 t] [t]);
  assert (D.scoped [t; u] (Var 0 t));
  assert (D.scoped_args [t; u] [Var 0 t]);
  assert (D.scoped [t; u] (App f [Var 0 t]));
  lemma_equality_shape [t; u] t (Var 0 t) term;
  lemma_equality_shape [t; u] u (Var 1 u) (App f [Var 0 t]);
  Shape.lemma_binary_shape [t; u] second p;
  assert_norm (R.boolean_domain [first; second; p] == [bool_sort; bool_sort; bool_sort]);
  assert_norm (T.classify (R.and_decl [first; second; p]) == T.Nary B.And);
  assert (D.scoped_args [t; u] [first; second; p]);
  assert (sorts_match [first; second; p] [bool_sort; bool_sort; bool_sort]);
  T.lemma_equality_at s bc model other [t; u] eta (Var 0 t) term;
  T.lemma_equality_at s bc model other [t; u] eta (Var 1 u) (App f [Var 0 t]);
  if T.truth_at s bc model other [t; u] eta first &&
     T.truth_at s bc model other [t; u] eta second then (
    match values with
    | [_; _] ->
      assert (V.evaluate_args sigma (T.interpretation s bc model other) [t; u] eta [Var 0 t] [t] ==
              V.evaluate_args sigma (T.interpretation s bc model other) [] rho [term] [t]);
      assert (T.evaluate_at s bc model other [t; u] eta (App f [Var 0 t]) ==
              T.evaluate s bc model other (App f [term]));
      assert (values == V.evaluate_args sigma (T.interpretation s bc model other)
                [] rho [term; App f [term]] [t; u]);
      lemma_replaced s bc model other [t; u] [term; App f [term]] p b values
    | _ -> ()
  );
  N.lemma_truth_nary s bc model other [t; u] eta
    (R.and_decl [first; second; p]) [first; second; p] B.And;
  assert_norm (L.map B.Atom [first; second; p] == B.Atom first :: L.map B.Atom [second; p]);
  N.lemma_pair (T.truth_at s bc model other [t; u] eta) B.And second p

let lemma_dependent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (t u:sort) (f:func_decl) (term p b:expr)
  : Lemma
      (requires E.exists_model s bc other /\ f.domain == [t] /\ f.range == u /\
                D.scoped [] term /\ get_sort term == t /\
                D.scoped [t; u] p /\ get_sort p == bool_sort /\
                SB.substitute [term; App f [term]] p == Some b /\
                D.scoped [] (dependent t u f term p) /\ D.scoped [] b)
      (ensures T.evaluate s bc model other (dependent t u f term p) ==
               T.evaluate s bc model other b) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let body = dependent_body t u f term p in
  let first = R.mk_eq_expr (Var 1 u) (App f [Var 0 t]) in
  let second = R.mk_eq_expr (Var 0 t) term in
  let args = [term; App f [term]] in
  V.lemma_sort_eq t t;
  V.lemma_sort_eq u u;
  assert (sorts_match [term] [t]);
  assert (D.scoped_args [] [term]);
  assert (D.scoped [] (App f [term]));
  assert (sorts_match [App f [term]] [u]);
  assert (sorts_match args [t; u]);
  assert (D.scoped_args [] args);
  let values = V.evaluate_args sigma (T.interpretation s bc model other) [] rho args [t; u] in
  let eta = V.extend sigma [] [t; u] values rho in
  Q.lemma_closed_values sigma (T.interpretation s bc model other) rho [term];
  Q.lemma_closed_syntax [] [t; u] 0 0 term;
  lemma_closed_at s bc model other [t; u] eta term;
  V.lemma_sort_eq t t;
  V.lemma_sort_eq u u;
  assert (sorts_match [Var 0 t] [t]);
  assert (D.scoped [t; u] (Var 0 t));
  assert (D.scoped_args [t; u] [Var 0 t]);
  assert (D.scoped [t; u] (App f [Var 0 t]));
  lemma_equality_shape [t; u] t (Var 0 t) term;
  lemma_equality_shape [t; u] u (Var 1 u) (App f [Var 0 t]);
  Shape.lemma_binary_shape [t; u] second p;
  assert_norm (R.boolean_domain [first; second; p] == [bool_sort; bool_sort; bool_sort]);
  assert (D.scoped_args [t; u] [first; second; p]);
  assert (sorts_match [first; second; p] [bool_sort; bool_sort; bool_sort]);
  lemma_replaced s bc model other [t; u] args p b values;
  let pointwise (vs:V.arguments base sigma [t; u])
    : Lemma
      (let env = V.extend sigma [] [t; u] vs rho in
       T.truth_at s bc model other [t; u] env body ==
         (T.truth_at s bc model other [t; u] env first &&
          T.truth_at s bc model other [t; u] env second && T.truth s bc model other b)) =
    lemma_dependent_point s bc model other t u f term p b vs in
  FStar.Classical.forall_intro pointwise;
  pointwise values;
  assert (V.evaluate_args sigma (T.interpretation s bc model other) [t; u] eta [Var 0 t] [t] ==
          V.evaluate_args sigma (T.interpretation s bc model other) [] rho [term] [t]);
  assert (T.evaluate_at s bc model other [t; u] eta (App f [Var 0 t]) ==
          T.evaluate s bc model other (App f [term]));
  T.lemma_equality_at s bc model other [t; u] eta (Var 1 u) (App f [Var 0 t]);
  T.lemma_equality_at s bc model other [t; u] eta (Var 0 t) term;
  assert (T.truth_at s bc model other [t; u] eta first &&
          T.truth_at s bc model other [t; u] eta second);
  assert (T.truth_at s bc model other [t; u] eta body == T.truth s bc model other b);
  assert_norm (L.rev [u; t] == [t; u]);
  assert_norm (L.rev [u; t] @ [] == [t; u]);
  N.lemma_exists_truth s bc model other [] rho [u; t] body;
  N.lemma_same_truth s bc model other [] rho (dependent t u f term p) b;
  N.lemma_same_at s bc model other [] rho (dependent t u f term p) b

let lemma_single_scope (a:expr) (kind:quantifier_kind) (t:sort) (term p:expr)
  : Lemma (requires D.scoped [] a /\ single_parts a == Some (kind, t, term, p))
          (ensures D.scoped [t] p) =
  match a with
  | Quantifier _ bound _ (App f [definition; predicate]) ->
    assert (bound == [t]);
    assert_norm (L.rev [t] @ [] == [t]);
    assert (D.scoped [t] (App f [definition; predicate]));
    assert (D.scoped_args [t] [definition; predicate]);
    assert (D.scoped_args [t] [predicate])
  | _ -> ()

let lemma_dependent_scope (a:expr) (t u:sort) (f:func_decl) (term p:expr)
  : Lemma (requires D.scoped [] a /\ dependent_parts a == Some (t, u, f, term, p))
          (ensures D.scoped [t; u] p) =
  match a with
  | Quantifier _ bound _ (App g [first; second; predicate]) ->
    assert (bound == [u; t]);
    assert_norm (L.rev [u; t] @ [] == [t; u]);
    assert (D.scoped [t; u] (App g [first; second; predicate]));
    assert (D.scoped_args [t; u] [first; second; predicate]);
    assert (D.scoped_args [t; u] [second; predicate]);
    assert (D.scoped_args [t; u] [predicate])
  | _ -> ()

let lemma_directed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped [] a /\ D.scoped [] b /\ directed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if single_check a b then (
    match single_parts a with
    | Some (kind, t, term, p) ->
      lemma_single_scope a kind t term p;
      lemma_single s bc model other kind t term p b
    | None -> ()
  ) else
    match dependent_parts a with
    | Some (t, u, f, term, p) ->
      lemma_dependent_scope a t u f term p;
      lemma_dependent s bc model other t u f term p b
    | None -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if directed a b then lemma_directed s bc model other a b
  else lemma_directed s bc model other b a
