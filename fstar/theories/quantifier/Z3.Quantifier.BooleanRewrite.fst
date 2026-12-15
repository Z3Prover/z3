module Z3.Quantifier.BooleanRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module N = Z3.Quantifier.NnfReplay
module B = Z3.Bool.TruthTable
module L = FStar.List.Tot

let lemma_not_shape (scope:list sort) (x:expr)
  : Lemma (requires D.scoped scope x /\ get_sort x == bool_sort)
          (ensures D.scoped scope (R.mk_not_expr x) /\
                   get_sort (R.mk_not_expr x) == bool_sort /\
                   T.classify R.not_decl == T.Negation) =
  assert_norm (sort_eq bool_sort bool_sort);
  assert_norm (T.classify R.not_decl == T.Negation);
  assert (D.scoped_args scope [x]);
  assert (sorts_match [x] [bool_sort])

let lemma_binary_shape (scope:list sort) (x y:expr)
  : Lemma (requires D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures D.scoped_args scope [x; y] /\ sorts_match [x; y] [bool_sort; bool_sort] /\
                   D.scoped scope (App (R.and_decl [x; y]) [x; y]) /\
                   D.scoped scope (App (R.or_decl [x; y]) [x; y]) /\
                   T.classify (R.and_decl [x; y]) == T.Nary B.And /\
                   T.classify (R.or_decl [x; y]) == T.Nary B.Or) =
  assert_norm (sort_eq bool_sort bool_sort);
  assert_norm (R.boolean_domain [x; y] == [bool_sort; bool_sort]);
  assert_norm (T.classify (R.and_decl [x; y]) == T.Nary B.And);
  assert_norm (T.classify (R.or_decl [x; y]) == T.Nary B.Or);
  assert (sorts_match [y] [bool_sort]);
  assert (sorts_match [x; y] [bool_sort; bool_sort]);
  assert (D.scoped_args scope [y]);
  assert (D.scoped_args scope [x; y])

let lemma_combined (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (negative:bool) (x y:expr)
  : Lemma (requires D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures D.scoped scope (combined negative x y) /\
                   D.scoped scope (negated negative x) /\
                   D.scoped scope (negated negative y) /\
                   T.truth_at s bc model other scope rho (combined negative x y) ==
                     (T.truth_at s bc model other scope rho (negated negative x) &&
                      T.truth_at s bc model other scope rho (negated negative y))) =
  lemma_binary_shape scope x y;
  lemma_not_shape scope x;
  lemma_not_shape scope y;
  if negative then (
    lemma_not_shape scope (App (R.or_decl [x; y]) [x; y]);
    N.lemma_truth_or2 s bc model other scope rho (R.or_decl [x; y]) x y B.Or;
    N.lemma_truth_not s bc model other scope rho R.not_decl (App (R.or_decl [x; y]) [x; y]);
    N.lemma_truth_not s bc model other scope rho R.not_decl x;
    N.lemma_truth_not s bc model other scope rho R.not_decl y
  ) else
    N.lemma_truth_or2 s bc model other scope rho (R.and_decl [x; y]) x y B.And

let lemma_distribution (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (negative:bool) (bs:list sort) (x y:expr)
  : Lemma (requires Q.forall_model s bc other /\
                    D.scoped (L.rev bs @ []) x /\ D.scoped (L.rev bs @ []) y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort /\
                    D.scoped [] (Quantifier Forall_k bs bool_sort (combined negative x y)) /\
                    D.scoped [] (distributed negative bs x y))
          (ensures T.evaluate s bc model other
                     (Quantifier Forall_k bs bool_sort (combined negative x y)) ==
                   T.evaluate s bc model other (distributed negative bs x y)) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let scope = L.rev bs @ [] in
  let body = combined negative x y in
  let left = negated negative x in
  let right = negated negative y in
  lemma_binary_shape scope x y;
  lemma_not_shape scope x;
  lemma_not_shape scope y;
  lemma_not_shape scope (App (R.or_decl [x; y]) [x; y]);
  let pointwise (vs:V.arguments base sigma (L.rev bs))
    : Lemma
      (T.truth_at s bc model other scope (V.extend sigma [] (L.rev bs) vs rho) body ==
       (T.truth_at s bc model other scope (V.extend sigma [] (L.rev bs) vs rho) left &&
        T.truth_at s bc model other scope (V.extend sigma [] (L.rev bs) vs rho) right)) =
    lemma_combined s bc model other scope (V.extend sigma [] (L.rev bs) vs rho) negative x y in
  FStar.Classical.forall_intro pointwise;
  assert (D.scoped scope body /\ get_sort body == bool_sort /\
          D.scoped scope left /\ get_sort left == bool_sort /\
          D.scoped scope right /\ get_sort right == bool_sort);
  Q.lemma_forall_truth s bc model other [] rho bs body;
  Q.lemma_forall_truth s bc model other [] rho bs left;
  Q.lemma_forall_truth s bc model other [] rho bs right;
  let qleft = Quantifier Forall_k bs bool_sort left in
  let qright = Quantifier Forall_k bs bool_sort right in
  lemma_binary_shape [] qleft qright;
  N.lemma_truth_or2 s bc model other [] rho (R.and_decl [qleft; qright]) qleft qright B.And;
  N.lemma_same_truth s bc model other [] rho
    (Quantifier Forall_k bs bool_sort body) (distributed negative bs x y);
  N.lemma_same_at s bc model other [] rho
    (Quantifier Forall_k bs bool_sort body) (distributed negative bs x y)

let lemma_false_forall (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (p:expr)
  : Lemma (requires Q.forall_model s bc other /\ D.scoped [] p /\ get_sort p == bool_sort /\
                    D.scoped [] (Quantifier Forall_k [bool_sort] bool_sort
                      (App (R.and_decl [Var 0 bool_sort; p]) [Var 0 bool_sort; p])))
          (ensures
            (let v = Var 0 bool_sort in
             let body = App (R.and_decl [v; p]) [v; p] in
             T.evaluate s bc model other (Quantifier Forall_k [bool_sort] bool_sort body) ==
             T.evaluate s bc model other R.false_expr)) =
  let sigma = S.signature s in
  let rho = T.empty_environment sigma in
  let v = Var 0 bool_sort in
  let body = App (R.and_decl [v; p]) [v; p] in
  let values : V.arguments base sigma [bool_sort] = [T.boolean s bc false] in
  let eta = V.extend sigma [] [bool_sort] values rho in
  Q.lemma_closed_syntax [] [bool_sort] 0 0 p;
  lemma_binary_shape [bool_sort] v p;
  T.lemma_truth_boolean s bc false;
  N.lemma_truth_or2 s bc model other [bool_sort] eta (R.and_decl [v; p]) v p B.And;
  Q.lemma_forall_truth s bc model other [] rho [bool_sort] body;
  N.lemma_truth_constant s bc model other [] rho R.false_expr false;
  N.lemma_same_truth s bc model other [] rho
    (Quantifier Forall_k [bool_sort] bool_sort body) R.false_expr;
  N.lemma_same_at s bc model other [] rho
    (Quantifier Forall_k [bool_sort] bool_sort body) R.false_expr

let lemma_parts (negative:bool) (a:expr) (bs:list sort) (x y:expr)
  : Lemma (requires D.scoped [] a /\ parts negative a == Some (bs, x, y))
          (ensures a == Quantifier Forall_k bs bool_sort (combined negative x y) /\
                   D.scoped (L.rev bs @ []) x /\ D.scoped (L.rev bs @ []) y) =
  match a with
  | Quantifier Forall_k bound _ body ->
    assert (bound == bs);
    assert (D.scoped (L.rev bs @ []) body);
    if negative then (
      match body with
      | App _ [App f [left; right]] ->
        assert (D.scoped_args (L.rev bs @ []) [App f [left; right]]);
        assert (D.scoped (L.rev bs @ []) (App f [left; right]));
        assert (D.scoped_args (L.rev bs @ []) [left; right]);
        assert (D.scoped_args (L.rev bs @ []) [right])
      | _ -> ()
    ) else (
      match body with
      | App _ [left; right] ->
        assert (D.scoped_args (L.rev bs @ []) [left; right]);
        assert (D.scoped_args (L.rev bs @ []) [right])
      | _ -> ()
    )
  | _ -> ()

let lemma_directed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped [] a /\ D.scoped [] b /\ directed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if distribution false a b then (
    match parts false a with
    | Some (bs, x, y) ->
      lemma_parts false a bs x y;
      lemma_distribution s bc model other false bs x y
    | _ -> ()
  ) else if distribution true a b then (
    match parts true a with
    | Some (bs, x, y) ->
      lemma_parts true a bs x y;
      lemma_distribution s bc model other true bs x y
    | _ -> ()
  ) else
    match a with
    | Quantifier Forall_k [_] _ (App _ [_; p]) -> lemma_false_forall s bc model other p
    | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if directed a b then lemma_directed s bc model other a b
  else lemma_directed s bc model other b a
