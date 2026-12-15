module Z3.Proof.DistinctRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.List.Tot
module A = Z3.Proof.Distinct
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module L = FStar.List.Tot
module I = Z3.Arith.Integer.Semantics
module B = Z3.Bool.Semantics
module TT = Z3.Bool.TruthTable
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module K = Z3.Proof.DistinctSoundness

private let lemma_literal (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (v:bool)
  : Lemma (T.truth s bc core other (if v then R.true_expr else R.false_expr) == v) =
  let e = if v then R.true_expr else R.false_expr in
  match e with
  | App f args ->
    T.lemma_evaluate_core s bc core other f args;
    T.lemma_truth_boolean s bc v
  | _ -> ()

private let rec lemma_boolean_domain (args:list expr)
  : Lemma (T.boolean_sorts (R.boolean_domain args))
          (decreases args) =
  match args with [] -> () | _ :: rest -> lemma_boolean_domain rest

private let rec lemma_append (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (xs ys:list expr)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
      sorts_match xs (R.boolean_domain xs) /\ sorts_match ys (R.boolean_domain ys))
    (ensures D.scoped_args [] (xs @ ys) /\
      sorts_match (xs @ ys) (R.boolean_domain (xs @ ys)) /\
      T.truths s bc core other (xs @ ys) ==
        (T.truths s bc core other xs && T.truths s bc core other ys))
    (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_append s bc core other rest ys

private let lemma_pair_scope (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b)
    (ensures D.scoped [] (R.mk_eq_expr a b) /\
      D.scoped [] (R.mk_not_expr (R.mk_eq_expr a b))) =
  V.lemma_sort_eq (get_sort b) (get_sort a);
  V.lemma_sort_eq (get_sort a) (get_sort a);
  assert (sorts_match [b] [get_sort a]);
  assert (sorts_match [a; b] [get_sort a; get_sort a]);
  assert (D.scoped_args [] [b]);
  assert (D.scoped_args [] [a; b]);
  assert (D.scoped [] (R.mk_eq_expr a b));
  assert (get_sort (R.mk_eq_expr a b) == bool_sort);
  assert (sorts_match [R.mk_eq_expr a b] [bool_sort]);
  assert (D.scoped_args [] [R.mk_eq_expr a b])

private let rec lemma_from (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a:expr) (args:list expr)
  : Lemma (requires D.scoped [] a /\ D.scoped_args [] args /\
      L.for_all (at_sort (get_sort a)) args)
    (ensures D.scoped_args [] (A.disequalities_from a args) /\
      sorts_match (A.disequalities_from a args)
        (R.boolean_domain (A.disequalities_from a args)) /\
      T.truths s bc core other (A.disequalities_from a args) ==
        K.distinct_from_at s bc core other []
          (T.empty_environment (S.signature s)) a args)
    (decreases args) =
  match args with
  | [] -> K.lemma_from_nil s bc core other [] (T.empty_environment (S.signature s)) a
  | b :: rest ->
    lemma_pair_scope a b;
    T.lemma_equality s bc core other a b;
    T.lemma_equal_tree core.T.reflection (T.evaluate s bc core other a)
      (T.evaluate s bc core other b);
    T.lemma_negation s bc core other R.not_decl (R.mk_eq_expr a b);
    K.lemma_from_cons s bc core other [] (T.empty_environment (S.signature s)) a b rest;
    lemma_from s bc core other a rest

private let lemma_uniform_tail (a:expr) (args:list expr)
  : Lemma (requires L.for_all (at_sort (get_sort a)) args)
          (ensures uniform args)
  =
  match args with
  | [] -> ()
  | b :: rest ->
    assert (get_sort b == get_sort a);
    assert (L.for_all (at_sort (get_sort a)) rest);
    assert (L.for_all (at_sort (get_sort b)) rest)

private let rec lemma_pairs (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (args:list expr)
  : Lemma (requires D.scoped_args [] args /\ uniform args)
    (ensures D.scoped_args [] (A.disequalities args) /\
      sorts_match (A.disequalities args) (R.boolean_domain (A.disequalities args)) /\
      T.truths s bc core other (A.disequalities args) ==
        K.distinct_values_at s bc core other []
          (T.empty_environment (S.signature s)) args)
    (decreases args) =
  match args with
  | [] -> K.lemma_values_nil s bc core other [] (T.empty_environment (S.signature s))
  | a :: rest ->
    lemma_uniform_tail a rest;
    lemma_from s bc core other a rest;
    lemma_pairs s bc core other rest;
    lemma_append s bc core other (A.disequalities_from a rest) (A.disequalities rest);
    K.lemma_values_cons s bc core other [] (T.empty_environment (S.signature s)) a rest

private let lemma_expansion (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (args:list expr)
  : Lemma (requires D.scoped_args [] args /\ uniform args)
    (ensures D.scoped [] (A.expanded args) /\
      T.truth s bc core other (A.expanded args) ==
        K.distinct_values_at s bc core other []
          (T.empty_environment (S.signature s)) args) =
  lemma_pairs s bc core other args;
  match args with
  | [] | [_] -> lemma_literal s bc core other true
  | [a; b] ->
    let atom = R.mk_not_expr (R.mk_eq_expr a b) in
    assert_norm (A.disequalities [a; b] == [atom]);
    assert_norm (A.expanded [a; b] == atom);
    assert (A.disequalities args == [atom]);
    assert (T.truths s bc core other [] == true);
    assert (T.truths s bc core other [atom] == T.truth s bc core other atom)
  | _ ->
    let pairs = A.disequalities args in
    lemma_boolean_domain pairs;
    T.lemma_nary s bc core other (R.and_decl pairs) pairs TT.And;
    T.lemma_truths s bc core other pairs

let lemma_integer (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (e:expr) (n:int)
  : Lemma (requires integer e == Some n)
    (ensures D.scoped [] e /\ get_sort e == SortApp IntSymbol [] /\
      T.evaluate s bc core other e == I.value s core.T.integers n) =
  match e with
  | App f [] ->
    assert (I.classify f == I.Numeral n);
    T.lemma_evaluate_nonconstructor_at s bc core other []
      (T.empty_environment (S.signature s)) f []
  | _ -> ()

let lemma_integer_equality #base s bc core other a b n m =
  lemma_integer s bc core other a n;
  lemma_integer s bc core other b m;
  I.lemma_number s core.T.integers n;
  I.lemma_number s core.T.integers m;
  T.lemma_equality s bc core other a b;
  T.lemma_boolean_iff (T.truth s bc core other (R.mk_eq_expr a b)) (n = m)

private let rec lemma_integer_from (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a:expr) (n:int)
    (args:list expr) (ns:list int)
  : Lemma (requires integer a == Some n /\ integers args == Some ns)
    (ensures D.scoped [] a /\ D.scoped_args [] args /\
      K.distinct_from_at s bc core other []
        (T.empty_environment (S.signature s)) a args == B.all_distinct_from n ns)
    (decreases args) =
  lemma_integer s bc core other a n;
  match args, ns with
  | [], [] ->
    K.lemma_from_nil s bc core other [] (T.empty_environment (S.signature s)) a
  | b :: rest, m :: tail ->
    lemma_integer s bc core other b m;
    lemma_integer_from s bc core other a n rest tail;
    I.lemma_number s core.T.integers n;
    I.lemma_number s core.T.integers m;
    T.lemma_equal_tree core.T.reflection (T.evaluate s bc core other a)
      (T.evaluate s bc core other b);
    K.lemma_from_cons s bc core other [] (T.empty_environment (S.signature s)) a b rest
  | _, _ -> ()

private let rec lemma_integers (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (args:list expr) (ns:list int)
  : Lemma (requires integers args == Some ns)
    (ensures D.scoped_args [] args /\
      K.distinct_values_at s bc core other []
        (T.empty_environment (S.signature s)) args == B.all_distinct ns)
    (decreases args) =
  match args, ns with
  | [], [] -> K.lemma_values_nil s bc core other [] (T.empty_environment (S.signature s))
  | a :: rest, n :: tail ->
    lemma_integer_from s bc core other a n rest tail;
    lemma_integers s bc core other rest tail;
    K.lemma_values_cons s bc core other [] (T.empty_environment (S.signature s)) a rest
  | _, _ -> ()

private let lemma_forward (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires forward a b /\ D.scoped [] a /\ D.scoped [] b /\
      get_sort a == bool_sort /\ get_sort b == bool_sort /\ K.model s bc core other)
    (ensures T.truth s bc core other a == T.truth s bc core other b) =
  match a with
  | App f args ->
    if A.duplicate_rewrite a b then
      K.lemma_duplicate_rewrite s bc core other []
        (T.empty_environment (S.signature s)) a b
    else if b = A.expanded args then lemma_expansion s bc core other args
    else
      (match integers args with
       | Some ns ->
         lemma_integers s bc core other args ns;
         lemma_literal s bc core other (B.all_distinct ns)
       | None -> ())
  | _ -> ()

let lemma_check #base s bc core other a b =
  (if forward a b then lemma_forward s bc core other a b
   else lemma_forward s bc core other b a);
  T.lemma_boolean s bc (T.evaluate s bc core other a);
  T.lemma_boolean s bc (T.evaluate s bc core other b)
