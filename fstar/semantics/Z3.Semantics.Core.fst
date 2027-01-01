module Z3.Semantics.Core

open Z3.Ast.Syntax
open Z3.Ast.Tags
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module Distinct = Z3.Proof.Distinct
module L = FStar.List.Tot
module I = Z3.Arith.Integer.Semantics
module OS = Z3.Proof.Observation.Semantics

(* Typed-root G2 slice: scalar equality is a GHOST decision (equality of
   reals, of array functions and of uninterpreted carrier elements has no Tot
   decision procedure); its payload is still an ordinary bool. *)
let rec lemma_equal_tree (#base:sort -> Type0) (equality:scalar_equality base)
                         (x y:V.tree base)
  : Lemma (equal_tree equality x y <==> x == y) (decreases x) =
  match x, y with
  | V.Scalar _ _, V.Scalar _ _ -> ()
  | V.Constructor _ xs, V.Constructor _ ys -> lemma_equal_fields equality xs ys
  | _, _ -> ()

and lemma_equal_fields (#base:sort -> Type0) (equality:scalar_equality base)
                       (xs ys:list (V.tree base))
  : Lemma (equal_fields equality xs ys <==> xs == ys) (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    lemma_equal_tree equality x y;
    lemma_equal_fields equality rest tail
  | _, _ -> ()

let rec lemma_registered_sort (sigma:V.signature) (f:func_decl)
  : Lemma (requires L.mem f sigma)
          (ensures V.datatype_sort sigma f.range)
          (decreases sigma) =
  match sigma with
  | [] -> ()
  | g :: rest -> if f <> g then lemma_registered_sort rest f

let lemma_boolean (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (v:V.value base (S.signature s) bool_sort)
  : Lemma (boolean s bc (truth_value s bc v) == v) =
  match v with
  | V.Scalar _ _ -> ()
  | V.Constructor f _ -> lemma_registered_sort (S.signature s) f

let lemma_truth_boolean (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (b:bool)
  : Lemma (truth_value s bc (boolean s bc b) == b) =
  assert (bc.decode_bool (bc.encode_bool b) == b)

let lemma_boolean_iff (p q:bool)
  : Lemma (requires p <==> q) (ensures p == q) =
  if p then assert q else assert (not q)

let lemma_application_agreement (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:scalar_model base)
    (left right:V.interpretation base (S.signature s))
    (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : Lemma (requires S.application s bc left f xs == S.application s bc right f xs)
          (ensures application s bc equality left f xs == application s bc equality right f xs) =
  match classify f with
  | Other -> (match I.classify f with I.Other -> () | _ -> ())
  | _ -> ()

let lemma_registered_constructor (s:S.checked_schema) (f:func_decl)
  : Lemma (requires L.mem f (S.signature s))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_constructor) =
  S.lemma_case_of s.cases f;
  let c = Some?.v (S.case_of s.cases f) in
  S.lemma_case_member (S.signature s) s.sorts s.cases c

let lemma_evaluate_nonconstructor_at (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:scalar_model base)
    (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\
                    f.interp <> Some Z3.Datatype.Syntax.op_constructor)
          (ensures evaluate_at s bc equality other scope rho (App f args) ==
            application s bc equality other f
              (evaluate_arguments_at s bc equality other scope rho args f.domain)) =
  if L.mem f (S.signature s) then lemma_registered_constructor s f

let lemma_core_not_constructor (s:S.checked_schema) (f:func_decl)
  : Lemma (requires classify f <> Other)
          (ensures not (L.mem f (S.signature s))) =
  if L.mem f (S.signature s) then lemma_registered_constructor s f

let lemma_evaluate_core_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ classify f <> Other)
          (ensures evaluate_at s bc equality other scope rho (App f args) ==
                   application s bc equality other f
                     (evaluate_arguments_at s bc equality other scope rho args f.domain)) =
  lemma_core_not_constructor s f

let lemma_evaluate_core (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                        (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped [] (App f args) /\ classify f <> Other)
          (ensures evaluate s bc equality other (App f args) ==
                   application s bc equality other f
                     (evaluate_arguments s bc equality other args f.domain)) =
  lemma_evaluate_core_at s bc equality other [] (empty_environment (S.signature s)) f args

let lemma_choice_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (equality:scalar_model base) (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (f:func_decl) (c a b:expr)
  : Lemma (requires D.scoped scope (App f [c; a; b]) /\ classify f == Choice (get_sort a))
          (ensures evaluate_at s bc equality other scope rho (App f [c; a; b]) ==
            (if truth_at s bc equality other scope rho c
             then evaluate_at s bc equality other scope rho a
             else evaluate_at s bc equality other scope rho b)) =
  assert (f.domain == [bool_sort; get_sort a; get_sort a]);
  V.lemma_sort_eq (get_sort c) bool_sort;
  V.lemma_sort_eq (get_sort b) (get_sort a);
  let vc = evaluate_at s bc equality other scope rho c in
  let va = evaluate_at s bc equality other scope rho a in
  let vb = evaluate_at s bc equality other scope rho b in
  assert_norm (evaluate_arguments_at s bc equality other scope rho
                 [c; a; b] [bool_sort; get_sort a; get_sort a] == [vc; va; vb]);
  lemma_evaluate_core_at s bc equality other scope rho f [c; a; b];
  assert (evaluate_at s bc equality other scope rho (App f [c; a; b]) ==
          (if truth_value s bc vc then va else vb))

let lemma_boolean_choice_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (equality:scalar_model base) (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (f:func_decl) (c a b:expr)
  : Lemma (requires D.scoped scope (App f [c; a; b]) /\ classify f == Choice bool_sort)
          (ensures truth_at s bc equality other scope rho (App f [c; a; b]) ==
            (if truth_at s bc equality other scope rho c
             then truth_at s bc equality other scope rho a
             else truth_at s bc equality other scope rho b)) =
  assert (f.domain == [bool_sort; bool_sort; bool_sort]);
  V.lemma_sort_eq (get_sort c) bool_sort;
  V.lemma_sort_eq (get_sort a) bool_sort;
  V.lemma_sort_eq (get_sort b) bool_sort;
  let vc = evaluate_at s bc equality other scope rho c in
  let va = evaluate_at s bc equality other scope rho a in
  let vb = evaluate_at s bc equality other scope rho b in
  assert_norm (evaluate_arguments_at s bc equality other scope rho
                 [c; a; b] [bool_sort; bool_sort; bool_sort] == [vc; va; vb]);
  lemma_evaluate_core_at s bc equality other scope rho f [c; a; b];
  assert (evaluate_at s bc equality other scope rho (App f [c; a; b]) ==
          (if truth_value s bc vc then va else vb))

let lemma_equality_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b)
          (ensures truth_at s bc equality other scope rho (R.mk_eq_expr a b) <==>
                   evaluate_at s bc equality other scope rho a ==
                   evaluate_at s bc equality other scope rho b) =
  V.lemma_sort_eq (get_sort a) (get_sort b);
  lemma_evaluate_core_at s bc equality other scope rho (R.eq_decl (get_sort a)) [a; b];
  lemma_equal_tree equality.reflection (evaluate_at s bc equality other scope rho a)
                            (evaluate_at s bc equality other scope rho b)

#push-options "--fuel 3"
let lemma_distinct_pair (#base:sort -> Type0) (equality:scalar_equality base) (x y:V.tree base)
  : Lemma (distinct_values equality [x; y] == not (equal_tree equality x y)) = ()
#pop-options

let lemma_distinct_binary_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (f:func_decl) (a b:expr)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ Distinct.distinct_app f [a; b])
          (ensures truth_at s bc equality other scope rho
                     (App f [a; b]) ==
                   not (truth_at s bc equality other scope rho (R.mk_eq_expr a b))) =
  assert (Distinct.distinct_app f [a; b]);
  Distinct.lemma_sorts_match_length [a; b] f.domain;
  assert (match f.domain with [_; _] -> true | _ -> false);
  assert (Distinct.distinct_declaration f);
  assert (sorts_match [a; b] f.domain);
  (match f.domain with
   | [sa; sb] ->
     assert (sort_eq (get_sort a) sa);
     V.lemma_sort_eq (get_sort a) sa;
     assert (get_sort a == sa);
     assert (sort_eq (get_sort b) sb);
     V.lemma_sort_eq (get_sort b) sb;
     assert (get_sort b == sb);
     assert (sa == sb);
     V.lemma_sort_eq (get_sort a) (get_sort b);
     assert (classify f == Distinct (get_sort a))
   | _ -> FStar.Pervasives.false_elim ());
  let distinct_expr = App f [a; b] in
  let va = evaluate_at s bc equality other scope rho a in
  let vb = evaluate_at s bc equality other scope rho b in
  let distinct_truth = not (equal_tree equality.reflection va vb) in
  assert_norm (evaluate_arguments_at s bc equality other scope rho [a; b] [get_sort a; get_sort a] == [va; vb]);
  lemma_distinct_pair equality.reflection va vb;
  lemma_evaluate_core_at s bc equality other scope rho f [a; b];
  assert (evaluate_at s bc equality other scope rho distinct_expr ==
          boolean s bc distinct_truth);
  lemma_truth_boolean s bc distinct_truth;
  assert (truth_at s bc equality other scope rho distinct_expr == distinct_truth);
  lemma_equality_at s bc equality other scope rho a b;
  let equality_truth = truth_at s bc equality other scope rho (R.mk_eq_expr a b) in
  let values_equal = va == vb in
  lemma_boolean_iff equality_truth values_equal;
  lemma_equal_tree equality.reflection va vb;
  lemma_boolean_iff (equal_tree equality.reflection va vb) values_equal;
  assert (equality_truth == equal_tree equality.reflection va vb);
  assert (truth_at s bc equality other scope rho distinct_expr ==
          not equality_truth)

let lemma_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b)
          (ensures truth s bc equality other (R.mk_eq_expr a b) <==>
                   evaluate s bc equality other a == evaluate s bc equality other b) =
  lemma_equality_at s bc equality other [] (empty_environment (S.signature s)) a b

let lemma_boolean_equality_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort)
          (ensures truth_at s bc equality other scope rho (R.mk_eq_expr a b) ==
                   (truth_at s bc equality other scope rho a = truth_at s bc equality other scope rho b)) =
  lemma_equality_at s bc equality other scope rho a b;
  lemma_boolean s bc (evaluate_at s bc equality other scope rho a);
  lemma_boolean s bc (evaluate_at s bc equality other scope rho b)

let lemma_boolean_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                           (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort)
          (ensures truth s bc equality other (R.mk_eq_expr a b) ==
                   (truth s bc equality other a = truth s bc equality other b)) =
  lemma_boolean_equality_at s bc equality other [] (empty_environment (S.signature s)) a b

let rec lemma_boolean_arguments_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (args:list expr) (ss:list sort) (op:B.nary_op)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ boolean_sorts ss)
          (ensures combine op (boolean_values s bc ss
                     (evaluate_arguments_at s bc equality other scope rho args ss)) ==
                   B.geval_args (truth_at s bc equality other scope rho) op (L.map B.Atom args))
          (decreases args) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    lemma_boolean_arguments_at s bc equality other scope rho rest tail op
  | _, _ -> ()

let lemma_boolean_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                            (args:list expr) (ss:list sort) (op:B.nary_op)
  : Lemma (requires D.scoped_args [] args /\ sorts_match args ss /\ boolean_sorts ss)
          (ensures combine op (boolean_values s bc ss (evaluate_arguments s bc equality other args ss)) ==
                   B.geval_args (truth s bc equality other) op (L.map B.Atom args)) =
  lemma_boolean_arguments_at s bc equality other [] (empty_environment (S.signature s)) args ss op

let rec lemma_cut_with_boundaries_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope)
                  (boundaries:list expr) (fuel:nat) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort)
          (ensures B.geval (truth_at s bc equality other scope rho) (cut_with_boundaries boundaries fuel e) ==
                   truth_at s bc equality other scope rho e)
          (decreases e) =
  if fuel = 0 || L.mem e boundaries then ()
  else match e with
  | App f args ->
    (if classify f <> Other then lemma_evaluate_core_at s bc equality other scope rho f args);
    (match classify f, args with
     | Constant _, _ -> ()
     | Negation, [a] -> lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) a
     | Implication, [a; b] ->
       lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) a;
       lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) b
     | Nary op, _ ->
       lemma_boolean_arguments_at s bc equality other scope rho args f.domain op;
       lemma_cut_args_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) args f.domain op
     | Equality t, [a; b] ->
       V.lemma_sort_eq (get_sort a) t;
       V.lemma_sort_eq (get_sort b) t;
       if a = b then lemma_equality_at s bc equality other scope rho a b
       else if t = bool_sort then (
         lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) a;
         lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) b;
         lemma_boolean_equality_at s bc equality other scope rho a b)
     | Choice t, [c; a; b] ->
       if t = bool_sort then (
         V.lemma_sort_eq (get_sort c) bool_sort;
         V.lemma_sort_eq (get_sort a) t;
         V.lemma_sort_eq (get_sort b) t;
         lemma_boolean_choice_at s bc equality other scope rho f c a b;
         lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) c;
         lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) a;
         lemma_cut_with_boundaries_at s bc equality other scope rho boundaries (fuel - 1) b;
         B.lemma_boolean_ite_geval (truth_at s bc equality other scope rho)
           (cut_with_boundaries boundaries (fuel - 1) c)
           (cut_with_boundaries boundaries (fuel - 1) a)
           (cut_with_boundaries boundaries (fuel - 1) b))
     | _, _ -> ())
  | _ -> ()

and lemma_cut_args_with_boundaries_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (boundaries:list expr) (fuel:nat) (args:list expr) (ss:list sort) (op:B.nary_op)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ boolean_sorts ss)
          (ensures B.geval_args (truth_at s bc equality other scope rho) op
                     (cut_args_with_boundaries boundaries fuel args) ==
                   B.geval_args (truth_at s bc equality other scope rho) op (L.map B.Atom args))
          (decreases args) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    lemma_cut_with_boundaries_at s bc equality other scope rho boundaries fuel a;
    lemma_cut_args_with_boundaries_at s bc equality other scope rho boundaries fuel rest tail op
  | _, _ -> ()

let lemma_cut_with_boundaries (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (equality:scalar_model base) (other:V.interpretation base (S.signature s))
                  (boundaries:list expr) (fuel:nat) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == bool_sort)
          (ensures B.geval (truth s bc equality other) (cut_with_boundaries boundaries fuel e) ==
                   truth s bc equality other e) =
  lemma_cut_with_boundaries_at s bc equality other [] (empty_environment (S.signature s)) boundaries fuel e

let lemma_cut (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (equality:scalar_model base) (other:V.interpretation base (S.signature s))
              (fuel:nat) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == bool_sort)
          (ensures B.geval (truth s bc equality other) (cut fuel e) == truth s bc equality other e) =
  lemma_cut_with_boundaries s bc equality other [] fuel e

let lemma_nary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:scalar_model base) (other:V.interpretation base (S.signature s))
               (f:func_decl) (args:list expr) (op:B.nary_op)
  : Lemma (requires D.scoped [] (App f args) /\ classify f == Nary op)
          (ensures truth s bc eq other (App f args) ==
                   B.geval_args (truth s bc eq other) op (L.map B.Atom args)) =
  lemma_evaluate_core s bc eq other f args;
  lemma_boolean_arguments s bc eq other args f.domain op

let lemma_negation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                   (f:func_decl) (arg:expr)
  : Lemma (requires D.scoped [] (App f [arg]) /\ classify f == Negation)
          (ensures truth s bc eq other (App f [arg]) == not (truth s bc eq other arg)) =
  lemma_evaluate_core s bc eq other f [arg];
  V.lemma_sort_eq (get_sort arg) bool_sort

let rec lemma_truths (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                     (es:list expr)
  : Lemma (B.geval_args (truth s bc eq other) B.And (L.map B.Atom es) ==
           truths s bc eq other es) (decreases es) =
  match es with [] -> () | _ :: rest -> lemma_truths s bc eq other rest

let lemma_same_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                     (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b)
          (ensures same_value s bc eq other a b <==>
                   evaluate s bc eq other a == evaluate s bc eq other b) =
  lemma_equal_tree eq.reflection (evaluate s bc eq other a) (evaluate s bc eq other b)

let lemma_boolean_observation_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (e:expr{D.scoped scope e})
  : Lemma (requires get_sort e == bool_sort)
          (ensures OS.boolean_value (boolean s bc true) (boolean s bc false)
                     (evaluate_at s bc eq other scope rho e)) =
  lemma_boolean s bc (evaluate_at s bc eq other scope rho e)

let lemma_observations_values_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (a:expr{D.scoped scope a}) (b:expr{D.scoped scope b})
  : Lemma (requires observations_agree_at s bc eq other scope rho a b)
          (ensures evaluate_at s bc eq other scope rho a == evaluate_at s bc eq other scope rho b) =
  (if get_sort a = bool_sort then (
    lemma_boolean_observation_at s bc eq other scope rho a;
    lemma_boolean_observation_at s bc eq other scope rho b));
  OS.lemma_values (boolean s bc true) (boolean s bc false)
    (observation_denotation_at s bc eq other scope rho) a b

let lemma_values_observations_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:scalar_model base) (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (a:expr{D.scoped scope a}) (b:expr{D.scoped scope b})
  : Lemma (requires get_sort a == get_sort b /\
                    evaluate_at s bc eq other scope rho a == evaluate_at s bc eq other scope rho b)
          (ensures observations_agree_at s bc eq other scope rho a b) =
  OS.lemma_from_values (boolean s bc true) (observation_denotation_at s bc eq other scope rho) a b
