module Z3.Proof.Checker

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module AR = Z3.Arith.Soundness
module FAR = Z3.Arith.RewriteDispatch
module DT = Z3.Datatype.Soundness
module U = Z3.Proof.Syntax
module P = Z3.Document.Preparation
module R = Z3.Proof.Clause
module D = Z3.Ast.Scope
module DR = Z3.Definition.Recognition
module L = FStar.List.Tot
module I = Z3.Proof.Index
module IT = Z3.Util.IdTable
module B = Z3.Bool.TruthTable
module TN = Z3.Proof.Normalize
module Q = Z3.Quantifier.Semantics
module N = Z3.Bool.NormalForm
module BR = Z3.Bool.Rewrite
module SB = Z3.Bool.Soundness
module E = Z3.Quantifier.SkolemSoundness
module SK = Z3.Quantifier.Skolem
module NR = Z3.Quantifier.NnfReplay
module ED = Z3.Quantifier.ExistentialDer
module IB = Z3.Arith.Integer.Bounds
module RB = Z3.Arith.Real.Bounds
module DS = Z3.Quantifier.DependentSkolem
module LA = Z3.Arith.Linear.Syntax
module IC = Z3.Arith.Linear.IntegerCutSyntax
module GS = Z3.Arith.Linear.GomorySyntax
module RL = Z3.Arith.Real.Semantics
module LIN = Z3.Arith.Real.Linear
module RC = Z3.Arith.Real.RewriteCast
module RSG = Z3.Arith.Real.RewriteBound
module RFP = Z3.Arith.Real.RewriteFloorPredicate
module RZ = Z3.Arith.Real.RewriteZero
module RCON = Z3.Arith.Real.RewriteConsecutive
module RPS = Z3.Arith.Real.RewriteProductSign
module RPOW = Z3.Arith.Real.RewritePower
module RCC = Z3.Arith.Real.RewriteCastComparison
module RO = Z3.Arith.Real.Order
module RP = Z3.Arith.Real.Product
module RPN = Z3.Arith.Real.Nonnegative
module RPG = Z3.Arith.Real.GreaterOne
module RDC = Z3.Arith.Real.DivisionClause
module SI = Z3.Arith.Integer.Semantics
module IZ = Z3.Arith.Integer.ProductZero
module DV = Z3.Arith.Integer.DivisionSoundness
module DW = Z3.Arith.Integer.RewriteDivision
module IQ = Z3.Arith.Integer.QuotientClause
module CD = Z3.Definition.Conditional
module IA = Z3.Arith.IteAdd
module LS = Z3.Arith.Integer.SplitReplay
module AS = Z3.Array.Syntax
module ZA = Z3.Array.Soundness
module RX = Z3.Arith.Real.ModelExtension
module DX = Z3.Arith.Integer.DivisionExtension
module Reach = Z3.Util.RelationalReachability
module H = Z3.Proof.Hypotheses
module CS = Z3.Proof.ClausalSemantics
module DRW = Z3.Proof.DistinctRewrite
module DSO = Z3.Proof.DistinctSoundness

let rec lemma_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures equations_hold s bc eq other (equations facts))
          (decreases facts) =
  match facts with
  | [] -> ()
  | App f [a; b] :: rest ->
    if f = R.eq_decl (get_sort a) && get_sort a = get_sort b then (
      T.lemma_equality s bc eq other a b;
      T.lemma_same_value s bc eq other a b);
    lemma_equations s bc eq other rest
  | _ :: rest -> lemma_equations s bc eq other rest

let rec lemma_known_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (origin:expr) (known:list expr) (e:expr)
  : Lemma (requires known_equal s bc eq other origin known /\ L.mem e known)
          (ensures T.same_value s bc eq other origin e)
          (decreases known) =
  match known with
  | [] -> ()
  | x :: rest -> if x <> e then lemma_known_member s bc eq other origin rest e

let lemma_same_transitive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (a b c:expr)
  : Lemma (requires T.same_value s bc eq other a b /\ T.same_value s bc eq other b c)
          (ensures T.same_value s bc eq other a c) =
  T.lemma_same_value s bc eq other a b;
  T.lemma_same_value s bc eq other b c;
  T.lemma_same_value s bc eq other a c

let lemma_same_symmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (a b:expr)
  : Lemma (requires T.same_value s bc eq other a b)
          (ensures T.same_value s bc eq other b a) =
  T.lemma_same_value s bc eq other a b;
  T.lemma_same_value s bc eq other b a

let lemma_sorted_relation_laws (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
  : Lemma (Reach.symmetric (sorted_relation s bc eq other) /\
           Reach.transitive (sorted_relation s bc eq other)) =
  let sym (a b:expr)
    : Lemma (sorted_relation s bc eq other a b ==> sorted_relation s bc eq other b a) =
    if T.same_value s bc eq other a b then lemma_same_symmetric s bc eq other a b in
  let trans (a b c:expr)
    : Lemma (sorted_relation s bc eq other a b /\ sorted_relation s bc eq other b c ==>
             sorted_relation s bc eq other a c) =
    if T.same_value s bc eq other a b && T.same_value s bc eq other b c then
      lemma_same_transitive s bc eq other a b c in
  FStar.Classical.forall_intro_2 sym;
  FStar.Classical.forall_intro_3 trans

let rec lemma_sorted_edges (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (js:list U.judgment)
  : Lemma (requires equations_hold s bc eq other js)
          (ensures Reach.edges_hold (sorted_relation s bc eq other) U.Equality js)
          (decreases js) =
  match js with
  | [] -> ()
  | _ :: rest -> lemma_sorted_edges s bc eq other rest

let rec lemma_known_member_prop (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (origin:expr) (known:list expr) (e:expr)
  : Lemma (requires known_equal s bc eq other origin known /\ L.memP e known)
          (ensures T.same_value s bc eq other origin e)
          (decreases known) =
  match known with
  | [] -> ()
  | x :: rest -> if x <> e then lemma_known_member_prop s bc eq other origin rest e

let lemma_known_sound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (origin:expr) (known:list expr)
  : Lemma (requires known_equal s bc eq other origin known)
          (ensures Reach.reachable_sound (sorted_relation s bc eq other) origin known) =
  let member (e:expr)
    : Lemma (requires L.memP e known)
            (ensures sorted_relation s bc eq other origin e) =
    lemma_known_member_prop s bc eq other origin known e in
  FStar.Classical.forall_intro (FStar.Classical.move_requires member)

let rec lemma_known_from_sound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (origin:expr) (known:list expr)
  : Lemma (requires Reach.reachable_sound (sorted_relation s bc eq other) origin known)
          (ensures known_equal s bc eq other origin known)
          (decreases known) =
  match known with
  | [] -> ()
  | _ :: rest -> lemma_known_from_sound s bc eq other origin rest

let lemma_extend_reachable (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (origin:expr) (js:list U.judgment) (known:list expr)
  : Lemma (requires equations_hold s bc eq other js /\ known_equal s bc eq other origin known)
          (ensures known_equal s bc eq other origin (U.extend_reachable U.Equality js known)) =
  lemma_sorted_relation_laws s bc eq other;
  lemma_sorted_edges s bc eq other js;
  lemma_known_sound s bc eq other origin known;
  Reach.lemma_extend_reachable (sorted_relation s bc eq other) U.Equality origin js known;
  lemma_known_from_sound s bc eq other origin (U.extend_reachable U.Equality js known)

let lemma_reachable (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (fuel:nat) (origin:expr) (js:list U.judgment) (known:list expr)
  : Lemma (requires equations_hold s bc eq other js /\ known_equal s bc eq other origin known)
          (ensures known_equal s bc eq other origin (U.reachable fuel U.Equality js known)) =
  lemma_sorted_relation_laws s bc eq other;
  lemma_sorted_edges s bc eq other js;
  lemma_known_sound s bc eq other origin known;
  Reach.lemma_reachable (sorted_relation s bc eq other) U.Equality origin js known fuel;
  lemma_known_from_sound s bc eq other origin (U.reachable fuel U.Equality js known)

(* Set matching tries many pairs; cap the recursive work for each candidate. *)
let lemma_propositional (rho:expr -> bool) (arithmetic:bool) (negated:bool) (a b:expr)
  : Lemma (requires propositional arithmetic negated a b)
          (ensures B.eval rho
            (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b))) =
  if arithmetic then (
    N.lemma_shape_equal_sound rho 32
      (N.normalize negated (T.cut 64 a)) (N.normalize false (T.cut 64 b));
    N.lemma_normalize_sound rho negated (T.cut 64 a);
    N.lemma_normalize_sound rho false (T.cut 64 b))
  else DT.lemma_bounded_propositional rho
    (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b))

(* Typed-root G2: the Sorted truth is a GHOST valuation. The executable
   propositional checks are sound for it through an executable valuation
   frozen on the atoms of the checked formula (B.freeze / B.lemma_freeze),
   never by casting the ghost valuation to Tot. *)
let lemma_propositional_g (sigma:expr -> GTot bool) (arithmetic:bool) (negated:bool) (a b:expr)
  : Lemma (requires propositional arithmetic negated a b)
          (ensures B.geval sigma
            (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b))) =
  let f = B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b) in
  lemma_propositional (B.freeze sigma (B.support f)) arithmetic negated a b;
  B.lemma_freeze sigma (B.support f) f

(* N.normalize preserves every ghost valuation (frozen on the atoms of both
   formulas). *)
let lemma_normalize_geval (sigma:expr -> GTot bool) (negative:bool) (f:B.skeleton)
  : Lemma (B.geval sigma (N.normalize negative f) ==
           (if negative then not (B.geval sigma f) else B.geval sigma f)) =
  B.lemma_freeze_pair sigma f (N.normalize negative f);
  N.lemma_normalize_sound (B.freeze sigma (L.append (B.support f) (B.support (N.normalize negative f))))
    negative f

(* Ghost twin of N.lemma_shape_equal_by_sound: its hypothesis relates the
   valuation on EVERY pair accepted by `same`, so it cannot go through a
   finite freeze; the same structural proof is repeated over B.geval. *)
let rec lemma_shape_equal_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                   (fuel:nat) (s t:B.skeleton)
  : Lemma (requires N.shape_equal_by same fuel s t /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures B.geval rho s == B.geval rho t)
          (decreases %[fuel; 0]) =
  if s = t || fuel = 0 then ()
  else match s, t with
  | B.Atom _, B.Atom _ -> ()
  | B.Not a, B.Not b -> lemma_shape_equal_by_geval rho same (fuel - 1) a b
  | B.Eq a b, B.Eq c d ->
    if N.shape_equal_by same (fuel - 1) a c && N.shape_equal_by same (fuel - 1) b d then (
      lemma_shape_equal_by_geval rho same (fuel - 1) a c;
      lemma_shape_equal_by_geval rho same (fuel - 1) b d)
    else (
      lemma_shape_equal_by_geval rho same (fuel - 1) a d;
      lemma_shape_equal_by_geval rho same (fuel - 1) b c)
  | B.Nary op xs, B.Nary other ys ->
    lemma_shape_included_by_geval rho same (fuel - 1) xs ys;
    lemma_shape_included_by_geval rho same (fuel - 1) ys xs;
    (match op with B.And | B.Or | B.Xor -> ())
  | _, _ -> ()

and lemma_shape_included_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                  (fuel:nat) (xs ys:list B.skeleton)
  : Lemma (requires N.shape_included_by same fuel xs ys /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures
            (B.geval_args rho B.And ys ==> B.geval_args rho B.And xs) /\
            (B.geval_args rho B.Or xs ==> B.geval_args rho B.Or ys))
          (decreases %[fuel; L.length xs + L.length ys + 1]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_shape_member_by_geval rho same fuel x ys;
    lemma_shape_included_by_geval rho same fuel rest ys

and lemma_shape_member_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                (fuel:nat) (x:B.skeleton) (ys:list B.skeleton)
  : Lemma (requires N.shape_member_by same fuel x ys /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures
            (B.geval_args rho B.And ys ==> B.geval rho x) /\
            (B.geval rho x ==> B.geval_args rho B.Or ys))
          (decreases %[fuel; L.length ys]) =
  match ys with
  | [] -> ()
  | y :: rest ->
    if fuel > 0 && N.shape_equal_by same (fuel - 1) x y
    then lemma_shape_equal_by_geval rho same (fuel - 1) x y
    else lemma_shape_member_by_geval rho same fuel x rest

let lemma_scoped_binary (scope:list sort) (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped scope (App f [x; y]))
          (ensures D.scoped scope x /\ D.scoped scope y) =
  assert (D.scoped_args scope [x; y]);
  assert (D.scoped_args scope [y])

let lemma_scoped_ternary (scope:list sort) (f:func_decl) (c x y:expr)
  : Lemma (requires D.scoped scope (App f [c; x; y]))
          (ensures D.scoped scope c /\ D.scoped scope x /\ D.scoped scope y) =
  assert (D.scoped_args scope [c; x; y]);
  assert (D.scoped_args scope [x; y]);
  assert (D.scoped_args scope [y])

let lemma_congruent_boolean_shape (arithmetic:bool) (search_atoms:bool) (scope:list sort)
                                  (fuel:nat) (a b:expr)
  : Lemma (requires congruent_boolean arithmetic search_atoms scope fuel a b)
          (ensures N.shape_equal_by (congruent_atom arithmetic scope fuel)
                     32 (N.normalize false (T.cut 64 a)) (N.normalize false (T.cut 64 b))) =
  assert_norm (congruent_boolean arithmetic search_atoms scope fuel a b ==
    (if not search_atoms || scope = [] then false else
     if not (Some? (expression_budget 256 a) && Some? (expression_budget 256 b)) then false else
     if T.cut 64 a = B.Atom a && T.cut 64 b = B.Atom b then false
     else N.shape_equal_by (congruent_atom arithmetic scope fuel)
       32 (N.normalize false (T.cut 64 a)) (N.normalize false (T.cut 64 b))))

let rec lemma_congruent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (arithmetic:bool) (search_atoms:bool) (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ congruent arithmetic search_atoms scope fuel a b)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)
          (decreases %[fuel; 0]) =
  if a = b then ()
  else if arithmetic && AR.equivalent a b then AR.lemma_equivalent s bc eq other scope rho a b
  else if arithmetic && scope = [] && FAR.check 64 a b then (
    FAR.lemma_check s bc eq other 64 a b;
    Q.lemma_closed_values (S.signature s) (T.interpretation s bc eq other)
      (T.empty_environment (S.signature s)) [a; b])
  else if arithmetic && ite_add_shape a && IA.check a b then IA.lemma_check s bc eq other scope rho a b
  else if get_sort a = bool_sort && propositional arithmetic false a b then (
    T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 a;
    T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 b;
    lemma_propositional_g (T.truth_at s bc eq other scope rho) arithmetic false a b;
    T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho a);
    T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho b))
  else if fuel > 0 then (
    match a, b with
    | App f xs, App g ys ->
      if not (f = g && congruent_application arithmetic search_atoms scope (fuel - 1) f xs ys) then
        lemma_congruent_boolean s bc eq other scope rho arithmetic search_atoms (fuel - 1) a b
      else if congruent_arguments arithmetic search_atoms scope (fuel - 1) xs ys then
        lemma_congruent_arguments s bc eq other scope rho arithmetic search_atoms (fuel - 1) xs ys f.domain
      else (match xs, ys with
      | [x; y], [u; v] ->
        lemma_scoped_binary scope f x y;
        lemma_scoped_binary scope g u v;
        assert (f = R.eq_decl (get_sort x));
        V.lemma_sort_eq (get_sort y) (get_sort x);
        V.lemma_sort_eq (get_sort u) (get_sort x);
        V.lemma_sort_eq (get_sort v) (get_sort x);
        lemma_congruent s bc eq other scope rho arithmetic search_atoms (fuel - 1) x v;
        lemma_congruent s bc eq other scope rho arithmetic search_atoms (fuel - 1) y u;
        T.lemma_equality_at s bc eq other scope rho x y;
        T.lemma_equality_at s bc eq other scope rho u v;
        T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho a);
        T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho b)
      | [c; x; y], [d; u; v] ->
        assert (propositional arithmetic true c d);
        lemma_scoped_ternary scope f c x y;
        lemma_scoped_ternary scope g d u v;
        assert (T.classify f = T.Choice (get_sort x));
        assert (f = T.ite_decl (get_sort x));
        assert (g == f /\ f.domain == [bool_sort; get_sort x; get_sort x]);
        assert (sorts_match [c; x; y] f.domain /\ sorts_match [d; u; v] f.domain);
        assert_norm (sorts_match [c; x; y] [bool_sort; get_sort x; get_sort x] ==
          (sort_eq (get_sort c) bool_sort && sort_eq (get_sort x) (get_sort x) &&
           sort_eq (get_sort y) (get_sort x)));
        assert_norm (sorts_match [d; u; v] [bool_sort; get_sort x; get_sort x] ==
          (sort_eq (get_sort d) bool_sort && sort_eq (get_sort u) (get_sort x) &&
           sort_eq (get_sort v) (get_sort x)));
        V.lemma_sort_eq (get_sort c) bool_sort;
        V.lemma_sort_eq (get_sort d) bool_sort;
        V.lemma_sort_eq (get_sort y) (get_sort x);
        V.lemma_sort_eq (get_sort u) (get_sort x);
        V.lemma_sort_eq (get_sort v) (get_sort x);
        lemma_congruent s bc eq other scope rho arithmetic search_atoms (fuel - 1) x v;
        lemma_congruent s bc eq other scope rho arithmetic search_atoms (fuel - 1) y u;
        T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 c;
        T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 d;
        lemma_propositional_g (T.truth_at s bc eq other scope rho) arithmetic true c d;
        assert_norm (T.cut 64 c == T.cut_with_boundaries [] 64 c /\
                     T.cut 64 d == T.cut_with_boundaries [] 64 d);
        assert_norm (B.geval (T.truth_at s bc eq other scope rho)
                       (B.Eq (B.Not (T.cut 64 c)) (T.cut 64 d)) ==
                     (not (B.geval (T.truth_at s bc eq other scope rho) (T.cut 64 c)) =
                      B.geval (T.truth_at s bc eq other scope rho) (T.cut 64 d)));
        assert (T.truth_at s bc eq other scope rho c <>
                T.truth_at s bc eq other scope rho d)
          by (FStar.Tactics.V2.smt_sync' 0 0);
        T.lemma_choice_at s bc eq other scope rho f c x y;
        T.lemma_choice_at s bc eq other scope rho f d u v;
        assert (T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b)
          by (FStar.Tactics.V2.smt_sync' 0 0)
      | _, _ -> ())
    | Quantifier k bs t body, Quantifier k' bs' t' body' ->
      if not (k = k' && bs = bs' && t = t' &&
              congruent arithmetic search_atoms (L.rev bs @ scope) (fuel - 1) body body') then
        lemma_congruent_boolean s bc eq other scope rho arithmetic search_atoms (fuel - 1) a b
      else (
      let pointwise (vs:V.arguments base (S.signature s) (L.rev bs))
        : Lemma (
            T.evaluate_at s bc eq other (L.rev bs @ scope)
              (V.extend (S.signature s) scope (L.rev bs) vs rho) body ==
            T.evaluate_at s bc eq other (L.rev bs @ scope)
              (V.extend (S.signature s) scope (L.rev bs) vs rho) body') =
        lemma_congruent s bc eq other (L.rev bs @ scope)
          (V.extend (S.signature s) scope (L.rev bs) vs rho) arithmetic search_atoms (fuel - 1) body body' in
      FStar.Classical.forall_intro pointwise;
      V.lemma_quantifier_congruence (S.signature s) (T.interpretation s bc eq other)
        scope rho k bs (get_sort body) body body')
    | _, _ -> lemma_congruent_boolean s bc eq other scope rho arithmetic search_atoms (fuel - 1) a b)

and lemma_congruent_arguments (#base:sort -> Type0) (s:S.checked_schema)
                              (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                              (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (arithmetic:bool) (search_atoms:bool) (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ congruent_arguments arithmetic search_atoms scope fuel xs ys)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho xs ss ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho ys ss)
          (decreases %[fuel; L.length xs + 1]) =
  match xs, ys, ss with
  | x :: rest, y :: tail, t :: remaining ->
    V.lemma_sort_eq (get_sort x) t;
    V.lemma_sort_eq (get_sort y) t;
    lemma_congruent s bc eq other scope rho arithmetic search_atoms fuel x y;
    lemma_congruent_arguments s bc eq other scope rho arithmetic search_atoms fuel rest tail remaining
  | _, _, _ -> ()

and lemma_congruent_boolean (#base:sort -> Type0) (s:S.checked_schema)
                           (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                           (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (arithmetic:bool) (search_atoms:bool) (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    congruent_boolean arithmetic search_atoms scope fuel a b)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)
          (decreases %[fuel; 2]) =
  lemma_congruent_boolean_shape arithmetic search_atoms scope fuel a b;
  assert (N.shape_equal_by
    (congruent_atom arithmetic scope fuel)
    32 (N.normalize false (T.cut 64 a)) (N.normalize false (T.cut 64 b)));
  let same = congruent_atom arithmetic scope fuel in
  let atoms (x y:expr)
    : Lemma (same x y ==>
             T.truth_at s bc eq other scope rho x == T.truth_at s bc eq other scope rho y) =
    if same x y then lemma_congruent s bc eq other scope rho arithmetic false (atom_fuel fuel) x y in
  FStar.Classical.forall_intro_2 atoms;
  lemma_shape_equal_by_geval (T.truth_at s bc eq other scope rho) same
    32 (N.normalize false (T.cut 64 a)) (N.normalize false (T.cut 64 b));
  lemma_normalize_geval (T.truth_at s bc eq other scope rho) false (T.cut 64 a);
  lemma_normalize_geval (T.truth_at s bc eq other scope rho) false (T.cut 64 b);
  T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 a;
  T.lemma_cut_with_boundaries_at s bc eq other scope rho [] 64 b;
  T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho a);
  T.lemma_boolean s bc (T.evaluate_at s bc eq other scope rho b)

let rec lemma_equal_core (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (facts:list expr) (a b:expr)
  : Lemma (requires T.truths s bc eq other facts /\ equal_core s fuel facts a b)
          (ensures T.same_value s bc eq other a b)
          (decreases %[fuel; 0]) =
  T.lemma_same_value s bc eq other a b;
  if a = b then ()
  else if congruent false true [] 64 a b then
    lemma_congruent s bc eq other [] (T.empty_environment (S.signature s)) false true 64 a b
  else if L.mem b (U.reachable 8 U.Equality (equations facts) [a]) then (
    T.lemma_same_value s bc eq other a a;
    lemma_equations s bc eq other facts;
    lemma_reachable s bc eq other 8 a (equations facts) [a];
    lemma_known_member s bc eq other a (U.reachable 8 U.Equality (equations facts) [a]) b)
  else
    let congruent =
      fuel > 0 &&
      (match a, b with
       | App f xs, App g ys -> f = g && equal_arguments_core s (fuel - 1) facts xs ys
       | _, _ -> false) in
    if not congruent then (
      DT.lemma_normalize s bc eq other 64 a (Some?.v (DT.normalize s 64 a));
      DT.lemma_normalize s bc eq other 64 b (Some?.v (DT.normalize s 64 b)))
    else
      (match a, b with
       | App f xs, App _ ys ->
         lemma_equal_arguments_core s bc eq other (fuel - 1) facts xs ys f.domain
       | _, _ -> ())

and lemma_equal_arguments_core (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (fuel:nat) (facts:list expr) (xs ys:list expr) (ss:list sort)
  : Lemma (requires T.truths s bc eq other facts /\
                    D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\
                    equal_arguments_core s fuel facts xs ys)
          (ensures T.evaluate_arguments s bc eq other xs ss == T.evaluate_arguments s bc eq other ys ss)
          (decreases %[fuel; L.length xs + 1]) =
  match xs, ys, ss with
  | x :: rest, y :: tail, t :: remaining ->
    V.lemma_sort_eq (get_sort x) t;
    V.lemma_sort_eq (get_sort y) t;
    lemma_equal_core s bc eq other fuel facts x y;
    T.lemma_same_value s bc eq other x y;
    lemma_equal_arguments_core s bc eq other fuel facts rest tail remaining
  | _, _, _ -> ()

let lemma_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (fuel:nat) (facts:list expr) (a b:expr)
  : Lemma (requires T.truths s bc eq other facts /\ equal s fuel facts a b)
          (ensures T.same_value s bc eq other a b) =
  if equal_core s fuel facts a b then lemma_equal_core s bc eq other fuel facts a b
  else (
    T.lemma_same_value s bc eq other a b;
    lemma_congruent s bc eq other [] (T.empty_environment (S.signature s)) true true 64 a b)

let rec lemma_replace (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (source target e:expr)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\ D.scoped [] e)
          (ensures D.scoped [] (TN.replace source target e) /\
                   get_sort (TN.replace source target e) == get_sort e /\
                   T.evaluate s bc eq other (TN.replace source target e) == T.evaluate s bc eq other e)
          (decreases e) =
  T.lemma_same_value s bc eq other source target;
  if e = source then ()
  else match e with
  | App f args -> lemma_replace_args s bc eq other source target args f.domain
  | _ -> ()

and lemma_replace_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (source target:expr) (args:list expr) (ss:list sort)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\
                    D.scoped_args [] args /\ sorts_match args ss)
          (ensures D.scoped_args [] (TN.replace_args source target args) /\
                   sorts_match (TN.replace_args source target args) ss /\
                   T.evaluate_arguments s bc eq other (TN.replace_args source target args) ss ==
                     T.evaluate_arguments s bc eq other args ss)
          (decreases args) =
  match args, ss with
  | e :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort e) t;
    lemma_replace s bc eq other source target e;
    V.lemma_sort_eq (get_sort (TN.replace source target e)) t;
    lemma_replace_args s bc eq other source target rest tail
  | _, _ -> ()

let rec lemma_replace_facts (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (source target:expr) (facts:list expr)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (TN.replace_args source target facts))
          (decreases facts) =
  match facts with
  | [] -> ()
  | f :: rest ->
    lemma_replace s bc eq other source target f;
    lemma_replace_facts s bc eq other source target rest

let rec lemma_constructor_premise (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (source target:expr)
  : Lemma (requires T.truths s bc eq other facts /\
                    TN.constructor_premise facts == Some (source, target))
          (ensures T.same_value s bc eq other source target /\ get_sort source == get_sort target)
          (decreases facts) =
  match facts with
  | [] -> ()
  | e :: rest ->
    (match TN.constructor_replacement e with
     | Some _ ->
       (match e with
        | App _ [a; b] ->
          T.lemma_equality s bc eq other a b;
          T.lemma_same_value s bc eq other source target
        | _ -> ())
     | None -> lemma_constructor_premise s bc eq other rest source target)

let rec lemma_negative_atoms (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (negative_atoms facts))))
          (decreases facts) =
  match facts with
  | [] -> ()
  | App f [arg] :: rest ->
    if T.classify f = T.Negation then T.lemma_negation s bc eq other f arg;
    lemma_negative_atoms s bc eq other rest
  | _ :: rest -> lemma_negative_atoms s bc eq other rest

let lemma_negative_exhaustion (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ negative_exhaustion s facts)
          (ensures False) =
  let atoms = negative_atoms facts in
  let disjunction = R.or_decl atoms in
  lemma_negative_atoms s bc eq other facts;
  DT.lemma_exhaustive s bc eq other (App disjunction atoms);
  T.lemma_nary s bc eq other disjunction atoms B.Or

let rec lemma_truth_scopes (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures D.scoped_args [] facts)
          (decreases facts) =
  match facts with [] -> () | _ :: rest -> lemma_truth_scopes s bc eq other rest

let rec lemma_reconstruction_conflict (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                      (facts remaining:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ T.truths s bc eq other remaining /\
                    reconstruction_conflict s facts remaining)
          (ensures False)
          (decreases remaining) =
  match remaining with
  | [] -> ()
  | App f [arg] :: rest ->
    if T.classify f = T.Negation && DT.reconstruction_from s facts arg then (
      lemma_truth_scopes s bc eq other facts;
      T.lemma_negation s bc eq other f arg;
      DT.lemma_reconstruction_from s bc eq other facts arg)
    else lemma_reconstruction_conflict s bc eq other facts rest
  | _ :: rest -> lemma_reconstruction_conflict s bc eq other facts rest

let rec lemma_field_position (child:expr) (args:list expr) (n:nat)
  : Lemma (requires field_position child args == Some n)
          (ensures n < L.length args /\ L.index args n == child)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    if a <> child then
      match field_position child rest with
      | Some k -> lemma_field_position child rest k
      | None -> ()

let rec lemma_sorts_match_length (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss)
          (ensures L.length args == L.length ss)
          (decreases args) =
  match args, ss with
  | _ :: rest, _ :: tail -> lemma_sorts_match_length rest tail
  | _, _ -> ()

let lemma_immediate_field (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (parent child:expr)
  : Lemma (requires D.scoped [] parent /\ D.scoped [] child /\ immediate_field s parent child)
          (ensures T.evaluate s bc eq other parent =!= T.evaluate s bc eq other child) =
  match parent with
  | App c args ->
    let n = Some?.v (field_position child args) in
    lemma_field_position child args n;
    lemma_sorts_match_length args c.domain;
    DT.lemma_arguments_index s bc eq other args c.domain n;
    let xs = T.evaluate_arguments s bc eq other args c.domain in
    assert (T.evaluate s bc eq other parent == V.Constructor c xs);
    V.lemma_acyclic c xs n
  | _ -> ()

let lemma_cyclic_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (e:expr)
  : Lemma (requires T.truth s bc eq other e /\ cyclic_equation s e)
          (ensures False) =
  match e with
  | App _ [a; b] ->
    T.lemma_equality s bc eq other a b;
    if immediate_field s a b then lemma_immediate_field s bc eq other a b
    else lemma_immediate_field s bc eq other b a
  | _ -> ()

let rec lemma_cyclic_conflict (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ cyclic_conflict s facts)
          (ensures False)
          (decreases facts) =
  match facts with
  | [] -> ()
  | e :: rest ->
    if cyclic_equation s e then lemma_cyclic_equation s bc eq other e
    else lemma_cyclic_conflict s bc eq other rest

let lemma_scoped_quantifier_pair (f:func_decl) (k k':quantifier_kind) (bs bs':list sort) (t t':sort) (a b:expr)
  : Lemma (requires D.scoped [] (App f [Quantifier k bs t a; Quantifier k' bs' t' b]))
          (ensures D.scoped [] (Quantifier k bs t a) /\ D.scoped [] (Quantifier k' bs' t' b) /\
                   D.scoped (L.rev bs @ []) a /\ D.scoped (L.rev bs' @ []) b) =
  assert (D.scoped_args [] [Quantifier k bs t a; Quantifier k' bs' t' b]);
  assert (D.scoped_args [] [Quantifier k' bs' t' b])

let lemma_quantifier_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ quantifier_equality conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match conclusion with
  | App f [Quantifier k bs t a; Quantifier k' bs' t' b] ->
    lemma_scoped_quantifier_pair f k k' bs bs' t t' a b;
    let sigma = S.signature s in
    let scope = L.rev bs in
    let body_scope = L.append scope [] in
    let rho = T.empty_environment sigma in
    let left (vs:V.arguments base sigma scope) =
      T.evaluate_at s bc eq other body_scope (V.extend sigma [] scope vs rho) a in
    let right (vs:V.arguments base sigma scope) =
      T.evaluate_at s bc eq other body_scope (V.extend sigma [] scope vs rho) b in
    let pointwise (vs:V.arguments base sigma scope)
      : Lemma (left vs == right vs) =
      let bound = V.extend sigma [] scope vs rho in
      T.lemma_cut_with_boundaries_at s bc eq other body_scope bound [] 64 a;
      T.lemma_cut_with_boundaries_at s bc eq other body_scope bound [] 64 b;
      DT.lemma_propositional_g (T.truth_at s bc eq other body_scope bound)
        (B.Eq (T.cut 64 a) (T.cut 64 b));
      T.lemma_boolean s bc (left vs);
      T.lemma_boolean s bc (right vs)
    in
    FStar.Classical.forall_intro pointwise;
    V.lemma_quantifier_congruence sigma (T.interpretation s bc eq other)
      [] rho k bs bool_sort a b;
    T.lemma_equality s bc eq other (Quantifier k bs t a) (Quantifier k' bs' t' b)
  | _ -> ()

(* ---------------------------------------------------------------------- *)
(* Int equality/order laws: the producer's triangle clauses and implied    *)
(* equalities over two Int terms x and y (arith_eq_adapter: x = y gives    *)
(* x <= y and x >= y, directly or on x + (-1)*y or (-1)*y + x against 0,  *)
(* and the two bounds give x = y back). x and y are any Int terms, read    *)
(* only as their typed scalar values in the same Sorted interpretation: an *)
(* opaque application, a nonlinear product or a sum is one value, matched  *)
(* by expression identity and never linearized. Formula-based, so the rule *)
(* label is never read.                                                    *)
(* ---------------------------------------------------------------------- *)

(* The operands l and r of an Int comparison read against the pair (x, y):
   l - r is x - y (Some true) or y - x (Some false), either directly or as a
   difference (AR.difference, either addition operand order) compared with
   the numeral 0. *)
let lemma_offset (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (x y l r:expr) (sign:bool)
  : Lemma (requires D.scoped [] l /\ D.scoped [] r /\ offset x y l r == Some sign)
          (ensures integer_value s bc eq other l - integer_value s bc eq other r ==
                   (if sign then integer_value s bc eq other x - integer_value s bc eq other y
                    else integer_value s bc eq other y - integer_value s bc eq other x)) =
  if l = x && r = y then ()
  else if l = y && r = x then ()
  else (
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_numeral s bc eq other [] rho 0 r;
    match AR.difference l with
    | Some (a, b) -> AR.lemma_difference s bc eq other [] rho l a b
    | None -> ())

let lemma_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (e x y:expr)
  : Lemma (requires D.scoped [] e /\ int_equation e == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s /\
                   (T.truth s bc eq other e <==>
                    integer_value s bc eq other x == integer_value s bc eq other y)) =
  match e with
  | App f [_; _] ->
    V.lemma_sort_eq (get_sort x) LA.int_s;
    V.lemma_sort_eq (get_sort y) LA.int_s;
    T.lemma_equality s bc eq other x y;
    AR.lemma_integer_equality s bc eq other [] (T.empty_environment (S.signature s)) x y
  | _ -> ()

let lemma_negated (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (e a:expr)
  : Lemma (requires D.scoped [] e /\ negated e == Some a)
          (ensures D.scoped [] a /\ T.truth s bc eq other e == not (T.truth s bc eq other a)) =
  match e with
  | App f [_] -> T.lemma_negation s bc eq other f a
  | _ -> ()

let lemma_implied_by_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (x y c:expr)
  : Lemma (requires D.scoped [] c /\ implied_by_equation x y c /\
                    integer_value s bc eq other x == integer_value s bc eq other y)
          (ensures T.truth s bc eq other c) =
  match LA.comparison c with
  | Some (rel, l, r) ->
    AR.lemma_int_comparison s bc eq other [] (T.empty_environment (S.signature s)) c rel l r;
    lemma_offset s bc eq other x y l r (Some?.v (offset x y l r))
  | None -> ()

let lemma_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (x y c:expr) (upper:bool)
  : Lemma (requires D.scoped [] c /\ bound x y c == Some upper /\ T.truth s bc eq other c)
          (ensures (if upper then integer_value s bc eq other x <= integer_value s bc eq other y
                    else integer_value s bc eq other y <= integer_value s bc eq other x)) =
  match LA.comparison c with
  | Some (rel, l, r) ->
    AR.lemma_int_comparison s bc eq other [] (T.empty_environment (S.signature s)) c rel l r;
    lemma_offset s bc eq other x y l r (Some?.v (offset x y l r))
  | None -> ()

(* A true literal of a clause makes the clause true. *)
let lemma_clause_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion lit:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem lit (DT.literals conclusion) /\ T.truth s bc eq other lit)
          (ensures T.truth s bc eq other conclusion) =
  DT.lemma_literal_member (T.truth s bc eq other) (DT.literals conclusion) lit;
  DT.lemma_literals s bc eq other conclusion

let rec lemma_literals_scoped (es:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] es /\ L.mem e es) (ensures D.scoped [] e) (decreases es) =
  match es with [] -> () | d :: rest -> if d <> e then lemma_literals_scoped rest e

let lemma_literals_of (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion)
          (ensures D.scoped_args [] (DT.literals conclusion)) =
  match conclusion with
  | App f es -> ()
  | _ -> ()

let lemma_equation_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (conclusion ne c:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem ne (DT.literals conclusion) /\ L.mem c (DT.literals conclusion) /\
                    equation_order ne c)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) ne;
  lemma_literals_scoped (DT.literals conclusion) c;
  let e = Some?.v (negated ne) in
  lemma_negated s bc eq other ne e;
  let x, y = Some?.v (int_equation e) in
  lemma_equation s bc eq other e x y;
  if T.truth s bc eq other ne then lemma_clause_member s bc eq other conclusion ne
  else (
    lemma_implied_by_equation s bc eq other x y c;
    lemma_clause_member s bc eq other conclusion c)

let lemma_antisymmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion e n1 n2:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem e (DT.literals conclusion) /\ L.mem n1 (DT.literals conclusion) /\
                    L.mem n2 (DT.literals conclusion) /\ antisymmetric e n1 n2)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) e;
  lemma_literals_scoped (DT.literals conclusion) n1;
  lemma_literals_scoped (DT.literals conclusion) n2;
  let x, y = Some?.v (int_equation e) in
  let c1 = Some?.v (negated n1) in
  let c2 = Some?.v (negated n2) in
  lemma_equation s bc eq other e x y;
  lemma_negated s bc eq other n1 c1;
  lemma_negated s bc eq other n2 c2;
  if T.truth s bc eq other n1 then lemma_clause_member s bc eq other conclusion n1
  else if T.truth s bc eq other n2 then lemma_clause_member s bc eq other conclusion n2
  else (
    lemma_bound s bc eq other x y c1 (Some?.v (bound x y c1));
    lemma_bound s bc eq other x y c2 (Some?.v (bound x y c2));
    lemma_clause_member s bc eq other conclusion e)

let lemma_order_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ order_clause conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match DT.literals conclusion with
  | [a; b] ->
    if equation_order a b then lemma_equation_order s bc eq other conclusion a b
    else lemma_equation_order s bc eq other conclusion b a
  | [a; b; c] ->
    if antisymmetric a b c then lemma_antisymmetric s bc eq other conclusion a b c
    else if antisymmetric b a c then lemma_antisymmetric s bc eq other conclusion b a c
    else lemma_antisymmetric s bc eq other conclusion c a b
  | _ -> ()

let rec lemma_has_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (x y:expr) (upper:bool) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ has_bound x y upper facts)
          (ensures (if upper then integer_value s bc eq other x <= integer_value s bc eq other y
                    else integer_value s bc eq other y <= integer_value s bc eq other x))
          (decreases facts) =
  match facts with
  | [] -> ()
  | e :: rest ->
    if bound x y e = Some upper then lemma_bound s bc eq other x y e upper
    else lemma_has_bound s bc eq other x y upper rest

let lemma_order_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\ order_equation facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let x, y = Some?.v (int_equation conclusion) in
  lemma_equation s bc eq other conclusion x y;
  lemma_has_bound s bc eq other x y true facts;
  lemma_has_bound s bc eq other x y false facts

(* ---------------------------------------------------------------------- *)
(* Real equality/order laws: the Real mirror of the Int clauses above       *)
(* ---------------------------------------------------------------------- *)

(* The same producer clauses over two Real terms x and y (arith_eq_adapter:
   not (x = y) \/ c with c = x <= y, x >= y, x = y, or any of them on
   x + (-1)*y or (-1)*y + x against 0, and (x = y) \/ not c1 \/ not c2 with
   c1 and c2 opposite bounds on x - y). The equation is the canonical Real
   equality and the comparisons and operands are the canonical Real ones
   (Z3.Arith.Real.Linear.real_equation, real_offset, real_bound: exact
   declaration identity, never a name). x and y are read only as their typed
   Real values in the same Sorted interpretation and matched by expression
   identity: an opaque application, a nonlinear product, a quotient or a
   to_real is one value, and nothing is linearized or searched. Strict
   comparisons are not implied by an equation and are no bound. The literals
   are at most three and the clause must be shallow (Z3.Quantifier.NnfReplay.shallow)
   before any comparison. Formula-based like the Int check, so the rule label
   is never read; the laws it reads are the Sorted Real laws. *)

(* not (x = y) \/ c, c implied by x = y. *)
let lemma_real_equation_sides (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (e x y:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] e /\ LIN.real_equation e == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.real_s /\
                   (T.truth s bc eq other e <==>
                    RL.real_at s bc eq other reals [] (T.empty_environment (S.signature s)) x ==
                    RL.real_at s bc eq other reals [] (T.empty_environment (S.signature s)) y)) =
  let rho = T.empty_environment (S.signature s) in
  LIN.lemma_comparison s bc eq other reals [] rho e x y LA.Eq;
  RO.lemma_numeric_at_real s bc eq other reals [] rho x;
  RO.lemma_numeric_at_real s bc eq other reals [] rho y

let lemma_real_equation_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (conclusion ne c:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\
                    L.mem ne (DT.literals conclusion) /\ L.mem c (DT.literals conclusion) /\
                    real_equation_order ne c)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) ne;
  lemma_literals_scoped (DT.literals conclusion) c;
  let e = Some?.v (negated ne) in
  lemma_negated s bc eq other ne e;
  let x, y = Some?.v (LIN.real_equation e) in
  lemma_real_equation_sides s bc eq other reals e x y;
  if T.truth s bc eq other ne then lemma_clause_member s bc eq other conclusion ne
  else (
    RO.lemma_real_implied_by_equation s bc eq other reals [] (T.empty_environment (S.signature s)) x y c;
    lemma_clause_member s bc eq other conclusion c)

let lemma_real_antisymmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (conclusion e n1 n2:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\
                    L.mem e (DT.literals conclusion) /\ L.mem n1 (DT.literals conclusion) /\
                    L.mem n2 (DT.literals conclusion) /\ real_antisymmetric e n1 n2)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) e;
  lemma_literals_scoped (DT.literals conclusion) n1;
  lemma_literals_scoped (DT.literals conclusion) n2;
  let x, y = Some?.v (LIN.real_equation e) in
  let c1 = Some?.v (negated n1) in
  let c2 = Some?.v (negated n2) in
  lemma_real_equation_sides s bc eq other reals e x y;
  lemma_negated s bc eq other n1 c1;
  lemma_negated s bc eq other n2 c2;
  if T.truth s bc eq other n1 then lemma_clause_member s bc eq other conclusion n1
  else if T.truth s bc eq other n2 then lemma_clause_member s bc eq other conclusion n2
  else (
    let rho = T.empty_environment (S.signature s) in
    RO.lemma_real_bound s bc eq other reals [] rho x y c1 (Some?.v (RO.real_bound x y c1));
    RO.lemma_real_bound s bc eq other reals [] rho x y c2 (Some?.v (RO.real_bound x y c2));
    lemma_clause_member s bc eq other conclusion e)

let lemma_real_order_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ real_order_clause conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match DT.literals conclusion with
  | [a; b] ->
    if real_equation_order a b then lemma_real_equation_order s bc eq other reals conclusion a b
    else lemma_real_equation_order s bc eq other reals conclusion b a
  | [a; b; c] ->
    if real_antisymmetric a b c then lemma_real_antisymmetric s bc eq other reals conclusion a b c
    else if real_antisymmetric b a c then lemma_real_antisymmetric s bc eq other reals conclusion b a c
    else lemma_real_antisymmetric s bc eq other reals conclusion c a b
  | _ -> ()

(* ---------------------------------------------------------------------- *)
(* Guarded Int div/mod clauses                                              *)
(* ---------------------------------------------------------------------- *)

(* z3's arithmetic div/mod axioms for a non-numeral divisor d, as the
   producer states them (premise-free th-lemma clauses), over any two Int
   terms x and d, with q = div x d and m = mod x d the CANONICAL declarations
   (Z3.Arith.Integer.DivisionSoundness.classify: exact name, kind tag, domain, range and
   parameters, never a name alone):

     d = 0   \/ m >= 0
     d <= 0  \/ m + (-1)*d <= -1        (AR.difference: either operand order)
     d >= 0  \/ m + d <= -1
     d = 0   \/ x = d*q + m             (and the sides of the equation swapped)

   with the guard against the canonical Int numeral 0, the bound against the
   canonical Int numeral -1, + and * the canonical Int operators (two
   operands) and the guard's d the very d of the division. x and d are read
   only as their typed Int values in the same Sorted interpretation, matched
   by expression identity: an opaque application, a datatype accessor or a
   product is one value. Each clause is a theorem of every Sorted model
   satisfying the division laws (Z3.Arith.Integer.DivisionSoundness.division_laws: the
   Euclidean quotient and remainder at a NONZERO divisor, nothing at zero),
   because the guard is false exactly where the divisor is nonzero (and of the
   sign the bound needs); a clause with another guard, bound, operand order
   or declaration is not recognized. The unguarded identity of a division
   with its div0/mod0 alias is not a clause of this shape and is not proved.
   The clause is two literals and must be shallow (Z3.Quantifier.NnfReplay.shallow)
   before any comparison. Formula-based like the Int and Real order clauses,
   so the rule label is never read. *)

(* d = 0 \/ mod x d >= 0 *)
let lemma_remainder_lower (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_lower guard body)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) guard;
  lemma_literals_scoped (DT.literals conclusion) body;
  let rho = T.empty_environment (S.signature s) in
  match LA.comparison body with
  | Some (LA.Ge, m, z) ->
    AR.lemma_int_comparison s bc eq other [] rho body LA.Ge m z;
    AR.lemma_int_numeral s bc eq other [] rho 0 z;
    let x, d = Some?.v (DV.remainder_arguments m) in
    DV.lemma_zero_guard s bc eq other [] rho d guard;
    DV.lemma_remainder_arguments s bc eq other [] rho m x d;
    if T.truth s bc eq other guard then lemma_clause_member s bc eq other conclusion guard
    else (
      DV.lemma_euclid (integer_value s bc eq other x) (integer_value s bc eq other d);
      lemma_clause_member s bc eq other conclusion body)
  | _ -> ()

let lemma_remainder_upper_positive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_positive guard body)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) guard;
  lemma_literals_scoped (DT.literals conclusion) body;
  let rho = T.empty_environment (S.signature s) in
  match LA.comparison body with
  | Some (LA.Le, l, r) ->
    AR.lemma_int_comparison s bc eq other [] rho body LA.Le l r;
    AR.lemma_int_numeral s bc eq other [] rho (-1) r;
    let m, d = Some?.v (AR.difference l) in
    AR.lemma_difference s bc eq other [] rho l m d;
    let x, _ = Some?.v (DV.remainder_arguments m) in
    DV.lemma_sign_guard s bc eq other [] rho LA.Le d guard;
    DV.lemma_remainder_arguments s bc eq other [] rho m x d;
    if T.truth s bc eq other guard then lemma_clause_member s bc eq other conclusion guard
    else (
      DV.lemma_euclid (integer_value s bc eq other x) (integer_value s bc eq other d);
      lemma_clause_member s bc eq other conclusion body)
  | _ -> ()

let lemma_remainder_upper_negative (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_negative guard body)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) guard;
  lemma_literals_scoped (DT.literals conclusion) body;
  let rho = T.empty_environment (S.signature s) in
  match LA.comparison body with
  | Some (LA.Le, l, r) ->
    AR.lemma_int_comparison s bc eq other [] rho body LA.Le l r;
    AR.lemma_int_numeral s bc eq other [] rho (-1) r;
    (match l with
     | App f [m; d] ->
       AR.lemma_int_binary s bc eq other [] rho f m d LA.Add;
       let x, _ = Some?.v (DV.remainder_arguments m) in
       DV.lemma_sign_guard s bc eq other [] rho LA.Ge d guard;
       DV.lemma_remainder_arguments s bc eq other [] rho m x d;
       if T.truth s bc eq other guard then lemma_clause_member s bc eq other conclusion guard
       else (
         DV.lemma_euclid (integer_value s bc eq other x) (integer_value s bc eq other d);
         lemma_clause_member s bc eq other conclusion body)
     | _ -> ())
  | _ -> ()

let lemma_remainder_upper_constant (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_constant guard body)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) guard;
  lemma_literals_scoped (DT.literals conclusion) body;
  let rho = T.empty_environment (S.signature s) in
  match LA.comparison body with
  | Some (LA.Le, m, c) ->
    AR.lemma_int_comparison s bc eq other [] rho body LA.Le m c;
    let x, d = Some?.v (DV.remainder_arguments m) in
    let limit = Some?.v (DV.numeral_of c) in
    let k = Some?.v (DV.numeral_of d) in
    AR.lemma_int_numeral s bc eq other [] rho limit c;
    DV.lemma_zero_guard s bc eq other [] rho d guard;
    DV.lemma_remainder_arguments s bc eq other [] rho m x d;
    AR.lemma_int_numeral s bc eq other [] rho k d;
    if T.truth s bc eq other guard then lemma_clause_member s bc eq other conclusion guard
    else (
      DV.lemma_euclid (integer_value s bc eq other x) k;
      lemma_clause_member s bc eq other conclusion body)
  | _ -> ()

let lemma_decomposed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (x sum guard:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] sum /\ D.scoped [] guard /\
                    decomposed x sum guard /\ D.scoped [] x /\
                    ~(T.truth s bc eq other guard))
          (ensures integer_value s bc eq other x == integer_value s bc eq other sum) =
  let rho = T.empty_environment (S.signature s) in
  match sum with
  | App f [p; m] ->
    AR.lemma_int_binary s bc eq other [] rho f p m LA.Add;
    (match p with
     | App g [d; q] ->
       AR.lemma_int_binary s bc eq other [] rho g d q LA.Mul;
       DV.lemma_zero_guard s bc eq other [] rho d guard;
       DV.lemma_quotient_arguments s bc eq other [] rho q x d;
       DV.lemma_remainder_arguments s bc eq other [] rho m x d;
       DV.lemma_euclid (integer_value s bc eq other x) (integer_value s bc eq other d)
     | _ -> ())
  | _ -> ()

let lemma_remainder_decomposition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_decomposition guard body)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) guard;
  lemma_literals_scoped (DT.literals conclusion) body;
  match int_equation body with
  | Some (a, b) ->
    lemma_equation s bc eq other body a b;
    if T.truth s bc eq other guard then lemma_clause_member s bc eq other conclusion guard
    else (
      if decomposed a b guard then lemma_decomposed s bc eq other a b guard
      else lemma_decomposed s bc eq other b a guard;
      lemma_clause_member s bc eq other conclusion body)
  | None -> ()

let lemma_division_literals (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    division_literals guard body)
          (ensures T.truth s bc eq other conclusion) =
  if remainder_lower guard body then lemma_remainder_lower s bc eq other conclusion guard body
  else if remainder_upper_positive guard body then lemma_remainder_upper_positive s bc eq other conclusion guard body
  else if remainder_upper_negative guard body then lemma_remainder_upper_negative s bc eq other conclusion guard body
  else if remainder_upper_constant guard body then lemma_remainder_upper_constant s bc eq other conclusion guard body
  else lemma_remainder_decomposition s bc eq other conclusion guard body

let lemma_division_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (conclusion:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    division_clause conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match DT.literals conclusion with
  | [a; b] ->
    if division_literals a b then lemma_division_literals s bc eq other conclusion a b
    else lemma_division_literals s bc eq other conclusion b a
  | _ -> ()

(* ---------------------------------------------------------------------- *)
(* Term if-then-else branch clauses                                         *)
(* ---------------------------------------------------------------------- *)

(* The producer's two clauses of a term choice (smt_internalizer,
   internalize_ite_term): (not c) \/ t = (ite c t u) and c \/ u = (ite c t u).
   A theorem of the same Sorted interpretation: the canonical choice
   evaluates to the branch its condition selects and the canonical equality
   reflects that value. No symbol is introduced and the interpretation is not
   extended. Any branch sort, either equality orientation, either literal
   order. *)

(* lit holds exactly when c does not: lit is (not c), or c is (not lit). *)
let lemma_branch_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (lit v ch:expr)
  : Lemma (requires D.scoped [] lit /\ D.scoped [] ch /\ branch_equation lit v ch /\
                    not (T.truth s bc eq other lit))
          (ensures D.scoped [] v /\ get_sort ch == get_sort v /\
                   T.evaluate s bc eq other ch == T.evaluate s bc eq other v) =
  match ch with
  | App g [c; t; u] ->
    assert (g == T.ite_decl (get_sort t));
    V.lemma_sort_eq (get_sort c) bool_sort;
    V.lemma_sort_eq (get_sort u) (get_sort t);
    let rho = T.empty_environment (S.signature s) in
    T.lemma_evaluate_core_at s bc eq other [] rho g [c; t; u];
    assert_norm (T.evaluate_arguments_at s bc eq other [] rho [c; t; u] [bool_sort; get_sort t; get_sort t] ==
                 [T.evaluate_at s bc eq other [] rho c; T.evaluate_at s bc eq other [] rho t;
                  T.evaluate_at s bc eq other [] rho u]);
    (match negated lit with
     | Some a -> if a = c then lemma_negated s bc eq other lit a
     | None -> ());
    (match negated c with
     | Some a -> if a = lit then lemma_negated s bc eq other c a
     | None -> ())
  | _ -> ()

let lemma_branch_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (lit e:expr)
  : Lemma (requires D.scoped [] lit /\ D.scoped [] e /\ branch_literal lit e /\
                    not (T.truth s bc eq other lit))
          (ensures T.truth s bc eq other e) =
  match e with
  | App f [a; b] ->
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b;
    if branch_equation lit a b then lemma_branch_equation s bc eq other lit a b
    else lemma_branch_equation s bc eq other lit b a
  | _ -> ()

let lemma_choice_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ choice_clause conclusion)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  match DT.literals conclusion with
  | [a; b] ->
    lemma_literals_scoped (DT.literals conclusion) a;
    lemma_literals_scoped (DT.literals conclusion) b;
    if T.truth s bc eq other a then lemma_clause_member s bc eq other conclusion a
    else if T.truth s bc eq other b then lemma_clause_member s bc eq other conclusion b
    else if branch_literal a b then lemma_branch_literal s bc eq other a b
    else lemma_branch_literal s bc eq other b a
  | _ -> ()

(* ---------------------------------------------------------------------- *)
(* Boolean or-gate definition clauses                                       *)
(* ---------------------------------------------------------------------- *)

(* The producer's clauses for a Boolean gate g = (or x1 ... xn), the
   def-axiom of an `or` subterm: or-intro (or g l), l the complement of a
   disjunct x_i, and or-elim (or (not g) x1 ... xn), the literals after
   (not g) exactly the disjuncts of g, in order. Tautologies of the same
   Sorted interpretation, checked structurally on the canonical or/not
   declarations (T.classify fixes their Boolean argument and result sorts)
   and exact expression identity. No cut, truth table or boundary search, so
   a gate whose shared disjunct the bounded propositional cut would read at
   two depths is still decided, linearly in the clause size. *)

(* The disjuncts of a canonical `or`. *)
let rec lemma_has_complement (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (l:expr) (xs:list expr)
  : Lemma (requires D.scoped [] l /\ D.scoped_args [] xs /\ has_complement l xs /\
                    not (T.truth s bc eq other l))
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom xs))
          (decreases xs) =
  match xs with
  | x :: rest ->
    if complement l x then (
      (match negated l with Some a -> if a = x then lemma_negated s bc eq other l a | None -> ());
      (match negated x with Some a -> if a = l then lemma_negated s bc eq other x a | None -> ());
      DT.lemma_literal_member (T.truth s bc eq other) xs x)
    else lemma_has_complement s bc eq other l rest
  | [] -> ()

let lemma_or_intro (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (conclusion g l:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem g (DT.literals conclusion) /\ L.mem l (DT.literals conclusion) /\ or_intro g l)
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  lemma_literals_scoped (DT.literals conclusion) g;
  lemma_literals_scoped (DT.literals conclusion) l;
  if T.truth s bc eq other l then lemma_clause_member s bc eq other conclusion l
  else match g with
  | App f xs ->
    lemma_has_complement s bc eq other l xs;
    T.lemma_nary s bc eq other f xs B.Or;
    lemma_clause_member s bc eq other conclusion g
  | _ -> ()

let lemma_or_elim (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    or_elim (DT.literals conclusion))
          (ensures T.truth s bc eq other conclusion) =
  lemma_literals_of conclusion;
  DT.lemma_literals s bc eq other conclusion;
  match DT.literals conclusion with
  | n :: ys ->
    lemma_literals_scoped (DT.literals conclusion) n;
    let g = Some?.v (negated n) in
    lemma_negated s bc eq other n g;
    (match g with
     | App f xs -> T.lemma_nary s bc eq other f xs B.Or
     | _ -> ())
  | [] -> ()

let lemma_gate_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ gate_clause conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match DT.literals conclusion with
  | [a; b] ->
    if or_intro a b then lemma_or_intro s bc eq other conclusion a b
    else if or_intro b a then lemma_or_intro s bc eq other conclusion b a
    else lemma_or_elim s bc eq other conclusion
  | _ -> lemma_or_elim s bc eq other conclusion

let lemma_direct_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ direct_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if D.scoped [] conclusion && get_sort conclusion = bool_sort && DT.simple_consequence facts conclusion then
    DT.lemma_simple_consequence s bc eq other facts conclusion
  else if equality_consequence s facts conclusion then (
    match conclusion with
    | App _ [a; b] ->
      lemma_equal s bc eq other 8 facts a b;
      T.lemma_same_value s bc eq other a b;
      T.lemma_equality s bc eq other a b
    | _ -> ())
  else if D.scoped [] conclusion && quantifier_equality conclusion then
    lemma_quantifier_equality s bc eq other conclusion
  else if negative_exhaustion s facts then lemma_negative_exhaustion s bc eq other facts
  else if cyclic_conflict s facts then lemma_cyclic_conflict s bc eq other facts
  else if reconstruction_conflict s facts facts then lemma_reconstruction_conflict s bc eq other facts facts
  else if DT.consequence s facts conclusion then DT.lemma_consequence s bc eq other facts conclusion
  else if order_clause conclusion then lemma_order_clause s bc eq other conclusion
  else if order_equation facts conclusion then lemma_order_equation s bc eq other facts conclusion
  else if choice_clause conclusion then lemma_choice_clause s bc eq other conclusion
  else lemma_gate_clause s bc eq other conclusion

let rec lemma_propagate_scoped (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (fuel:nat) (facts:list expr) (conclusion:expr)
                               (scoped:bool{scoped == D.scoped [] conclusion})
  : Lemma (requires D.scoped [] conclusion /\ T.truths s bc eq other facts /\
                    propagate_scoped s fuel facts conclusion scoped)
          (ensures T.truth s bc eq other conclusion)
          (decreases fuel) =
  if direct_consequence s facts conclusion then lemma_direct_consequence s bc eq other facts conclusion
  else if fuel > 0 then
    match TN.constructor_premise facts with
    | Some (source, target) ->
      lemma_constructor_premise s bc eq other facts source target;
      lemma_replace_facts s bc eq other source target facts;
      lemma_replace s bc eq other source target conclusion;
      let conclusion' = TN.replace source target conclusion in
      lemma_propagate_scoped s bc eq other (fuel - 1)
        (TN.replace_args source target facts) conclusion' (D.scoped [] conclusion')
    | None -> ()

let lemma_propagate (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (facts:list expr) (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ T.truths s bc eq other facts /\
                    propagate s fuel facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  lemma_propagate_scoped s bc eq other fuel facts conclusion (D.scoped [] conclusion)

let lemma_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  lemma_propagate s bc eq other 8 facts conclusion

let lemma_observational_proposition (#base:sort -> Type0) (s:S.checked_schema)
                                    (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                    (other:V.interpretation base (S.signature s))
                                    (a:expr{D.scoped [] a}) (b:expr{D.scoped [] b})
  : Lemma (requires T.observations_agree_at s bc eq other []
                      (T.empty_environment (S.signature s)) a b)
          (ensures T.truth s bc eq other (proposition (U.Observational a b))) =
  T.lemma_observations_values_at s bc eq other [] (T.empty_environment (S.signature s)) a b;
  T.lemma_equality s bc eq other a b

let rec lemma_boolean_expressions (s:S.checked_schema) (es:list expr)
  : Lemma (requires boolean_expressions s es)
          (ensures D.scoped_args [] es /\
                   (forall (e:expr). L.mem e es ==> get_sort e == bool_sort))
          (decreases es) =
  match es with [] -> () | _ :: rest -> lemma_boolean_expressions s rest

let lemma_scoped_proposition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (p:U.checked_fact)
  : Lemma (requires fact_valid s p)
          (ensures D.scoped [] (scoped_proposition p) /\
                   T.truth s bc eq other (scoped_proposition p) == fact_holds s bc eq other p) =
  lemma_boolean_expressions s p.hypotheses;
  DT.lemma_boolean_domain p.hypotheses;
  assert (D.scoped [] (App (R.and_decl p.hypotheses) p.hypotheses));
  assert (D.scoped [] (proposition p.conclusion));
  assert (get_sort (proposition p.conclusion) == bool_sort);
  assert (D.scoped [] (scoped_proposition p));
  DT.lemma_conjunction s bc eq other p.hypotheses;
  T.lemma_truths s bc eq other p.hypotheses;
  T.lemma_evaluate_core s bc eq other implies_decl [
    App (R.and_decl p.hypotheses) p.hypotheses;
    proposition p.conclusion]

let rec lemma_scoped_propositions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (ps:list U.checked_fact)
  : Lemma (requires facts_valid s ps /\ facts_hold s bc eq other ps)
          (ensures T.truths s bc eq other (scoped_propositions ps))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    lemma_scoped_proposition s bc eq other p;
    lemma_scoped_propositions s bc eq other rest

let rec lemma_truth_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (es:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other es /\ L.mem e es)
          (ensures T.truth s bc eq other e)
          (decreases es) =
  match es with [] -> () | x :: rest -> if x <> e then lemma_truth_member s bc eq other rest e

let rec lemma_truths_valuation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs:list expr)
  : Lemma (T.truths s bc eq other xs == CS.conj_holds (T.truth s bc eq other) xs)
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_truths_valuation s bc eq other rest

let lemma_hypothesis_union (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs ys:list expr)
  : Lemma (requires T.truths s bc eq other (U.add_hypotheses xs ys))
          (ensures T.truths s bc eq other xs /\ T.truths s bc eq other ys) =
  lemma_truths_valuation s bc eq other (U.add_hypotheses xs ys);
  H.lemma_union (T.truth s bc eq other) xs ys;
  lemma_truths_valuation s bc eq other xs;
  lemma_truths_valuation s bc eq other ys

let rec lemma_premise_hypotheses (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (ps:list U.checked_fact)
  : Lemma (requires facts_hold s bc eq other ps /\
                    T.truths s bc eq other (U.premise_hypotheses ps))
          (ensures T.truths s bc eq other (propositions ps))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    lemma_hypothesis_union s bc eq other p.hypotheses (U.premise_hypotheses rest);
    lemma_premise_hypotheses s bc eq other rest

let lemma_discharged (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (h conclusion:expr)
  : Lemma (requires boolean_expression s h /\ boolean_expression s conclusion /\
                    not (T.truth s bc eq other conclusion) /\
                    DT.eliminated (conclusion :: DT.literals conclusion) h)
          (ensures T.truth s bc eq other h) =
  DT.lemma_literals s bc eq other conclusion;
  let clause = conclusion :: DT.literals conclusion in
  if L.mem (R.mk_not_expr h) clause then (
    if T.truth s bc eq other (R.mk_not_expr h) then
      DT.lemma_literal_member (T.truth s bc eq other) clause (R.mk_not_expr h);
    T.lemma_negation s bc eq other R.not_decl h)
  else match h with
  | App f [a] ->
    if T.truth s bc eq other a then DT.lemma_literal_member (T.truth s bc eq other) clause a;
    T.lemma_negation s bc eq other f a
  | _ -> ()

let rec lemma_remaining_hypotheses (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (hyps:list expr) (conclusion:expr)
  : Lemma (requires boolean_expressions s hyps /\ boolean_expression s conclusion /\
                    not (T.truth s bc eq other conclusion) /\
                    T.truths s bc eq other (remaining_hypotheses hyps conclusion))
          (ensures T.truths s bc eq other hyps)
          (decreases hyps) =
  match hyps with
  | [] -> ()
  | h :: rest ->
    if DT.eliminated (conclusion :: DT.literals conclusion) h then lemma_discharged s bc eq other h conclusion;
    lemma_remaining_hypotheses s bc eq other rest conclusion

let rec lemma_context_union (s:S.checked_schema) (xs ys:list expr)
  : Lemma (requires boolean_expressions s xs /\ boolean_expressions s ys)
          (ensures boolean_expressions s (U.add_hypotheses xs ys))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_context_union s rest (if L.mem x ys then ys else x :: ys)

let rec lemma_premise_context (s:S.checked_schema) (ps:list U.checked_fact)
  : Lemma (requires facts_valid s ps)
          (ensures boolean_expressions s (U.premise_hypotheses ps))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    lemma_premise_context s rest;
    lemma_context_union s p.hypotheses (U.premise_hypotheses rest)

let rec lemma_remaining_context (s:S.checked_schema) (hyps:list expr) (conclusion:expr)
  : Lemma (requires boolean_expressions s hyps)
          (ensures boolean_expressions s (remaining_hypotheses hyps conclusion) /\
                   boolean_expressions s (U.remaining_hypotheses hyps conclusion))
          (decreases hyps) =
  match hyps with
  | [] -> ()
  | _ :: rest -> lemma_remaining_context s rest conclusion

let rec lemma_arithmetic_assumptions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                    (facts lits:list expr)
  : Lemma (requires T.truths s bc eq other facts /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures AR.assumptions_hold s bc eq other
            (L.map Z3.Arith.Linear.Syntax.positive_literal facts @
             L.map Z3.Arith.Linear.Syntax.negative_literal lits))
          (decreases %[facts; lits]) =
  match facts with
  | _ :: rest -> lemma_arithmetic_assumptions s bc eq other rest lits
  | [] ->
    (match lits with
     | [] -> ()
     | _ :: rest -> lemma_arithmetic_assumptions s bc eq other [] rest)

(* ---------------------------------------------------------------------- *)
(* Coefficient-free linear Int consequences                                 *)
(* ---------------------------------------------------------------------- *)

(* The producer's implied Int equalities and bound conflicts carry no Farkas
   coefficients (only its arith farkas/bound steps do). The checker
   recomputes them from the step's own formulas: the existing bounded search
   LA.synthesize (unchanged and untrusted: at most 32 literals, 16
   elimination rounds and 128 rows) proposes weights for the premises with
   one target negated, and the existing typed check AR.check_contradiction
   validates them against exactly those literals (one weight per literal,
   signs and orientation, the strict-Int rounding, atoms by expression
   identity, closed scope, Int comparisons only, every contribution). A
   failed or wrong search leaves the step open. Only the entry formula and
   the premise propositions are read, never the rule label or a payload;
   the two bounds below are internal checker terms. *)

(* Every literal an Int comparison or its negation (AR.integer_formula):
   Real, mixed and non-arithmetic literals are refused before any search. *)
let lemma_int_bounds (x y:expr)
  : Lemma (requires get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures LA.comparison (int_le x y) == Some (LA.Le, x, y) /\
                   LA.comparison (int_ge x y) == Some (LA.Ge, x, y) /\
                   R.formula_clause (int_le x y) == [int_le x y] /\
                   R.formula_clause (int_ge x y) == [int_ge x y]) =
  ()

(* Int equations use two checked bounds and antisymmetry. Unit conclusions
   and false use one checked refutation. Bound the conclusion before
   extracting its clause. *)
let lemma_refutes (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ refutes facts c /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (R.formula_clause c))))
          (ensures False) =
  lemma_arithmetic_assumptions s bc eq other facts (R.formula_clause c);
  AR.lemma_check_contradiction s bc eq other (LA.assumptions c facts) (Some?.v (LA.synthesize c facts))

let lemma_false_clause (truth:expr -> GTot bool)
  : Lemma (not (B.geval_args truth B.Or (L.map B.Atom (R.formula_clause R.false_expr)))) =
  assert_norm (R.formula_clause R.false_expr == []);
  assert_norm (B.geval_args truth B.Or [] == false)

(* A refuted unit clause is true. *)
let lemma_unit_refuted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ refutes facts c /\ R.formula_clause c == [c])
          (ensures T.truth s bc eq other c) =
  if not (T.truth s bc eq other c) then (
    assert_norm (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom [c]) ==
                 B.combine B.Or (T.truth s bc eq other c) (B.neutral B.Or));
    lemma_refutes s bc eq other facts c)

let lemma_linear_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    linear_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  match int_equation conclusion with
  | Some (x, y) ->
    let le = int_le x y in
    let ge = int_ge x y in
    lemma_equation s bc eq other conclusion x y;
    lemma_int_bounds x y;
    assert (R.formula_clause le == [le] /\ R.formula_clause ge == [ge]);
    lemma_unit_refuted s bc eq other facts le;
    lemma_unit_refuted s bc eq other facts ge;
    assert (LA.comparison le == Some (LA.Le, x, y) /\ LA.comparison ge == Some (LA.Ge, x, y));
    assert (has_bound x y true [le; ge] /\ has_bound x y false [le; ge]);
    lemma_order_equation s bc eq other [le; ge] conclusion
  | None ->
    if conclusion = R.false_expr then (
      assert_norm (R.formula_clause R.false_expr == []);
      lemma_refutes s bc eq other facts R.false_expr)
    else lemma_unit_refuted s bc eq other facts conclusion

let lemma_cut_refutation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (facts:list expr) (conclusion:expr) (weights:list LA.coefficient)
  : Lemma (requires T.truths s bc eq other facts /\
                    AR.check_contradiction (LA.assumptions conclusion facts) weights /\
                    not (B.geval_args (T.truth s bc eq other) B.Or
                           (L.map B.Atom (R.formula_clause conclusion))))
          (ensures False) =
  lemma_arithmetic_assumptions s bc eq other facts (R.formula_clause conclusion);
  AR.lemma_check_contradiction s bc eq other (LA.assumptions conclusion facts) weights

let rec lemma_integer_cut_steps (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (steps:list IC.step) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ check_integer_cut_steps steps facts)
          (ensures T.truths s bc eq other (integer_cut_facts steps facts))
          (decreases steps) =
  match steps with
  | [] -> ()
  | step :: rest ->
    if not (T.truth s bc eq other step.IC.bound) then (
      assert_norm (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom [step.IC.bound]) ==
                   B.combine B.Or (T.truth s bc eq other step.IC.bound) (B.neutral B.Or));
      lemma_cut_refutation s bc eq other facts step.IC.bound step.IC.weights);
    DT.lemma_truths_append s bc eq other facts [step.IC.bound];
    lemma_integer_cut_steps s bc eq other rest (facts @ [step.IC.bound])

let lemma_integer_cut (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ check_integer_cut facts)
          (ensures False) =
  let certificate = Some?.v (IC.synthesize R.false_expr facts) in
  lemma_integer_cut_steps s bc eq other certificate.IC.steps facts;
  assert_norm (R.formula_clause R.false_expr == []);
  lemma_cut_refutation s bc eq other (integer_cut_facts certificate.IC.steps facts)
    R.false_expr certificate.IC.refutation

let lemma_int_constant_shape (n:int)
  : Lemma (ensures D.scoped [] (int_constant n) /\ get_sort (int_constant n) == LA.int_s /\
                   AR.int_numeral n (int_constant n)) =
  assert_norm (D.scoped [] (int_constant n));
  assert_norm (get_sort (int_constant n) == LA.int_s);
  assert_norm (AR.int_numeral n (int_constant n))

let lemma_int_equation_shape (x y:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (R.mk_eq_expr x y) /\
                   int_equation (R.mk_eq_expr x y) == Some (x, y)) =
  assert_norm (sort_eq LA.int_s LA.int_s);
  assert (sorts_match [x; y] [LA.int_s; LA.int_s]);
  assert (D.scoped_args [] [x; y])

let lemma_int_product_domain (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ SI.classify f == SI.Calculate LA.Mul)
          (ensures f.domain == [LA.int_s; LA.int_s] /\ f.range == LA.int_s) =
  assert (sorts_match [x; y] f.domain);
  assert (SI.integer_sorts f.domain);
  match f.domain with
  | a :: b :: rest ->
    assert (rest == []);
    assert (SI.integer_sorts [b])
  | _ -> ()

let lemma_int_application_shape (f:func_decl) (x y:expr)
  : Lemma (requires f.domain == [LA.int_s; LA.int_s] /\ f.range == LA.int_s /\
                    D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (App f [x; y]) /\ get_sort (App f [x; y]) == LA.int_s) =
  assert_norm (sort_eq LA.int_s LA.int_s);
  assert (sorts_match [x; y] f.domain);
  assert (D.scoped_args [] [x; y])

let lemma_int_bound_shape (lower:bool) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == LA.int_s)
          (ensures AR.int_numeral 0 int_zero /\ D.scoped [] (int_bound lower e) /\
                   LA.comparison (int_bound lower e) == Some ((if lower then LA.Ge else LA.Le), e, int_zero) /\
                   R.formula_clause (int_bound lower e) == [int_bound lower e]) =
  assert_norm (get_sort int_zero == LA.int_s);
  assert_norm (AR.int_numeral 0 int_zero);
  if lower then assert (LA.application
    { decl_name = ">="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
    [e; int_zero] bool_sort ">=" Z3.Ast.Tags.op_arith_ge)
  else assert (LA.application
    { decl_name = "<="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_le; int_params = [] }
    [e; int_zero] bool_sort "<=" Z3.Ast.Tags.op_arith_le)

let lemma_int_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (facts:list expr) (lower:bool) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] e /\ get_sort e == LA.int_s /\
                    refutes facts (int_bound lower e))
          (ensures (if lower then integer_value s bc eq other e >= 0 else integer_value s bc eq other e <= 0)) =
  let rho = T.empty_environment (S.signature s) in
  lemma_int_bound_shape lower e;
  lemma_unit_refuted s bc eq other facts (int_bound lower e);
  AR.lemma_int_comparison s bc eq other [] rho (int_bound lower e) (if lower then LA.Ge else LA.Le) e int_zero;
  AR.lemma_int_numeral s bc eq other [] rho 0 int_zero

let lemma_int_strict_bound_shape (lower:bool) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == LA.int_s)
          (ensures AR.int_numeral 1 int_one /\ AR.int_numeral (-1) int_minus_one /\
                   D.scoped [] (int_strict_bound lower e) /\
                   LA.comparison (int_strict_bound lower e) ==
                     Some ((if lower then LA.Ge else LA.Le), e, (if lower then int_one else int_minus_one)) /\
                   R.formula_clause (int_strict_bound lower e) == [int_strict_bound lower e]) =
  assert_norm (get_sort int_one == LA.int_s);
  assert_norm (get_sort int_minus_one == LA.int_s);
  assert_norm (AR.int_numeral 1 int_one);
  assert_norm (AR.int_numeral (-1) int_minus_one);
  if lower then assert (LA.application
    { decl_name = ">="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
    [e; int_one] bool_sort ">=" Z3.Ast.Tags.op_arith_ge)
  else assert (LA.application
    { decl_name = "<="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_le; int_params = [] }
    [e; int_minus_one] bool_sort "<=" Z3.Ast.Tags.op_arith_le)

let lemma_int_strict_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (lower:bool) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] e /\ get_sort e == LA.int_s /\
                    refutes facts (int_strict_bound lower e))
          (ensures (if lower then integer_value s bc eq other e >= 1 else integer_value s bc eq other e <= -1)) =
  let rho = T.empty_environment (S.signature s) in
  lemma_int_strict_bound_shape lower e;
  lemma_unit_refuted s bc eq other facts (int_strict_bound lower e);
  AR.lemma_int_comparison s bc eq other [] rho (int_strict_bound lower e)
    (if lower then LA.Ge else LA.Le) e (if lower then int_one else int_minus_one);
  AR.lemma_int_numeral s bc eq other [] rho (if lower then 1 else (-1)) (if lower then int_one else int_minus_one)

#push-options "--smtencoding.nl_arith_repr native --using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_int_multiply_nonnegative (x y:int)
  : Lemma (requires (x >= 0 /\ y >= 0) \/ (x <= 0 /\ y <= 0)) (ensures x * y >= 0) = ()

let lemma_int_multiply_nonpositive (x y:int)
  : Lemma (requires (x >= 0 /\ y <= 0) \/ (x <= 0 /\ y >= 0)) (ensures x * y <= 0) = ()

let lemma_int_multiply_positive (x y:int)
  : Lemma (requires (x >= 1 /\ y >= 1) \/ (x <= -1 /\ y <= -1)) (ensures x * y >= 1) = ()

let lemma_int_multiply_negative (x y:int)
  : Lemma (requires (x >= 1 /\ y <= -1) \/ (x <= -1 /\ y >= 1)) (ensures x * y <= -1) = ()

let lemma_int_multiply_zero (x y:int)
  : Lemma (requires x == 0 \/ y == 0) (ensures x * y == 0) = ()

let lemma_int_multiply_constant (x y n:int) (left:bool)
  : Lemma (requires (if left then x else y) == n)
          (ensures x * y == n * (if left then y else x) /\
                   (n == 1 ==> x * y == (if left then y else x))) = ()
#pop-options

let lemma_nonnegative_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ nonnegative_int_product facts p)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    if refutes facts (int_bound true x) && refutes facts (int_bound true y) then (
      lemma_int_bound s bc eq other facts true x;
      lemma_int_bound s bc eq other facts true y)
    else (
      lemma_int_bound s bc eq other facts false x;
      lemma_int_bound s bc eq other facts false y);
    lemma_int_multiply_nonnegative (integer_value s bc eq other x) (integer_value s bc eq other y);
    lemma_int_bound_shape true p;
    AR.lemma_int_comparison s bc eq other [] rho (int_ge p int_zero) LA.Ge p int_zero;
    AR.lemma_int_numeral s bc eq other [] rho 0 int_zero;
    assert (T.truth s bc eq other (int_ge p int_zero));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_ge p int_zero :: facts) R.false_expr
  | _ -> ()

let lemma_nonpositive_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ nonpositive_int_product facts p)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    if refutes facts (int_bound true x) && refutes facts (int_bound false y) then (
      lemma_int_bound s bc eq other facts true x;
      lemma_int_bound s bc eq other facts false y)
    else (
      lemma_int_bound s bc eq other facts false x;
      lemma_int_bound s bc eq other facts true y);
    lemma_int_multiply_nonpositive (integer_value s bc eq other x) (integer_value s bc eq other y);
    lemma_int_bound_shape false p;
    AR.lemma_int_comparison s bc eq other [] rho (int_le p int_zero) LA.Le p int_zero;
    AR.lemma_int_numeral s bc eq other [] rho 0 int_zero;
    assert (T.truth s bc eq other (int_le p int_zero));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_le p int_zero :: facts) R.false_expr
  | _ -> ()

let lemma_positive_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ positive_int_product facts p)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    if refutes facts (int_strict_bound true x) && refutes facts (int_strict_bound true y) then (
      lemma_int_strict_bound s bc eq other facts true x;
      lemma_int_strict_bound s bc eq other facts true y)
    else (
      lemma_int_strict_bound s bc eq other facts false x;
      lemma_int_strict_bound s bc eq other facts false y);
    lemma_int_multiply_positive (integer_value s bc eq other x) (integer_value s bc eq other y);
    lemma_int_strict_bound_shape true p;
    AR.lemma_int_comparison s bc eq other [] rho (int_ge p int_one) LA.Ge p int_one;
    AR.lemma_int_numeral s bc eq other [] rho 1 int_one;
    assert (T.truth s bc eq other (int_ge p int_one));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_ge p int_one :: facts) R.false_expr
  | _ -> ()

let lemma_negative_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ negative_int_product facts p)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    if refutes facts (int_strict_bound true x) && refutes facts (int_strict_bound false y) then (
      lemma_int_strict_bound s bc eq other facts true x;
      lemma_int_strict_bound s bc eq other facts false y)
    else (
      lemma_int_strict_bound s bc eq other facts false x;
      lemma_int_strict_bound s bc eq other facts true y);
    lemma_int_multiply_negative (integer_value s bc eq other x) (integer_value s bc eq other y);
    lemma_int_strict_bound_shape false p;
    AR.lemma_int_comparison s bc eq other [] rho (int_le p int_minus_one) LA.Le p int_minus_one;
    AR.lemma_int_numeral s bc eq other [] rho (-1) int_minus_one;
    assert (T.truth s bc eq other (int_le p int_minus_one));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_le p int_minus_one :: facts) R.false_expr
  | _ -> ()

let lemma_zero_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ zero_int_product facts p)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    if refutes facts (int_bound true x) && refutes facts (int_bound false x) then (
      lemma_int_bound s bc eq other facts true x;
      lemma_int_bound s bc eq other facts false x)
    else (
      lemma_int_bound s bc eq other facts true y;
      lemma_int_bound s bc eq other facts false y);
    lemma_int_multiply_zero (integer_value s bc eq other x) (integer_value s bc eq other y);
    lemma_int_bound_shape true p;
    lemma_int_bound_shape false p;
    AR.lemma_int_comparison s bc eq other [] rho (int_ge p int_zero) LA.Ge p int_zero;
    AR.lemma_int_comparison s bc eq other [] rho (int_le p int_zero) LA.Le p int_zero;
    AR.lemma_int_numeral s bc eq other [] rho 0 int_zero;
    assert (T.truth s bc eq other (int_ge p int_zero) /\ T.truth s bc eq other (int_le p int_zero));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_ge p int_zero :: int_le p int_zero :: facts) R.false_expr
  | _ -> ()

let lemma_constant_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (p:expr) (n:int) (left:bool)
  : Lemma (requires T.truths s bc eq other facts /\ constant_int_product facts p n left)
          (ensures False) =
  match p with
  | App f [x; y] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    lemma_int_product_domain f x y;
    let factor = if left then x else y in
    let other_factor = if left then y else x in
    let k = int_constant n in
    lemma_int_constant_shape n;
    let fixed = R.mk_eq_expr factor k in
    lemma_int_equation_shape factor k;
    assert (int_equation fixed == Some (factor, k) /\ linear_consequence facts fixed);
    lemma_linear_consequence s bc eq other facts fixed;
    lemma_equation s bc eq other fixed factor k;
    AR.lemma_int_numeral s bc eq other [] rho n k;
    lemma_int_multiply_constant (integer_value s bc eq other x) (integer_value s bc eq other y) n left;
    let value = constant_int_product_value f x y n left in
    if n <> 1 then (
      lemma_int_application_shape f k other_factor;
      AR.lemma_int_binary s bc eq other [] rho f k other_factor LA.Mul);
    assert (integer_value s bc eq other value ==
            (if n = 1 then integer_value s bc eq other other_factor
             else n * integer_value s bc eq other other_factor));
    assert (integer_value s bc eq other p == integer_value s bc eq other value);
    let equation = R.mk_eq_expr p value in
    lemma_int_equation_shape p value;
    lemma_equation s bc eq other equation p value;
    assert (T.truth s bc eq other equation);
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (equation :: facts) R.false_expr
  | _ -> ()

let lemma_zero_product_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (facts:list expr) (pair:expr & expr)
  : Lemma (requires T.truths s bc eq other facts /\ zero_product_pair facts pair)
          (ensures T.truth s bc eq other (int_ge (fst pair) int_zero) /\
                   T.truth s bc eq other (int_le (fst pair) int_zero)) =
  let p, factor = pair in
  match p with
  | App f args ->
    let rho = T.empty_environment (S.signature s) in
    lemma_int_bound s bc eq other facts true factor;
    lemma_int_bound s bc eq other facts false factor;
    IZ.lemma_product_zero s bc eq other [] rho f args factor;
    lemma_int_bound_shape true p;
    lemma_int_bound_shape false p;
    AR.lemma_int_comparison s bc eq other [] rho (int_ge p int_zero) LA.Ge p int_zero;
    AR.lemma_int_comparison s bc eq other [] rho (int_le p int_zero) LA.Le p int_zero;
    AR.lemma_int_numeral s bc eq other [] rho 0 int_zero
  | _ -> ()

let rec lemma_zero_product_bounds (#base:sort -> Type0) (s:S.checked_schema)
                                  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                  (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (pairs:list (expr & expr))
  : Lemma (requires T.truths s bc eq other facts /\ valid_zero_product_pairs facts pairs)
          (ensures T.truths s bc eq other (zero_product_bounds pairs))
          (decreases pairs) =
  match pairs with
  | [] -> ()
  | pair :: rest ->
    lemma_zero_product_pair s bc eq other facts pair;
    lemma_zero_product_bounds s bc eq other facts rest

let lemma_multiple_zero_products (#base:sort -> Type0) (s:S.checked_schema)
                                 (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                 (other:V.interpretation base (S.signature s)) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ multiple_zero_products facts)
          (ensures False) =
  let pairs = zero_products_witness facts in
  lemma_zero_product_bounds s bc eq other facts pairs;
  DT.lemma_truths_append s bc eq other (zero_product_bounds pairs) facts;
  assert_norm (R.formula_clause R.false_expr == []);
  lemma_false_clause (T.truth s bc eq other);
  lemma_refutes s bc eq other (zero_product_bounds pairs @ facts) R.false_expr

let lemma_product_equality_bounds (x y:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (int_le x y) /\ get_sort (int_le x y) == bool_sort /\
                   D.scoped [] (int_ge x y) /\ get_sort (int_ge x y) == bool_sort /\
                   LA.comparison (int_le x y) == Some (LA.Le, x, y) /\
                   LA.comparison (int_ge x y) == Some (LA.Ge, x, y)) =
  assert (LA.application
    { decl_name = "<="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_le; int_params = [] }
    [x; y] bool_sort "<=" Z3.Ast.Tags.op_arith_le);
  assert (LA.application
    { decl_name = ">="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
      interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
    [x; y] bool_sort ">=" Z3.Ast.Tags.op_arith_ge)

let lemma_congruent_int_products (#base:sort -> Type0) (s:S.checked_schema)
                                (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                (other:V.interpretation base (S.signature s))
                                (facts:list expr) (p q:expr)
  : Lemma (requires T.truths s bc eq other facts /\ congruent_int_products facts p q)
          (ensures False) =
  match p, q with
  | App f [x; y], App g [u; v] ->
    let rho = T.empty_environment (S.signature s) in
    AR.lemma_int_binary s bc eq other [] rho f x y LA.Mul;
    AR.lemma_int_binary s bc eq other [] rho g u v LA.Mul;
    let a, b = if x = u then (y, v) else (x, u) in
    let equation = R.mk_eq_expr a b in
    lemma_int_equation_shape a b;
    assert (linear_consequence facts equation);
    lemma_linear_consequence s bc eq other facts equation;
    lemma_equation s bc eq other equation a b;
    assert (integer_value s bc eq other p == integer_value s bc eq other q);
    lemma_product_equality_bounds p q;
    AR.lemma_int_comparison s bc eq other [] rho (int_le p q) LA.Le p q;
    AR.lemma_int_comparison s bc eq other [] rho (int_ge p q) LA.Ge p q;
    assert (T.truths s bc eq other (int_le p q :: int_ge p q :: facts));
    assert_norm (R.formula_clause R.false_expr == []);
    lemma_false_clause (T.truth s bc eq other);
    lemma_refutes s bc eq other (int_le p q :: int_ge p q :: facts) R.false_expr
  | _, _ -> ()

let lemma_integer_product_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ integer_product_check facts)
          (ensures False) =
  if Some? (integer_product_witness facts) then (
    let p = Some?.v (integer_product_witness facts) in
    if nonnegative_int_product facts p then lemma_nonnegative_int_product s bc eq other facts p
    else if positive_int_product facts p then lemma_positive_int_product s bc eq other facts p
    else if nonpositive_int_product facts p then lemma_nonpositive_int_product s bc eq other facts p
    else if negative_int_product facts p then lemma_negative_int_product s bc eq other facts p
    else lemma_zero_int_product s bc eq other facts p)
  else if Some? (constant_int_product_witness facts) then (
    let p, n, left = Some?.v (constant_int_product_witness facts) in
    lemma_constant_int_product s bc eq other facts p n left)
  else if multiple_zero_products facts then lemma_multiple_zero_products s bc eq other facts
  else (
    let p, q = Some?.v (congruent_int_products_witness facts) in
    lemma_congruent_int_products s bc eq other facts p q)

let lemma_product_complement_scope (c:expr)
  : Lemma (requires D.scoped [] c /\ get_sort c == bool_sort)
          (ensures D.scoped [] (R.mk_not_expr c)) =
  assert_norm (R.not_decl.domain == [bool_sort]);
  assert (sorts_match [c] R.not_decl.domain);
  assert (D.scoped_args [] [c])

let lemma_integer_product_unit (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] c /\ get_sort c == bool_sort /\
                    integer_product_check (R.mk_not_expr c :: facts))
          (ensures T.truth s bc eq other c) =
  lemma_product_complement_scope c;
  if not (T.truth s bc eq other c) then (
    T.lemma_negation s bc eq other R.not_decl c;
    lemma_integer_product_check s bc eq other (R.mk_not_expr c :: facts))

let lemma_integer_product_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    integer_product_equality facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let x, y = Some?.v (int_equation conclusion) in
  let le = int_le x y in
  let ge = int_ge x y in
  lemma_equation s bc eq other conclusion x y;
  lemma_product_equality_bounds x y;
  lemma_integer_product_unit s bc eq other facts le;
  lemma_integer_product_unit s bc eq other facts ge;
  assert (has_bound x y true [le; ge] /\ has_bound x y false [le; ge]);
  lemma_order_equation s bc eq other [le; ge] conclusion

let rec lemma_clause_complements (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (lits:list expr)
  : Lemma (requires D.scoped_args [] (L.map R.mk_not_expr lits) /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures T.truths s bc eq other (L.map R.mk_not_expr lits))
          (decreases lits) =
  match lits with
  | [] -> ()
  | lit :: rest ->
    T.lemma_negation s bc eq other R.not_decl lit;
    lemma_clause_complements s bc eq other rest

let rec lemma_clause_complements_except (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                       (lits:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] (L.map R.mk_not_expr lits) /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures T.truths s bc eq other (L.map R.mk_not_expr (L.filter (fun (t:expr) -> t <> e) lits)))
          (decreases lits) =
  match lits with
  | [] -> ()
  | lit :: rest ->
    if lit <> e then T.lemma_negation s bc eq other R.not_decl lit;
    lemma_clause_complements_except s bc eq other rest e

let lemma_integer_product_clause_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                         (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ integer_product_clause_equality facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if not (T.truth s bc eq other conclusion) then (
    let lits = DT.literals conclusion in
    let e = Some?.v (integer_clause_equality_witness facts lits lits) in
    DT.lemma_literals s bc eq other conclusion;
    lemma_literals_of conclusion;
    lemma_literals_scoped lits e;
    lemma_clause_complements_except s bc eq other lits e;
    Z3.Util.List.lemma_filter (fun (t:expr) -> t <> e) lits;
    DT.lemma_truths_append s bc eq other facts (L.map R.mk_not_expr (L.filter (fun (t:expr) -> t <> e) lits));
    lemma_integer_product_equality s bc eq other (product_equality_clause_facts facts lits e) e;
    lemma_clause_member s bc eq other conclusion e)

let lemma_integer_product_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ integer_product_clause facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if integer_product_equality facts conclusion then
    lemma_integer_product_equality s bc eq other facts conclusion
  else if integer_product_check (facts @ L.map R.mk_not_expr (DT.literals conclusion)) then (
    if not (T.truth s bc eq other conclusion) then (
      DT.lemma_literals s bc eq other conclusion;
      lemma_clause_complements s bc eq other (DT.literals conclusion);
      DT.lemma_truths_append s bc eq other facts (L.map R.mk_not_expr (DT.literals conclusion));
      lemma_integer_product_check s bc eq other (facts @ L.map R.mk_not_expr (DT.literals conclusion))))
  else lemma_integer_product_clause_equality s bc eq other facts conclusion

let lemma_real_product_literal_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                       (reals:RL.carrier base) (facts:list expr) (e:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ T.truths s bc eq other facts /\
                    real_product_literal_equality s facts e)
          (ensures T.truth s bc eq other e) =
  match e with
  | App f [a; b] -> RP.lemma_equality_check s bc eq other reals facts a b
  | _ -> ()

let lemma_real_product_clause_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                      (reals:RL.carrier base) (facts:list expr) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ T.truths s bc eq other facts /\
                    D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    real_product_clause_equality s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if not (T.truth s bc eq other conclusion) then (
    let lits = DT.literals conclusion in
    let e = Some?.v (real_clause_equality_witness s facts lits lits) in
    DT.lemma_literals s bc eq other conclusion;
    lemma_clause_complements_except s bc eq other lits e;
    Z3.Util.List.lemma_filter (fun (t:expr) -> t <> e) lits;
    DT.lemma_truths_append s bc eq other facts (L.map R.mk_not_expr (L.filter (fun (t:expr) -> t <> e) lits));
    lemma_real_product_literal_equality s bc eq other reals (product_equality_clause_facts facts lits e) e;
    lemma_clause_member s bc eq other conclusion e)

let lemma_real_product_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\
                    T.truths s bc eq other (propositions node.premises) /\
                    RL.real_model s bc eq other /\ real_product_clause s node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Holds c ->
    let facts = propositions node.premises in
    let complements = L.map R.mk_not_expr (DT.literals c) in
    if RDC.check c then
      FStar.Classical.exists_elim (T.truth s bc eq other c)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RDC.lemma_check s bc eq other reals c)
    else if RP.check s (facts @ complements) || not (real_product_clause_equality s facts c) then (
      if not (T.truth s bc eq other c) then (
        DT.lemma_literals s bc eq other c;
        lemma_clause_complements s bc eq other (DT.literals c);
        DT.lemma_truths_append s bc eq other facts complements;
        FStar.Classical.exists_elim False
          #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
          (fun reals ->
            if RP.check s (facts @ complements) then
              RP.lemma_check s bc eq other reals (facts @ complements)
            else if RPN.check s (facts @ complements) then
               RPN.lemma_check s bc eq other reals (facts @ complements)
             else RPG.lemma_check s bc eq other reals (facts @ complements))))
    else
      FStar.Classical.exists_elim (T.truth s bc eq other c)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> lemma_real_product_clause_equality s bc eq other reals facts c)
  | _ -> ()

(* The NNF certificate replay (Z3.Quantifier.NnfReplay) of a premise-free
   QuantifierIntroduction node whose certificate root is nnf-neg or nnf-pos.
   Every other node, and every other certificate, is Unreplayed here and
   keeps the previous treatment. *)
let lemma_check_node_context (s:S.checked_schema) (assertions:list expr)
                             (node:U.proof_node) (fact:U.checked_fact) (pending:nat)
  : Lemma (requires facts_valid s node.premises /\
                    check_node_cached s assertions node == Some (fact, pending))
          (ensures fact_valid s fact) =
  match node.kind with
  | U.Asserted | U.Hypothesis -> ()
  | _ ->
    lemma_premise_context s node.premises;
    if lemma_step node then (
      match node.premises with
      | [p] -> lemma_remaining_context s p.hypotheses (proposition node.conclusion)
      | _ -> ())
    else if node.kind = U.LemmaRule then
      lemma_remaining_context s (U.premise_hypotheses node.premises) (proposition node.conclusion)

let lemma_check_node_context_array (s:S.checked_schema) (assertions:list expr)
                                  (node:U.proof_node) (fact:U.checked_fact) (pending:nat)
  : Lemma (requires facts_valid s node.premises /\
                   check_node_cached_array s assertions node == Some (fact, pending))
         (ensures fact_valid s fact) =
  let original, original_pending = Some?.v (check_node_cached s assertions node) in
  assert (original == fact);
  lemma_check_node_context s assertions node fact original_pending

(* A replayed NNF node: its conclusion, a closed equation of two values, is
   true (Z3.Quantifier.NnfReplay.lemma_replay at the scope [] and the empty environment). *)
let lemma_nnf_node (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (assertions:list expr) (node:U.proof_node)
  : Lemma (requires T.truths s bc eq other assertions /\
                    Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (RL.real_primitive s ==> RL.real_model s bc eq other) /\
                    boolean_expression s (proposition node.conclusion) /\
                    nnf_verdict s assertions node == NR.Replayed)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.kind with
  | U.QuantifierIntroduction c ->
    NR.lemma_replay_with s bc eq other (RL.real_primitive s) assertions c node.conclusion;
    (match node.conclusion with
     | U.Equal a b ->
       V.lemma_sort_eq (get_sort b) (get_sort a);
       T.lemma_same_value s bc eq other a b;
       T.lemma_equality s bc eq other a b
     | U.Observational a b ->
       V.lemma_sort_eq (get_sort b) (get_sort a);
       T.lemma_same_value s bc eq other a b;
       T.lemma_values_observations_at s bc eq other [] (T.empty_environment (S.signature s)) a b;
       lemma_observational_proposition s bc eq other a b
     | U.Holds _ -> ())
  | _ -> ()

let lemma_truth_true (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
  : Lemma (T.truth s bc eq other R.true_expr) =
  match R.true_expr with
  | App f args ->
    T.lemma_evaluate_core s bc eq other f args;
    assert (T.classify f == T.Constant true);
    assert (T.truth s bc eq other R.true_expr)
  | _ -> ()

let lemma_definition_axiom_search (#base:sort -> Type0) (s:S.checked_schema)
                                  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                  (other:V.interpretation base (S.signature s))
                                  (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\
                    definition_axiom_search node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  let e = proposition node.conclusion in
  let rho = T.empty_environment (S.signature s) in
  assert_norm (D.scoped [] R.true_expr);
  assert_norm (get_sort R.true_expr == bool_sort);
  if choice_clause e then
    lemma_choice_clause s bc eq other e
  else if DR.propositional_tautology e then (
    let valuation = T.truth_at s bc eq other [] rho in
    let boundaries = BR.boolean_frontier 3 e in
    let cut = BR.boolean_cut boundaries 4 e in
    let frozen = B.freeze valuation (B.support cut) in
    B.lemma_freeze valuation (B.support cut) cut;
    N.lemma_clause_tautology_sound frozen cut;
    assert (B.geval valuation cut);
    SB.lemma_cut s bc eq other [] rho boundaries 4 e)
  else if BR.boolean_search e R.true_expr then (
    SB.lemma_search s bc eq other [] rho e R.true_expr;
    lemma_truth_true s bc eq other)
  else (
    assert (BR.boolean_equiv 8 10 e R.true_expr);
    SB.lemma_equivalent s bc eq other [] rho 8 10 e R.true_expr;
    lemma_truth_true s bc eq other)

(* An accepted typed Int/Real certificate refutes its literals in every
   Sorted model satisfying the Real laws (RL.real_model: SOME Real carrier). *)
let lemma_real_contradiction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (xs:list (bool & expr)) (cs:list LA.coefficient)
  : Lemma (requires RL.real_model s bc eq other /\ LIN.check_numeric_contradiction s xs cs /\
                    AR.assumptions_hold s bc eq other xs)
          (ensures False) =
  FStar.Classical.exists_elim False #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
    (fun reals -> LIN.lemma_check_numeric_contradiction s bc eq other reals xs cs)

(* An accepted Real rewrite equation is true in every Sorted model
   satisfying the Real laws. *)
let lemma_real_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (node:U.proof_node)
  : Lemma (requires RL.real_model s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    real_rewrite s node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    if LIN.real_equivalent a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> LIN.lemma_real_equivalent s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RC.check [] a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RC.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RSG.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RSG.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RFP.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RFP.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RZ.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RZ.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RCON.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RCON.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RPS.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RPS.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RPOW.check a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RPOW.lemma_check s bc eq other reals a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RCC.check [] a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RCC.lemma_check s bc eq other reals [] (T.empty_environment (S.signature s)) a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if RB.check_large_equations a b then (
      FStar.Classical.exists_elim (T.evaluate s bc eq other a == T.evaluate s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> RB.lemma_large_equations s bc eq other reals a b);
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else if NR.real_conditional_rewrite_ok true a b then (
      let cert = Some?.v (NR.real_conditional_rewrite_evidence true 64 a b) in
      NR.lemma_real_conditional_rewrite_at s bc eq other true 64 a b cert;
      V.lemma_sort_eq (get_sort b) (get_sort a);
      T.lemma_equality s bc eq other a b)
    else (
      FStar.Classical.exists_elim (T.truth s bc eq other a == T.truth s bc eq other b)
        #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
        (fun reals -> if RB.check a b then RB.lemma_check s bc eq other reals a b
                      else RB.lemma_check s bc eq other reals b a);
      T.lemma_boolean_equality s bc eq other a b)
  | U.Holds _ -> ()

let lemma_int_bounds_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ int_bounds_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    if IB.check a b then IB.lemma_check s bc eq other a b
    else IB.lemma_check s bc eq other b a;
    T.lemma_boolean_equality s bc eq other a b
  | U.Holds _ -> ()

(* An accepted Real equality/order clause is true in every Sorted model
   satisfying the Real laws. *)
let lemma_real_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (node:U.proof_node)
  : Lemma (requires RL.real_model s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    real_order s node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Holds c ->
    FStar.Classical.exists_elim (T.truth s bc eq other c)
      #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
      (fun reals -> lemma_real_order_clause s bc eq other reals c)
  | _ -> ()

(* An accepted guarded Int div/mod clause is true in every Sorted model
   satisfying the division laws. *)
let lemma_division_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (node:U.proof_node)
  : Lemma (requires DV.division_laws s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    division_order node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Holds c ->
    if division_clause c then lemma_division_clause s bc eq other c
    else IQ.lemma_check s bc eq other c
  | U.Equal a b | U.Observational a b ->
    DW.lemma_check s bc eq other a b;
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b

(* An accepted ITE rewrite equation is true in every Sorted model: the ITE
   laws at the scope [] and the empty environment. *)
let lemma_ite_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ ite_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    let rho = T.empty_environment (S.signature s) in
    NR.lemma_ite_rewritten_at s bc eq other [] rho a b;
    NR.lemma_same_at s bc eq other [] rho a b;
    assert (T.evaluate s bc eq other a == T.evaluate s bc eq other b);
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b
  | U.Holds _ -> ()

let lemma_sorted_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ sorted_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    let rho = T.empty_environment (S.signature s) in
    if NR.rewrite_ok a b then NR.lemma_rewrite_at s bc eq other [] rho a b
    else
      (match NR.conditional_rewrite_evidence 64 a b with
       | Some cert -> NR.lemma_conditional_rewrite_at s bc eq other 64 a b cert
       | None ->
         if BR.boolean_search a b then (
           SB.lemma_search s bc eq other [] rho a b;
           NR.lemma_same_truth s bc eq other [] rho a b)
         else FStar.Pervasives.false_elim ());
    NR.lemma_same_at s bc eq other [] rho a b;
    assert (T.evaluate s bc eq other a == T.evaluate s bc eq other b);
    V.lemma_sort_eq (get_sort b) (get_sort a);
    (match node.conclusion with
     | U.Equal _ _ -> T.lemma_equality s bc eq other a b
     | U.Observational _ _ ->
       T.lemma_values_observations_at s bc eq other [] rho a b;
       lemma_observational_proposition s bc eq other a b
     | U.Holds _ -> ())
  | U.Holds _ -> ()

(* An accepted Int factor permutation equation is true in every Sorted
   model: the law at the scope [] and the empty environment. *)
let lemma_product_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ product_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    let rho = T.empty_environment (S.signature s) in
    NR.lemma_product_permuted_at s bc eq other [] rho a b;
    NR.lemma_same_at s bc eq other [] rho a b;
    assert (T.evaluate s bc eq other a == T.evaluate s bc eq other b);
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b
  | U.Holds _ -> ()

(* An accepted ElimUnused equation is true in every Sorted model satisfying
   the universal and existential laws: the law at the scope [] and the empty
   environment. *)
let lemma_unused_elimination (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (node:U.proof_node)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    boolean_expression s (proposition node.conclusion) /\ unused_elimination node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    let rho = T.empty_environment (S.signature s) in
    NR.lemma_unused_eliminated_at s bc eq other [] rho a b;
    NR.lemma_same_at s bc eq other [] rho a b;
    assert (T.evaluate s bc eq other a == T.evaluate s bc eq other b);
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b
  | U.Holds _ -> ()

(* An accepted der equation is true in every Sorted quantifier model. *)
let lemma_der_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (node:U.proof_node)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    boolean_expression s (proposition node.conclusion) /\ der_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    let rho = T.empty_environment (S.signature s) in
    (if NR.der_step a b then (
      NR.lemma_der_at s bc eq other [] rho a b;
      NR.lemma_same_at s bc eq other [] rho a b)
     else ED.lemma_check s bc eq other a b);
    assert (T.evaluate s bc eq other a == T.evaluate s bc eq other b);
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b
  | U.Holds _ -> ()

let lemma_distinct_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (a b:expr)
  : Lemma (requires DRW.check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   T.truth s bc eq other a == T.truth s bc eq other b) =
  DSO.lemma_model s bc eq other;
  DRW.lemma_check s bc eq other a b;
  V.lemma_sort_eq (get_sort a) bool_sort;
  V.lemma_sort_eq (get_sort b) bool_sort

(* An accepted distinct rewrite or its def-axiom clause is true in every
   Sorted model: distinct is pairwise at every arity. *)
let lemma_distinct_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ distinct_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion)) =
  match node.conclusion with
  | U.Equal a b ->
    DSO.lemma_model s bc eq other;
    DRW.lemma_check s bc eq other a b;
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b
  | U.Holds c ->
    lemma_literals_of c;
    (match DT.literals c with
     | [l; r] ->
       lemma_literals_scoped (DT.literals c) l;
       lemma_literals_scoped (DT.literals c) r;
       (match negated l with
        | Some a ->
          if DRW.check a r then (
            lemma_negated s bc eq other l a;
            lemma_distinct_equation s bc eq other a r;
            if T.truth s bc eq other l then lemma_clause_member s bc eq other c l
            else lemma_clause_member s bc eq other c r)
        | None -> ());
       (match negated r with
        | Some b ->
          if DRW.check l b then (
            lemma_negated s bc eq other r b;
            lemma_distinct_equation s bc eq other l b;
            if T.truth s bc eq other r then lemma_clause_member s bc eq other c r
            else lemma_clause_member s bc eq other c l)
        | None -> ())
     | _ -> ())
  | U.Observational _ _ -> ()

let cached_node_shape (s:S.checked_schema) (assertions:list expr)
                      (node:U.proof_node) (fact:U.checked_fact) : prop =
            fact.conclusion == node.conclusion /\
            (node.kind <> U.Asserted /\ node.kind <> U.Hypothesis ==>
              (not (lemma_step node) /\ node.kind <> U.LemmaRule ==>
                fact.hypotheses == U.premise_hypotheses node.premises) /\
              (let conclusion = proposition node.conclusion in
               expanded_definition_axiom node || definition_axiom_search node ||
               arithmetic_farkas node || arithmetic_lattice node || real_farkas s node ||
               quantifier_instantiation node || quantifier_flattening node || lemma_step node ||
               int_bounds_rewrite node || real_rewrite s node || sorted_rewrite node ||
               real_order s node || real_equality s node || real_product s node || division_order node ||
               nnf_verdict s assertions node = NR.Replayed || conditional_definition node ||
               (node.kind <> U.LemmaRule && consequence s (propositions node.premises) conclusion) ||
               DT.consequence s (scoped_propositions node.premises) (scoped_proposition fact) ||
               (node.kind <> U.LemmaRule && linear_consequence (propositions node.premises) conclusion) ||
               (node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
                 check_integer_cut (propositions node.premises)) ||
               (node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
                 inferred_integer_split (propositions node.premises)) ||
               integer_product node ||
               (node.kind <> U.LemmaRule && integer_product_clause (propositions node.premises) conclusion) ||
               real_product_clause s node || ite_rewrite node || product_rewrite node ||
               unused_elimination node || der_rewrite node || distinct_rewrite node))

let lemma_check_node_shape (s:S.checked_schema) (assertions:list expr)
                          (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires check_node_cached s assertions node == Some (fact, 0))
          (ensures cached_node_shape s assertions node fact) =
  assert (check_node_cached s assertions node == Some (fact, 0) ==>
    cached_node_shape s assertions node fact)
    by (FStar.Tactics.V2.norm [delta_only [`%check_node_cached; `%cached_node_shape]];
        FStar.Tactics.V2.smt_sync' 0 0)

let lemma_check_node_cached (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (assertions:list expr) (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires T.truths s bc eq other assertions /\ facts_hold s bc eq other node.premises /\
                    facts_valid s node.premises /\
                    (quantifier_instantiation node ==> Q.forall_elimination_model s bc other) /\
                    (quantifier_flattening node ==> Q.forall_model s bc other) /\
                    (binder_rule node.kind ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (real_node s node ==> RL.real_model s bc eq other) /\
                    (division_node node ==> DV.division_laws s bc eq other) /\
                    check_node_cached s assertions node == Some (fact, 0))
          (ensures fact_holds s bc eq other fact) =
  lemma_check_node_context s assertions node fact 0;
  lemma_check_node_shape s assertions node fact;
  match node.kind with
  | U.Asserted -> lemma_truth_member s bc eq other assertions (proposition node.conclusion)
  | U.Hypothesis -> ()
  | _ ->
    let conclusion = proposition node.conclusion in
    if arithmetic_farkas node then (
      if T.truths s bc eq other fact.hypotheses && not (T.truth s bc eq other conclusion) then (
        lemma_premise_hypotheses s bc eq other node.premises;
        DT.lemma_literals s bc eq other conclusion;
        lemma_arithmetic_assumptions s bc eq other (propositions node.premises) (DT.literals conclusion);
        match node.kind with
        | U.ArithmeticFarkas cs | U.ArithmeticBound cs ->
          AR.lemma_check_contradiction s bc eq other (arithmetic_assumptions node) cs
        | _ -> ()))
    else if arithmetic_lattice node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        match node.kind with
        | U.ArithmeticLattice c ->
          LS.lemma_check s bc eq other c conclusion (propositions node.premises)
        | _ -> ()))
    else if real_farkas s node then (
      if T.truths s bc eq other fact.hypotheses && not (T.truth s bc eq other conclusion) then (
        lemma_premise_hypotheses s bc eq other node.premises;
        DT.lemma_literals s bc eq other conclusion;
        lemma_arithmetic_assumptions s bc eq other (propositions node.premises) (DT.literals conclusion);
        match node.kind with
        | U.ArithmeticFarkas cs | U.ArithmeticBound cs ->
          lemma_real_contradiction s bc eq other (arithmetic_assumptions node) cs
        | _ -> ()))
    else if int_bounds_rewrite node then lemma_int_bounds_rewrite s bc eq other node
    else if real_rewrite s node then lemma_real_rewrite s bc eq other node
    else if sorted_rewrite node then lemma_sorted_rewrite s bc eq other node
    else if real_order s node then lemma_real_order s bc eq other node
    else if real_equality s node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        match node.conclusion with
        | U.Equal a b | U.Observational a b ->
          FStar.Classical.exists_elim (T.truth s bc eq other (proposition node.conclusion))
            #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
            (fun reals ->
              if (node.kind = U.RewriteRule || node.kind = U.Unverified "th-lemma") &&
                 LIN.implied_equality s (propositions node.premises) a b
              then LIN.lemma_implied_equality s bc eq other reals (propositions node.premises) a b
              else RP.lemma_equality_check s bc eq other reals (propositions node.premises) a b)
        | _ -> ()))
    else if real_product s node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        FStar.Classical.exists_elim False
          #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
          (fun reals -> RP.lemma_check s bc eq other reals (propositions node.premises))))
    else if division_order node then lemma_division_order s bc eq other node
    else if quantifier_instantiation node then (
      match node.kind, node.conclusion with
      | U.QuantifierInstantiation args, U.Holds formula ->
        Q.lemma_check s bc eq other args formula
      | _, _ -> ())
    else if quantifier_flattening node then
      Q.lemma_check_flatten s bc eq other conclusion
    else if lemma_step node then (
      match node.premises with
      | [p] ->
        if T.truths s bc eq other fact.hypotheses && not (T.truth s bc eq other conclusion) then (
          lemma_remaining_hypotheses s bc eq other p.hypotheses conclusion;
          assert_norm (T.cut 1 R.false_expr == B.Bool false);
          T.lemma_cut s bc eq other 1 R.false_expr)
      | _ -> ())
    else if nnf_verdict s assertions node = NR.Replayed then
      lemma_nnf_node s bc eq other assertions node
    else if conditional_definition node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        match node.premises, node.conclusion with
        | [p], U.Equal a b | [p], U.Observational a b ->
          CD.lemma_check s bc eq other (conditional_premise p) a b
        | _, _ -> ()))
    else if expanded_definition_axiom node then
      CD.lemma_ite_definition_axiom s bc eq other conclusion
    else if definition_axiom_search node then
      lemma_definition_axiom_search s bc eq other node
    else if node.kind <> U.LemmaRule && consequence s (propositions node.premises) conclusion then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_consequence s bc eq other (propositions node.premises) conclusion))
    else if DT.consequence s (scoped_propositions node.premises) (scoped_proposition fact) then (
      lemma_scoped_propositions s bc eq other node.premises;
      DT.lemma_consequence s bc eq other (scoped_propositions node.premises) (scoped_proposition fact);
      lemma_scoped_proposition s bc eq other fact)
    else if node.kind <> U.LemmaRule && linear_consequence (propositions node.premises) conclusion then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_linear_consequence s bc eq other (propositions node.premises) conclusion))
    else if node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
            check_integer_cut (propositions node.premises) then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_integer_cut s bc eq other (propositions node.premises)))
    else if node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
            inferred_integer_split (propositions node.premises) then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        match integer_split_certificate (propositions node.premises) with
        | Some certificate ->
          LS.lemma_check s bc eq other certificate R.false_expr (propositions node.premises)
        | None -> ()))
    else if integer_product node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_integer_product_check s bc eq other (propositions node.premises)))
    else if node.kind <> U.LemmaRule && integer_product_clause (propositions node.premises) conclusion then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_integer_product_clause s bc eq other (propositions node.premises) conclusion))
    else if real_product_clause s node then (
      if T.truths s bc eq other fact.hypotheses then (
        lemma_premise_hypotheses s bc eq other node.premises;
        lemma_real_product_clause s bc eq other node))
    else if ite_rewrite node then lemma_ite_rewrite s bc eq other node
    else if product_rewrite node then lemma_product_rewrite s bc eq other node
    else if unused_elimination node then lemma_unused_elimination s bc eq other node
    else if distinct_rewrite node then lemma_distinct_rewrite s bc eq other node
    else (
      assert (der_rewrite node) by (FStar.Tactics.V2.smt_sync' 1 0);
      assert (node.kind == U.DestructiveEquality);
      assert_norm (binder_rule U.DestructiveEquality);
      lemma_der_rewrite s bc eq other node)

let lemma_check_node_cached_array (#base:sort -> Type0) (s:S.checked_schema)
                     (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                     (other:V.interpretation base (S.signature s))
                     (arrays:array_kernel s bc eq other)
                     (assertions:list expr) (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires T.truths s bc eq other assertions /\ facts_hold s bc eq other node.premises /\
                    facts_valid s node.premises /\
                    (quantifier_instantiation node ==> Q.forall_elimination_model s bc other) /\
                    (quantifier_flattening node ==> Q.forall_model s bc other) /\
                    (binder_rule node.kind ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (real_node s node ==> RL.real_model s bc eq other) /\
                    (division_node node ==> DV.division_laws s bc eq other) /\
                    check_node_cached_array s assertions node == Some (fact, 0))
          (ensures fact_holds s bc eq other fact) =
  if array_lemma_node s node then (
    lemma_check_node_context_array s assertions node fact 0;
    let e = proposition node.conclusion in
    assert (boolean_expression s e);
    assert (D.scoped [] e);
    arrays.model;
    arrays.supports e;
    ZA.lemma_array_lemma s bc eq other arrays.family [] (T.empty_environment (S.signature s)) e;
    assert (T.truth s bc eq other e))
  else (
    let original, original_pending = Some?.v (check_node_cached s assertions node) in
    assert (original == fact /\ original_pending == 0);
    lemma_check_node_cached s bc eq other assertions node fact
  )

let rec lemma_pending (s:S.checked_schema) (assertions:list expr)
                      (cache:I.index_tree U.checked_fact) (next pending:nat) (entries:list P.entry)
                      (result:I.index_tree U.checked_fact) (count:nat)
  : Lemma (requires check_entries s assertions cache next pending entries == Some (result, count))
          (ensures pending <= count)
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    let node = Some?.v (prepare_entry s cache e) in
    let fact, local = Some?.v (check_node_cached s assertions node) in
    lemma_pending s assertions (I.index_put cache next fact) (next + 1) (pending + local) rest result count

let rec lemma_pending_array (s:S.checked_schema) (assertions:list expr)
                            (cache:I.index_tree U.checked_fact) (next pending:nat)
                            (entries:list P.entry) (result:I.index_tree U.checked_fact)
                            (count:nat)
  : Lemma (requires check_entries_array s assertions cache next pending entries == Some (result, count))
          (ensures pending <= count)
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    let node = Some?.v (prepare_entry s cache e) in
    let fact, local = Some?.v (check_node_cached_array s assertions node) in
    lemma_pending_array s assertions (I.index_put cache next fact)
      (next + 1) (pending + local) rest result count

let lemma_cache_insert (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (cache:I.index_tree U.checked_fact) (key:nat) (fact:U.checked_fact)
  : Lemma (requires cache_sound s bc eq other cache /\ fact_valid s fact /\ fact_holds s bc eq other fact)
          (ensures cache_sound s bc eq other (I.index_put cache key fact)) =
  let at (query:nat)
    : Lemma (forall (p:U.checked_fact).
        I.index_get (I.index_put cache key fact) query == Some p ==>
        fact_valid s p /\ fact_holds s bc eq other p) =
    I.lemma_index_put cache key fact query in
  FStar.Classical.forall_intro at

let rec lemma_premise_lookup (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (cache:I.index_tree U.checked_fact) (ids:list int) (ps:list U.checked_fact)
  : Lemma (requires cache_sound s bc eq other cache /\
                    I.opt_map (I.index_find cache) ids == Some ps)
          (ensures facts_valid s ps /\ facts_hold s bc eq other ps)
          (decreases ids) =
  match ids, ps with
  | id :: rest, p :: tail ->
    assert (id >= 0);
    assert (I.index_get cache id == Some p);
    assert (fact_valid s p /\ fact_holds s bc eq other p);
    lemma_premise_lookup s bc eq other cache rest tail
  | _, _ -> ()

let lemma_division_node_entry (s:S.checked_schema) (cache:I.index_tree U.checked_fact) (e:P.entry)
                              (node:U.proof_node)
  : Lemma (requires prepare_entry s cache e == Some node /\ division_node node)
          (ensures division_order_entry e) =
  assert (prepare_entry s cache e == Some node /\ division_node node ==> division_order_entry e)
    by (FStar.Tactics.V2.norm [delta_only [`%prepare_entry; `%prepare_entry_from;
          `%division_node; `%division_order; `%division_order_entry; `%U.classify_fact]];
        FStar.Tactics.V2.smt_sync' 0 0)

let rec lemma_needs_real_primitive (s:S.checked_schema) (entries:list P.entry)
  : Lemma (requires needs_real_semantics s entries) (ensures RL.real_primitive s) (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    if not (RL.real_primitive s && (real_rule e.P.rule || real_order_entry e || real_product_entry e ||
                                  real_product_clause_entry e || real_equality_entry e))
    then lemma_needs_real_primitive s rest

let lemma_real_node_entry (s:S.checked_schema) (cache:I.index_tree U.checked_fact) (e:P.entry)
                          (node:U.proof_node)
  : Lemma (requires prepare_entry s cache e == Some node /\ real_node s node)
          (ensures RL.real_primitive s /\
                   (real_rule e.P.rule \/ real_order_entry e \/ real_product_entry e \/
                    real_product_clause_entry e \/ real_equality_entry e)) =
  assert (node.kind == e.rule /\ U.classify_fact e.formula == Some node.conclusion);
  if real_farkas s node then ()
  else if real_rewrite s node then ()
  else if real_order s node then ()
  else if real_equality s node then ()
  else if real_product s node then ()
  else ()

let rec lemma_entries (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (assertions:list expr) (cache:I.index_tree U.checked_fact)
                      (next pending:nat) (entries:list P.entry) (result:I.index_tree U.checked_fact)
  : Lemma (requires T.truths s bc eq other assertions /\ cache_sound s bc eq other cache /\
                    (needs_forall_semantics entries ==> Q.forall_elimination_model s bc other) /\
                    (needs_forall_truth entries ==> Q.forall_model s bc other) /\
                    (needs_binder_semantics entries ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (needs_real_semantics s entries ==> RL.real_model s bc eq other) /\
                    (needs_division_semantics entries ==> DV.division_laws s bc eq other) /\
                    check_entries s assertions cache next pending entries == Some (result, 0))
          (ensures cache_sound s bc eq other result)
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    let node = Some?.v (prepare_entry s cache e) in
    let fact, local = Some?.v (check_node_cached s assertions node) in
    lemma_pending s assertions (I.index_put cache next fact) (next + 1) (pending + local) rest result 0;
    lemma_premise_lookup s bc eq other cache e.premise_ids node.premises;
    lemma_check_node_context s assertions node fact local;
    if real_node s node then lemma_real_node_entry s cache e node;
    if division_node node then lemma_division_node_entry s cache e node;
    lemma_check_node_cached s bc eq other assertions node fact;
    lemma_cache_insert s bc eq other cache next fact;
    lemma_entries s bc eq other assertions (I.index_put cache next fact) (next + 1)
      (pending + local) rest result

let lemma_check_document (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (doc:P.document)
  : Lemma (requires check_document s doc == Some 0 /\
                    (needs_forall_semantics doc.entries ==> Q.forall_elimination_model s bc other) /\
                    (needs_forall_truth doc.entries ==> Q.forall_model s bc other) /\
                    (needs_binder_semantics doc.entries ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (needs_real_semantics s doc.entries ==> RL.real_model s bc eq other) /\
                    (needs_division_semantics doc.entries ==> DV.division_laws s bc eq other))
          (ensures not (T.truths s bc eq other doc.assertions)) =
  if T.truths s bc eq other doc.assertions then (
    let cache, _ = Some?.v (check_entries s doc.assertions I.Empty 0 0 doc.entries) in
    lemma_entries s bc eq other doc.assertions I.Empty 0 0 doc.entries cache;
    assert (doc.root >= 0);
    let root = Some?.v (I.index_find cache doc.root) in
    assert (I.index_get cache doc.root == Some root);
    assert (fact_valid s root /\ fact_holds s bc eq other root);
    assert (T.truth s bc eq other R.false_expr);
    assert_norm (T.cut 1 R.false_expr == B.Bool false);
    T.lemma_cut s bc eq other 1 R.false_expr)

#push-options "--using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_zero_local_pending (pending local:nat)
  : Lemma (requires pending + local <= 0) (ensures local == 0) = ()
#pop-options

let rec lemma_entries_array (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                      (other:V.interpretation base (S.signature s))
                      (arrays:array_kernel s bc eq other)
                      (assertions:list expr) (cache:I.index_tree U.checked_fact)
                      (next pending:nat) (entries:list P.entry)
                      (result:I.index_tree U.checked_fact)
  : Lemma (requires T.truths s bc eq other assertions /\ cache_sound s bc eq other cache /\
                    (needs_forall_semantics entries ==> Q.forall_elimination_model s bc other) /\
                    (needs_forall_truth entries ==> Q.forall_model s bc other) /\
                    (needs_binder_semantics entries ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (needs_real_semantics s entries ==> RL.real_model s bc eq other) /\
                    (needs_division_semantics entries ==> DV.division_laws s bc eq other) /\
                    check_entries_array s assertions cache next pending entries == Some (result, 0))
          (ensures cache_sound s bc eq other result)
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    let node = Some?.v (prepare_entry s cache e) in
    let fact, local = Some?.v (check_node_cached_array s assertions node) in
    lemma_pending_array s assertions (I.index_put cache next fact)
      (next + 1) (pending + local) rest result 0;
    lemma_zero_local_pending pending local;
    lemma_premise_lookup s bc eq other cache e.premise_ids node.premises;
    lemma_check_node_context_array s assertions node fact local;
    if real_node s node then lemma_real_node_entry s cache e node;
    if division_node node then lemma_division_node_entry s cache e node;
    lemma_check_node_cached_array s bc eq other arrays assertions node fact;
    lemma_cache_insert s bc eq other cache next fact;
    lemma_entries_array s bc eq other arrays assertions
      (I.index_put cache next fact) (next + 1) (pending + local) rest result

let lemma_check_document_array (#base:sort -> Type0) (s:S.checked_schema)
                         (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                         (other:V.interpretation base (S.signature s))
                         (arrays:array_kernel s bc eq other) (doc:P.document)
  : Lemma (requires check_document_array s doc == Some 0 /\
                    (needs_forall_semantics doc.entries ==> Q.forall_elimination_model s bc other) /\
                    (needs_forall_truth doc.entries ==> Q.forall_model s bc other) /\
                    (needs_binder_semantics doc.entries ==>
                       Q.forall_model s bc other /\ E.exists_model s bc other /\
                       (RL.real_primitive s ==> RL.real_model s bc eq other)) /\
                    (needs_real_semantics s doc.entries ==> RL.real_model s bc eq other) /\
                    (needs_division_semantics doc.entries ==> DV.division_laws s bc eq other))
          (ensures not (T.truths s bc eq other doc.assertions)) =
  if T.truths s bc eq other doc.assertions then (
    let cache, _ = Some?.v (check_entries_array s doc.assertions I.Empty 0 0 doc.entries) in
    lemma_entries_array s bc eq other arrays doc.assertions I.Empty 0 0 doc.entries cache;
    assert (doc.root >= 0);
    let root = Some?.v (I.index_find cache doc.root) in
    assert (I.index_get cache doc.root == Some root);
    assert (fact_valid s root /\ fact_holds s bc eq other root);
    assert (T.truth s bc eq other R.false_expr);
    assert_norm (T.cut 1 R.false_expr == B.Bool false);
    T.lemma_cut s bc eq other 1 R.false_expr)

let rec lemma_diagnose_entries (s:S.checked_schema) (assertions:list expr)
                               (cache:IT.t U.checked_fact) (tree:I.index_tree U.checked_fact) (next pending:nat)
                               (unmet:list P.unmet_obligation) (entries:list P.entry)
  : Lemma (requires P.agrees cache tree)
          (ensures P.entries_agree (diagnostic_entries_result (diagnose_entries s assertions cache next pending unmet entries))
                                   (check_entries s assertions tree next pending entries))
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    P.lemma_agrees_opt_map cache tree e.premise_ids;
    (match prepare_entry_table s cache e with
     | None -> ()
     | Some node ->
       (match check_node_cached s assertions node with
        | None -> ()
        | Some (fact, local) ->
          let unmet =
            if local = 0 then unmet
            else {
              P.obligation_index = next; obligation_rule = e.rule;
              obligation_conclusion = fact.conclusion;
              obligation_premises = U.premise_judgments node.premises;
              obligation_source = e.formula; obligation_count = local;
            } :: unmet in
          P.lemma_agrees_put cache tree next fact;
          lemma_diagnose_entries s assertions (IT.put cache next fact) (I.index_put tree next fact)
            (next + 1) (pending + local) unmet rest))

let lemma_diagnose_document (schema:S.schema) (doc:P.document)
  : Lemma (diagnostic_result (diagnose_document schema doc) == check_document schema doc) =
  if S.valid schema && boolean_expressions schema doc.assertions && U.ordinary_facts doc.assertions
  then (
    lemma_diagnose_entries schema doc.assertions IT.empty I.Empty 0 0 [] doc.entries;
    match diagnose_entries schema doc.assertions IT.empty 0 0 [] doc.entries with
    | P.EntriesRejected reason ->
      (match reason with P.DocumentRejected _ _ _ | P.DocumentChecked _ _ -> ())
    | P.EntriesChecked cache _ _ ->
      (match IT.find cache doc.root with None -> () | Some _ -> ()))

let rec lemma_epsilon_equations_rev_acc (s:S.checked_schema) (ds:list (E.definition s))
                                        (entries reversed:list P.entry)
  : Lemma (ensures epsilon_equations_loop s ds (L.rev_acc entries reversed) [] ==
                   epsilon_equations_loop s ds reversed (epsilon_equations s ds entries))
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_equations_rev_acc s ds rest (e :: reversed);
    assert (epsilon_equations s ds entries == epsilon_step s ds e (epsilon_equations s ds rest))

let lemma_epsilon_equations_loop s ds entries = lemma_epsilon_equations_rev_acc s ds entries []

let rec lemma_epsilon_entries_rev_acc (s:S.checked_schema) (ds:list (E.definition s))
                                      (entries reversed:list P.entry)
  : Lemma (ensures epsilon_entries_loop s ds (L.rev_acc entries reversed) [] ==
                   epsilon_entries_loop s ds reversed (epsilon_entries s ds entries))
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest -> lemma_epsilon_entries_rev_acc s ds rest (e :: reversed)

let lemma_epsilon_entries_loop s ds entries = lemma_epsilon_entries_rev_acc s ds entries []

let rec lemma_epsilon_entries_aligned (s:S.checked_schema) (ds:list (E.definition s))
                                      (entries:list P.entry) (n:nat)
  : Lemma (requires n < L.length entries)
          (ensures L.length (epsilon_entries s ds entries) == L.length entries /\
                   (let e = L.index entries n in
                    let e' = L.index (epsilon_entries s ds entries) n in
                    e'.P.formula == e.P.formula /\ e'.P.premise_ids == e.P.premise_ids /\
                    (e'.P.rule == e.P.rule \/ (epsilon_entry s ds e /\ e'.P.rule == U.Asserted))))
          (decreases entries) =
  match entries with
  | _ :: rest ->
    if n > 0 then lemma_epsilon_entries_aligned s ds rest (n - 1)
    else if Cons? rest then lemma_epsilon_entries_aligned s ds rest 0

(* The closures of the used dependent definitions (closed universal
   equations, proved in the dependent choice extension; not original
   inputs) are appended to the assertions. The replay accepts an open `sk`
   step only when its closure is one of them. *)
let lemma_diagnose_document_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (diagnostic_result (diagnose_document_epsilon schema doc) == check_document_epsilon schema doc) =
  if S.valid schema then
    lemma_diagnose_document schema (elaborate_full schema doc)

let rec lemma_inner_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (ds:list (E.definition s)) (bs:list U.binder_entry) (acc:list expr)
  : Lemma (requires E.context_model s bc eq other ds /\ T.truths s bc eq other acc)
          (ensures T.truths s bc eq other (inner_equations s ds bs acc))
          (decreases bs) =
  match bs with
  | [] -> ()
  | b :: rest ->
    if inner_entry s ds b then (
      let d = Some?.v (inner_definition s b) in
      E.lemma_context_member s bc eq other ds d;
      match U.classify_fact b.U.binder_formula with
      | Some (U.Observational x y) ->
        E.lemma_definition_parts s x y d;
        T.lemma_boolean_equality s bc eq other x y;
        lemma_inner_equations s bc eq other ds rest (proposition (U.Observational x y) :: acc)
      | _ -> ())
    else lemma_inner_equations s bc eq other ds rest acc

let rec lemma_epsilon_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (ds:list (E.definition s)) (entries:list P.entry)
  : Lemma (requires E.context_model s bc eq other ds)
          (ensures T.truths s bc eq other (epsilon_equations s ds entries))
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_equations s bc eq other ds rest;
    (match nnf_certificate e with
     | Some c -> lemma_inner_equations s bc eq other ds c.U.binder_entries (epsilon_equations s ds rest)
     | None -> ());
    let tail = match nnf_certificate e with
      | Some c -> inner_equations s ds c.U.binder_entries (epsilon_equations s ds rest)
      | None -> epsilon_equations s ds rest in
    assert (T.truths s bc eq other tail);
    if epsilon_entry s ds e then (
      let d = Some?.v (epsilon_definition s e) in
      E.lemma_context_member s bc eq other ds d;
      match U.classify_fact e.formula with
      | Some (U.Observational a b) ->
        assert (epsilon_equations s ds entries == proposition (U.Observational a b) :: tail);
        E.lemma_definition_parts s a b d;
        T.lemma_boolean_equality s bc eq other a b;
        assert (T.truth s bc eq other (proposition (U.Observational a b)));
        ()
      | _ -> ())

let rec lemma_truths_append (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (xs ys:list expr)
  : Lemma (T.truths s bc eq other (xs @ ys) ==
           (T.truths s bc eq other xs && T.truths s bc eq other ys))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_truths_append s bc eq other rest ys

(* The elimination law over GHOST bodies (Q.elimination_case), read off the
   universal law case by case. *)
let lemma_full_forall_elimination (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (other:V.interpretation base (S.signature s))
  : Lemma (requires Q.forall_model s bc other)
          (ensures Q.forall_elimination_model s bc other) =
  introduce forall (bound:list sort) (body:Q.ghost_body base s bound)
                   (vs:V.arguments base (S.signature s) (L.rev bound)).
    Q.elimination_case s bc other bound body vs
  with assert (Q.forall_case s bc other bound body)

(* ONE consistent extension per document, built from the ORIGINAL model:
   the closed choice context first (Z3.Quantifier.SkolemSoundness.build), then the
   dependent context on top of it (Z3.Quantifier.DependentSkolem.build). *)
let lemma_full_extension (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                         (doc:P.document) (other:V.interpretation base (S.signature s))
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other)
          (ensures (let j = full_extension s bc eq choice doc other in
                    j.V.quantification == other.V.quantification /\
                    Q.forall_model s bc j /\ E.exists_model s bc j /\
                    T.truths s bc eq j doc.assertions == T.truths s bc eq other doc.assertions /\
                    T.truths s bc eq j (epsilon_equations s (epsilon_context s doc) doc.entries) /\
                    T.truths s bc eq j (DS.closures s (dependent_context s doc (epsilon_context s doc))) /\
                    T.truths s bc eq j (elaborate_full s doc).P.assertions ==
                      T.truths s bc eq other doc.assertions)) =
  let ds = epsilon_context s doc in
  let dds = dependent_context s doc ds in
  let e1 = E.build s bc eq choice ds other in
  let j = DS.build s bc eq choice dds e1 in
  E.lemma_build_context s bc eq choice ds other;
  E.lemma_build_inputs s bc eq choice ds other doc.assertions;
  E.lemma_build_quantification s bc eq choice ds other;
  E.lemma_quantification_models s bc other e1;
  DS.lemma_ordered_append (DS.erase s dds) (E.erase s ds);
  DS.lemma_build_context s bc eq choice dds e1;
  DS.lemma_build_inputs s bc eq choice dds e1 doc.assertions;
  DS.lemma_build_closed s bc eq choice dds e1 ds;
  DS.lemma_build_quantification s bc eq choice dds e1;
  E.lemma_quantification_models s bc e1 j;
  lemma_epsilon_equations s bc eq j ds doc.entries;
  DS.lemma_context_truths s bc eq j dds;
  lemma_truths_append s bc eq j doc.assertions (epsilon_equations s ds doc.entries);
  lemma_truths_append s bc eq j (elaborate_epsilon s ds doc).P.assertions (DS.closures s dds)

(* The same extension keeps the Real laws of `other` (a witness is never a
   classified Real operator), so the Real hypothesis transfers from the
   original model to the elaborated one. *)
let lemma_full_extension_real (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                              (doc:P.document) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base)
  : Lemma (requires RL.real_laws s bc eq other reals)
          (ensures RL.real_laws s bc eq (full_extension s bc eq choice doc other) reals) =
  let ds = epsilon_context s doc in
  RX.lemma_build_real s bc eq choice ds other reals;
  RX.lemma_dbuild_real s bc eq choice (dependent_context s doc ds) (E.build s bc eq choice ds other) reals

let lemma_full_extension_real_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                    (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                    (doc:P.document) (other:V.interpretation base (S.signature s))
  : Lemma (requires RL.real_model s bc eq other)
          (ensures RL.real_model s bc eq (full_extension s bc eq choice doc other)) =
  FStar.Classical.exists_elim (RL.real_model s bc eq (full_extension s bc eq choice doc other))
    #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
    (fun reals -> lemma_full_extension_real s bc eq choice doc other reals)

(* The same extension keeps the Sorted Int division laws of `other` (a witness
   is never a classified division operator). *)
let lemma_full_extension_division (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                  (doc:P.document) (other:V.interpretation base (S.signature s))
  : Lemma (requires DV.division_laws s bc eq other)
          (ensures DV.division_laws s bc eq (full_extension s bc eq choice doc other)) =
  let ds = epsilon_context s doc in
  DX.lemma_build_division s bc eq choice ds other;
  DX.lemma_dbuild_division s bc eq choice (dependent_context s doc ds) (E.build s bc eq choice ds other)

let lemma_check_document_epsilon (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                 (other:V.interpretation base (S.signature s)) (doc:P.document)
  : Lemma (requires check_document_epsilon s doc == Some 0 /\
                    Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (RL.real_primitive s ==> RL.real_model s bc eq other) /\
                    DV.division_laws s bc eq other)
          (ensures not (T.truths s bc eq other doc.assertions)) =
  if T.truths s bc eq other doc.assertions then (
    let j = full_extension s bc eq choice doc other in
    lemma_full_extension s bc eq choice doc other;
    lemma_full_forall_elimination s bc j;
    if RL.real_primitive s then lemma_full_extension_real_model s bc eq choice doc other;
    lemma_full_extension_division s bc eq choice doc other;
    if needs_real_semantics s (elaborate_full s doc).P.entries then
      lemma_needs_real_primitive s (elaborate_full s doc).P.entries;
    lemma_check_document s bc eq j (elaborate_full s doc))
