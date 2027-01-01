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

let rec array_sorts_supported (sigma:V.signature) (e:expr) : Tot bool (decreases e) =
  (match get_sort e with
   | ArraySort _ _ -> not (V.contains_datatype sigma (get_sort e))
   | _ -> true) &&
  (match e with
   | App _ args -> array_sorts_supported_args sigma args
   | Quantifier _ bound _ body ->
     array_sorts_supported_sorts sigma bound && array_sorts_supported sigma body
   | _ -> true)

and array_sorts_supported_args (sigma:V.signature) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> true
  | e :: rest -> array_sorts_supported sigma e && array_sorts_supported_args sigma rest

and array_sorts_supported_sorts (sigma:V.signature) (sorts:list sort) : Tot bool (decreases sorts) =
  match sorts with
  | [] -> true
  | s :: rest ->
    (match s with ArraySort _ _ -> not (V.contains_datatype sigma s) | _ -> true) &&
    array_sorts_supported_sorts sigma rest

let array_lemma_supported (s:S.checked_schema) (e:expr) : bool =
  AS.array_lemma e && array_sorts_supported (S.signature s) e

let array_lemma_entry (s:S.checked_schema) (entry:P.entry) : bool =
  entry.P.rule = U.Unverified "th-lemma" && array_lemma_supported s entry.P.formula

noeq type array_kernel (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                      (other:V.interpretation base (S.signature s)) = {
  family: ZA.family base (S.signature s);
  model: ZA.model s bc eq other family;
  supports: e:expr -> Tot (array_lemma_supported s e ==> ZA.supported family e);
}

let rec equations (facts:list expr) : Tot (list U.judgment) (decreases facts) =
  match facts with
  | [] -> []
  | App f [a; b] :: rest ->
    if f = R.eq_decl (get_sort a) && get_sort a = get_sort b
    then U.Equal a b :: equations rest else equations rest
  | _ :: rest -> equations rest

let rec equations_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (js:list U.judgment) : GTot bool (decreases js) =
  match js with
  | [] -> true
  | U.Equal a b :: rest -> T.same_value s bc eq other a b && equations_hold s bc eq other rest
  | _ -> false

val lemma_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures equations_hold s bc eq other (equations facts))


let rec known_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (origin:expr) (known:list expr) : GTot bool (decreases known) =
  match known with
  | [] -> true
  | e :: rest -> T.same_value s bc eq other origin e && known_equal s bc eq other origin rest

val lemma_known_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (origin:expr) (known:list expr) (e:expr)
  : Lemma (requires known_equal s bc eq other origin known /\ L.mem e known)
          (ensures T.same_value s bc eq other origin e)


val lemma_same_transitive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (a b c:expr)
  : Lemma (requires T.same_value s bc eq other a b /\ T.same_value s bc eq other b c)
          (ensures T.same_value s bc eq other a c)

val lemma_same_symmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (a b:expr)
  : Lemma (requires T.same_value s bc eq other a b)
          (ensures T.same_value s bc eq other b a)

let sorted_relation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (a b:expr) : prop =
  T.same_value s bc eq other a b

val lemma_sorted_relation_laws (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
  : Lemma (Reach.symmetric (sorted_relation s bc eq other) /\
           Reach.transitive (sorted_relation s bc eq other))

val lemma_sorted_edges (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (js:list U.judgment)
  : Lemma (requires equations_hold s bc eq other js)
          (ensures Reach.edges_hold (sorted_relation s bc eq other) U.Equality js)


val lemma_known_member_prop (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (origin:expr) (known:list expr) (e:expr)
  : Lemma (requires known_equal s bc eq other origin known /\ L.memP e known)
          (ensures T.same_value s bc eq other origin e)


val lemma_known_sound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (origin:expr) (known:list expr)
  : Lemma (requires known_equal s bc eq other origin known)
          (ensures Reach.reachable_sound (sorted_relation s bc eq other) origin known)

val lemma_known_from_sound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (origin:expr) (known:list expr)
  : Lemma (requires Reach.reachable_sound (sorted_relation s bc eq other) origin known)
          (ensures known_equal s bc eq other origin known)


val lemma_extend_reachable (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (origin:expr) (js:list U.judgment) (known:list expr)
  : Lemma (requires equations_hold s bc eq other js /\ known_equal s bc eq other origin known)
          (ensures known_equal s bc eq other origin (U.extend_reachable U.Equality js known))

val lemma_reachable (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (fuel:nat) (origin:expr) (js:list U.judgment) (known:list expr)
  : Lemma (requires equations_hold s bc eq other js /\ known_equal s bc eq other origin known)
          (ensures known_equal s bc eq other origin (U.reachable fuel U.Equality js known))

let atom_fuel (fuel:nat) : n:nat{n <= fuel} = if fuel > 8 then 8 else fuel

let propositional (arithmetic:bool) (negated:bool) (a b:expr) : bool =
  (* Arithmetic matches must not unlock unbounded Boolean context specialization. *)
  if arithmetic then
    if not (Some? (expression_budget 256 a) && Some? (expression_budget 256 b)) then false
    else N.shape_equal 32 (N.normalize negated (T.cut 64 a)) (N.normalize false (T.cut 64 b))
  else DT.bounded_propositional (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b))

val lemma_propositional (rho:expr -> bool) (arithmetic:bool) (negated:bool) (a b:expr)
  : Lemma (requires propositional arithmetic negated a b)
          (ensures B.eval rho
            (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b)))

val lemma_propositional_g (sigma:expr -> GTot bool) (arithmetic:bool) (negated:bool) (a b:expr)
  : Lemma (requires propositional arithmetic negated a b)
          (ensures B.geval sigma
            (B.Eq (if negated then B.Not (T.cut 64 a) else T.cut 64 a) (T.cut 64 b)))

val lemma_normalize_geval (sigma:expr -> GTot bool) (negative:bool) (f:B.skeleton)
  : Lemma (B.geval sigma (N.normalize negative f) ==
           (if negative then not (B.geval sigma f) else B.geval sigma f))

val lemma_shape_equal_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                   (fuel:nat) (s t:B.skeleton)
  : Lemma (requires N.shape_equal_by same fuel s t /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures B.geval rho s == B.geval rho t)


val lemma_shape_included_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                  (fuel:nat) (xs ys:list B.skeleton)
  : Lemma (requires N.shape_included_by same fuel xs ys /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures
            (B.geval_args rho B.And ys ==> B.geval_args rho B.And xs) /\
            (B.geval_args rho B.Or xs ==> B.geval_args rho B.Or ys))


val lemma_shape_member_by_geval (rho:expr -> GTot bool) (same:expr -> expr -> Tot bool)
                                (fuel:nat) (x:B.skeleton) (ys:list B.skeleton)
  : Lemma (requires N.shape_member_by same fuel x ys /\
                    (forall (a b:expr). same a b ==> rho a == rho b))
          (ensures
            (B.geval_args rho B.And ys ==> B.geval rho x) /\
            (B.geval rho x ==> B.geval_args rho B.Or ys))


let ite_add_shape (e:expr) : bool =
  match e with
  | App _ [_; App _ [_; App _ [_; _]; App _ [_; _]]; _] -> true
  | _ -> false

let rec congruent (arithmetic:bool) (search_atoms:bool) (scope:list sort) (fuel:nat) (a b:expr)
  : Tot bool (decreases %[fuel; 0]) =
  get_sort a = get_sort b &&
  (a = b || (arithmetic && AR.equivalent a b) ||
   (arithmetic && scope = [] && FAR.check 64 a b) || (arithmetic && ite_add_shape a && IA.check a b) ||
   (get_sort a = bool_sort && propositional arithmetic false a b) ||
   (fuel > 0 &&
    ((match a, b with
     | App f xs, App g ys -> f = g && congruent_application arithmetic search_atoms scope (fuel - 1) f xs ys
     | Quantifier k bs t body, Quantifier k' bs' t' body' ->
       k = k' && bs = bs' && t = t' && congruent arithmetic search_atoms (L.rev bs @ scope) (fuel - 1) body body'
     | _, _ -> false) ||
     (get_sort a = bool_sort && congruent_boolean arithmetic search_atoms scope (fuel - 1) a b))))

and congruent_arguments (arithmetic:bool) (search_atoms:bool) (scope:list sort) (fuel:nat) (xs ys:list expr)
  : Tot bool (decreases %[fuel; L.length xs + 1]) =
  match xs, ys with
  | [], [] -> true
  | x :: rest, y :: tail ->
    congruent arithmetic search_atoms scope fuel x y && congruent_arguments arithmetic search_atoms scope fuel rest tail
  | _, _ -> false

and congruent_application (arithmetic:bool) (search_atoms:bool) (scope:list sort) (fuel:nat) (f:func_decl) (xs ys:list expr)
  : Tot bool (decreases %[fuel; L.length xs + 2]) =
  congruent_arguments arithmetic search_atoms scope fuel xs ys ||
  (* Boolean equality and choices use reflection instead of branching over operand orders. *)
  (match xs, ys with
   | [x; y], [u; v] ->
     get_sort x <> bool_sort &&
     f = R.eq_decl (get_sort x) &&
     congruent arithmetic search_atoms scope fuel x v && congruent arithmetic search_atoms scope fuel y u
   | [c; x; y], [d; u; v] ->
     get_sort x <> bool_sort &&
     T.classify f = T.Choice (get_sort x) &&
     propositional arithmetic true c d &&
     congruent arithmetic search_atoms scope fuel x v && congruent arithmetic search_atoms scope fuel y u
   | _, _ -> false)

and congruent_boolean (arithmetic:bool) (search_atoms:bool) (scope:list sort) (fuel:nat) (a b:expr)
  : Tot bool (decreases %[fuel; 2]) =
  if not search_atoms || scope = [] then false else
  if not (Some? (expression_budget 256 a) && Some? (expression_budget 256 b)) then false else
  let left = T.cut 64 a in
  let right = T.cut 64 b in
  (* Keep this guard lazy during normalization; opaque atoms would re-enter the same pair. *)
  if left = B.Atom a && right = B.Atom b then false
  else N.shape_equal_by (congruent_atom arithmetic scope fuel)
    32 (N.normalize false left) (N.normalize false right)

and congruent_atom (arithmetic:bool) (scope:list sort) (fuel:nat) (a b:expr)
  : Tot bool (decreases %[fuel; 1]) =
  (* Candidate comparison must not recursively restart the pair search. *)
  if D.scoped scope a && D.scoped scope b
  then congruent arithmetic false scope (atom_fuel fuel) a b else false

val lemma_scoped_binary (scope:list sort) (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped scope (App f [x; y]))
          (ensures D.scoped scope x /\ D.scoped scope y)

val lemma_scoped_ternary (scope:list sort) (f:func_decl) (c x y:expr)
  : Lemma (requires D.scoped scope (App f [c; x; y]))
          (ensures D.scoped scope c /\ D.scoped scope x /\ D.scoped scope y)

val lemma_congruent_boolean_shape (arithmetic:bool) (search_atoms:bool) (scope:list sort)
                                  (fuel:nat) (a b:expr)
  : Lemma (requires congruent_boolean arithmetic search_atoms scope fuel a b)
          (ensures N.shape_equal_by (congruent_atom arithmetic scope fuel)
                     32 (N.normalize false (T.cut 64 a)) (N.normalize false (T.cut 64 b)))

val lemma_congruent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (arithmetic:bool) (search_atoms:bool) (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ congruent arithmetic search_atoms scope fuel a b)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)


val lemma_congruent_arguments (#base:sort -> Type0) (s:S.checked_schema)
                              (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                              (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (arithmetic:bool) (search_atoms:bool) (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ congruent_arguments arithmetic search_atoms scope fuel xs ys)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho xs ss ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho ys ss)


val lemma_congruent_boolean (#base:sort -> Type0) (s:S.checked_schema)
                           (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                           (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (arithmetic:bool) (search_atoms:bool) (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    congruent_boolean arithmetic search_atoms scope fuel a b)
          (ensures T.evaluate_at s bc eq other scope rho a ==
                   T.evaluate_at s bc eq other scope rho b)


let rec equal_core (s:S.checked_schema) (fuel:nat) (facts:list expr) (a b:expr)
  : Tot bool (decreases %[fuel; 0]) =
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  (a = b || congruent false true [] 64 a b || L.mem b (U.reachable 8 U.Equality (equations facts) [a]) ||
   (fuel > 0 &&
    (match a, b with
     | App f xs, App g ys -> f = g && equal_arguments_core s (fuel - 1) facts xs ys
     | _, _ -> false)) ||
   (match DT.normalize s 64 a, DT.normalize s 64 b with
    | Some x, Some y -> x = y
    | _, _ -> false))

and equal_arguments_core (s:S.checked_schema) (fuel:nat) (facts:list expr) (xs ys:list expr)
  : Tot bool (decreases %[fuel; L.length xs + 1]) =
  match xs, ys with
  | [], [] -> true
  | x :: rest, y :: tail -> equal_core s fuel facts x y && equal_arguments_core s fuel facts rest tail
  | _, _ -> false

val lemma_equal_core (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (facts:list expr) (a b:expr)
  : Lemma (requires T.truths s bc eq other facts /\ equal_core s fuel facts a b)
          (ensures T.same_value s bc eq other a b)


val lemma_equal_arguments_core (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (fuel:nat) (facts:list expr) (xs ys:list expr) (ss:list sort)
  : Lemma (requires T.truths s bc eq other facts /\
                    D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\
                    equal_arguments_core s fuel facts xs ys)
          (ensures T.evaluate_arguments s bc eq other xs ss == T.evaluate_arguments s bc eq other ys ss)


let equal (s:S.checked_schema) (fuel:nat) (facts:list expr) (a b:expr) : bool =
  (* Preserve the original search before trying a separately bounded extension. *)
  if equal_core s fuel facts a b then true
  else if not (Some? (expression_budget 4096 a) && Some? (expression_budget 4096 b)) then false
  else D.scoped [] a && D.scoped [] b && congruent true true [] 64 a b

val lemma_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (fuel:nat) (facts:list expr) (a b:expr)
  : Lemma (requires T.truths s bc eq other facts /\ equal s fuel facts a b)
          (ensures T.same_value s bc eq other a b)

val lemma_replace (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (source target e:expr)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\ D.scoped [] e)
          (ensures D.scoped [] (TN.replace source target e) /\
                   get_sort (TN.replace source target e) == get_sort e /\
                   T.evaluate s bc eq other (TN.replace source target e) == T.evaluate s bc eq other e)


val lemma_replace_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (source target:expr) (args:list expr) (ss:list sort)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\
                    D.scoped_args [] args /\ sorts_match args ss)
          (ensures D.scoped_args [] (TN.replace_args source target args) /\
                   sorts_match (TN.replace_args source target args) ss /\
                   T.evaluate_arguments s bc eq other (TN.replace_args source target args) ss ==
                     T.evaluate_arguments s bc eq other args ss)


val lemma_replace_facts (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (source target:expr) (facts:list expr)
  : Lemma (requires T.same_value s bc eq other source target /\
                    get_sort source == get_sort target /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (TN.replace_args source target facts))


val lemma_constructor_premise (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (source target:expr)
  : Lemma (requires T.truths s bc eq other facts /\
                    TN.constructor_premise facts == Some (source, target))
          (ensures T.same_value s bc eq other source target /\ get_sort source == get_sort target)


let rec negative_atoms (facts:list expr) : Tot (list expr) (decreases facts) =
  match facts with
  | [] -> []
  | App f [arg] :: rest ->
    if T.classify f = T.Negation then arg :: negative_atoms rest else negative_atoms rest
  | _ :: rest -> negative_atoms rest

let negative_exhaustion (s:S.checked_schema) (facts:list expr) : bool =
  let atoms = negative_atoms facts in
  let clause = App (R.or_decl atoms) atoms in
  D.scoped [] clause && DT.exhaustive s clause

val lemma_negative_atoms (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (negative_atoms facts))))


val lemma_negative_exhaustion (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ negative_exhaustion s facts)
          (ensures False)

let rec reconstruction_conflict (s:S.checked_schema) (facts remaining:list expr)
  : Tot bool (decreases remaining) =
  match remaining with
  | [] -> false
  | App f [arg] :: rest ->
    (T.classify f = T.Negation && DT.reconstruction_from s facts arg) ||
    reconstruction_conflict s facts rest
  | _ :: rest -> reconstruction_conflict s facts rest

val lemma_truth_scopes (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures D.scoped_args [] facts)


val lemma_reconstruction_conflict (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                      (facts remaining:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ T.truths s bc eq other remaining /\
                    reconstruction_conflict s facts remaining)
          (ensures False)


let rec field_position (child:expr) (args:list expr)
  : Tot (option nat) (decreases args) =
  match args with
  | [] -> None
  | a :: rest ->
    if a = child then Some 0
    else match field_position child rest with Some n -> Some (n + 1) | None -> None

val lemma_field_position (child:expr) (args:list expr) (n:nat)
  : Lemma (requires field_position child args == Some n)
          (ensures n < L.length args /\ L.index args n == child)


val lemma_sorts_match_length (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss)
          (ensures L.length args == L.length ss)


let immediate_field (s:S.checked_schema) (parent child:expr) : bool =
  match parent with
  | App c args -> L.mem c (S.signature s) && Some? (field_position child args)
  | _ -> false

val lemma_immediate_field (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (parent child:expr)
  : Lemma (requires D.scoped [] parent /\ D.scoped [] child /\ immediate_field s parent child)
          (ensures T.evaluate s bc eq other parent =!= T.evaluate s bc eq other child)

let cyclic_equation (s:S.checked_schema) (e:expr) : bool =
  D.scoped [] e &&
  (match e with
   | App f [a; b] ->
     f = R.eq_decl (get_sort a) && get_sort a = get_sort b &&
     (immediate_field s a b || immediate_field s b a)
   | _ -> false)

let rec cyclic_conflict (s:S.checked_schema) (facts:list expr) : Tot bool (decreases facts) =
  match facts with
  | [] -> false
  | e :: rest -> cyclic_equation s e || cyclic_conflict s rest

val lemma_cyclic_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (e:expr)
  : Lemma (requires T.truth s bc eq other e /\ cyclic_equation s e)
          (ensures False)

val lemma_cyclic_conflict (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ cyclic_conflict s facts)
          (ensures False)


let equality_consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  match conclusion with
   | App f [a; b] -> f = R.eq_decl (get_sort a) && equal s 8 facts a b
   | _ -> false

let quantifier_equality (conclusion:expr) : bool =
  match conclusion with
  | App f [Quantifier k bs t a; Quantifier k' bs' _ b] ->
    f = R.eq_decl t && k = k' && bs = bs' &&
    get_sort a = bool_sort && get_sort b = bool_sort &&
    DT.propositional (B.Eq (T.cut 64 a) (T.cut 64 b))
  | _ -> false

val lemma_scoped_quantifier_pair (f:func_decl) (k k':quantifier_kind) (bs bs':list sort) (t t':sort) (a b:expr)
  : Lemma (requires D.scoped [] (App f [Quantifier k bs t a; Quantifier k' bs' t' b]))
          (ensures D.scoped [] (Quantifier k bs t a) /\ D.scoped [] (Quantifier k' bs' t' b) /\
                   D.scoped (L.rev bs @ []) a /\ D.scoped (L.rev bs' @ []) b)

val lemma_quantifier_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ quantifier_equality conclusion)
          (ensures T.truth s bc eq other conclusion)

let offset (x y l r:expr) : option bool =
  if l = x && r = y then Some true
  else if l = y && r = x then Some false
  else if not (AR.int_numeral 0 r) then None
  else match AR.difference l with
  | Some (a, b) ->
    if a = x && b = y then Some true
    else if a = y && b = x then Some false
    else None
  | None -> None

(* An equation x = y at Int (the canonical equality). *)
let int_equation (e:expr) : option (expr & expr) =
  match e with
  | App f [x; y] -> if f = R.eq_decl LA.int_s then Some (x, y) else None
  | _ -> None

(* An Int comparison l <= r, l >= r or l = r with l - r = +-(x - y): every
   equal pair x, y satisfies it. *)
let implied_by_equation (x y c:expr) : bool =
  match LA.comparison c with
  | Some (rel, l, r) ->
    get_sort l = LA.int_s && (rel = LA.Le || rel = LA.Ge || rel = LA.Eq) && Some? (offset x y l r)
  | None -> false

(* An Int comparison read as a bound on x - y: Some true for x - y <= 0,
   Some false for x - y >= 0. *)
let bound (x y c:expr) : option bool =
  match LA.comparison c with
  | Some (rel, l, r) ->
    if get_sort l <> LA.int_s then None
    else (match offset x y l r with
          | Some sign -> if rel = LA.Le then Some sign else if rel = LA.Ge then Some (not sign) else None
          | None -> None)
  | None -> None

let negated (e:expr) : option expr =
  match e with App f [a] -> if T.classify f = T.Negation then Some a else None | _ -> None

(* not (x = y) \/ c, c implied by x = y. *)
let equation_order (ne c:expr) : bool =
  match negated ne with
  | Some e -> (match int_equation e with Some (x, y) -> implied_by_equation x y c | None -> false)
  | None -> false

(* (x = y) \/ not c1 \/ not c2, c1 and c2 opposite bounds on x - y. *)
let antisymmetric (e n1 n2:expr) : bool =
  match int_equation e, negated n1, negated n2 with
  | Some (x, y), Some c1, Some c2 ->
    (match bound x y c1, bound x y c2 with
     | Some u1, Some u2 -> u1 <> u2
     | _, _ -> false)
  | _, _, _ -> false

(* The two- and three-literal clauses, literals in any order. *)
let order_clause (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [a; b] -> equation_order a b || equation_order b a
  | [a; b; c] -> antisymmetric a b c || antisymmetric b a c || antisymmetric c a b
  | _ -> false

let rec has_bound (x y:expr) (upper:bool) (facts:list expr) : Tot bool (decreases facts) =
  match facts with
  | [] -> false
  | e :: rest -> bound x y e = Some upper || has_bound x y upper rest

(* x = y from an upper and a lower bound on x - y among the facts. *)
let order_equation (facts:list expr) (conclusion:expr) : bool =
  match int_equation conclusion with
  | Some (x, y) -> has_bound x y true facts && has_bound x y false facts
  | None -> false

let integer_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (e:expr) : GTot int =
  AR.integer s bc eq other [] (T.empty_environment (S.signature s)) e

val lemma_offset (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (x y l r:expr) (sign:bool)
  : Lemma (requires D.scoped [] l /\ D.scoped [] r /\ offset x y l r == Some sign)
          (ensures integer_value s bc eq other l - integer_value s bc eq other r ==
                   (if sign then integer_value s bc eq other x - integer_value s bc eq other y
                    else integer_value s bc eq other y - integer_value s bc eq other x))

val lemma_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (e x y:expr)
  : Lemma (requires D.scoped [] e /\ int_equation e == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s /\
                   (T.truth s bc eq other e <==>
                    integer_value s bc eq other x == integer_value s bc eq other y))

val lemma_negated (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (e a:expr)
  : Lemma (requires D.scoped [] e /\ negated e == Some a)
          (ensures D.scoped [] a /\ T.truth s bc eq other e == not (T.truth s bc eq other a))

val lemma_implied_by_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (x y c:expr)
  : Lemma (requires D.scoped [] c /\ implied_by_equation x y c /\
                    integer_value s bc eq other x == integer_value s bc eq other y)
          (ensures T.truth s bc eq other c)

val lemma_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (x y c:expr) (upper:bool)
  : Lemma (requires D.scoped [] c /\ bound x y c == Some upper /\ T.truth s bc eq other c)
          (ensures (if upper then integer_value s bc eq other x <= integer_value s bc eq other y
                    else integer_value s bc eq other y <= integer_value s bc eq other x))

val lemma_clause_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion lit:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem lit (DT.literals conclusion) /\ T.truth s bc eq other lit)
          (ensures T.truth s bc eq other conclusion)

val lemma_literals_scoped (es:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] es /\ L.mem e es) (ensures D.scoped [] e)

val lemma_literals_of (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion)
          (ensures D.scoped_args [] (DT.literals conclusion))

val lemma_equation_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (conclusion ne c:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem ne (DT.literals conclusion) /\ L.mem c (DT.literals conclusion) /\
                    equation_order ne c)
          (ensures T.truth s bc eq other conclusion)

val lemma_antisymmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion e n1 n2:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem e (DT.literals conclusion) /\ L.mem n1 (DT.literals conclusion) /\
                    L.mem n2 (DT.literals conclusion) /\ antisymmetric e n1 n2)
          (ensures T.truth s bc eq other conclusion)

val lemma_order_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ order_clause conclusion)
          (ensures T.truth s bc eq other conclusion)

val lemma_has_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (x y:expr) (upper:bool) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ has_bound x y upper facts)
          (ensures (if upper then integer_value s bc eq other x <= integer_value s bc eq other y
                    else integer_value s bc eq other y <= integer_value s bc eq other x))


val lemma_order_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\ order_equation facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let real_equation_order (ne c:expr) : bool =
  match negated ne with
  | Some e ->
    (match LIN.real_equation e with
     | Some (x, y) -> RO.real_implied_by_equation x y c
     | None -> false)
  | None -> false

(* (x = y) \/ not c1 \/ not c2, c1 and c2 opposite bounds on x - y. *)
let real_antisymmetric (e n1 n2:expr) : bool =
  match LIN.real_equation e, negated n1, negated n2 with
  | Some (x, y), Some c1, Some c2 ->
    (match RO.real_bound x y c1, RO.real_bound x y c2 with
     | Some u1, Some u2 -> u1 <> u2
     | _, _ -> false)
  | _, _, _ -> false

(* The two- and three-literal clauses, literals in any order. *)
let real_order_clause (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [a; b] -> NR.shallow conclusion && (real_equation_order a b || real_equation_order b a)
  | [a; b; c] ->
    NR.shallow conclusion &&
    (real_antisymmetric a b c || real_antisymmetric b a c || real_antisymmetric c a b)
  | _ -> false

(* A closed Real equation, read at the Real values of its sides. *)
val lemma_real_equation_sides (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (e x y:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] e /\ LIN.real_equation e == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.real_s /\
                   (T.truth s bc eq other e <==>
                    RL.real_at s bc eq other reals [] (T.empty_environment (S.signature s)) x ==
                    RL.real_at s bc eq other reals [] (T.empty_environment (S.signature s)) y))

val lemma_real_equation_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (conclusion ne c:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\
                    L.mem ne (DT.literals conclusion) /\ L.mem c (DT.literals conclusion) /\
                    real_equation_order ne c)
          (ensures T.truth s bc eq other conclusion)

val lemma_real_antisymmetric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (conclusion e n1 n2:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\
                    L.mem e (DT.literals conclusion) /\ L.mem n1 (DT.literals conclusion) /\
                    L.mem n2 (DT.literals conclusion) /\ real_antisymmetric e n1 n2)
          (ensures T.truth s bc eq other conclusion)

val lemma_real_order_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ real_order_clause conclusion)
          (ensures T.truth s bc eq other conclusion)

let remainder_lower (guard body:expr) : bool =
  match LA.comparison body with
  | Some (LA.Ge, m, z) ->
    get_sort m = LA.int_s && AR.int_numeral 0 z &&
    (match DV.remainder_arguments m with
     | Some (_, d) -> DV.zero_guard d guard
     | None -> false)
  | _ -> false

(* d <= 0 \/ (mod x d) + (-1)*d <= -1 *)
let remainder_upper_positive (guard body:expr) : bool =
  match LA.comparison body with
  | Some (LA.Le, l, r) ->
    get_sort l = LA.int_s && AR.int_numeral (-1) r &&
    (match AR.difference l with
     | Some (m, d) ->
       (match DV.remainder_arguments m with
        | Some (_, d') -> d' = d && DV.sign_guard LA.Le d guard
        | None -> false)
     | None -> false)
  | _ -> false

(* d >= 0 \/ (mod x d) + d <= -1 *)
let remainder_upper_negative (guard body:expr) : bool =
  match LA.comparison body with
  | Some (LA.Le, l, r) ->
    get_sort l = LA.int_s && AR.int_numeral (-1) r &&
    (match l with
     | App f [m; d] ->
       SI.classify f = SI.Calculate LA.Add &&
       (match DV.remainder_arguments m with
        | Some (_, d') -> d' = d && DV.sign_guard LA.Ge d guard
        | None -> false)
     | _ -> false)
  | _ -> false

(* d = 0 \/ (mod x d) <= c, d and c numerals with |d| - 1 <= c: the upper remainder
   bound after z3 folds a constant divisor. *)
let remainder_upper_constant (guard body:expr) : bool =
  match LA.comparison body with
  | Some (LA.Le, m, c) ->
    get_sort m = LA.int_s &&
    (match DV.remainder_arguments m, DV.numeral_of c with
     | Some (_, d), Some limit ->
       DV.zero_guard d guard &&
       (match DV.numeral_of d with
        | Some k -> k <> 0 && (if k > 0 then k else -k) <= limit + 1
        | None -> false)
     | _, _ -> false)
  | _ -> false

(* x = d*(div x d) + mod x d, read from the sum side `sum` and the plain side `x`. *)
let decomposed (x sum guard:expr) : bool =
  match sum with
  | App f [p; m] ->
    SI.classify f = SI.Calculate LA.Add &&
    (match p with
     | App g [d; q] ->
       SI.classify g = SI.Calculate LA.Mul && DV.quotient_arguments q = Some (x, d) &&
       DV.remainder_arguments m = Some (x, d) && DV.zero_guard d guard
     | _ -> false)
  | _ -> false

(* d = 0 \/ x = d*q + m, the equation in either orientation. *)
let remainder_decomposition (guard body:expr) : bool =
  match int_equation body with
  | Some (a, b) -> decomposed a b guard || decomposed b a guard
  | None -> false

let division_literals (guard body:expr) : bool =
  remainder_lower guard body || remainder_upper_positive guard body ||
  remainder_upper_negative guard body || remainder_upper_constant guard body ||
  remainder_decomposition guard body

(* The two-literal clause, literals in either order. *)
let division_clause (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [a; b] -> NR.shallow conclusion && (division_literals a b || division_literals b a)
  | _ -> false

let integer_quotient_clause (conclusion:expr) : bool =
  match conclusion with
  | App f [_; _; _] -> T.classify f = T.Nary B.Or && IQ.check conclusion
  | _ -> false

val lemma_remainder_lower (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_lower guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_remainder_upper_positive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_positive guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_remainder_upper_negative (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_negative guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_remainder_upper_constant (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_upper_constant guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_decomposed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (x sum guard:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] sum /\ D.scoped [] guard /\
                    decomposed x sum guard /\ D.scoped [] x /\
                    ~(T.truth s bc eq other guard))
          (ensures integer_value s bc eq other x == integer_value s bc eq other sum)

val lemma_remainder_decomposition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    remainder_decomposition guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_division_literals (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (conclusion guard body:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem guard (DT.literals conclusion) /\ L.mem body (DT.literals conclusion) /\
                    division_literals guard body)
          (ensures T.truth s bc eq other conclusion)

val lemma_division_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (conclusion:expr)
  : Lemma (requires DV.division_laws s bc eq other /\ D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    division_clause conclusion)
          (ensures T.truth s bc eq other conclusion)

let complement (lit c:expr) : bool =
  (match negated lit with Some a -> a = c | None -> false) ||
  (match negated c with Some a -> a = lit | None -> false)

(* lit \/ v = ch, ch the canonical choice (ite c t u) at the sort of its
   branches and v the branch the condition selects whenever lit is false:
   t when lit is the complement of c, u when lit is c itself. *)
let branch_equation (lit v ch:expr) : bool =
  match ch with
  | App g [c; t; u] ->
    T.classify g = T.Choice (get_sort t) &&
    ((v = t && complement lit c) || (v = u && lit = c))
  | _ -> false

(* The canonical equality of a branch and its choice, in either order. *)
let branch_literal (lit e:expr) : bool =
  match e with
  | App f [a; b] -> f = R.eq_decl (get_sort a) && (branch_equation lit a b || branch_equation lit b a)
  | _ -> false

let choice_clause (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [a; b] -> branch_literal a b || branch_literal b a
  | _ -> false

val lemma_branch_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (lit v ch:expr)
  : Lemma (requires D.scoped [] lit /\ D.scoped [] ch /\ branch_equation lit v ch /\
                    not (T.truth s bc eq other lit))
          (ensures D.scoped [] v /\ get_sort ch == get_sort v /\
                   T.evaluate s bc eq other ch == T.evaluate s bc eq other v)

val lemma_branch_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (lit e:expr)
  : Lemma (requires D.scoped [] lit /\ D.scoped [] e /\ branch_literal lit e /\
                    not (T.truth s bc eq other lit))
          (ensures T.truth s bc eq other e)

val lemma_choice_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ choice_clause conclusion)
          (ensures T.truth s bc eq other conclusion)

let disjuncts (g:expr) : option (list expr) =
  match g with
  | App f xs -> if T.classify f = T.Nary B.Or then Some xs else None
  | _ -> None

let rec has_complement (l:expr) (xs:list expr) : Tot bool (decreases xs) =
  match xs with [] -> false | x :: rest -> complement l x || has_complement l rest

(* g \/ l, l the complement of some disjunct of g. *)
let or_intro (g l:expr) : bool =
  match disjuncts g with Some xs -> has_complement l xs | None -> false

(* (not g) \/ x1 \/ ... \/ xn, the literals after (not g) exactly the
   disjuncts of g. *)
let or_elim (lits:list expr) : bool =
  match lits with
  | n :: ys ->
    (match negated n with
     | Some g -> (match disjuncts g with Some xs -> xs = ys | None -> false)
     | None -> false)
  | [] -> false

let gate_clause (conclusion:expr) : bool =
  match DT.literals conclusion with
  | [a; b] -> or_intro a b || or_intro b a || or_elim [a; b]
  | lits -> or_elim lits

(* When l is false, the disjunct it complements is true, so the disjunction is. *)
val lemma_has_complement (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (l:expr) (xs:list expr)
  : Lemma (requires D.scoped [] l /\ D.scoped_args [] xs /\ has_complement l xs /\
                    not (T.truth s bc eq other l))
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom xs))


val lemma_or_intro (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (conclusion g l:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    L.mem g (DT.literals conclusion) /\ L.mem l (DT.literals conclusion) /\ or_intro g l)
          (ensures T.truth s bc eq other conclusion)

val lemma_or_elim (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    or_elim (DT.literals conclusion))
          (ensures T.truth s bc eq other conclusion)

val lemma_gate_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\ gate_clause conclusion)
          (ensures T.truth s bc eq other conclusion)

let direct_consequence_scoped (s:S.checked_schema) (facts:list expr) (conclusion:expr)
                              (scoped:bool{scoped == D.scoped [] conclusion}) : bool =
  (scoped && get_sort conclusion = bool_sort && DT.simple_consequence facts conclusion) ||
  equality_consequence s facts conclusion ||
  (scoped && quantifier_equality conclusion) ||
  negative_exhaustion s facts || cyclic_conflict s facts || reconstruction_conflict s facts facts ||
  DT.consequence s facts conclusion ||
  (scoped && get_sort conclusion = bool_sort &&
   (order_clause conclusion || order_equation facts conclusion || choice_clause conclusion ||
    gate_clause conclusion))

let direct_consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  direct_consequence_scoped s facts conclusion (D.scoped [] conclusion)

val lemma_direct_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ direct_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let rec propagate_scoped (s:S.checked_schema) (fuel:nat) (facts:list expr) (conclusion:expr)
                         (scoped:bool{scoped == D.scoped [] conclusion})
  : Tot bool (decreases fuel) =
  if direct_consequence_scoped s facts conclusion scoped then true
  else if fuel = 0 then false
  else let _ = assert (fuel > 0) in
  let next:nat = fuel - 1 in
  match TN.constructor_premise facts with
  | Some (source, target) ->
    let conclusion' = TN.replace source target conclusion in
    propagate_scoped s next (TN.replace_args source target facts) conclusion' (D.scoped [] conclusion')
  | None -> false

let propagate (s:S.checked_schema) (fuel:nat) (facts:list expr) (conclusion:expr) : bool =
  propagate_scoped s fuel facts conclusion (D.scoped [] conclusion)

val lemma_propagate_scoped (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (fuel:nat) (facts:list expr) (conclusion:expr)
                               (scoped:bool{scoped == D.scoped [] conclusion})
  : Lemma (requires D.scoped [] conclusion /\ T.truths s bc eq other facts /\
                    propagate_scoped s fuel facts conclusion scoped)
          (ensures T.truth s bc eq other conclusion)


val lemma_propagate (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (facts:list expr) (conclusion:expr)
  : Lemma (requires D.scoped [] conclusion /\ T.truths s bc eq other facts /\
                    propagate s fuel facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  D.scoped_args [] facts &&
  (let scoped = D.scoped [] conclusion in
   scoped && get_sort conclusion = bool_sort &&
   propagate_scoped s 8 facts conclusion scoped)

val lemma_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let proposition (j:U.judgment) : expr =
  match j with
  | U.Holds e -> e
  | U.Equal a b | U.Observational a b -> R.mk_eq_expr a b

val lemma_observational_proposition (#base:sort -> Type0) (s:S.checked_schema)
                                    (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                    (other:V.interpretation base (S.signature s))
                                    (a:expr{D.scoped [] a}) (b:expr{D.scoped [] b})
  : Lemma (requires T.observations_agree_at s bc eq other []
                      (T.empty_environment (S.signature s)) a b)
          (ensures T.truth s bc eq other (proposition (U.Observational a b)))

let declaration_in_context (s:S.checked_schema) (f:func_decl) : bool =
  if f.interp = Some Z3.Datatype.Syntax.op_constructor then Some? (S.case_of s.cases f)
  else if f.interp = Some Z3.Datatype.Syntax.op_recognizer then Some? (S.find_recognizer f s.cases)
  else if f.interp = Some Z3.Datatype.Syntax.op_accessor then Some? (S.find_accessor f s.cases)
  else true

let rec in_context (s:S.checked_schema) (e:expr) : Tot bool (decreases e) =
  match e with
  | App f es -> declaration_in_context s f && args_in_context s es
  | Quantifier _ _ _ body -> in_context s body
  | Var _ _ -> true

and args_in_context (s:S.checked_schema) (es:list expr) : Tot bool (decreases es) =
  match es with [] -> true | e :: rest -> in_context s e && args_in_context s rest

let boolean_expression (s:S.checked_schema) (e:expr) : bool =
  D.scoped [] e && get_sort e = bool_sort && in_context s e

let rec boolean_expressions (s:S.checked_schema) (es:list expr) : Tot bool (decreases es) =
  match es with [] -> true | e :: rest -> boolean_expression s e && boolean_expressions s rest

let fact_valid (s:S.checked_schema) (p:U.checked_fact) : bool =
  boolean_expression s (proposition p.conclusion) && boolean_expressions s p.hypotheses

let rec facts_valid (s:S.checked_schema) (ps:list U.checked_fact) : Tot bool (decreases ps) =
  match ps with [] -> true | p :: rest -> fact_valid s p && facts_valid s rest

let rec propositions (ps:list U.checked_fact) : Tot (list expr) (decreases ps) =
  match ps with [] -> [] | p :: rest -> proposition p.conclusion :: propositions rest

let implies_decl : func_decl = {
  decl_name = "=>"; domain = [bool_sort; bool_sort]; range = bool_sort;
  interp = Some Z3.Ast.Tags.op_implies; int_params = [];
}

let scoped_proposition (p:U.checked_fact) : expr =
  App implies_decl [
    App (R.and_decl p.hypotheses) p.hypotheses;
    proposition p.conclusion]

let rec scoped_propositions (ps:list U.checked_fact) : Tot (list expr) (decreases ps) =
  match ps with [] -> [] | p :: rest -> scoped_proposition p :: scoped_propositions rest

let fact_holds (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (p:U.checked_fact) : GTot bool =
  not (T.truths s bc eq other p.hypotheses) || T.truth s bc eq other (proposition p.conclusion)

let rec facts_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (ps:list U.checked_fact) : GTot bool (decreases ps) =
  match ps with [] -> true | p :: rest -> fact_holds s bc eq other p && facts_hold s bc eq other rest

val lemma_boolean_expressions (s:S.checked_schema) (es:list expr)
  : Lemma (requires boolean_expressions s es)
          (ensures D.scoped_args [] es /\
                   (forall (e:expr). L.mem e es ==> get_sort e == bool_sort))


val lemma_scoped_proposition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (p:U.checked_fact)
  : Lemma (requires fact_valid s p)
          (ensures D.scoped [] (scoped_proposition p) /\
                   T.truth s bc eq other (scoped_proposition p) == fact_holds s bc eq other p)

val lemma_scoped_propositions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (ps:list U.checked_fact)
  : Lemma (requires facts_valid s ps /\ facts_hold s bc eq other ps)
          (ensures T.truths s bc eq other (scoped_propositions ps))


val lemma_truth_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (es:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other es /\ L.mem e es)
          (ensures T.truth s bc eq other e)


val lemma_truths_valuation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs:list expr)
  : Lemma (T.truths s bc eq other xs == CS.conj_holds (T.truth s bc eq other) xs)


val lemma_hypothesis_union (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs ys:list expr)
  : Lemma (requires T.truths s bc eq other (U.add_hypotheses xs ys))
          (ensures T.truths s bc eq other xs /\ T.truths s bc eq other ys)

val lemma_premise_hypotheses (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (ps:list U.checked_fact)
  : Lemma (requires facts_hold s bc eq other ps /\
                    T.truths s bc eq other (U.premise_hypotheses ps))
          (ensures T.truths s bc eq other (propositions ps))


let rec remaining_hypotheses (hyps:list expr) (conclusion:expr)
  : Tot (list expr) (decreases hyps) =
  match hyps with
  | [] -> []
  | h :: rest ->
    if DT.eliminated (conclusion :: DT.literals conclusion) h then remaining_hypotheses rest conclusion
    else h :: remaining_hypotheses rest conclusion

val lemma_discharged (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (h conclusion:expr)
  : Lemma (requires boolean_expression s h /\ boolean_expression s conclusion /\
                    not (T.truth s bc eq other conclusion) /\
                    DT.eliminated (conclusion :: DT.literals conclusion) h)
          (ensures T.truth s bc eq other h)

val lemma_remaining_hypotheses (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (hyps:list expr) (conclusion:expr)
  : Lemma (requires boolean_expressions s hyps /\ boolean_expression s conclusion /\
                    not (T.truth s bc eq other conclusion) /\
                    T.truths s bc eq other (remaining_hypotheses hyps conclusion))
          (ensures T.truths s bc eq other hyps)


let lemma_step (node:U.proof_node) : bool =
  node.kind = U.LemmaRule &&
  (match node.premises with [p] -> p.conclusion = U.Holds R.false_expr | _ -> false)

val lemma_context_union (s:S.checked_schema) (xs ys:list expr)
  : Lemma (requires boolean_expressions s xs /\ boolean_expressions s ys)
          (ensures boolean_expressions s (U.add_hypotheses xs ys))


val lemma_premise_context (s:S.checked_schema) (ps:list U.checked_fact)
  : Lemma (requires facts_valid s ps)
          (ensures boolean_expressions s (U.premise_hypotheses ps))


val lemma_remaining_context (s:S.checked_schema) (hyps:list expr) (conclusion:expr)
  : Lemma (requires boolean_expressions s hyps)
          (ensures boolean_expressions s (remaining_hypotheses hyps conclusion) /\
                   boolean_expressions s (U.remaining_hypotheses hyps conclusion))


let quantifier_instantiation (node:U.proof_node) : bool =
  match node.kind, node.conclusion with
  | U.QuantifierInstantiation args, U.Holds formula ->
    node.premises = [] && Q.check args formula
  | _, _ -> false

let quantifier_flattening (node:U.proof_node) : bool =
  node.kind = U.PullQuantifier && node.premises = [] &&
  Q.check_flatten (proposition node.conclusion)

let conditional_premise (p:U.checked_fact) : expr =
  proposition p.conclusion

let conditional_definition (node:U.proof_node) : bool =
  node.kind = U.ApplyDefinition &&
  (match node.premises, node.conclusion with
   | [p], U.Equal a b | [p], U.Observational a b ->
     CD.check (conditional_premise p) a b
   | _, _ -> false)

let expanded_definition_axiom (node:U.proof_node) : bool =
  (node.kind = U.DefAxiom || node.kind = U.DefinitionIntroduction) &&
  node.premises = [] &&
  CD.ite_definition_axiom (proposition node.conclusion)

let definition_axiom_search (node:U.proof_node) : bool =
  match node.kind with
  | U.DefAxiom | U.DefinitionIntroduction ->
    node.premises = [] &&
    (choice_clause (proposition node.conclusion) ||
     DR.propositional_tautology (proposition node.conclusion) ||
     BR.boolean_search (proposition node.conclusion) R.true_expr ||
     DR.bounded_tautology (proposition node.conclusion))
  | _ -> false

let arithmetic_assumptions (node:U.proof_node) : list (bool & expr) =
  L.map Z3.Arith.Linear.Syntax.positive_literal (propositions node.premises) @
  L.map Z3.Arith.Linear.Syntax.negative_literal (DT.literals (proposition node.conclusion))

let arithmetic_farkas (node:U.proof_node) : bool =
  match node.kind with
  | U.ArithmeticFarkas cs | U.ArithmeticBound cs ->
    AR.check_contradiction (arithmetic_assumptions node) cs
  | _ -> false

let arithmetic_lattice (node:U.proof_node) : bool =
  match node.kind with
  | U.ArithmeticLattice c -> LS.check c (proposition node.conclusion) (propositions node.premises)
  | _ -> false

(* The SAME supplied weights against the SAME literals, replayed by the typed
   Int/Real check (Z3.Arith.Real.Linear.check_numeric_contradiction): enabled
   only when the executed schema check RL.real_primitive s holds (Real is not
   a datatype sort of the schema), Int literals rounded as on the Int path,
   Real strict literals kept strict. Tried after the unchanged Int path. *)
let real_farkas (s:S.checked_schema) (node:U.proof_node) : bool =
  match node.kind with
  | U.ArithmeticFarkas cs | U.ArithmeticBound cs ->
    LIN.check_numeric_contradiction s (arithmetic_assumptions node) cs
  | _ -> false

let bounds_equation (sort:sort) (e:expr) : bool =
  match e with
  | App f [_; _] -> f = R.eq_decl sort
  | _ -> false

(* A premise-free rewrite step whose closed equation the Real normal forms
   (Z3.Arith.Real.Linear.real_equivalent: Real and Int-with-to_real linear
   renormalization, comparison orientation and strictness, binary Real
   product commutation) or checked floor/integrality identities prove,
   enabled by the same schema gate. *)
let real_rewrite (s:S.checked_schema) (node:U.proof_node) : bool =
  node.kind = U.RewriteRule && Nil? node.premises && RL.real_primitive s &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b ->
     D.scoped [] a && D.scoped [] b &&
     (LIN.real_equivalent a b || RC.check [] a b || RSG.check a b || RFP.check a b ||
      RZ.check a b || RCON.check a b || RPS.check a b || RPOW.check a b || RCC.check [] a b ||
      NR.real_conditional_rewrite_ok true a b ||
      (bounds_equation LA.real_s a && bounds_equation LA.real_s b && RB.check_large_equations a b) ||
      (get_sort a = bool_sort && get_sort b = bool_sort &&
       (bounds_equation LA.real_s a && RB.check a b || bounds_equation LA.real_s b && RB.check b a)))
   | U.Holds _ -> false)

(* Reuse sorted-safe rewrites and Legacy's bounded Boolean search. *)
let sorted_rewrite (node:U.proof_node) : bool =
  node.kind = U.RewriteRule && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b ->
     D.scoped [] a && D.scoped [] b &&
     (NR.rewrite_ok a b || NR.conditional_rewrite_ok a b ||
      (get_sort a = bool_sort && get_sort b = bool_sort && BR.boolean_search a b))
   | U.Holds _ -> false)

let int_bounds_rewrite (node:U.proof_node) : bool =
  node.kind = U.RewriteRule && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b ->
     (bounds_equation LA.int_s a && IB.check a b || bounds_equation LA.int_s b && IB.check b a) &&
     D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort
   | U.Holds _ -> false)

(* A premise-free rewrite step whose closed equation is one of the ITE laws
   of Z3.Quantifier.NnfReplay.ite_rewritten (negated-condition swap, then-branch merge by
   `or`, else-branch merge by `and`, one canonical ite declaration at any
   result sort): the same check as on the quant-intro rewrite leaves, read
   at the scope []. No schema gate: the laws hold in every Sorted model. *)
let ite_rewrite (node:U.proof_node) : bool =
  node.kind = U.RewriteRule && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b -> D.scoped [] a && D.scoped [] b && NR.ite_rewritten a b
   | U.Holds _ -> false)

(* A premise-free rewrite step whose closed Int equation permutes and
   regroups the factors of canonical Int products
   (Z3.Quantifier.NnfReplay.product_permuted, the check of the quant-intro rewrite
   leaves, read at the scope []). No schema gate: the Int product is the
   one the Sorted semantics gives `*` in every Sorted model. *)
let product_rewrite (node:U.proof_node) : bool =
  node.kind = U.RewriteRule && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b -> D.scoped [] a && D.scoped [] b && NR.product_permuted a b
   | U.Holds _ -> false)

(* A premise-free closed ElimUnused step (q = e, exported as iff(q, e)):
   the check of the quant-intro elim-unused entries
   (Z3.Quantifier.NnfReplay.unused_eliminated, z3's elim_unused_vars recomputed from q),
   read at the scope []. It reads the universal and existential laws, and
   the removed binders' carriers are inhabited by the interpretation. *)
let unused_elimination (node:U.proof_node) : bool =
  node.kind = U.ElimUnused && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b -> D.scoped [] a && D.scoped [] b && NR.unused_eliminated a b
   | U.Holds _ -> false)

(* A premise-free closed der step (q = e, exported as iff(q, e)): the check
   of the quant-intro der entries (Z3.Quantifier.NnfReplay.der_step: one eliminated
   binder of a universal over a disjunction, the binder list kept), or an
   existential equality with a closed witness, read at the scope []. *)
let der_rewrite (node:U.proof_node) : bool =
  node.kind = U.DestructiveEquality && Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b | U.Observational a b ->
     D.scoped [] a && D.scoped [] b && (NR.der_step a b || ED.check a b)
   | U.Holds _ -> false)

(* The def-axiom clause of a distinct rewrite a = b, literals in this order:
   (not a) \/ b or a \/ (not b). *)
let distinct_literals (l r:expr) : bool =
  (match negated l with Some a -> DRW.check a r | None -> false) ||
  (match negated r with Some b -> DRW.check l b | None -> false)

(* A premise-free closed distinct rewrite (Z3.Proof.DistinctRewrite: the
   pairwise expansion, a duplicate argument, Int literals) or its def-axiom
   clause. No schema gate: every Sorted model interprets distinct pairwise at
   every arity (Z3.Proof.DistinctSoundness.lemma_model). *)
let distinct_rewrite (node:U.proof_node) : bool =
  Nil? node.premises &&
  (match node.conclusion with
   | U.Equal a b -> node.kind = U.RewriteRule && DRW.check a b
   | U.Holds c ->
     (node.kind = U.DefAxiom || node.kind = U.DefinitionIntroduction) &&
     D.scoped [] c && get_sort c = bool_sort && NR.shallow c &&
     (match DT.literals c with [l; r] -> distinct_literals l r | _ -> false)
   | U.Observational _ _ -> false)

(* The rules whose checks read the universal and existential laws: a binder
   certificate (the NNF and quant-intro replay), an ElimUnused step and a
   der step. *)
let binder_rule (r:U.rule) : bool =
  U.QuantifierIntroduction? r || r = U.ElimUnused || r = U.DestructiveEquality

(* The rules whose entries may be closed Real order clauses: every rule but
   the two leaves and the lemma rule (the Int clauses are read by the same
   rule-independent consequence kernel). *)
let order_rule (r:U.rule) : bool = not (r = U.Asserted || r = U.Hypothesis || r = U.LemmaRule)

(* A closed Real equality/order clause (real_order_clause above), judged from
   the entry formula alone: no premise, rule label or payload is read. It is a
   theorem of every Sorted model satisfying the Real laws, enabled by the same
   executed schema gate RL.real_primitive as the other Real kernels. *)
let real_order (s:S.checked_schema) (node:U.proof_node) : bool =
  order_rule node.kind &&
  (match node.conclusion with
   | U.Holds c -> real_order_clause c && D.scoped [] c && get_sort c = bool_sort
   | U.Equal _ _ | U.Observational _ _ -> false) &&
  RL.real_primitive s

(* The node kernels that read the Sorted Real laws. *)
let real_equality (s:S.checked_schema) (node:U.proof_node) : bool =
  match node.conclusion with
  | U.Equal a b | U.Observational a b ->
    ((node.kind = U.RewriteRule || node.kind = U.Unverified "th-lemma") &&
     LIN.implied_equality s (propositions node.premises) a b) ||
    (order_rule node.kind && RP.equality_check s (propositions node.premises) a b)
  | _ -> false

let real_product (s:S.checked_schema) (node:U.proof_node) : bool =
  node.kind = U.Unverified "th-lemma" && node.conclusion = U.Holds R.false_expr &&
  RP.check s (propositions node.premises)

let product_equality_clause_facts (facts lits:list expr) (e:expr) : list expr =
  facts @ L.map R.mk_not_expr (Z3.Util.List.filter (fun (t:expr) -> t <> e) lits)

let real_product_literal_equality (s:S.checked_schema) (facts:list expr) (e:expr) : bool =
  match e with
  | App f [a; b] -> f = R.eq_decl LA.real_s && RP.equality_check s facts a b
  | _ -> false

let rec real_clause_equality_witness (s:S.checked_schema) (facts lits candidates:list expr)
  : Tot (option (e:expr{L.mem e lits /\
      real_product_literal_equality s (product_equality_clause_facts facts lits e) e}))
        (decreases candidates) =
  match candidates with
  | [] -> None
  | e :: rest ->
    if L.mem e lits && real_product_literal_equality s (product_equality_clause_facts facts lits e) e
    then Some e
    else real_clause_equality_witness s facts lits rest

let real_product_clause_equality (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  if L.length facts > 29 then false
  else if None? (arguments_budget 4096 (conclusion :: facts)) then false
  else
    let lits = DT.literals conclusion in
    if L.length facts + L.length lits > 30 then false
    else D.scoped_args [] (L.map R.mk_not_expr lits) &&
         Some? (real_clause_equality_witness s facts lits lits)

let real_product_clause_shape (c:expr) : bool =
  if c = R.false_expr then false
  else if None? (expression_budget 4096 c) then false
  else not (Nil? (RP.products 16 c))

let real_product_clause (s:S.checked_schema) (node:U.proof_node) : bool =
  RL.real_primitive s && order_rule node.kind &&
  (match node.conclusion with
   | U.Holds c ->
     if not (real_product_clause_shape c) then false
     else
       let complements = L.map R.mk_not_expr (DT.literals c) in
       D.scoped_args [] complements &&
       (RDC.check c ||
        RP.check s (propositions node.premises @ complements) ||
        real_product_clause_equality s (propositions node.premises) c ||
        RPN.check s (propositions node.premises @ complements) ||
         RPG.check s (propositions node.premises @ complements))
   | _ -> false)

let real_node (s:S.checked_schema) (node:U.proof_node) : bool =
  real_farkas s node || real_rewrite s node || real_order s node || real_equality s node ||
  real_product s node || real_product_clause s node

(* A closed guarded Int div/mod clause, or a premise-free checked div/mod rewrite. It is a
   theorem of every Sorted model satisfying the Sorted Int division laws
   (Z3.Arith.Integer.DivisionSoundness.division_laws). No schema gate: Int is never a
   datatype sort of a checked schema, and the laws are derived from R2 of the
   same root model whatever the schema. *)
let division_order (node:U.proof_node) : bool =
  if not (order_rule node.kind) then false
  else match node.conclusion with
  | U.Holds c ->
    if not (D.scoped [] c && get_sort c = bool_sort) then false
    else if division_clause c then true
    else integer_quotient_clause c
  | U.Equal a b | U.Observational a b ->
    node.kind = U.RewriteRule && Nil? node.premises &&
    D.scoped [] a && D.scoped [] b && DW.check a b

(* The node kernels that read the Sorted division laws. *)
let division_node (node:U.proof_node) : bool = division_order node

val lemma_arithmetic_assumptions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                    (facts lits:list expr)
  : Lemma (requires T.truths s bc eq other facts /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures AR.assumptions_hold s bc eq other
            (L.map Z3.Arith.Linear.Syntax.positive_literal facts @
             L.map Z3.Arith.Linear.Syntax.negative_literal lits))


let rec integer_literals (lits:list (bool & expr)) : Tot bool (decreases lits) =
  match lits with
  | [] -> true
  | (_, e) :: rest -> AR.integer_formula 16 e && integer_literals rest

(* The existing input bounds, enforced before the search: synthesize's
   literal cap, check_contradiction's expression budget, Int-only literals. *)
let linear_inputs (lits:list (bool & expr)) : bool =
  L.length lits <= 32 && Some? (arguments_budget 4096 (L.map snd lits)) && integer_literals lits

(* The facts and the negation of c are contradictory: the search's weights
   for the literals it refutes (LA.assumptions c facts), validated. *)
let refutes (facts:list expr) (c:expr) : bool =
  let lits = LA.assumptions c facts in
  linear_inputs lits &&
  (match LA.synthesize c facts with
   | Some cs -> AR.check_contradiction lits cs
   | None -> false)

let int_le (x y:expr) : expr =
  App { decl_name = "<="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
        interp = Some Z3.Ast.Tags.op_arith_le; int_params = [] } [x; y]

let int_ge (x y:expr) : expr =
  App { decl_name = ">="; domain = [LA.int_s; LA.int_s]; range = bool_sort;
        interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] } [x; y]

val lemma_int_bounds (x y:expr)
  : Lemma (requires get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures LA.comparison (int_le x y) == Some (LA.Le, x, y) /\
                   LA.comparison (int_ge x y) == Some (LA.Ge, x, y) /\
                   R.formula_clause (int_le x y) == [int_le x y] /\
                   R.formula_clause (int_ge x y) == [int_ge x y])

let linear_consequence (facts:list expr) (conclusion:expr) : bool =
  match int_equation conclusion with
  | Some (x, y) -> refutes facts (int_le x y) && refutes facts (int_ge x y)
  | None ->
    if conclusion = R.false_expr then refutes facts R.false_expr
    else if None? (expression_budget 4096 conclusion) then false
    else R.formula_clause conclusion = [conclusion] && refutes facts conclusion

(* A refuted c is not false where the facts hold: the facts and the negated
   literals of c would satisfy every literal of the validated certificate
   (lemma_arithmetic_assumptions), contradicting AR.lemma_check_contradiction.
   The search itself is not trusted. *)
val lemma_refutes (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ refutes facts c /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (R.formula_clause c))))
          (ensures False)

val lemma_unit_refuted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ refutes facts c /\ R.formula_clause c == [c])
          (ensures T.truth s bc eq other c)

val lemma_linear_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    linear_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let rec check_integer_cut_steps (steps:list IC.step) (facts:list expr)
  : Tot bool (decreases steps) =
  match steps with
  | [] -> true
  | step :: rest ->
    R.formula_clause step.IC.bound = [step.IC.bound] &&
    AR.check_contradiction (LA.assumptions step.IC.bound facts) step.IC.weights &&
    check_integer_cut_steps rest (facts @ [step.IC.bound])

let rec integer_cut_facts (steps:list IC.step) (facts:list expr)
  : Tot (list expr) (decreases steps) =
  match steps with
  | [] -> facts
  | step :: rest -> integer_cut_facts rest (facts @ [step.IC.bound])

let check_integer_cut (facts:list expr) : bool =
  if facts = [] || not (linear_inputs (LA.assumptions R.false_expr facts)) ||
     not (LA.linear_facts (length facts + 1) facts) then false
  else match IC.synthesize R.false_expr facts with
  | None -> false
  | Some certificate ->
    check_integer_cut_steps certificate.IC.steps facts &&
    AR.check_contradiction
      (LA.assumptions R.false_expr (integer_cut_facts certificate.IC.steps facts))
      certificate.IC.refutation

let integer_split_certificate (facts:list expr) : option GS.certificate =
  if length facts > 8 || not (linear_inputs (LA.assumptions R.false_expr facts)) ||
     not (LA.linear_facts (length facts + 1) facts) then None
  else GS.synthesize_split R.false_expr facts

let inferred_integer_split (facts:list expr) : bool =
  match integer_split_certificate facts with
  | Some certificate -> LS.check certificate R.false_expr facts
  | None -> false

val lemma_cut_refutation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (facts:list expr) (conclusion:expr) (weights:list LA.coefficient)
  : Lemma (requires T.truths s bc eq other facts /\
                    AR.check_contradiction (LA.assumptions conclusion facts) weights /\
                    not (B.geval_args (T.truth s bc eq other) B.Or
                           (L.map B.Atom (R.formula_clause conclusion))))
          (ensures False)

val lemma_integer_cut_steps (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (steps:list IC.step) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ check_integer_cut_steps steps facts)
          (ensures T.truths s bc eq other (integer_cut_facts steps facts))


val lemma_integer_cut (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ check_integer_cut facts)
          (ensures False)

let int_zero : expr =
  App { decl_name = "0"; domain = []; range = LA.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [0; 1] } []

let int_one : expr =
  App { decl_name = "1"; domain = []; range = LA.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [1; 1] } []

let int_minus_one : expr =
  App { decl_name = "-1"; domain = []; range = LA.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [-1; 1] } []

let int_bound (lower:bool) (e:expr) : expr =
  if lower then int_ge e int_zero else int_le e int_zero

let int_strict_bound (lower:bool) (e:expr) : expr =
  if lower then int_ge e int_one else int_le e int_minus_one

let nonnegative_int_product (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    ((refutes facts (int_bound true x) && refutes facts (int_bound true y)) ||
     (refutes facts (int_bound false x) && refutes facts (int_bound false y))) &&
    refutes (int_ge p int_zero :: facts) R.false_expr
  | _ -> false

let nonpositive_int_product (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    ((refutes facts (int_bound true x) && refutes facts (int_bound false y)) ||
     (refutes facts (int_bound false x) && refutes facts (int_bound true y))) &&
    refutes (int_le p int_zero :: facts) R.false_expr
  | _ -> false

let positive_int_product (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    ((refutes facts (int_strict_bound true x) && refutes facts (int_strict_bound true y)) ||
     (refutes facts (int_strict_bound false x) && refutes facts (int_strict_bound false y))) &&
    refutes (int_ge p int_one :: facts) R.false_expr
  | _ -> false

let negative_int_product (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    ((refutes facts (int_strict_bound true x) && refutes facts (int_strict_bound false y)) ||
     (refutes facts (int_strict_bound false x) && refutes facts (int_strict_bound true y))) &&
    refutes (int_le p int_minus_one :: facts) R.false_expr
  | _ -> false

let zero_int_product (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    ((refutes facts (int_bound true x) && refutes facts (int_bound false x)) ||
     (refutes facts (int_bound true y) && refutes facts (int_bound false y))) &&
    refutes (int_ge p int_zero :: int_le p int_zero :: facts) R.false_expr
  | _ -> false

let rec integer_products (fuel:nat) (e:expr) : Tot (list expr) (decreases fuel) =
  if fuel = 0 then []
  else match e with
  | App f args ->
    (if SI.classify f = SI.Calculate LA.Mul && L.length args = 2 then [e] else []) @
    L.concatMap (integer_products (fuel - 1)) args
  | _ -> []

let rec integer_product_candidate (facts:list expr) (fuel:nat) (rest:list expr)
  : Tot (p:option expr{Some? p ==> (nonnegative_int_product facts (Some?.v p) ||
                                   positive_int_product facts (Some?.v p) ||
                                   nonpositive_int_product facts (Some?.v p) ||
                                   negative_int_product facts (Some?.v p) ||
                                   zero_int_product facts (Some?.v p))}) (decreases fuel) =
  if fuel = 0 then None
  else match rest with
  | [] -> None
  | p :: tail ->
    let next : nat = fuel - 1 in
    if nonnegative_int_product facts p || positive_int_product facts p ||
       nonpositive_int_product facts p || negative_int_product facts p || zero_int_product facts p then Some p
    else integer_product_candidate facts next tail

let integer_product_witness (facts:list expr) : option expr =
  integer_product_candidate facts 32 (L.concatMap (integer_products 16) facts)

let int_constant (n:int) : expr =
  App { decl_name = "n"; domain = []; range = LA.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []

val lemma_int_constant_shape (n:int)
  : Lemma (ensures D.scoped [] (int_constant n) /\ get_sort (int_constant n) == LA.int_s /\
                   AR.int_numeral n (int_constant n))

val lemma_int_equation_shape (x y:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (R.mk_eq_expr x y) /\
                   int_equation (R.mk_eq_expr x y) == Some (x, y))

val lemma_int_product_domain (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ SI.classify f == SI.Calculate LA.Mul)
          (ensures f.domain == [LA.int_s; LA.int_s] /\ f.range == LA.int_s)

val lemma_int_application_shape (f:func_decl) (x y:expr)
  : Lemma (requires f.domain == [LA.int_s; LA.int_s] /\ f.range == LA.int_s /\
                    D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (App f [x; y]) /\ get_sort (App f [x; y]) == LA.int_s)

let constant_int_product_value (f:func_decl) (x y:expr) (n:int) (left:bool) : expr =
  let other = if left then y else x in
  if n = 1 then other else App f [int_constant n; other]

let constant_int_product (facts:list expr) (p:expr) (n:int) (left:bool) : bool =
  if n = 0 then false
  else match p with
  | App f [x; y] ->
    SI.classify f = SI.Calculate LA.Mul && D.scoped [] p &&
    (let factor = if left then x else y in
     let k = int_constant n in
     refutes facts (int_le factor k) && refutes facts (int_ge factor k) &&
     refutes (R.mk_eq_expr p (constant_int_product_value f x y n left) :: facts) R.false_expr)
  | _ -> false

let rec take_int_constants (fuel:nat) (ns:list int) : Tot (list int) (decreases fuel) =
  if fuel = 0 then []
  else match ns with [] -> [] | n :: rest -> n :: take_int_constants (fuel - 1) rest

let rec insert_int_constant (n:int) (ns:list int) : Tot (list int) (decreases ns) =
  match ns with
  | [] -> [n]
  | m :: rest ->
    if n = m then ns else if n < m then n :: ns else m :: insert_int_constant n rest

(* Retain the smallest sixteen distinct numeral proposals throughout traversal. *)
let rec integer_product_constants (fuel:nat) (e:expr) (known:list int)
  : Tot (list int) (decreases fuel) =
  if fuel = 0 then known
  else
  let next : nat = fuel - 1 in
  match e with
  | App f args ->
    let known : list int =
      match SI.classify f, args with
      | SI.Numeral n, [] -> take_int_constants 16 (insert_int_constant n known)
      | _ -> known in
    L.fold_left (fun (ns:list int) (child:expr) -> integer_product_constants next child ns) known args
  | _ -> known

type int_constant_witness (facts:list expr) =
  w:(expr & int & bool){let p, n, left = w in constant_int_product facts p n left}

let rec constant_int_factor_candidate (facts:list expr) (p:expr) (values:list int)
  : Tot (option (int_constant_witness facts)) (decreases values) =
  match values with
  | [] -> None
  | n :: rest ->
    if constant_int_product facts p n true then Some (p, n, true)
    else if constant_int_product facts p n false then Some (p, n, false)
    else constant_int_factor_candidate facts p rest

let rec constant_int_product_candidate (facts:list expr) (values:list int) (fuel:nat) (products:list expr)
  : Tot (option (int_constant_witness facts)) (decreases fuel) =
  if fuel = 0 then None
  else match products with
  | [] -> None
  | p :: rest ->
    (match constant_int_factor_candidate facts p values with
     | Some w -> Some w
     | None -> constant_int_product_candidate facts values (fuel - 1) rest)

let constant_int_product_witness (facts:list expr) : option (int_constant_witness facts) =
  let values = L.fold_left (fun ns e -> integer_product_constants 16 e ns) [-1; 0; 1] facts in
  constant_int_product_candidate facts values 32 (L.concatMap (integer_products 16) facts)

let rec nary_integer_products (fuel:nat) (e:expr) : Tot (list expr) (decreases fuel) =
  if fuel = 0 then []
  else match e with
  | App f args ->
    (if SI.classify f = SI.Calculate LA.Mul && L.length args >= 2 &&
        L.length args <= 8 then [e] else []) @
    L.concatMap (nary_integer_products (fuel - 1)) args
  | _ -> []

let zero_factor (facts:list expr) (factor:expr) : bool =
  D.scoped [] factor && get_sort factor = LA.int_s &&
  refutes facts (int_bound true factor) && refutes facts (int_bound false factor)

let rec find_zero_factor (facts:list expr) (args:list expr) : Tot (option expr) (decreases args) =
  match args with
  | [] -> None
  | x :: rest -> if zero_factor facts x then Some x else find_zero_factor facts rest

let zero_product_pair (facts:list expr) (pair:expr & expr) : bool =
  let p, factor = pair in
  match p with
  | App f args ->
    D.scoped [] p && SI.classify f = SI.Calculate LA.Mul &&
    L.mem factor args && zero_factor facts factor
  | _ -> false

let rec zero_product_pairs (facts:list expr) (fuel:nat) (products:list expr)
  : Tot (list (expr & expr)) (decreases fuel) =
  if fuel = 0 then []
  else match products with
  | [] -> []
  | p :: rest ->
    let tail = zero_product_pairs facts (fuel - 1) rest in
    match p with
    | App f args ->
      if not (D.scoped [] p && SI.classify f = SI.Calculate LA.Mul) then tail
      else (match find_zero_factor facts args with
            | Some factor -> (p, factor) :: tail
            | None -> tail)
    | _ -> tail

let rec zero_product_bounds (pairs:list (expr & expr)) : Tot (list expr) (decreases pairs) =
  match pairs with
  | [] -> []
  | (p, _) :: rest -> int_ge p int_zero :: int_le p int_zero :: zero_product_bounds rest

let rec valid_zero_product_pairs (facts:list expr) (pairs:list (expr & expr))
  : Tot bool (decreases pairs) =
  match pairs with
  | [] -> true
  | pair :: rest -> zero_product_pair facts pair && valid_zero_product_pairs facts rest

let rec distinct_products (fuel:nat) (products:list expr) : Tot (list expr) (decreases fuel) =
  if fuel = 0 then []
  else match products with
  | [] -> []
  | p :: rest ->
    let tail = distinct_products (fuel - 1) rest in
    if L.mem p tail then tail else p :: tail

let zero_products_witness (facts:list expr) : list (expr & expr) =
  let products = distinct_products 32 (L.concatMap (nary_integer_products 16) facts) in
  if L.length products < 2 then [] else zero_product_pairs facts 8 products

let multiple_zero_products (facts:list expr) : bool =
  let pairs = zero_products_witness facts in
  L.length pairs >= 2 && valid_zero_product_pairs facts pairs &&
  refutes (zero_product_bounds pairs @ facts) R.false_expr

(* Lift a checked equality of opaque Int factors through a common product.
   The inferred bounds still have to refute the original facts. *)
let congruent_int_products (facts:list expr) (p q:expr) : bool =
  match p, q with
  | App f [x; y], App g [u; v] ->
    f = g && (x = u || y = v) && p <> q && SI.classify f = SI.Calculate LA.Mul &&
    D.scoped [] p && D.scoped [] q &&
    (let a, b = if x = u then (y, v) else (x, u) in
     refutes facts (int_le a b) && refutes facts (int_ge a b) &&
     refutes (int_le p q :: int_ge p q :: facts) R.false_expr)
  | _, _ -> false

type int_congruence_witness (facts:list expr) =
  pair:(expr & expr){congruent_int_products facts (fst pair) (snd pair)}

let rec congruent_int_product_candidate (facts:list expr) (p:expr) (fuel:nat) (products:list expr)
  : Tot (option (int_congruence_witness facts)) (decreases fuel) =
  if fuel = 0 then None
  else let previous : nat = fuel - 1 in match products with
  | [] -> None
  | q :: rest ->
    if congruent_int_products facts p q then Some (p, q)
    else congruent_int_product_candidate facts p previous rest

let rec congruent_int_products_candidate (facts:list expr) (fuel:nat) (products:list expr)
  : Tot (option (int_congruence_witness facts)) (decreases fuel) =
  if fuel = 0 then None
  else match products with
  | [] -> None
  | p :: rest ->
    (match congruent_int_product_candidate facts p 32 rest with
     | Some pair -> Some pair
     | None -> congruent_int_products_candidate facts (fuel - 1) rest)

let congruent_int_products_witness (facts:list expr) : option (int_congruence_witness facts) =
  congruent_int_products_candidate facts 32
    (distinct_products 32 (L.concatMap (integer_products 16) facts))

let integer_product_check (facts:list expr) : bool =
  if L.length facts > 30 then false
  else if not (integer_literals (L.map LA.positive_literal facts)) then false
  else if None? (arguments_budget 4096 facts) then false
  else
    (Some? (integer_product_witness facts) || Some? (constant_int_product_witness facts) ||
     multiple_zero_products facts || Some? (congruent_int_products_witness facts))

let integer_product (node:U.proof_node) : bool =
  node.kind = U.Unverified "th-lemma" && node.conclusion = U.Holds R.false_expr &&
  integer_product_check (propositions node.premises)

val lemma_int_bound_shape (lower:bool) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == LA.int_s)
          (ensures AR.int_numeral 0 int_zero /\ D.scoped [] (int_bound lower e) /\
                   LA.comparison (int_bound lower e) == Some ((if lower then LA.Ge else LA.Le), e, int_zero) /\
                   R.formula_clause (int_bound lower e) == [int_bound lower e])

val lemma_int_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (facts:list expr) (lower:bool) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] e /\ get_sort e == LA.int_s /\
                    refutes facts (int_bound lower e))
          (ensures (if lower then integer_value s bc eq other e >= 0 else integer_value s bc eq other e <= 0))

val lemma_int_strict_bound_shape (lower:bool) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == LA.int_s)
          (ensures AR.int_numeral 1 int_one /\ AR.int_numeral (-1) int_minus_one /\
                   D.scoped [] (int_strict_bound lower e) /\
                   LA.comparison (int_strict_bound lower e) ==
                     Some ((if lower then LA.Ge else LA.Le), e, (if lower then int_one else int_minus_one)) /\
                   R.formula_clause (int_strict_bound lower e) == [int_strict_bound lower e])

val lemma_int_strict_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (lower:bool) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] e /\ get_sort e == LA.int_s /\
                    refutes facts (int_strict_bound lower e))
          (ensures (if lower then integer_value s bc eq other e >= 1 else integer_value s bc eq other e <= -1))

#push-options "--smtencoding.nl_arith_repr native --using_facts_from 'Prims' --fuel 0 --ifuel 0"
val lemma_int_multiply_nonnegative (x y:int)
  : Lemma (requires (x >= 0 /\ y >= 0) \/ (x <= 0 /\ y <= 0)) (ensures x * y >= 0)

val lemma_int_multiply_nonpositive (x y:int)
  : Lemma (requires (x >= 0 /\ y <= 0) \/ (x <= 0 /\ y >= 0)) (ensures x * y <= 0)

val lemma_int_multiply_positive (x y:int)
  : Lemma (requires (x >= 1 /\ y >= 1) \/ (x <= -1 /\ y <= -1)) (ensures x * y >= 1)

val lemma_int_multiply_negative (x y:int)
  : Lemma (requires (x >= 1 /\ y <= -1) \/ (x <= -1 /\ y >= 1)) (ensures x * y <= -1)

val lemma_int_multiply_zero (x y:int)
  : Lemma (requires x == 0 \/ y == 0) (ensures x * y == 0)

val lemma_int_multiply_constant (x y n:int) (left:bool)
  : Lemma (requires (if left then x else y) == n)
          (ensures x * y == n * (if left then y else x) /\
                   (n == 1 ==> x * y == (if left then y else x)))

#pop-options

val lemma_nonnegative_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ nonnegative_int_product facts p)
          (ensures False)

val lemma_nonpositive_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ nonpositive_int_product facts p)
          (ensures False)

val lemma_positive_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ positive_int_product facts p)
          (ensures False)

val lemma_negative_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ negative_int_product facts p)
          (ensures False)

val lemma_zero_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (p:expr)
  : Lemma (requires T.truths s bc eq other facts /\ zero_int_product facts p)
          (ensures False)

val lemma_constant_int_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (p:expr) (n:int) (left:bool)
  : Lemma (requires T.truths s bc eq other facts /\ constant_int_product facts p n left)
          (ensures False)

val lemma_zero_product_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (facts:list expr) (pair:expr & expr)
  : Lemma (requires T.truths s bc eq other facts /\ zero_product_pair facts pair)
          (ensures T.truth s bc eq other (int_ge (fst pair) int_zero) /\
                   T.truth s bc eq other (int_le (fst pair) int_zero))

val lemma_zero_product_bounds (#base:sort -> Type0) (s:S.checked_schema)
                                  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                  (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (pairs:list (expr & expr))
  : Lemma (requires T.truths s bc eq other facts /\ valid_zero_product_pairs facts pairs)
          (ensures T.truths s bc eq other (zero_product_bounds pairs))


val lemma_multiple_zero_products (#base:sort -> Type0) (s:S.checked_schema)
                                 (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                 (other:V.interpretation base (S.signature s)) (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ multiple_zero_products facts)
          (ensures False)

val lemma_product_equality_bounds (x y:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ get_sort x == LA.int_s /\ get_sort y == LA.int_s)
          (ensures D.scoped [] (int_le x y) /\ get_sort (int_le x y) == bool_sort /\
                   D.scoped [] (int_ge x y) /\ get_sort (int_ge x y) == bool_sort /\
                   LA.comparison (int_le x y) == Some (LA.Le, x, y) /\
                   LA.comparison (int_ge x y) == Some (LA.Ge, x, y))

val lemma_congruent_int_products (#base:sort -> Type0) (s:S.checked_schema)
                                (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                (other:V.interpretation base (S.signature s))
                                (facts:list expr) (p q:expr)
  : Lemma (requires T.truths s bc eq other facts /\ congruent_int_products facts p q)
          (ensures False)

val lemma_integer_product_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts /\ integer_product_check facts)
          (ensures False)

let integer_product_equality (facts:list expr) (conclusion:expr) : bool =
  if L.length facts > 29 then false
  else match int_equation conclusion with
  | Some (x, y) ->
    if None? (arguments_budget 4096 (x :: y :: facts)) then false
    else get_sort x = LA.int_s && get_sort y = LA.int_s && D.scoped [] x && D.scoped [] y &&
         integer_product_check (R.mk_not_expr (int_le x y) :: facts) &&
         integer_product_check (R.mk_not_expr (int_ge x y) :: facts)
  | None -> false

val lemma_product_complement_scope (c:expr)
  : Lemma (requires D.scoped [] c /\ get_sort c == bool_sort)
          (ensures D.scoped [] (R.mk_not_expr c))

val lemma_integer_product_unit (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (c:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] c /\ get_sort c == bool_sort /\
                    integer_product_check (R.mk_not_expr c :: facts))
          (ensures T.truth s bc eq other c)

val lemma_integer_product_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    integer_product_equality facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let rec integer_clause_equality_witness (facts lits candidates:list expr)
  : Tot (option (e:expr{L.mem e lits /\
      integer_product_equality (product_equality_clause_facts facts lits e) e}))
        (decreases candidates) =
  match candidates with
  | [] -> None
  | e :: rest ->
    if L.mem e lits && Some? (int_equation e) &&
       integer_product_equality (product_equality_clause_facts facts lits e) e
    then Some e
    else integer_clause_equality_witness facts lits rest

let integer_product_clause_equality (facts:list expr) (conclusion:expr) : bool =
  if L.length facts > 29 then false
  else if None? (arguments_budget 4096 (conclusion :: facts)) then false
  else
    let lits = DT.literals conclusion in
    if L.length facts + L.length lits > 30 then false
    else D.scoped_args [] (L.map R.mk_not_expr lits) &&
         Some? (integer_clause_equality_witness facts lits lits)

let integer_product_clause (facts:list expr) (conclusion:expr) : bool =
  if integer_product_equality facts conclusion then true
  else if conclusion = R.false_expr then false
  else if None? (expression_budget 4096 conclusion) then false
  else
    let complements = L.map R.mk_not_expr (DT.literals conclusion) in
    D.scoped_args [] complements &&
    (integer_product_check (facts @ complements) || integer_product_clause_equality facts conclusion)

val lemma_clause_complements (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (lits:list expr)
  : Lemma (requires D.scoped_args [] (L.map R.mk_not_expr lits) /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures T.truths s bc eq other (L.map R.mk_not_expr lits))


val lemma_clause_complements_except (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                       (lits:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] (L.map R.mk_not_expr lits) /\
                    not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom lits)))
          (ensures T.truths s bc eq other (L.map R.mk_not_expr (L.filter (fun (t:expr) -> t <> e) lits)))


val lemma_integer_product_clause_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                         (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ integer_product_clause_equality facts conclusion)
          (ensures T.truth s bc eq other conclusion)

val lemma_integer_product_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ D.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ integer_product_clause facts conclusion)
          (ensures T.truth s bc eq other conclusion)

val lemma_real_product_literal_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                       (reals:RL.carrier base) (facts:list expr) (e:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ T.truths s bc eq other facts /\
                    real_product_literal_equality s facts e)
          (ensures T.truth s bc eq other e)

val lemma_real_product_clause_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                      (reals:RL.carrier base) (facts:list expr) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc eq other reals /\ T.truths s bc eq other facts /\
                    D.scoped [] conclusion /\ get_sort conclusion == bool_sort /\
                    real_product_clause_equality s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

val lemma_real_product_clause (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\
                    T.truths s bc eq other (propositions node.premises) /\
                    RL.real_model s bc eq other /\ real_product_clause s node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

let nnf_verdict (s:S.checked_schema) (assertions:list expr) (node:U.proof_node) : NR.verdict =
  match node.U.kind with
  | U.QuantifierIntroduction c ->
    if Nil? node.U.premises then NR.replay_with (RL.real_primitive s) assertions c node.U.conclusion
    else NR.Unreplayed
  | _ -> NR.Unreplayed

let check_node_cached (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : option (U.checked_fact & nat) =
  let conclusion = proposition node.conclusion in
  if not (boolean_expression s conclusion) then None
  else match node.kind with
  | U.Asserted ->
    if node.premises = [] && L.mem conclusion assertions
    then Some ({ U.conclusion = node.conclusion; hypotheses = [] }, 0)
    else None
  | U.Hypothesis ->
    if node.premises = []
    then Some ({ U.conclusion = node.conclusion; hypotheses = [conclusion] }, 0)
    else None
  | _ ->
    let nnf = nnf_verdict s assertions node in
    (* A certificate whose premise ids are not earlier entries is a malformed
       proof entry, reported as a rejection rather than as a pending step. *)
    if nnf = NR.Malformed then None else
    let inherited = U.premise_hypotheses node.premises in
    let hypotheses =
      if lemma_step node then
        match node.premises with [p] -> remaining_hypotheses p.hypotheses conclusion | _ -> inherited
      else if node.kind = U.LemmaRule then U.remaining_hypotheses inherited conclusion
      else inherited in
    let fact = { U.conclusion = node.conclusion; hypotheses = hypotheses } in
    let checked =
      expanded_definition_axiom node ||
      definition_axiom_search node ||
      arithmetic_farkas node || arithmetic_lattice node || real_farkas s node ||
      quantifier_instantiation node || quantifier_flattening node ||
      lemma_step node || int_bounds_rewrite node || real_rewrite s node || sorted_rewrite node ||
      real_order s node || real_equality s node || real_product s node ||
      division_order node ||
      nnf = NR.Replayed || conditional_definition node ||
      (node.kind <> U.LemmaRule && consequence s (propositions node.premises) conclusion) ||
      DT.consequence s (scoped_propositions node.premises) (scoped_proposition fact) ||
      (node.kind <> U.LemmaRule && linear_consequence (propositions node.premises) conclusion) ||
      (node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
       check_integer_cut (propositions node.premises)) ||
      (node.kind = U.Unverified "th-lemma" && conclusion = R.false_expr &&
       inferred_integer_split (propositions node.premises)) ||
      integer_product node ||
      (node.kind <> U.LemmaRule && integer_product_clause (propositions node.premises) conclusion) ||
      real_product_clause s node ||
      ite_rewrite node || product_rewrite node || unused_elimination node || der_rewrite node ||
      distinct_rewrite node in
    Some (fact, (if checked then 0 else 1))

let array_lemma_node (s:S.checked_schema) (node:U.proof_node) : bool =
  node.kind = U.Unverified "th-lemma" &&
  array_lemma_supported s (proposition node.conclusion)

let check_node_cached_array (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : option (U.checked_fact & nat) =
  let conclusion = proposition node.conclusion in
  if not (boolean_expression s conclusion) then None
  else if array_lemma_node s node then
    Some ({ U.conclusion = node.conclusion; hypotheses = U.premise_hypotheses node.premises }, 0)
  else check_node_cached s assertions node

let check_node (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : option (U.checked_fact & nat) =
  if facts_valid s node.premises then check_node_cached s assertions node else None

val lemma_check_node_context (s:S.checked_schema) (assertions:list expr)
                             (node:U.proof_node) (fact:U.checked_fact) (pending:nat)
  : Lemma (requires facts_valid s node.premises /\
                    check_node_cached s assertions node == Some (fact, pending))
          (ensures fact_valid s fact)

val lemma_check_node_context_array (s:S.checked_schema) (assertions:list expr)
                                  (node:U.proof_node) (fact:U.checked_fact) (pending:nat)
  : Lemma (requires facts_valid s node.premises /\
                   check_node_cached_array s assertions node == Some (fact, pending))
         (ensures fact_valid s fact)

val lemma_nnf_node (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (assertions:list expr) (node:U.proof_node)
  : Lemma (requires T.truths s bc eq other assertions /\
                    Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (RL.real_primitive s ==> RL.real_model s bc eq other) /\
                    boolean_expression s (proposition node.conclusion) /\
                    nnf_verdict s assertions node == NR.Replayed)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_truth_true (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
  : Lemma (T.truth s bc eq other R.true_expr)

val lemma_definition_axiom_search (#base:sort -> Type0) (s:S.checked_schema)
                                  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                  (other:V.interpretation base (S.signature s))
                                  (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\
                    definition_axiom_search node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_real_contradiction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (xs:list (bool & expr)) (cs:list LA.coefficient)
  : Lemma (requires RL.real_model s bc eq other /\ LIN.check_numeric_contradiction s xs cs /\
                    AR.assumptions_hold s bc eq other xs)
          (ensures False)

val lemma_real_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (node:U.proof_node)
  : Lemma (requires RL.real_model s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    real_rewrite s node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_int_bounds_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ int_bounds_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_real_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (node:U.proof_node)
  : Lemma (requires RL.real_model s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    real_order s node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_division_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (node:U.proof_node)
  : Lemma (requires DV.division_laws s bc eq other /\ boolean_expression s (proposition node.conclusion) /\
                    division_order node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_ite_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ ite_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_sorted_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ sorted_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_product_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ product_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_unused_elimination (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (node:U.proof_node)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    boolean_expression s (proposition node.conclusion) /\ unused_elimination node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_der_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (node:U.proof_node)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    boolean_expression s (proposition node.conclusion) /\ der_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_distinct_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (node:U.proof_node)
  : Lemma (requires boolean_expression s (proposition node.conclusion) /\ distinct_rewrite node)
          (ensures T.truth s bc eq other (proposition node.conclusion))

val lemma_check_node_cached (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
          (ensures fact_holds s bc eq other fact)

val lemma_check_node_cached_array (#base:sort -> Type0) (s:S.checked_schema)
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
          (ensures fact_holds s bc eq other fact)

let prepare_entry_from (s:S.checked_schema) (premises:option (list U.checked_fact)) (e:P.entry)
  : option U.proof_node =
  if not (D.scoped [] e.formula && in_context s e.formula) then None
  else match U.classify_fact e.formula, premises with
  | Some conclusion, Some premises ->
    Some { U.kind = e.rule; conclusion = conclusion; premises = premises }
  | _, _ -> None

let prepare_entry (s:S.checked_schema) (cache:I.index_tree U.checked_fact) (e:P.entry)
  : option U.proof_node =
  prepare_entry_from s (I.opt_map_tail (I.index_find cache) e.premise_ids) e

let prepare_entry_table (s:S.checked_schema) (cache:IT.t U.checked_fact) (e:P.entry)
  : option U.proof_node =
  prepare_entry_from s (I.opt_map_tail (IT.find cache) e.premise_ids) e

let rec check_entries (s:S.checked_schema) (assertions:list expr)
                      (cache:I.index_tree U.checked_fact) (next pending:nat) (entries:list P.entry)
  : Tot (option (I.index_tree U.checked_fact & nat)) (decreases entries) =
  match entries with
  | [] -> Some (cache, pending)
  | e :: rest ->
    (match prepare_entry s cache e with
     | None -> None
     | Some node ->
       (match check_node_cached s assertions node with
        | None -> None
        | Some (fact, local) ->
          check_entries s assertions (I.index_put cache next fact) (next + 1) (pending + local) rest))

let check_document (schema:S.schema) (doc:P.document) : option nat =
  if not (S.valid schema) then None
  else if not (boolean_expressions schema doc.assertions && U.ordinary_facts doc.assertions) then None
  else match check_entries schema doc.assertions I.Empty 0 0 doc.entries with
  | None -> None
  | Some (cache, pending) ->
    (match I.index_find cache doc.root with
     | Some fact ->
       if fact.conclusion = U.Holds R.false_expr && fact.hypotheses = [] then Some pending else None
     | None -> None)

let rec check_entries_array (s:S.checked_schema) (assertions:list expr)
                            (cache:I.index_tree U.checked_fact) (next pending:nat)
                            (entries:list P.entry)
  : Tot (option (I.index_tree U.checked_fact & nat)) (decreases entries) =
  match entries with
  | [] -> Some (cache, pending)
  | e :: rest ->
    (match prepare_entry s cache e with
     | None -> None
     | Some node ->
       (match check_node_cached_array s assertions node with
        | None -> None
        | Some (fact, local) ->
          check_entries_array s assertions (I.index_put cache next fact)
            (next + 1) (pending + local) rest))

let check_document_array (schema:S.schema) (doc:P.document) : option nat =
  if not (S.valid schema) then None
  else if not (boolean_expressions schema doc.assertions && U.ordinary_facts doc.assertions)
  then None
  else match check_entries_array schema doc.assertions I.Empty 0 0 doc.entries with
  | None -> None
  | Some (cache, pending) ->
    (match I.index_find cache doc.root with
     | Some fact ->
       if fact.conclusion = U.Holds R.false_expr && fact.hypotheses = []
       then Some pending else None
     | None -> None)

val lemma_pending (s:S.checked_schema) (assertions:list expr)
                      (cache:I.index_tree U.checked_fact) (next pending:nat) (entries:list P.entry)
                      (result:I.index_tree U.checked_fact) (count:nat)
  : Lemma (requires check_entries s assertions cache next pending entries == Some (result, count))
          (ensures pending <= count)


val lemma_pending_array (s:S.checked_schema) (assertions:list expr)
                            (cache:I.index_tree U.checked_fact) (next pending:nat)
                            (entries:list P.entry) (result:I.index_tree U.checked_fact)
                            (count:nat)
  : Lemma (requires check_entries_array s assertions cache next pending entries == Some (result, count))
          (ensures pending <= count)


let cache_sound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (cache:I.index_tree U.checked_fact) : prop =
  forall (key:nat) (p:U.checked_fact).
    I.index_get cache key == Some p ==> fact_valid s p /\ fact_holds s bc eq other p

val lemma_cache_insert (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (cache:I.index_tree U.checked_fact) (key:nat) (fact:U.checked_fact)
  : Lemma (requires cache_sound s bc eq other cache /\ fact_valid s fact /\ fact_holds s bc eq other fact)
          (ensures cache_sound s bc eq other (I.index_put cache key fact))

val lemma_premise_lookup (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (cache:I.index_tree U.checked_fact) (ids:list int) (ps:list U.checked_fact)
  : Lemma (requires cache_sound s bc eq other cache /\
                    I.opt_map (I.index_find cache) ids == Some ps)
          (ensures facts_valid s ps /\ facts_hold s bc eq other ps)


let rec needs_forall_semantics (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest ->
    (match e.P.rule with U.QuantifierInstantiation _ -> true | _ -> needs_forall_semantics rest)

let rec needs_forall_truth (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest ->
    e.P.rule = U.PullQuantifier || needs_forall_truth rest

(* An entry with a binder certificate (the NNF replay reads the universal and
   existential laws, Z3.Quantifier.NnfReplay.lemma_replay) or an ElimUnused step. *)
let rec needs_binder_semantics (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest -> binder_rule e.P.rule || needs_binder_semantics rest

(* A Farkas or rewrite entry over a Real-primitive schema: the typed Int/Real
   replay (real_farkas) and the Real rewrite check (real_rewrite) read the
   Real laws. *)
let real_rule (r:U.rule) : bool = U.ArithmeticFarkas? r || U.ArithmeticBound? r || r = U.RewriteRule

(* An entry whose formula is a closed Real order clause (real_order reads the
   Real laws for exactly those). *)
let real_order_entry (e:P.entry) : bool = order_rule e.P.rule && real_order_clause e.P.formula

let real_product_entry (e:P.entry) : bool =
  e.P.rule = U.Unverified "th-lemma" && e.P.formula = R.false_expr

let real_product_clause_entry (e:P.entry) : bool =
  order_rule e.P.rule &&
  (match U.classify_fact e.P.formula with
   | Some (U.Holds c) -> real_product_clause_shape c
   | _ -> false)

let real_equality_entry (e:P.entry) : bool =
  order_rule e.P.rule &&
  (match U.classify_fact e.P.formula with
   | Some (U.Equal a b) | Some (U.Observational a b) -> get_sort a = LA.real_s && get_sort b = LA.real_s
   | _ -> false)

let rec needs_real_semantics (s:S.checked_schema) (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest ->
    (RL.real_primitive s && (real_rule e.P.rule || real_order_entry e || real_product_entry e ||
                            real_product_clause_entry e || real_equality_entry e)) ||
    needs_real_semantics s rest

(* Entries whose clauses or rewrite equations can read the division laws. *)
let division_order_entry (e:P.entry) : bool =
  if not (order_rule e.P.rule) then false
  else if division_clause e.P.formula then true
  else integer_quotient_clause e.P.formula
    || (e.P.rule = U.RewriteRule &&
        (match U.classify_fact e.P.formula with
         | Some (U.Equal a b) | Some (U.Observational a b) -> DW.check a b
         | _ -> false))

let rec needs_division_semantics (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest -> division_order_entry e || needs_division_semantics rest

val lemma_division_node_entry (s:S.checked_schema) (cache:I.index_tree U.checked_fact) (e:P.entry)
                              (node:U.proof_node)
  : Lemma (requires prepare_entry s cache e == Some node /\ division_node node)
          (ensures division_order_entry e)

val lemma_needs_real_primitive (s:S.checked_schema) (entries:list P.entry)
  : Lemma (requires needs_real_semantics s entries) (ensures RL.real_primitive s)

val lemma_real_node_entry (s:S.checked_schema) (cache:I.index_tree U.checked_fact) (e:P.entry)
                          (node:U.proof_node)
  : Lemma (requires prepare_entry s cache e == Some node /\ real_node s node)
          (ensures RL.real_primitive s /\
                   (real_rule e.P.rule \/ real_order_entry e \/ real_product_entry e \/
                    real_product_clause_entry e \/ real_equality_entry e))

val lemma_entries (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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


val lemma_check_document (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
          (ensures not (T.truths s bc eq other doc.assertions))

val lemma_entries_array (#base:sort -> Type0) (s:S.checked_schema)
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


val lemma_check_document_array (#base:sort -> Type0) (s:S.checked_schema)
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
          (ensures not (T.truths s bc eq other doc.assertions))

let rec diagnose_entries (s:S.checked_schema) (assertions:list expr)
                         (cache:IT.t U.checked_fact) (next pending:nat)
                         (unmet:list P.unmet_obligation) (entries:list P.entry)
  : Tot P.entries_diagnostic (decreases entries) =
  match entries with
  | [] -> P.EntriesChecked cache pending (L.rev unmet)
  | e :: rest ->
    let reject = P.EntriesRejected (P.DocumentRejected P.ProofEntry (Some next) (Some e.formula)) in
    match prepare_entry_table s cache e with
    | None -> reject
    | Some node ->
      (match check_node_cached s assertions node with
       | None -> reject
       | Some (fact, local) ->
         let cache = IT.put cache next fact in
         let unmet =
           if local = 0 then unmet
           else {
             P.obligation_index = next; obligation_rule = e.rule;
             obligation_conclusion = fact.conclusion;
             obligation_premises = U.premise_judgments node.premises;
             obligation_source = e.formula; obligation_count = local;
           } :: unmet in
         diagnose_entries s assertions cache (next + 1) (pending + local) unmet rest)

let diagnostic_entries_result (d:P.entries_diagnostic) : option (IT.t U.checked_fact & nat) =
  match d with P.EntriesChecked cache pending _ -> Some (cache, pending) | P.EntriesRejected _ -> None

val lemma_diagnose_entries (s:S.checked_schema) (assertions:list expr)
                               (cache:IT.t U.checked_fact) (tree:I.index_tree U.checked_fact) (next pending:nat)
                               (unmet:list P.unmet_obligation) (entries:list P.entry)
  : Lemma (requires P.agrees cache tree)
          (ensures P.entries_agree (diagnostic_entries_result (diagnose_entries s assertions cache next pending unmet entries))
                                   (check_entries s assertions tree next pending entries))


let diagnose_document (schema:S.schema) (doc:P.document) : P.document_diagnostic =
  if not (S.valid schema) then P.DocumentRejected P.LogicalDeclarations None None
  else if not (boolean_expressions schema doc.assertions && U.ordinary_facts doc.assertions)
  then P.DocumentRejected P.OriginalAssertions None None
  else match diagnose_entries schema doc.assertions IT.empty 0 0 [] doc.entries with
  | P.EntriesRejected reason ->
    (match reason with
     | P.DocumentRejected _ _ _ -> reason
     | P.DocumentChecked _ _ -> P.DocumentRejected P.ProofEntry None None)
  | P.EntriesChecked cache pending unmet ->
    (match IT.find cache doc.root with
     | None -> P.DocumentRejected P.MissingRoot None None
     | Some fact ->
       if fact.conclusion = U.Holds R.false_expr && fact.hypotheses = []
       then P.DocumentChecked pending unmet else P.DocumentRejected P.OpenRoot None None)

let diagnostic_result (d:P.document_diagnostic) : option nat =
  match d with P.DocumentChecked n _ -> Some n | P.DocumentRejected _ _ _ -> None

val lemma_diagnose_document (schema:S.schema) (doc:P.document)
  : Lemma (diagnostic_result (diagnose_document schema doc) == check_document schema doc)

let check_document_diagnosed (schema:S.schema) (doc:P.document)
  : result:(option nat & P.document_diagnostic){
     fst result == check_document schema doc /\
     diagnostic_result (snd result) == fst result} =
  lemma_diagnose_document schema doc;
  let diagnostic = diagnose_document schema doc in
  diagnostic_result diagnostic, diagnostic

let epsilon_definition (s:S.checked_schema) (e:P.entry) : option (E.definition s) =
  if e.rule <> U.Skolemization || e.premise_ids <> [] ||
     not (Some? (expression_budget 4096 e.formula)) then None
  else match U.classify_fact e.formula with
  | Some (U.Observational a b) -> E.definition_of s a b
  | _ -> None

let rec collect_epsilon (s:S.checked_schema) (defs:list SK.definition) (entries:list P.entry)
  : Tot (option (list SK.definition)) (decreases entries) =
  match entries with
  | [] -> Some defs
  | e :: rest ->
    (match epsilon_definition s e with
     | None -> collect_epsilon s defs rest
     | Some d ->
       (match SK.add_definition defs d with
        | None -> None
        | Some more -> collect_epsilon s more rest))

let rec certify_epsilon (s:S.checked_schema) (defs:list SK.definition)
  : Tot (option (list (E.definition s))) (decreases defs) =
  match defs with
  | [] -> Some []
  | d :: rest ->
    if not (E.eligible s d) then None
    else match certify_epsilon s rest with None -> None | Some more -> Some (d :: more)

(* The collections list definitions in document order, oldest first, while an
   ordered context lists the newest first (each definition's witnesses fresh in
   every later body). Ordering the reversed list makes the common case a single
   `SK.ordered_context` pass instead of `order_context`'s repeated selection,
   which is cubic in the number of definitions (243 merged definitions: 17 s
   instead of 0.2 s). The selection still runs when the reversed list is not
   ordered, and every result passes the same gates below. *)
let certified_context (s:S.checked_schema) (doc:P.document) (collected:option (list SK.definition))
  : ds:list (E.definition s){SK.ordered_context (E.erase s ds) /\ SK.fresh_inputs (E.erase s ds) doc.assertions} =
  match collected with
  | None -> []
  | Some defs ->
    (match SK.order_context (L.length defs) (L.rev defs) with
     | None -> []
     | Some ordered ->
       (match certify_epsilon s ordered with
        | None -> []
        | Some ds ->
          if SK.ordered_context (E.erase s ds) && SK.fresh_inputs (E.erase s ds) doc.assertions
          then ds else []))

(* A closed Skolem step inside an NNF certificate (Z3.Quantifier.NnfReplay): the shape of
   a top-level step (premise-free, no binder sorts, a closed eligible
   definition of Skolem CONSTANTS: E.definition_of, so dependent Skolem
   functions and open steps are never collected), and a formula in the
   schema context, which the elaborated assertions require. *)
let inner_definition (s:S.checked_schema) (b:U.binder_entry) : option (E.definition s) =
  if b.U.binder_name <> "sk" || b.U.binder_premises <> [] || Some? b.U.binder_sorts then None
  else match U.classify_fact b.U.binder_formula with
  | Some (U.Observational x y) ->
    if Some? (expression_budget 4096 x) && Some? (expression_budget 4096 y) &&
       D.scoped [] b.U.binder_formula && in_context s b.U.binder_formula
    then E.definition_of s x y else None
  | _ -> None

let rec collect_inner (s:S.checked_schema) (defs:list SK.definition) (bs:list U.binder_entry)
  : Tot (option (list SK.definition)) (decreases bs) =
  match bs with
  | [] -> Some defs
  | b :: rest ->
    (match inner_definition s b with
     | None -> collect_inner s defs rest
     | Some d ->
       (match SK.add_definition defs d with
        | None -> None
        | Some more -> collect_inner s more rest))

(* The certificate of an entry, when the NNF replay consumes it. *)
let nnf_certificate (e:P.entry) : option U.binder_certificate =
  match e.P.rule with
  | U.QuantifierIntroduction c -> if NR.nnf_root c then Some c else None
  | _ -> None

(* The top-level Skolem steps and the inner Skolem steps of NNF certificates,
   in document order. *)
let rec collect_merged (s:S.checked_schema) (defs:list SK.definition) (entries:list P.entry)
  : Tot (option (list SK.definition)) (decreases entries) =
  match entries with
  | [] -> Some defs
  | e :: rest ->
    let here =
      match epsilon_definition s e with
      | None -> Some defs
      | Some d -> SK.add_definition defs d in
    (match here with
     | None -> None
     | Some defs' ->
       (match nnf_certificate e with
        | None -> collect_merged s defs' rest
        | Some c ->
          (match collect_inner s defs' c.U.binder_entries with
           | None -> None
           | Some more -> collect_merged s more rest)))

(* The epsilon context: the definitions of the top-level Skolem steps and of
   the closed inner Skolem steps of NNF certificates, through the unchanged
   gates (E.eligible, disjoint witnesses, an acyclic order, witnesses fresh in
   every original assertion). When the merged collection fails a gate, the
   top-level context alone is used, exactly as before; the inner Skolem steps
   then stay pending. *)
let epsilon_context (s:S.checked_schema) (doc:P.document)
  : ds:list (E.definition s){SK.ordered_context (E.erase s ds) /\ SK.fresh_inputs (E.erase s ds) doc.assertions} =
  match certified_context s doc (collect_merged s [] doc.entries) with
  | [] -> certified_context s doc (collect_epsilon s [] doc.entries)
  | ds -> ds

(* An OPEN Skolem step inside an NNF certificate: a dependent Skolem
   function of outer binders (Z3.Quantifier.DependentSkolem). The shape of a
   closed inner step (premise-free, no binder sorts, the 4096-node
   expression budget), a formula that is NOT closed (closed steps are
   inner_definition's), an eligible dependent definition (complete typed
   argument tuples, safe witness functions, typed dependency scope), and a
   closure the kernel accepts as an assertion (closed, Boolean, in the
   schema context). *)
let dependent_definition (s:S.checked_schema) (b:U.binder_entry) : option (DS.definition s) =
  if b.U.binder_name <> "sk" || b.U.binder_premises <> [] || Some? b.U.binder_sorts ||
     not (Some? (expression_budget 4096 b.U.binder_formula)) || D.scoped [] b.U.binder_formula then None
  else match U.classify_fact b.U.binder_formula with
  | Some (U.Observational x y) ->
    (match DS.definition_of s x y with
     | Some d -> if boolean_expression s (DS.closure d) then Some d else None
     | None -> None)
  | _ -> None

let rec collect_dependent (s:S.checked_schema) (defs:list SK.definition) (bs:list U.binder_entry)
  : Tot (option (list SK.definition)) (decreases bs) =
  match bs with
  | [] -> Some defs
  | b :: rest ->
    (match dependent_definition s b with
     | None -> collect_dependent s defs rest
     | Some d ->
       (match SK.add_definition defs d with
        | None -> None
        | Some more -> collect_dependent s more rest))

(* The dependent Skolem steps of every consumed NNF certificate, in document
   order; a duplicate is collected once, a conflicting redefinition of a
   witness fails the collection (SK.add_definition). *)
let rec collect_dependents (s:S.checked_schema) (defs:list SK.definition) (entries:list P.entry)
  : Tot (option (list SK.definition)) (decreases entries) =
  match entries with
  | [] -> Some defs
  | e :: rest ->
    (match nnf_certificate e with
     | None -> collect_dependents s defs rest
     | Some c ->
       (match collect_dependent s defs c.U.binder_entries with
        | None -> None
        | Some more -> collect_dependents s more rest))

let rec certify_dependent (s:S.checked_schema) (defs:list SK.definition)
  : Tot (option (list (DS.definition s))) (decreases defs) =
  match defs with
  | [] -> Some []
  | d :: rest ->
    if not (DS.eligible s d) then None
    else if not (boolean_expression s (DS.closure #s d)) then None
    else match certify_dependent s rest with None -> None | Some more -> Some (d :: more)

(* The dependent context, on top of the closed epsilon context `closed`: the
   collected definitions in an acyclic order (from the reversed collection,
   as certified_context), each eligible, the dependent definitions followed
   by the closed ones an ordered context (every dependent witness fresh in
   every later body, closed bodies included), and every dependent witness
   fresh in every ORIGINAL assertion. Otherwise no dependent definition is
   used and the dependent steps stay pending. *)
let dependent_context (s:S.checked_schema) (doc:P.document)
                      (closed:list (E.definition s){SK.ordered_context (E.erase s closed)})
  : dds:list (DS.definition s){SK.ordered_context (DS.erase s dds @ E.erase s closed) /\
                               SK.fresh_inputs (DS.erase s dds) doc.assertions} =
  match collect_dependents s [] doc.entries with
  | None -> []
  | Some defs ->
    (match SK.order_context (L.length defs) (L.rev defs) with
     | None -> []
     | Some ordered ->
       (match certify_dependent s ordered with
        | None -> []
        | Some dds ->
          if SK.ordered_context (DS.erase s dds @ E.erase s closed) &&
             SK.fresh_inputs (DS.erase s dds) doc.assertions
          then dds else []))

let epsilon_entry (s:S.checked_schema) (ds:list (E.definition s)) (e:P.entry) : bool =
  match epsilon_definition s e with None -> false | Some d -> L.mem d ds

let inner_entry (s:S.checked_schema) (ds:list (E.definition s)) (b:U.binder_entry) : bool =
  match inner_definition s b with None -> false | Some d -> L.mem d ds

(* The choice equations of the used inner definitions, prepended to acc (a
   loop over the certificate). *)
let rec inner_equations (s:S.checked_schema) (ds:list (E.definition s)) (bs:list U.binder_entry)
                        (acc:list expr)
  : Tot (list expr) (decreases bs) =
  match bs with
  | [] -> acc
  | b :: rest ->
    if inner_entry s ds b then
      (match U.classify_fact b.U.binder_formula with
       | Some j -> inner_equations s ds rest (proposition j :: acc)
       | None -> inner_equations s ds rest acc)
    else inner_equations s ds rest acc

let rec epsilon_equations (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : Tot (list expr) (decreases entries) =
  match entries with
  | [] -> []
  | e :: rest ->
    let tail =
      match nnf_certificate e with
      | Some c -> inner_equations s ds c.U.binder_entries (epsilon_equations s ds rest)
      | None -> epsilon_equations s ds rest in
    if epsilon_entry s ds e then
      match U.classify_fact e.formula with
      | Some j -> proposition j :: tail
      | None -> tail
    else tail

let rec epsilon_entries (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : Tot (list P.entry) (decreases entries) =
  match entries with
  | [] -> []
  | e :: rest ->
    (if epsilon_entry s ds e then { e with P.rule = U.Asserted } else e) :: epsilon_entries s ds rest

(* epsilon_equations and epsilon_entries specify the elaboration by structural
   recursion over every proof entry; documents have tens of thousands of entries,
   so the executable elaboration runs these tail-recursive loops over the
   reversed entries instead, proved equal to the specifications. *)
let epsilon_step (s:S.checked_schema) (ds:list (E.definition s)) (e:P.entry) (acc:list expr)
  : list expr =
  let tail =
    match nnf_certificate e with
    | Some c -> inner_equations s ds c.U.binder_entries acc
    | None -> acc in
  if epsilon_entry s ds e then
    match U.classify_fact e.formula with
    | Some j -> proposition j :: tail
    | None -> tail
  else tail

let rec epsilon_equations_loop (s:S.checked_schema) (ds:list (E.definition s))
                               (reversed:list P.entry) (acc:list expr)
  : Tot (list expr) (decreases reversed) =
  match reversed with
  | [] -> acc
  | e :: rest -> epsilon_equations_loop s ds rest (epsilon_step s ds e acc)

let rec epsilon_entries_loop (s:S.checked_schema) (ds:list (E.definition s))
                             (reversed:list P.entry) (acc:list P.entry)
  : Tot (list P.entry) (decreases reversed) =
  match reversed with
  | [] -> acc
  | e :: rest ->
    epsilon_entries_loop s ds rest ((if epsilon_entry s ds e then { e with P.rule = U.Asserted } else e) :: acc)

val lemma_epsilon_equations_loop (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : Lemma (epsilon_equations_loop s ds (L.rev entries) [] == epsilon_equations s ds entries)

val lemma_epsilon_entries_loop (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : Lemma (epsilon_entries_loop s ds (L.rev entries) [] == epsilon_entries s ds entries)

let epsilon_equations_tail (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : r:list expr{r == epsilon_equations s ds entries} =
  lemma_epsilon_equations_loop s ds entries;
  epsilon_equations_loop s ds (L.rev entries) []

let epsilon_entries_tail (s:S.checked_schema) (ds:list (E.definition s)) (entries:list P.entry)
  : r:list P.entry{r == epsilon_entries s ds entries} =
  lemma_epsilon_entries_loop s ds entries;
  epsilon_entries_loop s ds (L.rev entries) []

(* Only choice equations proved in a fresh, typed model extension become
   assumptions of the unchanged kernel; they are not original inputs. *)
let elaborate_epsilon (s:S.checked_schema) (ds:list (E.definition s)) (doc:P.document) : P.document =
  if ds = [] then doc
  else { doc with P.assertions = doc.assertions @ epsilon_equations_tail s ds doc.entries;
                  P.entries = epsilon_entries_tail s ds doc.entries }

(* Source-node alignment, which both native frontends' readable reports rely
   on (they render the elaborated diagnostic against the ORIGINAL entries):
   elaboration keeps one entry per original entry, at the same index, with
   the same formula and premise ids; only the rule of a used Skolem step
   becomes Asserted. Choice equations are appended to the assertions, and a
   rejected assertion list is reported without an index. *)
val lemma_epsilon_entries_aligned (s:S.checked_schema) (ds:list (E.definition s))
                                      (entries:list P.entry) (n:nat)
  : Lemma (requires n < L.length entries)
          (ensures L.length (epsilon_entries s ds entries) == L.length entries /\
                   (let e = L.index entries n in
                    let e' = L.index (epsilon_entries s ds entries) n in
                    e'.P.formula == e.P.formula /\ e'.P.premise_ids == e.P.premise_ids /\
                    (e'.P.rule == e.P.rule \/ (epsilon_entry s ds e /\ e'.P.rule == U.Asserted))))


let elaborate_dependent (s:S.checked_schema) (dds:list (DS.definition s)) (doc:P.document) : P.document =
  if dds = [] then doc
  else { doc with P.assertions = doc.assertions @ DS.closures s dds }

(* The whole elaboration of the epsilon route: the closed choice equations
   of the epsilon context, then the closures of the dependent context. *)
let elaborate_full (s:S.checked_schema) (doc:P.document) : P.document =
  let ds = epsilon_context s doc in
  elaborate_dependent s (dependent_context s doc ds) (elaborate_epsilon s ds doc)

let check_document_epsilon (schema:S.schema) (doc:P.document) : option nat =
  if not (S.valid schema) then None
  else check_document schema (elaborate_full schema doc)

let diagnose_document_epsilon (schema:S.schema) (doc:P.document) : P.document_diagnostic =
  if not (S.valid schema) then P.DocumentRejected P.LogicalDeclarations None None
  else diagnose_document schema (elaborate_full schema doc)

val lemma_diagnose_document_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (diagnostic_result (diagnose_document_epsilon schema doc) == check_document_epsilon schema doc)

let check_document_epsilon_diagnosed (schema:S.schema) (doc:P.document)
  : result:(option nat & P.document_diagnostic){
      fst result == check_document_epsilon schema doc /\ diagnostic_result (snd result) == fst result} =
  lemma_diagnose_document_epsilon schema doc;
  let diagnostic = diagnose_document_epsilon schema doc in
  diagnostic_result diagnostic, diagnostic

(* The choice equations of the used inner definitions hold in every model of
   the epsilon context (in the proof below: the choice extension of the
   original model, never the original model itself). *)
val lemma_inner_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (ds:list (E.definition s)) (bs:list U.binder_entry) (acc:list expr)
  : Lemma (requires E.context_model s bc eq other ds /\ T.truths s bc eq other acc)
          (ensures T.truths s bc eq other (inner_equations s ds bs acc))


val lemma_epsilon_equations (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (ds:list (E.definition s)) (entries:list P.entry)
  : Lemma (requires E.context_model s bc eq other ds)
          (ensures T.truths s bc eq other (epsilon_equations s ds entries))


val lemma_truths_append (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (xs ys:list expr)
  : Lemma (T.truths s bc eq other (xs @ ys) ==
           (T.truths s bc eq other xs && T.truths s bc eq other ys))


val lemma_full_forall_elimination (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (other:V.interpretation base (S.signature s))
  : Lemma (requires Q.forall_model s bc other)
          (ensures Q.forall_elimination_model s bc other)

let full_extension (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                   (doc:P.document) (other:V.interpretation base (S.signature s))
  : GTot (V.interpretation base (S.signature s)) =
  let ds = epsilon_context s doc in
  DS.build s bc eq choice (dependent_context s doc ds) (E.build s bc eq choice ds other)

(* The extension keeps the quantifiers (hence both quantifier laws) and the
   truth of every ORIGINAL assertion, and makes every generated assertion
   (closed choice equation, dependent closure) true: the elaborated
   assertions hold in it exactly when the original ones hold in `other`. *)
val lemma_full_extension (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
                      T.truths s bc eq other doc.assertions))

val lemma_full_extension_real (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                              (doc:P.document) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base)
  : Lemma (requires RL.real_laws s bc eq other reals)
          (ensures RL.real_laws s bc eq (full_extension s bc eq choice doc other) reals)

val lemma_full_extension_real_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                    (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                    (doc:P.document) (other:V.interpretation base (S.signature s))
  : Lemma (requires RL.real_model s bc eq other)
          (ensures RL.real_model s bc eq (full_extension s bc eq choice doc other))

val lemma_full_extension_division (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                  (doc:P.document) (other:V.interpretation base (S.signature s))
  : Lemma (requires DV.division_laws s bc eq other)
          (ensures DV.division_laws s bc eq (full_extension s bc eq choice doc other))

val lemma_check_document_epsilon (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                 (other:V.interpretation base (S.signature s)) (doc:P.document)
  : Lemma (requires check_document_epsilon s doc == Some 0 /\
                    Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (RL.real_primitive s ==> RL.real_model s bc eq other) /\
                    DV.division_laws s bc eq other)
          (ensures not (T.truths s bc eq other doc.assertions))
