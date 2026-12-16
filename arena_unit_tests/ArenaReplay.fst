module ArenaReplay
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module P = Z3.Checker.InMemory
module K = Z3.Proof.Checker
module S = Z3.Datatype.Signature
module U = Z3.Proof.Syntax
module I = FStar.UInt32
module A = Z3.Arith.RewriteDispatch
module Complex = Z3.Complex.RewriteDispatch
module Transcendental = Z3.Arith.Transcendental.RewriteDispatch
module InverseTranscendental = Z3.Arith.Transcendental.InverseDispatch
module Algebraic = Z3.Arith.Real.AlgebraicDispatch
module ScopedArithmetic = Z3.Arith.Integer.ScopedComparison
module IndexedBitwise = Z3.Arith.Integer.IndexedBitwise
module NaryDivision = Z3.Arith.NaryDivisionDispatch
module B = Z3.Bv.RewriteDispatch
module ScopedConcat = Z3.Bv.ScopedConcat
module BinderGuard = Z3.Proof.BinderGuard
module BoundedBinders = Z3.Quantifier.BoundedDispatch
module Arrays = Z3.Array.RewriteDispatch
module PB = Z3.PseudoBoolean.RewriteDispatch
module Datatypes = Z3.Datatype.RewriteDispatch
module PrimitiveArrays = Z3.Array.PrimitiveDispatch
module BooleanArrays = Z3.Array.BooleanDispatch
module FunctionArrays = Z3.Array.FunctionDispatch
module CarrierArrays = Z3.Array.CarrierDispatch
module Binders = Z3.Quantifier.RewriteDispatch
module NativeBinders = Z3.Quantifier.NativeRewriteDispatch
module Basic = Z3.Proof.BasicRewrite
module Distinct = Z3.Proof.DistinctRewrite
module ValueIte = Z3.Proof.ValueIte
module FiniteDomain = Z3.Proof.FiniteDomainRewrite
module Regex = Z3.Regex.RewriteDispatch
module ReverseRegex = Z3.Regex.ReverseDispatch
module LoopRegex = Z3.Regex.LoopDispatch
module ClosureRegex = Z3.Regex.ClosureDispatch
module AlgebraRegex = Z3.Regex.AlgebraDispatch
module MembershipRegex = Z3.Regex.MembershipDispatch
module StructuralMembershipRegex = Z3.Regex.MembershipStructureDispatch
module StructuralRegex = Z3.Regex.StructuralDispatch
module GroundRegex = Z3.Regex.GroundDispatch
module LanguageRegex = Z3.Regex.LanguageDispatch
module IntervalWordRegex = Z3.Regex.IntervalWordDispatch
module LoopAlgebraRegex = Z3.Regex.LoopAlgebraDispatch
module RangeEmptinessRegex = Z3.Regex.RangeEmptinessDispatch
module RepetitionRegex = Z3.Regex.RepetitionDispatch
module SingletonRegex = Z3.Regex.SingletonDispatch
module CharacterClassRegex = Z3.Regex.CharacterClassDispatch
module WordSequence = Z3.Seq.WordDispatch
module NativeReplacementSequence = Z3.Seq.NativeReplacementDispatch
module DecimalSequence = Z3.Seq.DecimalDispatch
module Sets = Z3.FiniteSet.RewriteDispatch
module ExtendedSets = Z3.FiniteSet.ExtendedDispatch
module EqualitySets = Z3.FiniteSet.EqualityDispatch
module Fields = Z3.FiniteField.RewriteDispatch
module BoundedPB = Z3.PseudoBoolean.BoundedDispatch
module PseudoBoolean = Z3.PseudoBoolean.ExhaustiveDispatch
module Field = Z3.FiniteField.Soundness
module Sequence = Z3.Seq.RewriteDispatch
module ScalarSequence = Z3.Seq.ScalarDispatch
module PredicateSequence = Z3.Seq.PredicateDispatch
module TraversalSequence = Z3.Seq.TraversalDispatch
module WindowSequence = Z3.Seq.WindowDispatch
module GroundSequence = Z3.Seq.GroundDispatch
module SearchSequence = Z3.Seq.SearchDispatch
module GroundPredicateSequence = Z3.Seq.GroundPredicateDispatch
module ConditionalSequence = Z3.Seq.ConditionalDispatch
module ElementSequence = Z3.Seq.ElementDispatch
module CharacterSequence = Z3.Seq.CharacterDispatch
module BoundarySequence = Z3.Seq.BoundaryDispatch
module HigherOrderSequence = Z3.Seq.HigherOrderDispatch
module NativeCharacter = Z3.Char.NativeDispatch
module CharacterInterval = Z3.Char.IntervalDispatch
module FloatingPoint = Z3.FloatingPoint.RewriteDispatch
module FloatingPointArithmetic = Z3.FloatingPoint.ArithmeticDispatch
module FloatingPointConversion = Z3.FloatingPoint.ConversionDispatch
module FloatingPointPrimitive = Z3.FloatingPoint.PrimitiveDispatch
module FloatingPointInteger = Z3.FloatingPoint.IntegerDispatch
module EqualitySequence = Z3.Seq.EqualityDispatch
module ReplacementSequence = Z3.Seq.ReplacementDispatch
module ExtendedSearchSequence = Z3.Seq.SearchExtendedDispatch
module NumericSequence = Z3.Seq.NumericDispatch
module ReplaceAllSequence = Z3.Seq.ReplaceAllDispatch
module HigherAlgebraSequence = Z3.Seq.HigherOrderAlgebra
module FoldSequence = Z3.Seq.FoldDispatch
module SequenceRegex = Z3.Regex.SequenceDispatch
module FoldSummarySequence = Z3.Seq.FoldSummaryDispatch
module ReplacePreimageRegex = Z3.Regex.ReplacePreimageDispatch

let empty_schema : S.checked_schema =
  let s = { S.sorts = []; cases = [] } in
  assert_norm (S.valid s);
  s

let leaf_pending_in (scope:list sort) (a b:expr) : nat =
  if ScopedConcat.check scope a b || ScopedArithmetic.check scope a b ||
     IndexedBitwise.check a b || NaryDivision.check a b ||
     BinderGuard.check scope a b || BoundedBinders.check a b ||
     Binders.check a b || NativeBinders.check a b ||
     Arrays.check a b || PB.check a b || Datatypes.check a b ||
     Basic.check a b || Distinct.check a b || ValueIte.check a b ||
     FiniteDomain.check a b || Complex.check a b || Transcendental.check a b ||
     InverseTranscendental.check a b || Algebraic.check a b ||
     A.check 64 a b || B.check a b || Regex.check a b || ReverseRegex.check a b || LoopRegex.check a b ||
     ClosureRegex.check a b ||
     AlgebraRegex.check a b ||
     MembershipRegex.check a b ||
     StructuralMembershipRegex.check a b ||
     StructuralRegex.check a b ||
     GroundRegex.check a b ||
     LanguageRegex.check a b ||
     IntervalWordRegex.check a b || IntervalWordRegex.check_range a b ||
     LoopAlgebraRegex.check a b ||
     RangeEmptinessRegex.check a b ||
     RepetitionRegex.check a b ||
     SingletonRegex.check a b || CharacterClassRegex.check a b ||
     DecimalSequence.check a b || NativeReplacementSequence.check a b || WordSequence.check a b ||
     Sequence.check a b || ScalarSequence.check a b || PredicateSequence.check a b ||
     TraversalSequence.check a b || WindowSequence.check a b || GroundSequence.check a b ||
     SearchSequence.check a b || GroundPredicateSequence.check a b ||
     ConditionalSequence.check a b || ElementSequence.check a b || CharacterSequence.check a b ||
     BoundarySequence.check a b || HigherOrderSequence.check a b ||
     EqualitySequence.check a b || EqualitySequence.check_real a b ||
     ReplacementSequence.check a b || ReplacementSequence.check_length a b ||
     ReplacementSequence.check_window a b ||
     ReplacementSequence.check_prefix a b || ReplacementSequence.check_suffix a b ||
     ExtendedSearchSequence.check a b ||
     NumericSequence.check a b || NumericSequence.check_signed a b ||
     ReplaceAllSequence.check a b ||
     HigherAlgebraSequence.check a b ||
     FoldSequence.check a b || FoldSequence.check_indexed a b ||
     SequenceRegex.check a b || SequenceRegex.check_parity a b ||
     FoldSummarySequence.check a b ||
     ReplacePreimageRegex.check a b ||
     Sets.check a b || ExtendedSets.check a b || EqualitySets.check a b ||
     Fields.check a b || Field.term_equivalent a b ||
     PrimitiveArrays.check a b || BooleanArrays.check a b || FunctionArrays.check a b ||
     CarrierArrays.check_in scope a b ||
     BoundedPB.check a b || PseudoBoolean.check a b || FloatingPoint.check a b ||
     FloatingPointArithmetic.check a b || FloatingPointConversion.check a b ||
     FloatingPointPrimitive.check a b || FloatingPointPrimitive.exact_check a b ||
     FloatingPointInteger.check a b ||
     NativeCharacter.check a b || CharacterInterval.check a b then 0
  else
    let node = { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] } in
    match K.check_node empty_schema [] node with
    | Some (_, 0) -> 0
    | _ -> 1

let leaf_pending (a b:expr) : nat = leaf_pending_in [] a b

let rec pending_in (scope:list sort) (p:proof) : Tot nat (decreases p) =
  match p with
  | Refl _ -> 0
  | Sym q -> pending_in scope q
  | QuantIntro _ bs q -> pending_in (FStar.List.Tot.append (FStar.List.Tot.rev bs) scope) q
  | Trans q r -> pending_in scope q + pending_in scope r
  | Congr _ _ _ ps -> pending_list_in scope ps
  | Rewrite a b -> leaf_pending_in scope a b

and pending_list_in (scope:list sort) (ps:list proof) : Tot nat (decreases ps) =
  match ps with
  | [] -> 0
  | p :: rest -> pending_in scope p + pending_list_in scope rest

let pending (p:proof) : nat = pending_in [] p
let pending_list (ps:list proof) : nat = pending_list_in [] ps

let pending_either_in (scope:list sort) (x:P.proof_or_list) : nat =
  match x with
  | P.PNode p -> pending_in scope p
  | P.PList ps -> pending_list_in scope ps

let pending_either (x:P.proof_or_list) : nat = pending_either_in [] x

fn rec check_leaves_in (scope:list sort) (x:P.proof_or_list)
  requires emp
  returns result:nat
  ensures pure (result == pending_either_in scope x)
  decreases P.combined_size x
{
  match x {
    P.PNode p -> {
      match p {
        Refl _ -> { 0 }
        Sym q -> { check_leaves_in scope (P.PNode q) }
        QuantIntro _ bs q -> {
          check_leaves_in (FStar.List.Tot.append (FStar.List.Tot.rev bs) scope) (P.PNode q)
        }
        Trans q r -> {
          let left = check_leaves_in scope (P.PNode q);
          let right = check_leaves_in scope (P.PNode r);
          left + right
        }
        Congr _ _ _ ps -> { check_leaves_in scope (P.PList ps) }
        Rewrite a b -> {
          let basic = P.check_basic_rewrite a b;
          let arithmetic = P.check_arithmetic_rewrite a b;
          let bitvector = P.check_bitvector_rewrite a b;
          let regex = P.check_regex_rewrite a b;
          let sequence = P.check_sequence_rewrite a b;
          if (basic || arithmetic || bitvector || regex || sequence) { 0 }
          else { leaf_pending_in scope a b }
        }
      }
    }
    P.PList ps -> {
      match ps {
        [] -> { 0 }
        p :: rest -> {
          let head = check_leaves_in scope (P.PNode p);
          let tail = check_leaves_in scope (P.PList rest);
          head + tail
        }
      }
    }
  }
}

fn check_leaves (x:P.proof_or_list)
  requires emp
  returns result:nat
  ensures pure (result == pending_either x)
{
  check_leaves_in [] x
}

let outcome (p:proof) (source target:expr) : nat =
  if fact p = Some (source, target) then
    if pending p < 4294967294 then pending p else 4294967294
  else 4294967295

fn check (p:proof) (source target:expr)
  requires emp
  returns result:I.t
  ensures pure (I.v result == outcome p source target)
{
  let structural = P.checker_accepts p;
  if (structural && fact p = Some (source, target)) {
    let obligations = check_leaves (P.PNode p);
    if (obligations < 4294967294) { I.uint_to_t obligations }
    else { 4294967294ul }
  } else { 4294967295ul }
}
