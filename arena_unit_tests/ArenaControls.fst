module ArenaControls
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module B = Z3.Bv.Syntax
module S = ArenaBvSliceTests
module T = ArenaBvLinearTests
module R = Z3.Proof.Clause
module W = ArenaBvBitwiseTests
module Signed = Z3.Bv.Signed
module G = ArenaBasicTests
module E = ArenaBvEqualityTests
module US = ArenaBvUnsignedSplitTests
module PW = ArenaBvPowerOfTwoTests
module BL = ArenaBvBlockArithmeticTests
module SS = ArenaBvSelfShiftTests
module PC = ArenaBvPowerContextTests
module SP = ArenaBvShiftProductTests
module SC = ArenaBvShiftComposeTests
module OO = ArenaBvOffsetOrderTests
module CV = ArenaBvConversionTests
module OV = ArenaBvOverflowTests
module DV = ArenaBvDivisionTests
module BVAcceptance = ArenaBvAcceptanceTests
module A = ArenaArithTests
module Quotient = ArenaQuotientTests
module AS = Z3.Arith.Linear.Syntax
module Regex = ArenaSeqTests
module Sequence = ArenaSequenceTests
module Algebra = ArenaSequenceAlgebraTests
module ScalarSequence = ArenaSequenceScalarTests
module PredicateSequence = ArenaSequencePredicateTests
module TraversalSequence = ArenaSequenceTraversalTests
module WindowSequence = ArenaSequenceWindowTests
module GroundSequence = ArenaSequenceGroundTests
module SearchSequence = ArenaSequenceSearchTests
module GroundPredicateSequence = ArenaSequenceGroundPredicateTests
module ElementSequence = ArenaSequenceElementTests
module CharacterSequence = ArenaSequenceCharacterTests
module BoundarySequence = ArenaSequenceBoundaryTests
module HigherOrderSequence = ArenaSequenceHigherOrderTests
module FoldSummarySequence = ArenaSequenceHigherAlgebraTests
module ReverseRegex = ArenaRegexReverseTests
module LoopRegex = ArenaRegexLoopTests
module ClosureRegex = ArenaRegexClosureTests
module MembershipRegex = ArenaRegexMembershipTests
module StructuralRegex = ArenaRegexStructuralTests
module Field = ArenaFiniteFieldTermTests
module Arrays = ArenaArrayTests
module PB = ArenaPbTests
module Datatypes = ArenaDatatypeTests

let truth : expr = App {
  decl_name = "true"; domain = []; range = SortApp BoolSymbol [];
  interp = Some 8; int_params = []
} []

let falsehood : expr = App {
  decl_name = "false"; domain = []; range = SortApp BoolSymbol [];
  interp = Some 9; int_params = []
} []

let negation : func_decl = {
  decl_name = "not"; domain = [SortApp BoolSymbol []];
  range = SortApp BoolSymbol []; interp = Some 1; int_params = []
}

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 61000 && I.v index < 61203) {
    ArenaRegexDerivativeTests.run index
  } else if (I.v index >= 47000 && I.v index < 47027) {
    FoldSummarySequence.run index
  } else if (I.v index >= 60000 && I.v index < 60042) {
    ArenaSeqDecimalTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaSeqDecimalTests.cases (I.v index - 60000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 46100 && I.v index < 46123) {
    ArenaSequenceEqualityTests.run index
  } else if (I.v index >= 46200 && I.v index < 46223) {
    ArenaSequenceReplacementTests.run index
  } else if (I.v index >= 46300 && I.v index < 46323) {
    ArenaRegexLoopAlgebraTests.run index
  } else if (I.v index >= 30300 && I.v index < 30314) {
    ArenaCharacterTests.run index
  } else if (I.v index >= 46000 && I.v index < 46042) {
    ArenaSeqDecimalTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaSeqDecimalTests.cases (I.v index - 46000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 45000 && I.v index < 45027) {
    ArenaSequenceReplacementTests.run_length index
  } else if (I.v index >= 40400 && I.v index < 40422) {
    W.run index
  } else if (I.v index >= 40200 && I.v index < 40218) {
    T.run index
  } else if (ArenaIndexedLegacyTests.selected (I.v index)) {
    ArenaIndexedLegacyTests.run index
  } else if (I.v index >= 39000 && I.v index < 39040) {
    ArenaSeqReplacementTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaSeqReplacementTests.cases (I.v index - 39000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 38000 && I.v index < 38040) {
    ArenaSeqWordTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaSeqWordTests.cases (I.v index - 38000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 37000 && I.v index < 37040) {
    ArenaRegexSingletonClassTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaRegexSingletonClassTests.cases (I.v index - 37000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 36000 && I.v index < 36040) {
    ArenaRegexRepetitionTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaRegexRepetitionTests.cases (I.v index - 36000);
    // Refusal controls target this classifier, not the union of sound rules.
    if (Z3.Regex.RepetitionDispatch.check a b) {
      ArenaReplay.check (Rewrite a b) a b
    } else { 1ul }
  } else if (I.v index >= 35000 && I.v index < 35040) {
    ArenaRegexRangeEmptinessTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaRegexRangeEmptinessTests.cases (I.v index - 35000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 34000 && I.v index < 34040) {
    ArenaRegexMembershipStructureTests.cases_length ();
    let a, b = FStar.List.Tot.index ArenaRegexMembershipStructureTests.cases (I.v index - 34000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 31000 && I.v index < 31300) {
    ArenaRegexAlgebraTests.run index
  } else if (I.v index >= 30000 && I.v index < 30300) {
    ArenaCharacterTests.run index
  } else if (ArenaValueTests.selected (I.v index)) {
    ArenaValueTests.run index
  } else if (I.v index >= 24000 && I.v index < 24383) {
    ArenaFloatingPointTests.run index
  } else if ((I.v index >= 19000 && I.v index < 19212) ||
             (I.v index >= 23000 && I.v index < 23019) ||
             (I.v index >= 25000 && I.v index < 25019)) {
    ArenaBinderTests.run index
  } else if (I.v index >= 18000 && I.v index < 18212) {
    ArenaArrayFunctionTests.run index
  } else if (I.v index >= 16000 && I.v index < 16203) {
    ArenaArrayBooleanTests.run index
  } else if (I.v index >= 15000 && I.v index < 15203) {
    Datatypes.run index
  } else if (I.v index >= 14000 && I.v index < 14203) {
    PB.run index
  } else if (I.v index >= 13000 && I.v index < 13316) {
    Arrays.run index
  } else if (I.v index >= 33000 && I.v index < 33040) {
    StructuralRegex.run index
  } else if (I.v index >= 32000 && I.v index < 32040) {
    MembershipRegex.cases_length ();
    let a, b = FStar.List.Tot.index MembershipRegex.cases (I.v index - 32000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10600 && I.v index < 10640) {
    ClosureRegex.cases_length ();
    let a, b = FStar.List.Tot.index ClosureRegex.cases (I.v index - 10600);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10500 && I.v index < 10532) {
    LoopRegex.cases_length ();
    let a, b = FStar.List.Tot.index LoopRegex.cases (I.v index - 10500);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10400 && I.v index < 10440) {
    ReverseRegex.cases_length ();
    let a, b = FStar.List.Tot.index ReverseRegex.cases (I.v index - 10400);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10332 && I.v index < 10337) {
    HigherOrderSequence.indexed_extract_cases_length ();
    let a, b = FStar.List.Tot.index HigherOrderSequence.indexed_extract_cases (I.v index - 10332);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10300 && I.v index < 10332) {
    HigherOrderSequence.cases_length ();
    let a, b = FStar.List.Tot.index HigherOrderSequence.cases (I.v index - 10300);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10200 && I.v index < 10240) {
    BoundarySequence.cases_length ();
    let a, b = FStar.List.Tot.index BoundarySequence.cases (I.v index - 10200);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10100 && I.v index < 10165) {
    CharacterSequence.cases_length ();
    let a, b = FStar.List.Tot.index CharacterSequence.cases (I.v index - 10100);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10000 && I.v index < 10060) {
    ElementSequence.cases_length ();
    let a, b = FStar.List.Tot.index ElementSequence.cases (I.v index - 10000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 9900 && I.v index < 9948) {
    GroundPredicateSequence.cases_length ();
    let a, b = FStar.List.Tot.index GroundPredicateSequence.cases (I.v index - 9900);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 9800 && I.v index < 9849) {
    SearchSequence.run index
  } else if (I.v index >= 9700 && I.v index < 9750) {
    GroundSequence.run index
  } else if (I.v index >= 9600 && I.v index < 9656) {
    WindowSequence.run index
  } else if (I.v index >= 9500 && I.v index < 9512) {
    Field.run index
  } else if (I.v index >= 20000 && I.v index < 20300) {
    BVAcceptance.run index
  } else if (I.v index >= 6000 && I.v index < 6032) {
    let pairs = if I.v index < 6016 then Regex.cases Regex.string_re else Regex.cases Regex.integer_re;
    let offset = if I.v index < 6016 then 6000 else 6016;
    let a, b = Regex.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6100 && I.v index < 6108) {
    let a, b = Regex.at (I.v index - 6100) Regex.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6200 && I.v index < 6250) {
    let pairs = if I.v index < 6225 then Regex.boolean_cases Regex.string_re else Regex.boolean_cases Regex.integer_re;
    let offset = if I.v index < 6225 then 6200 else 6225;
    let a, b = Regex.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6300 && I.v index < 6308) {
    let a, b = Regex.at (I.v index - 6300) Regex.boolean_controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6400 && I.v index < 6450) {
    let pairs = if I.v index < 6425 then Sequence.cases Sequence.string_seq else Sequence.cases Sequence.integer_seq;
    let offset = if I.v index < 6425 then 6400 else 6425;
    let a, b = Sequence.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6500 && I.v index < 6512) {
    let a, b = Sequence.at (I.v index - 6500) Sequence.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6520 && I.v index < 6522) {
    let a, b = Sequence.at (I.v index - 6520) Sequence.equality_controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6600 && I.v index < 6628) {
    let pairs = if I.v index < 6614 then Algebra.cases Algebra.string_seq else Algebra.cases Algebra.integer_seq;
    let offset = if I.v index < 6614 then 6600 else 6614;
    let a, b = Algebra.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6700 && I.v index < 6716) {
    let a, b = Algebra.at (I.v index - 6700) Algebra.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6800 && I.v index < 6834) {
    let pairs = if I.v index < 6817 then ScalarSequence.cases Sequence.string_seq else ScalarSequence.cases Sequence.integer_seq;
    let offset = if I.v index < 6817 then 6800 else 6817;
    let a, b = Sequence.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 7200 && I.v index < 7228) {
    let pairs = if I.v index < 7214 then TraversalSequence.cases Sequence.string_seq else TraversalSequence.cases Sequence.integer_seq;
    let offset = if I.v index < 7214 then 7200 else 7214;
    let a, b = Sequence.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 7300 && I.v index < 7320) {
    let a, b = Sequence.at (I.v index - 7300) TraversalSequence.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 7000 && I.v index < 7032) {
    let pairs = if I.v index < 7016 then PredicateSequence.cases Sequence.string_seq else PredicateSequence.cases Sequence.integer_seq;
    let offset = if I.v index < 7016 then 7000 else 7016;
    let a, b = Sequence.at (I.v index - offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 7100 && I.v index < 7120) {
    let a, b = Sequence.at (I.v index - 7100) PredicateSequence.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6900 && I.v index < 6920) {
    let a, b = Sequence.at (I.v index - 6900) ScalarSequence.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else {
  match I.v index {
    2001 -> { ArenaReplay.check (Trans (Refl truth) (Refl falsehood)) truth falsehood }
    2002 -> {
      ArenaReplay.check (Congr negation [truth] [falsehood] [])
        (App negation [truth]) (App negation [falsehood])
    }
    2003 -> { ArenaReplay.check (Refl truth) truth falsehood }
    2004 -> { ArenaReplay.check (Rewrite truth falsehood) truth falsehood }
    2005 -> {
      let a = S.wrong_offsets_source;
      let b = S.wrong_offsets_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2006 -> {
      let a = S.extend false 8 3 (T.unary 8 B.op_not S.x);
      let b = T.unary 11 B.op_not (S.extend false 8 3 S.x);
      ArenaReplay.check (Rewrite a b) a b
    }
    2007 -> {
      let a = S.distributed_source;
      let b = S.distributed_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2008 -> {
      let a = S.arithmetic_source;
      let b = S.arithmetic_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2009 -> {
      let a = S.carry_source;
      let b = S.carry_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2010 -> {
      let a = S.precision_source;
      let b = S.precision_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2011 -> {
      let a = S.lost_overflow_source;
      let b = S.lost_overflow_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2012 -> {
      let a = S.repeat_source;
      let b = S.repeat_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2013 -> {
      let a = S.wrong_period_source;
      let b = S.wrong_period_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2014 -> {
      let a = S.repeat_high_source;
      let b = S.repeat_high_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2015 -> {
      let a = S.rotation_source;
      let b = S.rotation_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2016 -> {
      let a = S.rotation_source;
      let b = S.wrong_rotation_direction;
      ArenaReplay.check (Rewrite a b) a b
    }
    2017 -> {
      let a = S.rotation_source;
      let b = S.wrong_rotation_period;
      ArenaReplay.check (Rewrite a b) a b
    }
    2018 -> {
      let a = S.wide_rotation_source;
      let b = S.wide_rotation_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2019 -> {
      let a = S.wide_rotation_source;
      let b = S.truncated_rotation_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2020 -> {
      let a = S.shift_source;
      let b = S.shift_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2021 -> {
      let a = S.shift_source;
      let b = S.logical_shift_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2022 -> {
      let a = S.saturated_shift_source;
      let b = S.masked_shift_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2023 -> {
      let a = S.wide_shift_source;
      let b = S.wide_shift_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2024 -> {
      let a = S.wide_shift_source;
      let b = S.truncated_shift_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2025 -> {
      let a = S.choice_source;
      let b = S.choice_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2026 -> {
      let a = S.choice_source;
      let b = S.wrong_choice_guard;
      ArenaReplay.check (Rewrite a b) a b
    }
    2027 -> {
      let a = S.choice_source;
      let b = S.swapped_choice_branches;
      ArenaReplay.check (Rewrite a b) a b
    }
    2028 -> {
      let a = S.wide_choice_source;
      let b = S.truncated_choice_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2029 -> {
      let a = S.wide_choice_source;
      let b = S.wide_choice_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2030 -> {
      let a = S.guard_eq_source;
      let b = S.guard_eq_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2031 -> {
      let a = S.wide_guard_source;
      let b = S.truncated_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2032 -> {
      let a = S.saturated_shift_source;
      let b = S.sign_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2033 -> {
      let a = S.saturated_shift_source;
      let b = S.inverted_sign_guard;
      ArenaReplay.check (Rewrite a b) a b
    }
    2034 -> {
      let a = S.boolean_guard_source;
      let b = S.boolean_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2035 -> {
      let a = S.boolean_guard_source;
      let b = S.inverted_boolean_guard;
      ArenaReplay.check (Rewrite a b) a b
    }
    2036 -> {
      let a = S.wide_guard_source;
      let b = S.wide_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2037 -> {
      let a = S.malformed_guard_source;
      let b = S.boolean_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2038 -> {
      let a = S.opaque_guard_source;
      let b = S.opaque_guard_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2039 -> {
      let a = S.packed_source;
      let b = S.packed_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2040 -> {
      let a = S.packed_source;
      let b = S.reversed_packed_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2041 -> {
      let a = S.packed_select;
      let b = S.packed_q;
      ArenaReplay.check (Rewrite a b) a b
    }
    2042 -> {
      let a = S.packed_select;
      let b = S.packed_p;
      ArenaReplay.check (Rewrite a b) a b
    }
    2043 -> {
      let a = S.wide_packed_select;
      let b = S.packed_p;
      ArenaReplay.check (Rewrite a b) a b
    }
    2044 -> {
      let a = S.wide_packed_word;
      let b = ArenaBvLinearTests.num 65 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2045 -> {
      let a = S.connector_or_source;
      let b = S.connector_or_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2046 -> {
      let a = S.connector_xor_source;
      let b = S.connector_xor_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2047 -> {
      let a = S.connector_and_source;
      let b = S.connector_and_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2048 -> {
      let a = S.connector_or_source;
      let b = S.connector_xor_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2049 -> {
      let a = S.connector_and_source;
      let b = S.connector_or_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2050 -> {
      let a = S.connector_wide_source;
      let b = S.connector_wide_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2051 -> {
      let a = S.connector_or_source;
      let b = S.connector_bad_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2052 -> {
      let a = S.connector_ternary_source;
      let b = S.connector_ternary_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2053 -> {
      let a = S.connector_ternary_source;
      let b = S.connector_or_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2054 -> {
      let a = S.connector_wide_ternary_source;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2055 -> {
      let a = S.connector_ternary_source;
      let b = S.connector_bad_ternary_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2056 -> {
      let a = S.connector_empty_or;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2057 -> {
      let a = S.connector_unary_or;
      let b = S.packed_p;
      ArenaReplay.check (Rewrite a b) a b
    }
    2058 -> {
      let a = S.connector_budget_source;
      let b = S.connector_budget_guard;
      ArenaReplay.check (Rewrite a b) a b
    }
    2059 -> {
      let a = S.connector_budget_word_source;
      let b = S.connector_budget_word_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2060 -> {
      let a = S.connector_budget_source;
      let b = R.mk_not_expr S.connector_budget_guard;
      ArenaReplay.check (Rewrite a b) a b
    }
    2061 -> { ArenaReplay.check (Rewrite W.xnor_source W.target) W.xnor_source W.target }
    2062 -> { ArenaReplay.check (Rewrite W.xnor_wide_source W.xnor_wide_target) W.xnor_wide_source W.xnor_wide_target }
    2063 -> {
      let a = T.variable 256 "a";
      let s = W.xnor 256 a;
      let t = T.unary 256 B.op_not a;
      ArenaReplay.check (Rewrite s t) s t
    }
    2064 -> { ArenaReplay.check (Rewrite W.xnor_source W.x) W.xnor_source W.x }
    2065 -> {
      let t = T.unary 8 B.op_not W.y;
      ArenaReplay.check (Rewrite W.xnor_source t) W.xnor_source t
    }
    2066 -> { ArenaReplay.check (Rewrite W.xnor_binary W.target) W.xnor_binary W.target }
    2067 -> { ArenaReplay.check (Rewrite W.xnor_empty W.target) W.xnor_empty W.target }
    2068 -> { ArenaReplay.check (Rewrite W.xnor_parameters W.target) W.xnor_parameters W.target }
    2069 -> { ArenaReplay.check (Rewrite W.xnor_wrong_width W.target) W.xnor_wrong_width W.target }
    2070 -> { ArenaReplay.check (Rewrite W.xnor_wide_source W.xnor_high_bit_wrong) W.xnor_wide_source W.xnor_high_bit_wrong }
    2071 -> { ArenaReplay.check (Rewrite W.xnor_budget_source W.xnor_budget_atom) W.xnor_budget_source W.xnor_budget_atom }
    2072 -> { ArenaReplay.check (Rewrite W.xnor_budget_source W.xnor_budget_wrong) W.xnor_budget_source W.xnor_budget_wrong }
    2073 -> {
      let t = T.num 8 0;
      ArenaReplay.check (Rewrite W.xnor_nested_source t) W.xnor_nested_source t
    }
    2074 -> { ArenaReplay.check (Rewrite T.order_reflexive R.true_expr) T.order_reflexive R.true_expr }
    2075 -> {
      let a = B.unsigned 8 B.op_ult T.order_left T.order_left;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2076 -> {
      let x = T.variable 65 "a";
      let a = B.unsigned 65 B.op_uge x x;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2077 -> { ArenaReplay.check (Rewrite T.order_source T.order_target) T.order_source T.order_target }
    2078 -> {
      let a = B.unsigned 8 B.op_uge T.order_left T.order_right;
      let b = B.unsigned 8 B.op_ule T.order_right T.order_left;
      ArenaReplay.check (Rewrite a b) a b
    }
    2079 -> {
      let a = B.unsigned 8 B.op_ule (T.num 8 0) T.order_left;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2080 -> { ArenaReplay.check (Rewrite T.order_target T.order_source) T.order_target T.order_source }
    2081 -> { ArenaReplay.check (Rewrite T.order_reflexive R.false_expr) T.order_reflexive R.false_expr }
    2082 -> { ArenaReplay.check (Rewrite T.order_source T.order_wrong_direction) T.order_source T.order_wrong_direction }
    2083 -> { ArenaReplay.check (Rewrite T.order_parameters R.true_expr) T.order_parameters R.true_expr }
    2084 -> { ArenaReplay.check (Rewrite T.order_width R.true_expr) T.order_width R.true_expr }
    2085 -> { ArenaReplay.check (Rewrite T.order_range R.true_expr) T.order_range R.true_expr }
    2086 -> { ArenaReplay.check (Rewrite T.order_empty R.true_expr) T.order_empty R.true_expr }
    2087 -> { ArenaReplay.check (Rewrite T.order_unknown R.true_expr) T.order_unknown R.true_expr }
    2088 -> { ArenaReplay.check (Rewrite T.order_over_limit R.true_expr) T.order_over_limit R.true_expr }
    2089 -> { ArenaReplay.check (Rewrite T.order_mixed_source T.order_mixed_target) T.order_mixed_source T.order_mixed_target }
    2090 -> { ArenaReplay.check (Rewrite T.order_mixed_source T.order_mixed_wrong) T.order_mixed_source T.order_mixed_wrong }
    2091 -> {
      let x = T.variable 4096 "a";
      let a = B.unsigned 4096 B.op_ule x x;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2092 -> { ArenaReplay.check (Rewrite T.order_unscoped R.true_expr) T.order_unscoped R.true_expr }
    2093 -> {
      let x = T.variable 256 "a";
      let a = B.unsigned 256 B.op_ult x x;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2094 -> { ArenaReplay.check (Rewrite W.nand_source W.nand_target) W.nand_source W.nand_target }
    2095 -> { ArenaReplay.check (Rewrite W.nand_source W.nand_demorgan) W.nand_source W.nand_demorgan }
    2096 -> { ArenaReplay.check (Rewrite W.nor_source W.nor_target) W.nor_source W.nor_target }
    2097 -> { ArenaReplay.check (Rewrite W.xnor_binary W.xnor_binary_target) W.xnor_binary W.xnor_binary_target }
    2098 -> {
      let a = T.variable 65 "a"; let b = T.variable 65 "b";
      let s = W.nary 65 B.op_nor [a; b]; let t = W.negated_target 65 B.op_or a b;
      ArenaReplay.check (Rewrite s t) s t
    }
    2099 -> {
      let a = T.variable 256 "a"; let b = T.variable 256 "b";
      let s = W.nary 256 B.op_xnor [a; b]; let t = W.negated_target 256 B.op_xor a b;
      ArenaReplay.check (Rewrite s t) s t
    }
    2100 -> {
      let a = T.variable 1 "a"; let b = T.variable 1 "b";
      let s = W.nary 1 B.op_nand [a; b]; let t = W.negated_target 1 B.op_and a b;
      ArenaReplay.check (Rewrite s t) s t
    }
    2101 -> {
      let t = T.binary 8 B.op_and W.x W.y;
      ArenaReplay.check (Rewrite W.nand_source t) W.nand_source t
    }
    2102 -> { ArenaReplay.check (Rewrite W.nor_source W.xnor_binary_target) W.nor_source W.xnor_binary_target }
    2103 -> {
      let t = W.negated_target 8 B.op_xor W.x W.x;
      ArenaReplay.check (Rewrite W.xnor_binary t) W.xnor_binary t
    }
    2104 -> {
      let s = W.negated_parameters B.op_nand;
      ArenaReplay.check (Rewrite s W.nand_target) s W.nand_target
    }
    2105 -> {
      let s = W.negated_range B.op_nor;
      ArenaReplay.check (Rewrite s W.nor_target) s W.nor_target
    }
    2106 -> {
      let s = W.negated_domain B.op_xnor;
      ArenaReplay.check (Rewrite s W.xnor_binary_target) s W.xnor_binary_target
    }
    2107 -> {
      let s = W.nary 8 B.op_nand [W.x; W.y; T.variable 8 "z"];
      ArenaReplay.check (Rewrite s W.nand_target) s W.nand_target
    }
    2108 -> {
      let s = W.nary 8 B.op_nor [W.x; W.y; T.variable 8 "z"];
      ArenaReplay.check (Rewrite s W.nor_target) s W.nor_target
    }
    2109 -> {
      let s = W.nary 8 B.op_xnor [W.x; W.y; W.x];
      ArenaReplay.check (Rewrite s W.xnor_binary_target) s W.xnor_binary_target
    }
    2110 -> {
      let s = W.nary 8 B.op_nand [W.x]; let t = T.unary 8 B.op_not W.x;
      ArenaReplay.check (Rewrite s t) s t
    }
    2111 -> {
      let s = W.nary 8 B.op_nor [W.x]; let t = T.unary 8 B.op_not W.x;
      ArenaReplay.check (Rewrite s t) s t
    }
    2112 -> {
      let s = W.nary 8 B.op_nand [];
      ArenaReplay.check (Rewrite s W.nand_target) s W.nand_target
    }
    2113 -> {
      let s = W.negated_width B.op_nand;
      ArenaReplay.check (Rewrite s W.nand_target) s W.nand_target
    }
    2114 -> {
      let s = W.nary 65 B.op_xnor [T.variable 65 "a"; T.variable 65 "b"];
      let t = W.negated_high_bit_wrong B.op_xor;
      ArenaReplay.check (Rewrite s t) s t
    }
    2115 -> {
      let s = W.negated_budget_source B.op_nand; let t = W.negated_budget_atom B.op_nand;
      ArenaReplay.check (Rewrite s t) s t
    }
    2116 -> {
      let s = W.negated_budget_source B.op_nor; let t = W.negated_budget_atom B.op_nor;
      ArenaReplay.check (Rewrite s t) s t
    }
    2117 -> {
      let s = W.negated_budget_source B.op_xnor; let t = W.negated_budget_atom B.op_xnor;
      ArenaReplay.check (Rewrite s t) s t
    }
    2118 -> {
      let s = W.negated_budget_source B.op_nand; let t = T.unary 8 B.op_not (W.negated_budget_atom B.op_nand);
      ArenaReplay.check (Rewrite s t) s t
    }
    2119 -> {
      let s = W.nary 65 B.op_nor [T.variable 65 "a"; T.variable 65 "b"];
      let t = W.negated_high_bit_wrong B.op_or;
      ArenaReplay.check (Rewrite s t) s t
    }
    2120 -> {
      let s = W.negated_parameters B.op_xnor;
      ArenaReplay.check (Rewrite s W.xnor_binary_target) s W.xnor_binary_target
    }
    2121 -> {
      let s = W.unary_budget_source B.op_nand; let t = W.unary_budget_target B.op_nand;
      ArenaReplay.check (Rewrite s t) s t
    }
    2122 -> {
      let s = W.unary_budget_source B.op_nor; let t = W.unary_budget_target B.op_nor;
      ArenaReplay.check (Rewrite s t) s t
    }
    2123 -> {
      let s = W.unary_budget_source B.op_xnor; let t = W.unary_budget_target B.op_xnor;
      ArenaReplay.check (Rewrite s t) s t
    }
    2124 -> {
      let s = W.unary_budget_source B.op_nand; let t = W.negated_budget_atom B.op_nand;
      ArenaReplay.check (Rewrite s t) s t
    }
    2125 -> {
      let a = T.unit_source 8; let b = T.unit_target 8;
      ArenaReplay.check (Rewrite a b) a b
    }
    2126 -> {
      let a = T.nonunit_source 8; let b = T.nonunit_target 8;
      ArenaReplay.check (Rewrite a b) a b
    }
    2127 -> {
      let a = T.unit_source 65; let b = T.unit_target 65;
      ArenaReplay.check (Rewrite a b) a b
    }
    2128 -> {
      let a = T.unit_source 8; let b = R.mk_eq_expr (T.variable 8 "unit") (T.num 8 3);
      ArenaReplay.check (Rewrite a b) a b
    }
    2129 -> {
      let a = T.binary 256 B.op_mul (T.variable 256 "a") (T.variable 256 "b");
      let b = T.binary 256 B.op_mul (T.variable 256 "b") (T.variable 256 "a");
      ArenaReplay.check (Rewrite a b) a b
    }
    2130 -> {
      let a = T.binary 65 B.op_udiv (T.variable 65 "a") (T.num 65 0);
      let b = T.num 65 (pow2 65 - 1);
      ArenaReplay.check (Rewrite a b) a b
    }
    2131 -> {
      let a = T.binary 65 B.op_udiv (T.variable 65 "a") (T.num 65 0);
      let b = T.num 65 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2132 -> {
      let a = T.binary 8 B.op_udiv (T.variable 8 "a") (T.num 8 2);
      let b = T.variable 8 "a";
      ArenaReplay.check (Rewrite a b) a b
    }
    2133 -> {
      let a = B.unsigned 65 B.op_ult (T.variable 65 "a") (T.num 65 0);
      ArenaReplay.check (Rewrite a falsehood) a falsehood
    }
    2134 -> {
      let a = B.unsigned 65 B.op_ult (T.variable 65 "a") (T.num 65 0);
      ArenaReplay.check (Rewrite a truth) a truth
    }
    2135 -> {
      let a = T.variable 65 "a";
      let b = T.add 65 (T.num 65 (pow2 65 - 1)) a;
      let s = T.binary 65 B.op_urem b a;
      ArenaReplay.check (Rewrite s b) s b
    }
    2136 -> {
      let a = T.variable 8 "a";
      let b = T.add 8 (T.num 8 1) a;
      let s = T.binary 8 B.op_urem b a;
      ArenaReplay.check (Rewrite s b) s b
    }
    2137 -> {
      let a = Signed.compare 65 B.op_sle (T.variable 65 "s") (T.num 65 (pow2 64));
      let b = R.mk_eq_expr (T.variable 65 "s") (T.num 65 (pow2 64));
      ArenaReplay.check (Rewrite a b) a b
    }
    2138 -> {
      let a = Signed.compare 8 B.op_sle (T.variable 8 "s") (T.num 8 128);
      ArenaReplay.check (Rewrite a truth) a truth
    }
    2139 -> {
      let a = Signed.compare 256 B.op_slt (T.variable 256 "a") (T.variable 256 "b");
      let b = R.mk_not_expr (Signed.compare 256 B.op_sle (T.variable 256 "b") (T.variable 256 "a"));
      ArenaReplay.check (Rewrite a b) a b
    }
    2140 -> {
      let a = Signed.compare 8 B.op_slt (T.variable 8 "a") (T.variable 8 "b");
      let b = R.mk_not_expr (Signed.compare 8 B.op_sle (T.variable 8 "a") (T.variable 8 "b"));
      ArenaReplay.check (Rewrite a b) a b
    }
    2141 -> {
      let a = T.binary 1 B.op_sdiv (T.variable 1 "s") (T.num 1 1);
      let b = Signed.negation 1 (T.variable 1 "s");
      ArenaReplay.check (Rewrite a b) a b
    }
    2142 -> {
      let a = T.binary 8 B.op_smod (T.num 8 249) (T.num 8 3);
      let b = T.num 8 255;
      ArenaReplay.check (Rewrite a b) a b
    }
    2143 -> {
      let a = T.binary 8 B.op_smod (T.num 8 249) (T.num 8 3);
      let b = T.num 8 2;
      ArenaReplay.check (Rewrite a b) a b
    }
    2144 -> {
      let a = T.binary 8 B.op_srem (T.num 8 249) (T.num 8 3);
      let b = T.num 8 2;
      ArenaReplay.check (Rewrite a b) a b
    }
    2145 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 128) (T.num 8 255);
      let b = T.num 8 128;
      ArenaReplay.check (Rewrite a b) a b
    }
    2146 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 128) (T.num 8 0);
      let b = T.num 8 255;
      ArenaReplay.check (Rewrite a b) a b
    }
    2147 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 128) (T.num 8 0);
      let b = T.num 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2148 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 1) (T.num 8 0);
      let b = T.num 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2149 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 1) (T.num 8 0);
      let b = T.num 8 255;
      ArenaReplay.check (Rewrite a b) a b
    }
    2150 -> {
      let a = T.signed_malformed;
      let b = R.mk_eq_expr (T.variable 8 "signed") (T.num 8 128);
      ArenaReplay.check (Rewrite a b) a b
    }
    2151 -> {
      let a = T.signed_prefix 65;
      let b = B.unsigned 65 B.op_ule (T.variable 65 "concat-a") (T.variable 65 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2152 -> {
      let a = T.signed_prefix 8;
      let b = Signed.compare 8 B.op_sle (T.variable 8 "concat-a") (T.variable 8 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2153 -> {
      let a = T.signed_postfix 256;
      let b = Signed.compare 256 B.op_sle (T.variable 256 "concat-a") (T.variable 256 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2154 -> {
      let a = T.signed_postfix 8;
      let b = B.unsigned 8 B.op_ule (T.variable 8 "concat-a") (T.variable 8 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2155 -> {
      let a = T.signed_prefix 1;
      let b = B.unsigned 1 B.op_ule (T.variable 1 "concat-a") (T.variable 1 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2156 -> {
      let a = T.binary 65 B.op_srem (T.num 65 0) (T.variable 65 "s");
      let b = T.num 65 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2157 -> {
      let a = T.binary 256 B.op_smod (T.num 256 0) (T.variable 256 "s");
      let b = T.binary 256 B.op_urem (T.num 256 0) (T.variable 256 "s");
      ArenaReplay.check (Rewrite a b) a b
    }
    2158 -> {
      let a = T.binary 8 B.op_sdiv (T.num 8 0) (T.variable 8 "s");
      let b = T.num 8 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2159 -> {
      let a = T.binary 8 B.op_srem (T.num 8 0) (T.variable 8 "s");
      let b = T.num 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2160 -> {
      let a = T.signed_concat_malformed;
      let b = B.unsigned 8 B.op_ule (T.variable 8 "concat-a") (T.variable 8 "concat-b");
      ArenaReplay.check (Rewrite a b) a b
    }
    2161 -> {
      let a = T.binary 65 B.op_ashr (T.num 65 0) (T.variable 65 "count");
      let b = T.num 65 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2162 -> {
      let a = T.binary 8 B.op_ashr (T.num 8 0) (T.variable 8 "count");
      let b = T.num 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2163 -> {
      let a = T.binary 8 B.op_ashr (T.num 8 255) (T.variable 8 "count");
      let b = T.num 8 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2164 -> {
      let a = T.binary 1 B.op_sdiv (T.variable 1 "s") (T.num 1 0);
      let b = T.zero_quotient 1 (T.variable 1 "s");
      ArenaReplay.check (Rewrite a b) a b
    }
    2165 -> {
      let a = T.binary 256 B.op_sdiv (T.variable 256 "s") (T.num 256 0);
      let b = T.zero_quotient 256 (T.variable 256 "s");
      ArenaReplay.check (Rewrite a b) a b
    }
    2166 -> {
      let a = T.binary 8 B.op_sdiv (T.variable 8 "s") (T.num 8 0);
      let b = T.choice 8 (T.sign_test 8 6 (T.variable 8 "s")) (T.num 8 1) (T.num 8 255);
      ArenaReplay.check (Rewrite a b) a b
    }
    2167 -> {
      let a = T.binary 8 B.op_sdiv (T.variable 8 "s") (T.num 8 0);
      let b = T.choice 8 (T.sign_test 8 7 (T.variable 8 "s")) (T.num 8 255) (T.num 8 1);
      ArenaReplay.check (Rewrite a b) a b
    }
    2168 -> {
      let a = T.prefix_order 65 1 2;
      ArenaReplay.check (Rewrite a truth) a truth
    }
    2169 -> {
      let a = T.prefix_order 256 2 1;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2170 -> {
      let a = T.prefix_order 8 1 1;
      ArenaReplay.check (Rewrite a truth) a truth
    }
    2171 -> {
      let a = T.hoist_source 65;
      let b = T.hoist_target 65 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2172 -> {
      let a = T.hoist_source 8;
      let b = T.hoist_target 8 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2173 -> {
      let a = T.malformed_symbolic_shift 8;
      let b = T.num 8 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2174 -> {
      let a = T.bit_alias false;
      let b = T.num 1 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2175 -> {
      let a = T.bit_alias true;
      let b = T.num 1 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2176 -> {
      let a = T.bit_alias true;
      let b = T.num 1 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2177 -> {
      let a = T.comparison_source 65;
      let b = T.comparison_target 65 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2178 -> {
      let a = T.comparison_source 256;
      let b = T.comparison_target 256 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2179 -> {
      let a = T.reduction_source 256 false;
      let b = T.reduction_target 256 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2180 -> {
      let a = T.reduction_source 65 true;
      let b = T.reduction_target 65 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2181 -> {
      let a = T.full_adder true;
      let b = T.full_adder_target true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2182 -> {
      let a = T.full_adder false;
      let b = T.full_adder_target false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2183 -> {
      let a = T.full_adder true;
      let b = T.full_adder_target false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2184 -> {
      let e = T.comparison_source 8;
      let a = T.changed_definition e {(App?.decl e) with interp=None; decl_name="bvcomp"};
      let b = T.comparison_target 8 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2185 -> {
      let e = T.comparison_source 8;
      let a = T.changed_definition e {(App?.decl e) with range=B.bv_sort 8};
      let b = T.comparison_target 8 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2186 -> {
      let e = T.comparison_source 8;
      let a = T.changed_definition e {(App?.decl e) with int_params=[8; 0]};
      let b = T.comparison_target 8 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2187 -> {
      let a = T.word_definition 8 B.op_comp [T.variable 8 "definition-a"];
      let b = T.num 1 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2188 -> {
      let e = T.full_adder true;
      let a = T.changed_definition e {(App?.decl e) with int_params=[0]};
      let b = T.full_adder_target true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2189 -> {
      let e = T.full_adder true;
      let a = T.changed_definition e {(App?.decl e) with interp=None};
      let b = T.full_adder_target true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2190 -> {
      let e = T.bit_alias true;
      let a = T.changed_definition e {(App?.decl e) with int_params=[8]; range=B.bv_sort 8};
      let b = T.num 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2191 -> {
      let a = T.word_definition 8 B.op_redor [T.variable 65 "definition-a"];
      let b = T.reduction_target 8 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2192 -> {
      let e = T.full_adder true;
      let a = App {(App?.decl e) with domain=[bool_sort; bool_sort]}
        [T.boolean_variable "p"; T.boolean_variable "q"];
      let b = T.full_adder_target true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2193 -> {
      let a = G.boolean_distinct 0;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2194 -> {
      let a = G.boolean_distinct 1;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2195 -> {
      let a = G.boolean_distinct 2;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2196 -> {
      let a = G.boolean_distinct 3;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2197 -> {
      let a = G.distinct [G.variable 1 "a"; G.variable 1 "b"; G.variable 1 "c"];
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2198 -> {
      let a = G.word_distinct 2 false;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2199 -> {
      let a = G.word_distinct 2 true;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2200 -> {
      let a = G.word_distinct 3 true;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2201 -> {
      let a = G.word_distinct 65 true;
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2202 -> {
      let e = G.word_distinct 2 true;
      let a = G.changed_definition e {(App?.decl e) with interp=None};
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2203 -> {
      let e = G.word_distinct 2 true;
      let a = G.changed_definition e {(App?.decl e) with int_params=[2]};
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2204 -> {
      let a = Z3.Proof.Distinct.mk_distinct_expr (B.bv_sort 1)
        [T.num 1 0; T.num 1 1; T.variable 2 "wrong-width"];
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2205 -> {
      let a = G.boolean_distinct 3;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2206 -> {
      let a = G.unknown_distinct (BaseSort "unknown");
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2207 -> {
      let a = G.unknown_distinct (SortApp (DatatypeSymbol 7) []);
      ArenaReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    2208 -> {
      let a = R.mk_eq_expr G.opaque_a G.opaque_a;
      ArenaReplay.check (Rewrite a R.true_expr) a R.true_expr
    }
    2209 -> {
      let a = G.ite R.true_expr G.opaque_a G.opaque_b;
      ArenaReplay.check (Rewrite a G.opaque_a) a G.opaque_a
    }
    2210 -> {
      let e = G.ite R.true_expr G.opaque_a G.opaque_b;
      let a = G.changed_definition e {(App?.decl e) with interp=None};
      ArenaReplay.check (Rewrite a G.opaque_a) a G.opaque_a
    }
    2211 -> {
      let a = G.ite (G.boolean_variable "p") G.opaque_a G.opaque_b;
      ArenaReplay.check (Rewrite a G.opaque_a) a G.opaque_a
    }
    2212 -> {
      let a = G.ite R.false_expr G.opaque_a G.opaque_b;
      ArenaReplay.check (Rewrite a G.opaque_b) a G.opaque_b
    }
    2213 -> {
      let a = G.ite (G.boolean_variable "p") G.opaque_a G.opaque_a;
      ArenaReplay.check (Rewrite a G.opaque_a) a G.opaque_a
    }
    2214 -> {
      let a = E.concat_source;
      let b = E.concat_target;
      ArenaReplay.check (Rewrite a b) a b
    }
    2215 -> {
      let a = E.concat_source;
      let b = E.high_equality;
      ArenaReplay.check (Rewrite a b) a b
    }
    2216 -> {
      let a, b = E.literal_pair 6;
      ArenaReplay.check (Rewrite a b) a b
    }
    2217 -> {
      let a, b = E.literal_pair 7;
      ArenaReplay.check (Rewrite a b) a b
    }
    2218 -> {
      let a, b = E.bitblast_pair true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2219 -> {
      let a, b = E.bitblast_pair false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2220 -> {
      let a, b = E.wide_pair 4096;
      ArenaReplay.check (Rewrite a b) a b
    }
    2221 -> {
      let a, b = E.wide_pair 4097;
      ArenaReplay.check (Rewrite a b) a b
    }
    2222 -> {
      let a, b = US.right_pair ();
      ArenaReplay.check (Rewrite a b) a b
    }
    2223 -> {
      let a, b = US.left_pair ();
      ArenaReplay.check (Rewrite a b) a b
    }
    2224 -> {
      let a, b = US.numeral_pair ();
      ArenaReplay.check (Rewrite a b) a b
    }
    2225 -> {
      let a, b = US.left_pair ();
      let bad = (match b with App _ args -> App (R.and_decl args) args | _ -> b);
      ArenaReplay.check (Rewrite a bad) a bad
    }
    2226 -> {
      let a, b = US.left_pair ();
      let bad = (match b with App f [guard; lower] -> App f [R.mk_not_expr guard; lower] | _ -> b);
      ArenaReplay.check (Rewrite a bad) a bad
    }
    2227 -> {
      let a, b = US.left_pair ();
      let bad = (match b with App f args -> App {f with interp = None} args | _ -> b);
      ArenaReplay.check (Rewrite a bad) a bad
    }
    2228 -> {
      let a, b = US.wide_pair 65;
      ArenaReplay.check (Rewrite a b) a b
    }
    2229 -> {
      let a, b = US.wide_numeral_pair (pow2 64 + 5);
      ArenaReplay.check (Rewrite a b) a b
    }
    2230 -> {
      let a, b = US.wide_numeral_pair 5;
      ArenaReplay.check (Rewrite a b) a b
    }
    2231 -> {
      let _, b = US.left_pair ();
      let a = B.unsigned 8 B.op_ule (B.concat 4 4 (B.literal 4 1) US.low_word) US.word;
      ArenaReplay.check (Rewrite a b) a b
    }
    2232 -> {
      let a, b = PW.multiplication_pair 8;
      ArenaReplay.check (Rewrite a b) a b
    }
    2233 -> {
      let a, b = PW.multiplication_pair 6;
      ArenaReplay.check (Rewrite a b) a b
    }
    2234 -> {
      let a, b = PW.division_pair 8;
      ArenaReplay.check (Rewrite a b) a b
    }
    2235 -> {
      let a, b = PW.division_pair 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2236 -> {
      let a, b = PW.wide_pair false (pow2 65);
      ArenaReplay.check (Rewrite a b) a b
    }
    2237 -> {
      let a, b = PW.wide_pair false (pow2 64);
      ArenaReplay.check (Rewrite a b) a b
    }
    2238 -> {
      let a, b = PW.wide_pair true (pow2 65);
      ArenaReplay.check (Rewrite a b) a b
    }
    2239 -> {
      let a, b = PW.wide_pair true (pow2 64);
      ArenaReplay.check (Rewrite a b) a b
    }
    2240 -> {
      let a, b = PW.remainder_pair 8 8 7;
      ArenaReplay.check (Rewrite a b) a b
    }
    2241 -> {
      let a, b = PW.remainder_pair 8 8 15;
      ArenaReplay.check (Rewrite a b) a b
    }
    2242 -> {
      let a, b = PW.remainder_pair 66 (pow2 65) (pow2 65 - 1);
      ArenaReplay.check (Rewrite a b) a b
    }
    2243 -> {
      let a, b = PW.remainder_pair 66 (pow2 65) (pow2 64 - 1);
      ArenaReplay.check (Rewrite a b) a b
    }
    2244 -> {
      let a, b = BL.pair 4 4 0 0 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2245 -> {
      let a, b = BL.pair 4 4 0 0 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2246 -> {
      let a, b = BL.pair 4 4 1 0 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2247 -> {
      let a, b = BL.pair 4 4 0 1 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2248 -> {
      let a, b = BL.pair 65 1 0 0 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2249 -> {
      let a, _ = BL.pair 65 1 0 0 true;
      let b = B.concat 65 1 (BL.variable 65 "h") (B.literal 1 0);
      ArenaReplay.check (Rewrite a b) a b
    }
    2250 -> {
      let a, b = SS.pair 8 true B.op_lshr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2251 -> {
      let a, b = SS.pair 8 true B.op_lshr;
      ArenaReplay.check (Rewrite b a) b a
    }
    2252 -> {
      let a, b = SS.pair 1 true B.op_lshr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2253 -> {
      let a, b = SS.pair 66 true B.op_lshr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2254 -> {
      let a, b = SS.pair 8 false B.op_lshr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2255 -> {
      let a, b = SS.pair 8 true B.op_shl;
      ArenaReplay.check (Rewrite a b) a b
    }
    2256 -> {
      let a, b = SS.pair 8 true B.op_ashr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2257 -> {
      let a, _ = SS.pair 66 true B.op_lshr;
      let b = B.literal 66 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2258 -> {
      let a, b = SS.pair 8 true B.op_lshr;
      let lookalike = (match a with App f args -> App {f with interp = None} args | _ -> a);
      ArenaReplay.check (Rewrite lookalike b) lookalike b
    }
    2259 -> {
      let a, b = SS.pair 4097 true B.op_lshr;
      ArenaReplay.check (Rewrite a b) a b
    }
    2260 -> {
      let a, b = PC.pair 8 4 3 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2261 -> {
      let a, b = PC.pair 8 4 3 false;
      ArenaReplay.check (Rewrite b a) b a
    }
    2262 -> {
      let a, b = PC.pair 8 4 3 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2263 -> {
      let a, b = PC.pair 66 (pow2 65) (pow2 65 - 1) false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2264 -> {
      let a, b = PC.pair 8 4 7 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2265 -> {
      let a, b = PC.pair 8 2 3 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2266 -> {
      let a, b = PC.pair 66 (pow2 65) (pow2 66 - 1) false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2267 -> {
      let a, b = PC.pair 8 4 3 false;
      let lookalike = (match a with App f args -> App {f with interp = None} args | _ -> a);
      ArenaReplay.check (Rewrite lookalike b) lookalike b
    }
    2268 -> {
      let a, _ = PC.pair 8 4 3 false;
      let b = B.literal 8 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2269 -> {
      let a, b = PC.pair 4097 4 3 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2270 -> {
      let a, b = SP.pair 8 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2271 -> {
      let a, b = SP.pair 8 true;
      ArenaReplay.check (Rewrite b a) b a
    }
    2272 -> {
      let a, b = SP.pair 1 false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2273 -> {
      let a, b = SP.pair 66 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2274 -> {
      let a, _ = SP.pair 8 true;
      let product = SP.binary 8 B.op_mul (SP.variable 8 "y") (SP.variable 8 "x");
      let b = SP.binary 8 B.op_shl product (SP.variable 8 "other");
      ArenaReplay.check (Rewrite a b) a b
    }
    2275 -> {
      let a, _ = SP.pair 8 true;
      let product = SP.binary 8 B.op_mul (SP.variable 8 "y") (SP.variable 8 "x");
      let b = SP.binary 8 B.op_lshr product (SP.variable 8 "count");
      ArenaReplay.check (Rewrite a b) a b
    }
    2276 -> {
      let a, _ = SP.pair 8 true;
      let sum = SP.binary 8 B.op_add (SP.variable 8 "y") (SP.variable 8 "x");
      let b = SP.binary 8 B.op_shl sum (SP.variable 8 "count");
      ArenaReplay.check (Rewrite a b) a b
    }
    2277 -> {
      let _, b = SP.pair 8 true;
      let shifted = SP.binary 8 B.op_ashr (SP.variable 8 "x") (SP.variable 8 "count");
      let a = SP.binary 8 B.op_mul shifted (SP.variable 8 "y");
      ArenaReplay.check (Rewrite a b) a b
    }
    2278 -> {
      let a, b = SP.pair 8 true;
      let lookalike = (match a with App f args -> App {f with interp = None} args | _ -> a);
      ArenaReplay.check (Rewrite lookalike b) lookalike b
    }
    2279 -> {
      let a, b = SP.pair 4097 true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2280 -> {
      let a, b = SC.pair 8 B.op_add false 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2281 -> {
      let a, b = SC.pair 8 B.op_add false 0;
      ArenaReplay.check (Rewrite b a) b a
    }
    2282 -> {
      let a, b = SC.pair 1 B.op_add false 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2283 -> {
      let a, b = SC.pair 66 B.op_add false 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2284 -> {
      let a, b = SC.pair 8 B.op_or false 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2285 -> {
      let a, b = SC.pair 8 B.op_add true 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2286 -> {
      let a, b = SC.pair 8 B.op_add false 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2287 -> {
      let a, b = SC.pair 8 B.op_add false 0;
      let no_guard = (match b with App _ [_; shifted; _] -> shifted | _ -> b);
      ArenaReplay.check (Rewrite a no_guard) a no_guard
    }
    2288 -> {
      let a, b = SC.pair 8 B.op_add false 0;
      let lookalike = (match b with App f args -> App {f with interp = None} args | _ -> b);
      ArenaReplay.check (Rewrite a lookalike) a lookalike
    }
    2289 -> {
      let a, b = SC.pair 4097 B.op_add false 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2290 -> {
      let a, b = OO.bound_pair 8 5;
      ArenaReplay.check (Rewrite a b) a b
    }
    2291 -> {
      let a, b = OO.bound_pair 8 5;
      ArenaReplay.check (Rewrite b a) b a
    }
    2292 -> {
      let a, b = OO.difference_pair 8 2 5 [OO.variable 8 "x"; OO.variable 8 "y"];
      ArenaReplay.check (Rewrite a b) a b
    }
    2293 -> {
      let a, b = OO.interval_pair 8 5 2 [OO.variable 8 "x"; OO.variable 8 "y"];
      ArenaReplay.check (Rewrite a b) a b
    }
    2294 -> {
      let a, b = OO.bound_pair 66 5;
      ArenaReplay.check (Rewrite a b) a b
    }
    2295 -> {
      let a, b = OO.interval_pair 1 1 0 [OO.variable 1 "x"];
      ArenaReplay.check (Rewrite a b) a b
    }
    2296 -> {
      let a, _ = OO.bound_pair 8 5;
      let b = B.unsigned 8 B.op_ule (OO.variable 8 "x") (B.literal 8 249);
      ArenaReplay.check (Rewrite a b) a b
    }
    2297 -> {
      let x = OO.variable 8 "x";
      let y = OO.variable 8 "y";
      let a, _ = OO.difference_pair 8 2 5 [x; y];
      let b = B.unsigned 8 B.op_ule (B.literal 8 4) (OO.add 8 [B.literal 8 5; x; y]);
      ArenaReplay.check (Rewrite a b) a b
    }
    2298 -> {
      let x = OO.variable 8 "x";
      let y = OO.variable 8 "y";
      let a, _ = OO.interval_pair 8 5 2 [x; y];
      let sum = OO.add 8 [x; y];
      let lower = B.unsigned 8 B.op_ule (B.literal 8 251) sum;
      let upper = B.unsigned 8 B.op_ule sum (B.literal 8 254);
      let b = App (R.and_decl [lower; upper]) [lower; upper];
      ArenaReplay.check (Rewrite a b) a b
    }
    2299 -> {
      let x = OO.variable 8 "x";
      let y = OO.variable 8 "y";
      let z = OO.variable 8 "z";
      let a = B.unsigned 8 B.op_ule
        (OO.add 8 [B.literal 8 2; x; z]) (OO.add 8 [B.literal 8 5; x; y]);
      let b = B.unsigned 8 B.op_ule (B.literal 8 3) (OO.add 8 [B.literal 8 5; x; y]);
      ArenaReplay.check (Rewrite a b) a b
    }
    2300 -> {
      let a, b = A.distribution_pair AS.int_s false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2301 -> {
      let a, b = A.distribution_pair AS.int_s true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2302 -> {
      let a, b = A.distribution_pair AS.real_s false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2303 -> {
      let a, b = A.distribution_pair AS.real_s true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2304 -> {
      let a, b = A.multiplicity_pair false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2305 -> {
      let a, b = A.multiplicity_pair true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2306 -> {
      let a, b = A.equality_bounds_pair AS.int_s false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2307 -> {
      let a, b = A.equality_bounds_pair AS.int_s true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2308 -> {
      let a, b = A.equality_bounds_pair AS.real_s false;
      ArenaReplay.check (Rewrite a b) a b
    }
    2309 -> {
      let a, b = A.equality_bounds_pair AS.real_s true;
      ArenaReplay.check (Rewrite a b) a b
    }
    2310 -> {
      let a, b = A.division_pair 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2311 -> {
      let a, b = A.division_pair 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2312 -> {
      let a, b = A.division_pair 2;
      ArenaReplay.check (Rewrite a b) a b
    }
    2313 -> {
      let a, b = A.division_pair 3;
      ArenaReplay.check (Rewrite a b) a b
    }
    2314 -> {
      let a, b = A.division_pair 4;
      ArenaReplay.check (Rewrite a b) a b
    }
    2315 -> {
      let a, b = A.division_pair 5;
      ArenaReplay.check (Rewrite a b) a b
    }
    2316 -> {
      let a, b = A.division_pair 6;
      ArenaReplay.check (Rewrite a b) a b
    }
    2317 -> {
      let a, b = A.division_pair 7;
      ArenaReplay.check (Rewrite a b) a b
    }
    2318 -> {
      let a, b = A.division_pair 8;
      ArenaReplay.check (Rewrite a b) a b
    }
    2319 -> {
      let a, b = A.division_pair 9;
      ArenaReplay.check (Rewrite a b) a b
    }
    2320 -> {
      let a, b = A.division_pair 10;
      ArenaReplay.check (Rewrite a b) a b
    }
    2321 -> {
      let a, b = A.division_pair 11;
      ArenaReplay.check (Rewrite a b) a b
    }
    2322 -> {
      let a, b = A.division_pair 12;
      ArenaReplay.check (Rewrite a b) a b
    }
    2323 -> {
      let a, b = A.division_pair 13;
      ArenaReplay.check (Rewrite a b) a b
    }
    2324 -> {
      let a, b = A.division_pair 14;
      ArenaReplay.check (Rewrite a b) a b
    }
    2325 -> {
      let a, b = A.division_pair 15;
      ArenaReplay.check (Rewrite a b) a b
    }
    2326 -> {
      let a, b = A.coercion_pair 0;
      ArenaReplay.check (Rewrite a b) a b
    }
    2327 -> {
      let a, b = A.coercion_pair 1;
      ArenaReplay.check (Rewrite a b) a b
    }
    2328 -> {
      let a, b = A.coercion_pair 2;
      ArenaReplay.check (Rewrite a b) a b
    }
    2329 -> {
      let a, b = A.coercion_pair 3;
      ArenaReplay.check (Rewrite a b) a b
    }
    2365 -> {
      let a, b = CV.positive_pair 22;
      ArenaReplay.check (Rewrite a b) a b
    }
    2366 -> {
      let a, b = CV.positive_pair 23;
      ArenaReplay.check (Rewrite a b) a b
    }
    2367 -> {
      let a, b = CV.negative_pair 13;
      ArenaReplay.check (Rewrite a b) a b
    }
    2368 -> {
      let a, b = CV.positive_pair 24;
      ArenaReplay.check (Rewrite a b) a b
    }
    2369 -> {
      let a, b = CV.negative_pair 14;
      ArenaReplay.check (Rewrite a b) a b
    }
    2370 -> {
      let a, b = CV.negative_pair 15;
      ArenaReplay.check (Rewrite a b) a b
    }
    _ -> {
      if (I.v index >= 2330 && I.v index <= 2351) {
        let a, b = CV.positive_pair (I.v index - 2330);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2352 && I.v index <= 2364) {
        let a, b = CV.negative_pair (I.v index - 2352);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2400 && I.v index < 2424) {
        let a, b = A.cast_pair (I.v index - 2400);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9000 && I.v index < 9018) {
        let a, b = A.bound_pair (I.v index - 9000);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9020 && I.v index < 9033) {
        let a, b = A.floor_predicate_pair (I.v index - 9020);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2500 && I.v index < 2568) {
        let a, b = OV.positive_pair (I.v index - 2500);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2570 && I.v index < 2594) {
        let a, b = OV.negative_pair (I.v index - 2570);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2600 && I.v index < 2690) {
        let a, b = DV.positive_pair (I.v index - 2600);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 2700 && I.v index < 2724) {
        let a, b = DV.negative_pair (I.v index - 2700);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9040 && I.v index < 9053) {
        let a, b = A.zero_pair (I.v index - 9040);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9060 && I.v index < 9072) {
        let a, b = A.consecutive_pair (I.v index - 9060);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9080 && I.v index < 9093) {
        let a, b = A.product_sign_pair (I.v index - 9080);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9100 && I.v index < 9112) {
        let a, b = A.cast_comparison_pair (I.v index - 9100);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9120 && I.v index < 9132) {
        let a, b = A.guarded_division_pair (I.v index - 9120);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9140 && I.v index < 9154) {
        let a, b = A.modular_normalization_pair (I.v index - 9140);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9160 && I.v index < 9177) {
        let a, b = A.modular_congruence_pair (I.v index - 9160);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9180 && I.v index < 9196) {
        let a, b = Quotient.pair (I.v index - 9180);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9200 && I.v index < 9215) {
        let a, b = Quotient.guarded_pair (I.v index - 9200);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9215 && I.v index < 9227) {
        let a, b = Quotient.expanded_pair (I.v index - 9215);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9240 && I.v index < 9252) {
        let a, b = A.modulo_range_pair (I.v index - 9240);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9260 && I.v index < 9282) {
        let a, b = A.signed_remainder_pair (I.v index - 9260);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9300 && I.v index < 9318) {
        let a, b = A.remainder_lowering_pair (I.v index - 9300);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9320 && I.v index < 9344) {
        let a, b = A.divisibility_pair (I.v index - 9320);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9360 && I.v index < 9400) {
        let a, b = A.native_identity_pair (I.v index - 9360);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9400 && I.v index < 9432) {
        let a, b = A.absolute_pair (I.v index - 9400);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 9440 && I.v index < 9472) {
        let a, b = A.modular_inverse_pair (I.v index - 9440);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 17000 && I.v index < 17032) {
        let a, b = A.length_pair (I.v index - 17000);
        ArenaReplay.check (Rewrite a b) a b
      } else if (I.v index >= 10700 && I.v index < 10722) {
        let a, b = A.power_pair (I.v index - 10700);
        if (Z3.Arith.RewriteDispatch.leaf a b) {
          ArenaReplay.check (Rewrite a b) a b
        } else { 1ul }
      } else if (I.v index >= 10800 && I.v index < 10840) {
        let a, b = A.power_choice_pair (I.v index - 10800);
        if (Z3.Arith.Integer.RewritePowerChoice.check a b) {
          ArenaReplay.check (Rewrite a b) a b
        } else { 1ul }
      } else if (I.v index >= 100000 && I.v index < 50431648) {
        let code = I.v index - 100000;
        let a = code % 256;
        let b = (code / 256) % 256;
        let op = (code / 65536) % 3;
        let expected = code / 196608;
        let source = T.binary 8
          (if op = 0 then B.op_sdiv else if op = 1 then B.op_srem else B.op_smod)
          (T.num 8 a) (T.num 8 b);
        let target = T.num 8 expected;
        ArenaReplay.check (Rewrite source target) source target
      } else {
        4294967295ul
      }
    }
  }
  }
}

fn run_suffix (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 47000 && I.v index < 47024) {
    ElementSequence.suffix_cases_checked ();
    let a, b = FStar.List.Tot.index ElementSequence.suffix_cases (I.v index - 47000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 47024) {
    let a, b = FStar.List.Tot.index ElementSequence.suffix_positive_cases 0;
    ArenaReplay.check (Rewrite a b) a (Z3.Seq.ScalarDispatch.numeral 77)
  } else if (I.v index = 47025) {
    let a, b = FStar.List.Tot.index ElementSequence.suffix_positive_cases 0;
    let unrelated = Z3.Seq.ScalarDispatch.numeral 77;
    ArenaReplay.check (Trans (Rewrite a b) (Refl unrelated)) a unrelated
  } else if (I.v index = 47026) {
    let a, b = FStar.List.Tot.index ElementSequence.suffix_negative_cases 0;
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  } else { run index }
}
