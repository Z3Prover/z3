module ArenaBvBitwiseTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Checker.BvRewrite
module B = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module K = Z3.Bv.Bitwise
module T = ArenaBvBuilders
module L = FStar.List.Tot

let nary = T.nary

let cases (w:pos) : bool =
  let x = T.variable w "x" in let y = T.variable w "y" in let z = T.variable w "z" in
  let both = T.binary w B.op_and in let either = T.binary w B.op_or in
  let xor = T.binary w B.op_xor in let inv = T.unary w B.op_not in
  C.check (both x x) x &&
  C.check (xor x x) (T.num w 0) &&
  C.check (both (either x y) x) x &&
  C.check (either x (inv x)) (T.num w (pow2 w - 1)) &&
  C.check (xor x (T.num w (pow2 w - 1))) (inv x) &&
  C.check (both (either x y) z) (either (both x z) (both y z)) &&
  C.check (nary w B.op_xor [x; y; x]) y

let x = T.variable 8 "x"
let y = T.variable 8 "y"
let masked = T.binary 8 B.op_xor (T.binary 8 B.op_xor x (T.num 8 165)) (T.num 8 90)
let target = T.unary 8 B.op_not x
let malformed =
  App { decl_name = "bad-and"; domain = [B.bv_sort 8]; range = B.bv_sort 8;
        interp = Some B.op_and; int_params = [8] } [x; y]

let many : list expr = [T.variable 8 "a"; T.variable 8 "b"; T.variable 8 "c";
  T.variable 8 "d"; T.variable 8 "e"; T.variable 8 "f";
  T.variable 8 "g"; T.variable 8 "h"; T.variable 8 "i"]

let work_limit = nary 4096 B.op_or [T.variable 4096 "a"; T.variable 4096 "b";
  T.variable 4096 "c"; T.variable 4096 "d"; T.variable 4096 "e"]

let xnor (w:pos) (a:expr) : expr = nary w B.op_xnor [a]
let xnor_case (w:pos) : bool =
  let a = T.variable w "a" in
  K.check (xnor w a) (T.unary w B.op_not a) &&
  K.check (T.binary w B.op_and (xnor w a) a) (T.num w 0)

let xnor_source = xnor 8 x
let xnor_nested_source = T.binary 8 B.op_and xnor_source x
let xnor_wide_source = xnor 65 (T.variable 65 "a")
let xnor_wide_target = T.unary 65 B.op_not (T.variable 65 "a")
let xnor_high_bit_wrong = T.binary 65 B.op_xor xnor_wide_target (T.num 65 (pow2 64))
let xnor_binary = nary 8 B.op_xnor [x; y]
let xnor_empty = nary 8 B.op_xnor []
let xnor_parameters = App {
  decl_name = "xnor"; domain = [B.bv_sort 8]; range = B.bv_sort 8;
  interp = Some B.op_xnor; int_params = [8; 0] } [x]
let xnor_wrong_width = App {
  decl_name = "xnor"; domain = [B.bv_sort 4]; range = B.bv_sort 8;
  interp = Some B.op_xnor; int_params = [8] } [T.variable 4 "a"]
let xnor_budget_atom = xnor 8 (nary 8 B.op_or many)
let xnor_budget_source = nary 8 B.op_xor [xnor_budget_atom; y; y]
let xnor_budget_wrong = T.unary 8 B.op_not xnor_budget_atom

let lemma_xnor_cases () : Lemma True =
  assert_norm (xnor_case 1);
  assert_norm (xnor_case 8);
  assert_norm (xnor_case 65);
  assert_norm (xnor_case 256);
  assert_norm (not (K.check xnor_source x));
  assert_norm (not (K.check xnor_source (T.unary 8 B.op_not y)));
  assert_norm (not (K.check xnor_binary target));
  assert_norm (not (K.check xnor_empty target));
  assert_norm (not (K.check xnor_parameters target));
  assert_norm (not (K.check xnor_wrong_width target));
  assert_norm (not (K.check xnor_wide_source xnor_high_bit_wrong));
  assert_norm (K.check_bit_expanded K.OpaqueAtoms 8 0 xnor_budget_source xnor_budget_atom);
  assert_norm (not (K.check_bit_expanded K.NegatedBitwise 8 0 xnor_budget_source xnor_budget_atom));
  assert_norm (K.check xnor_budget_source xnor_budget_atom);
  assert_norm (not (K.check xnor_budget_source xnor_budget_wrong))

let negated_target (w:pos) (op:decl_kind) (a b:expr) : expr =
  T.unary w B.op_not (T.binary w op a b)

let nand_source = nary 8 B.op_nand [x; y]
let nand_target = negated_target 8 B.op_and x y
let nand_demorgan = T.binary 8 B.op_or (T.unary 8 B.op_not x) (T.unary 8 B.op_not y)
let nor_source = nary 8 B.op_nor [x; y]
let nor_target = negated_target 8 B.op_or x y
let xnor_binary_target = negated_target 8 B.op_xor x y

let negated_cases (w:pos) : bool =
  let a = T.variable w "a" in let b = T.variable w "b" in
  let nand = nary w B.op_nand [a; b] in
  let nor = nary w B.op_nor [a; b] in
  let xnor = nary w B.op_xnor [a; b] in
  K.check nand (negated_target w B.op_and a b) &&
  K.check nor (negated_target w B.op_or a b) &&
  K.check xnor (negated_target w B.op_xor a b) &&
  K.check (negated_target w B.op_xor a b) xnor &&
  K.check nand (T.binary w B.op_or (T.unary w B.op_not a) (T.unary w B.op_not b)) &&
  K.check (T.binary w B.op_and nand (T.binary w B.op_and a b)) (T.num w 0)

let negated_decl (op:decl_kind) : func_decl = {
  decl_name = "negated"; domain = [B.bv_sort 8; B.bv_sort 8]; range = B.bv_sort 8;
  interp = Some op; int_params = [8] }

let negated_parameters (op:decl_kind) : expr = App { (negated_decl op) with int_params = [8; 0] } [x; y]
let negated_width (op:decl_kind) : expr = App { (negated_decl op) with int_params = [4] } [x; y]
let negated_domain (op:decl_kind) : expr = App { (negated_decl op) with domain = [B.bv_sort 8] } [x; y]
let negated_range (op:decl_kind) : expr = App { (negated_decl op) with range = bool_sort } [x; y]

let negated_high_bit_wrong (op:decl_kind) : expr =
  let a = T.variable 65 "a" in let b = T.variable 65 "b" in
  T.binary 65 B.op_xor (negated_target 65 op a b) (T.num 65 (pow2 64))

let negated_mutations (op base:decl_kind) : bool =
  let source = nary 8 op [x; y] in let target = negated_target 8 base x y in
  not (K.check source (T.binary 8 base x y)) &&
  not (K.check source (negated_target 8 base x x)) &&
  not (K.check (negated_parameters op) target) &&
  not (K.check (negated_width op) target) &&
  not (K.check (negated_domain op) target) &&
  not (K.check (negated_range op) target) &&
  not (K.check (nary 8 op []) target) &&
  not (K.check (nary 8 op [x; y; T.variable 8 "z"]) target) &&
  not (K.check (nary 65 op [T.variable 65 "a"; T.variable 65 "b"]) (negated_high_bit_wrong base))

let negated_budget_atom (op:decl_kind) : expr = nary 8 op [nary 8 B.op_or many; x]
let negated_budget_source (op:decl_kind) : expr = nary 8 B.op_xor [negated_budget_atom op; y; y]
let negated_budget_cases (op:decl_kind) : bool =
  let source = negated_budget_source op in let atom = negated_budget_atom op in
  K.check_bit_expanded K.OpaqueAtoms 8 0 source atom &&
  not (K.check_bit_expanded K.NegatedBitwise 8 0 source atom) && K.check source atom &&
  not (K.check source (T.unary 8 B.op_not atom))

let unary_budget_source (op:decl_kind) : expr = xnor 8 (negated_budget_atom op)
let unary_budget_target (op:decl_kind) : expr = T.unary 8 B.op_not (negated_budget_atom op)
let unary_budget_cases (op:decl_kind) : bool =
  let source = unary_budget_source op in let target = unary_budget_target op in
  not (K.check_bit_expanded K.OpaqueAtoms 8 0 source target) &&
  not (K.check_bit_expanded K.NegatedBitwise 8 0 source target) &&
  K.check_bit_expanded K.UnaryXnor 8 0 source target && K.check source target &&
  not (K.check source (negated_budget_atom op))

let lemma_negated_cases () : Lemma True =
  assert_norm (negated_cases 1);
  assert_norm (negated_cases 8);
  assert_norm (negated_cases 65);
  assert_norm (negated_cases 256);
  assert_norm (negated_mutations B.op_nand B.op_and);
  assert_norm (negated_mutations B.op_nor B.op_or);
  assert_norm (negated_mutations B.op_xnor B.op_xor);
  assert_norm (not (K.check nand_source nor_target));
  assert_norm (not (K.check nor_source xnor_binary_target));
  assert_norm (not (K.check xnor_binary nand_target));
  assert_norm (K.check (nary 8 B.op_nand [x]) (T.unary 8 B.op_not x));
  assert_norm (K.check (nary 8 B.op_nor [x]) (T.unary 8 B.op_not x));
  assert_norm (K.cut 64 8 0 nand_source == Some (Z3.Bool.TruthTable.Atom nand_source));
  assert_norm (negated_budget_cases B.op_nand);
  assert_norm (negated_budget_cases B.op_nor);
  assert_norm (negated_budget_cases B.op_xnor);
  assert_norm (unary_budget_cases B.op_nand);
  assert_norm (unary_budget_cases B.op_nor);
  assert_norm (unary_budget_cases B.op_xnor)

let negated_nary (w:pos) (op:decl_kind) (args:list expr) : expr =
  T.unary w B.op_not (nary w op args)

let z = T.variable 8 "z"
let nand_three = nary 8 B.op_nand [x; y; z]
let nor_three = nary 8 B.op_nor [x; y; z]
let wide_args (w:pos) : list expr =
  [T.variable w "a"; T.variable w "b"; T.variable w "c"; T.variable w "d"]

let nand_nor_cases : list (expr & expr) = [
  (nary 8 B.op_nand [x], T.unary 8 B.op_not x);
  (nary 8 B.op_nor [x], T.unary 8 B.op_not x);
  (nary 1 B.op_nand (wide_args 1), negated_nary 1 B.op_and (wide_args 1));
  (nary 1 B.op_nor (wide_args 1), negated_nary 1 B.op_or (wide_args 1));
  (nand_three, negated_nary 8 B.op_and [x; y; z]);
  (nor_three, negated_nary 8 B.op_or [x; y; z]);
  (nary 65 B.op_nand (wide_args 65), negated_nary 65 B.op_and (wide_args 65));
  (nary 256 B.op_nor (wide_args 256), negated_nary 256 B.op_or (wide_args 256));
  (nand_three, T.binary 8 B.op_nand nand_source z);
  (nand_three, T.binary 8 B.op_nand x (T.binary 8 B.op_nand y z));
  (nor_three, T.binary 8 B.op_nor nor_source z);
  (nor_three, T.binary 8 B.op_nor x (T.binary 8 B.op_nor y z));
  (nand_three, nand_target);
  (nor_three, nary 8 B.op_or [x; y; z]);
  (nary 8 B.op_nand [], T.num 8 255);
  (negated_parameters B.op_nand, nand_target);
  (negated_domain B.op_nor, nor_target);
  (negated_range B.op_nor, nor_target);
  (nary 8 B.op_nand [Var 0 (B.bv_sort 8)], T.unary 8 B.op_not (Var 0 (B.bv_sort 8)));
  (nary 65 B.op_nand (wide_args 65),
   T.binary 65 B.op_xor (negated_nary 65 B.op_and (wide_args 65)) (T.num 65 (pow2 64)));
  (nary 8 B.op_nand [x; y; x], nand_target);
  (nary 8 B.op_nor [x; y; x], nor_target)]

let nand_nor_cases_length () : Lemma (L.length nand_nor_cases == 22) = assert_norm (L.length nand_nor_cases == 22)

fn run (index:FStar.UInt32.t)
  requires emp
  returns result:FStar.UInt32.t
  ensures emp
{
  if (FStar.UInt32.v index >= 40400 && FStar.UInt32.v index < 40422) {
    nand_nor_cases_length ();
    let a, b = L.index nand_nor_cases (FStar.UInt32.v index - 40400);
    ArenaReplay.check (Z3.Proof.Semantics.Rewrite a b) a b
  } else {
    FStar.UInt32.uint_to_t 4294967295
  }
}

let high_bit_wrong (w:pos) : bool =
  let a = T.variable w "a" in
  not (C.check (T.binary w B.op_xor a (T.num w (pow2 (w - 1)))) a)

let lemma_cases () : Lemma (
  cases 1 /\ cases 8 /\ cases 65 /\ cases 256 /\
  C.check masked target /\ high_bit_wrong 65 /\ high_bit_wrong 256 /\
  not (C.check (T.binary 8 B.op_and x y) x) /\
  not (C.check malformed x) /\
  not (K.check_bit 8 0 (nary 8 B.op_or many) (nary 8 B.op_or many)) /\
  not (K.check_bit 4096 0 work_limit work_limit) /\
  K.cut 0 8 0 x == None /\ K.cut 64 8 8 x == None) =
  assert_norm (cases 1);
  assert_norm (cases 8);
  assert_norm (cases 65);
  assert_norm (cases 256);
  assert_norm (C.check masked target);
  assert_norm (high_bit_wrong 65);
  assert_norm (high_bit_wrong 256);
  assert_norm (not (C.check (T.binary 8 B.op_and x y) x));
  assert_norm (not (C.check malformed x));
  assert_norm (not (K.check_bit 8 0 (nary 8 B.op_or many) (nary 8 B.op_or many)));
  assert_norm (not (K.check_bit 4096 0 work_limit work_limit));
  assert_norm (K.cut 0 8 0 x == None);
  assert_norm (K.cut 64 8 8 x == None)

fn test_bitwise_engine ()
  requires emp
  ensures emp
{
  lemma_cases ();
  lemma_xnor_cases ();
  lemma_negated_cases ();
  let accepted = check_bitvector_rewrite masked target;
  assert (pure accepted);
  let wrong_atom = check_bitvector_rewrite (T.binary 8 B.op_and x y) x;
  assert (pure (not wrong_atom));
  let bad_shape = check_bitvector_rewrite malformed x;
  assert (pure (not bad_shape));
}
