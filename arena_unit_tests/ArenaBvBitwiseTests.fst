module ArenaBvBitwiseTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3AstTheory
open Z3PulseProofChecker
module B = Z3BvSyntax
module C = Z3FocusedBvRewrite
module K = Z3BvBitwise
module T = ArenaBvLinearTests
module L = FStar.List.Tot

let nary (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name = "nary"; domain = L.map (fun _ -> B.bv_sort w) args;
        range = B.bv_sort w; interp = Some op; int_params = [w] } args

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
  let accepted = check_bitvector_rewrite masked target;
  assert (pure accepted);
  let wrong_atom = check_bitvector_rewrite (T.binary 8 B.op_and x y) x;
  assert (pure (not wrong_atom));
  let bad_shape = check_bitvector_rewrite malformed x;
  assert (pure (not bad_shape));
}
