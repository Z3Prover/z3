module Z3.Bv.RewriteTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Checker.InMemory
open Z3.Arena.Protocol
module BV = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module V = Z3.Arena.Bv.Rewriter
module P = Z3.Arena.Bv.Certificates
module I = FStar.Int32
module N = FStar.UInt32

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = BV.bv_sort w;
        interp = None; int_params = [] } []
let binary (w:pos) (op:decl_kind) (a b:expr) : expr =
  App { decl_name = "binary"; domain = [BV.bv_sort w; BV.bv_sort w]; range = BV.bv_sort w;
        interp = Some op; int_params = [w] } [a; b]
let add (w:pos) (a b:expr) = binary w BV.op_add a b
let num (w:pos) (n:int) = BV.literal w n
let x = variable 4 "x"
let y = variable 4 "y"
let reordered (w:pos) : bool =
  let a = variable w "x" in let b = variable w "y" in
  C.check (add w (add w a b) a) (add w a (add w a b))

let lemma_cases () : Lemma (
  C.check (add 4 x (num 4 0)) x /\
  C.check (binary 4 BV.op_mul x (num 4 1)) x /\
  C.check (add 4 (add 4 x (num 4 15)) (num 4 1)) x /\
  C.check (add 4 x y) (add 4 y x) /\
  reordered 1 /\ reordered 4 /\ reordered 65 /\ reordered 256 /\
  not (C.check (add 4 x (num 4 1)) x) /\
  not (C.check (add 4 x y) (add 4 x x)) /\
  not (C.check (add 4 (add 4 x y) x) (add 4 x y)) /\
  not (C.check (add 4 x (num 4 0)) (variable 5 "x"))) =
  assert_norm (C.check (add 4 x (num 4 0)) x);
  assert_norm (C.check (binary 4 BV.op_mul x (num 4 1)) x);
  assert_norm (C.check (add 4 (add 4 x (num 4 15)) (num 4 1)) x);
  assert_norm (C.check (add 4 x y) (add 4 y x));
  assert_norm (reordered 1);
  assert_norm (reordered 4);
  assert_norm (reordered 65);
  assert_norm (reordered 256);
  assert_norm (not (C.check (add 4 x (num 4 1)) x));
  assert_norm (not (C.check (add 4 x y) (add 4 x x)));
  assert_norm (not (C.check (add 4 (add 4 x y) x) (add 4 x y)));
  assert_norm (not (C.check (add 4 x (num 4 0)) (variable 5 "x")))

fn test_ast_certificates ()
  requires emp
  ensures emp
{
  lemma_cases ();
  let identity = check_bitvector_rewrite (add 4 x (num 4 0)) x;
  assert (pure identity);
  let product = check_bitvector_rewrite (binary 4 BV.op_mul x (num 4 1)) x;
  assert (pure product);
  let wrap_fallback = check_bitvector_rewrite (add 4 (add 4 x (num 4 15)) (num 4 1)) x;
  assert (pure wrap_fallback);
  let commute_fallback = check_bitvector_rewrite (add 4 x y) (add 4 y x);
  assert (pure commute_fallback);
  let p1 = check_bitvector_rewrite
    (add 1 (add 1 (variable 1 "x") (variable 1 "y")) (variable 1 "x"))
    (add 1 (variable 1 "x") (add 1 (variable 1 "x") (variable 1 "y")));
  assert (pure p1);
  let p4 = check_bitvector_rewrite (add 4 (add 4 x y) x) (add 4 x (add 4 x y));
  assert (pure p4);
  let p65 = check_bitvector_rewrite
    (add 65 (add 65 (variable 65 "x") (variable 65 "y")) (variable 65 "x"))
    (add 65 (variable 65 "x") (add 65 (variable 65 "x") (variable 65 "y")));
  assert (pure p65);
  let p256 = check_bitvector_rewrite
    (add 256 (add 256 (variable 256 "x") (variable 256 "y")) (variable 256 "x"))
    (add 256 (variable 256 "x") (add 256 (variable 256 "x") (variable 256 "y")));
  assert (pure p256);
  let wrong_constant = check_bitvector_rewrite (add 4 x (num 4 1)) x;
  assert (pure (not wrong_constant));
  let wrong_atom = check_bitvector_rewrite (add 4 x y) (add 4 x x);
  assert (pure (not wrong_atom));
  let dropped_duplicate = check_bitvector_rewrite (add 4 (add 4 x y) x) (add 4 x y);
  assert (pure (not dropped_duplicate));
  let wrong_sort = check_bitvector_rewrite (add 4 x (num 4 0)) (variable 5 "x");
  assert (pure (not wrong_sort));
}

let empty : node = {
  id = 0ul; op = 0ul; sort_tag = 4ul; width = 0ul; arity = 0ul; parameters = 0ul;
  arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; high = 0ul; low = 0ul;
  number = I.zero; number_valid = false; value = 0ul; value_valid = false; constant = 0ul; power = 0ul
}
let shift (w amount:N.t) : request = {
  source = { empty with id = 3ul; op = 22ul; sort_tag = 3ul; width = w;
                       arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  left = { empty with id = 1ul; sort_tag = 3ul; width = w };
  right = { empty with id = 2ul; op = 76ul; sort_tag = 3ul; width = w;
                      parameters = 2ul; value_valid = true; value = amount };
  target = empty; factor = empty; atom = empty; bound = empty;
  third = empty; right0 = empty; right1 = empty;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false
}

fn check_bitvector_plan (p:request) (r:plan)
  requires emp
  returns accepted:bool
  ensures pure (accepted == (r.kind <> 0ul && P.checked p r) /\ (accepted ==> P.valid p r))
{
  let accepted = r.kind <> 0ul && P.checked p r;
  if (accepted) {
    P.checked_sound p r;
    true
  } else {
    false
  }
}

let lemma_plans () : Lemma (
  (V.reduce (shift 1ul 1ul)).kind = 116ul /\
  (V.reduce (shift 4ul 1ul)).kind = 148ul /\
  (V.reduce (shift 65ul 1ul)).kind = 148ul /\
  (V.reduce (shift 256ul 255ul)).kind = 148ul /\
  (V.reduce (shift 1ul 1ul)).kind <> 0ul /\
  (V.reduce (shift 4ul 1ul)).kind <> 0ul /\
  (V.reduce (shift 65ul 1ul)).kind <> 0ul /\
  (V.reduce (shift 256ul 255ul)).kind <> 0ul /\
  P.checked (shift 1ul 1ul) (V.reduce (shift 1ul 1ul)) /\
  P.checked (shift 4ul 1ul) (V.reduce (shift 4ul 1ul)) /\
  P.checked (shift 65ul 1ul) (V.reduce (shift 65ul 1ul)) /\
  P.checked (shift 256ul 255ul) (V.reduce (shift 256ul 255ul)) /\
  not (P.checked (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with high = 2ul }) /\
  not (P.checked (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with opcode = 21ul })) =
  assert_norm ((V.reduce (shift 1ul 1ul)).kind = 116ul);
  assert_norm ((V.reduce (shift 4ul 1ul)).kind = 148ul);
  assert_norm ((V.reduce (shift 65ul 1ul)).kind = 148ul);
  assert_norm ((V.reduce (shift 256ul 255ul)).kind = 148ul);
  assert_norm ((V.reduce (shift 1ul 1ul)).kind <> 0ul);
  assert_norm ((V.reduce (shift 4ul 1ul)).kind <> 0ul);
  assert_norm ((V.reduce (shift 65ul 1ul)).kind <> 0ul);
  assert_norm ((V.reduce (shift 256ul 255ul)).kind <> 0ul);
  assert_norm (P.checked (shift 1ul 1ul) (V.reduce (shift 1ul 1ul)));
  assert_norm (P.checked (shift 4ul 1ul) (V.reduce (shift 4ul 1ul)));
  assert_norm (P.checked (shift 65ul 1ul) (V.reduce (shift 65ul 1ul)));
  assert_norm (P.checked (shift 256ul 255ul) (V.reduce (shift 256ul 255ul)));
  assert_norm (not (P.checked (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with high = 2ul }));
  assert_norm (not (P.checked (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with opcode = 21ul }))

fn test_plan_certificates ()
  requires emp
  ensures emp
{
  lemma_plans ();
  let w1 = check_bitvector_plan (shift 1ul 1ul) (V.reduce (shift 1ul 1ul));
  assert (pure w1);
  let w4 = check_bitvector_plan (shift 4ul 1ul) (V.reduce (shift 4ul 1ul));
  assert (pure w4);
  let w65 = check_bitvector_plan (shift 65ul 1ul) (V.reduce (shift 65ul 1ul));
  assert (pure w65);
  let w256 = check_bitvector_plan (shift 256ul 255ul) (V.reduce (shift 256ul 255ul));
  assert (pure w256);
  let wrong_amount = check_bitvector_plan (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with high = 2ul };
  assert (pure (not wrong_amount));
  let wrong_opcode = check_bitvector_plan (shift 4ul 1ul) { (V.reduce (shift 4ul 1ul)) with opcode = 21ul };
  assert (pure (not wrong_opcode));
  let missing = check_bitvector_plan (shift 4ul 1ul) (failed ());
  assert (pure (not missing));
}
