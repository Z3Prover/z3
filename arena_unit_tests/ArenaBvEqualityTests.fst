module ArenaBvEqualityTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module E = Z3.Bv.Equality
module R = Z3.Proof.Clause

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let extract (w:pos) (high low:nat) (x:expr) : expr =
  App { decl_name = "extract"; domain = [B.bv_sort w]; range = B.bv_sort (high - low + 1);
        interp = Some B.op_extract; int_params = [w; high; low] } [x]

let conjunction (args:list expr) : expr = App (R.and_decl args) args
let h = variable 4 "h"
let l = variable 4 "l"
let word = variable 8 "word"
let concat_source = R.mk_eq_expr (B.concat 4 4 h l) word
let high_equality = R.mk_eq_expr h (extract 8 7 4 word)
let low_equality = R.mk_eq_expr l (extract 8 3 0 word)
let concat_target = conjunction [high_equality; low_equality]

let concat_partition_cases () : bool =
  let a = variable 4 "a" in
  let b = variable 4 "b" in
  E.check concat_source concat_target &&
  E.check concat_target concat_source &&
  E.check concat_source (conjunction [low_equality; high_equality]) &&
  not (E.check concat_source high_equality) &&
  not (E.check concat_source
    (conjunction [high_equality; R.mk_eq_expr l (extract 8 4 1 word)])) &&
  E.check (R.mk_eq_expr (B.concat 4 4 h l) (B.concat 4 4 a b))
    (conjunction [R.mk_eq_expr l b; R.mk_eq_expr h a])

let literal_pair (value:int) : expr & expr =
  let x = variable 2 "x" in
  let y = variable 2 "y" in
  let source = B.concat 2 6 (B.literal 2 2)
    (B.concat 2 4 x (B.concat 2 2 (B.literal 2 3) y)) in
  R.mk_eq_expr source (B.literal 8 158),
  R.mk_eq_expr (B.concat 2 2 x y) (B.literal 4 value)

let interleaved_literal_case () : bool =
  let a, b = literal_pair 6 in
  let _, wrong = literal_pair 7 in
  E.check a b && not (E.check a wrong)

let bitblast_pair (complete:bool) : expr & expr =
  let a = variable 4 "a" in
  let b = variable 4 "b" in
  let x = App { decl_name = "bvor"; domain = [B.bv_sort 4; B.bv_sort 4];
                range = B.bv_sort 4; interp = Some B.op_or; int_params = [4] } [a; b] in
  let zero_bit (k:nat) = R.mk_eq_expr (extract 4 k k x) (B.literal 1 0) in
  R.mk_eq_expr x (B.literal 4 0),
  conjunction (if complete then [zero_bit 3; zero_bit 0; zero_bit 2; zero_bit 1]
               else [zero_bit 3; zero_bit 0; zero_bit 2])

let bitblast_case () : bool =
  let a, b = bitblast_pair true in
  let _, wrong = bitblast_pair false in
  E.check a b && not (E.check a wrong)

let wide_pair (w:pos{w > 1}) : expr & expr =
  let high = variable 1 "high" in
  let low = variable (w - 1) "low" in
  let x = variable w "wide" in
  R.mk_eq_expr (B.concat 1 (w - 1) high low) x,
  conjunction [R.mk_eq_expr high (extract w (w - 1) (w - 1) x);
               R.mk_eq_expr low (extract w (w - 2) 0 x)]

let bounds_and_metadata () : bool =
  let a, b = wide_pair 65 in
  let too_wide, target = wide_pair 257 in
  let malformed = App {(R.eq_decl (B.bv_sort 4)) with interp = None} [h; h] in
  E.check a b &&
  not (E.check too_wide target) &&
  not (E.check malformed R.true_expr)

let test_equalities () : Lemma True =
  assert_norm (concat_partition_cases ());
  assert_norm (interleaved_literal_case ());
  assert_norm (bitblast_case ());
  assert_norm (bounds_and_metadata ())
