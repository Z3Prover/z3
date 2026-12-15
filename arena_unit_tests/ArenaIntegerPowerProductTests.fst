module ArenaIntegerPowerProductTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Arith.Linear.Syntax
module O = Z3.Ast.Operators
module P = Z3.Arith.Integer.RewritePowerProduct
module PS = Z3.Arith.Real.RewriteProductSign
module C = Z3.Proof.Clause
module T = Z3.Semantics.Core
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let num (n:int) =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []
let x = atom A.int_s "power-product.x"
let y = atom A.int_s "power-product.y"
let mul_decl (xs:list expr) =
  { decl_name = "*"; domain = L.map get_sort xs; range = A.int_s;
    interp = Some Z3.Ast.Tags.op_arith_mul; int_params = [] }
let mul (xs:list expr) = App (mul_decl xs) xs
let pow (base exponent:expr) = App O.int_power_decl [base; exponent]
let rec copies (n:nat) (base:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else base :: copies (n - 1) base
let sum =
  App { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_arith_add; int_params = [] } [x; y]
let function_base =
  App { decl_name = "power-product.f"; domain = [A.int_s]; range = A.int_s;
        interp = None; int_params = [] } [x]
let positive_cases : list (expr & expr) = [
  (pow x (num 2), mul [x; x]);
  (pow x (num 3), mul [x; x; x]);
  (pow x (num 4), mul [x; x; x; x]);
  (mul [x; x; x], pow x (num 3));
  (pow sum (num 3), mul [sum; sum; sum]);
  (pow function_base (num 2), mul [function_base; function_base]);
  (pow x (num 64), mul (copies 64 x));
  (pow (num 1) y, num 1);
  (pow x (num 0), num 1);
  (pow x (num 1), x);
  (pow (num 0) (num 0), num 1);
  (pow (num 2) (num 3), num 8)
]
let real_x = atom A.real_s "power-product.real-x"
let real_three =
  App { decl_name = "num"; domain = []; range = A.real_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [3; 1] } []
let bad_cases : list (expr & expr) = [
  (pow x (num 3), mul [x; x]);
  (pow x (num 3), mul [x; x; y]);
  (pow x y, mul [x; x; x]);
  (pow x (num (-3)), mul [x; x; x]);
  (pow x (num 65), mul (copies 65 x));
  (App { O.int_power_decl with interp = None } [x; num 3], mul [x; x; x]);
  (App { O.int_power_decl with int_params = [0] } [x; num 3], mul [x; x; x]);
  (App { O.int_power_decl with decl_name = "other" } [x; num 3], mul [x; x; x]);
  (pow x (num 3), App { (mul_decl [x; x; x]) with interp = None } [x; x; x]);
  (pow x (num 3), App { (mul_decl [x; x; x]) with int_params = [0] } [x; x; x]);
  (pow x (num 3), App (mul_decl [x; x]) [x; x; x]);
  (App { O.int_power_decl with domain = [A.real_s; A.real_s]; range = A.real_s }
    [real_x; real_three],
   App { (mul_decl [real_x; real_x; real_x]) with range = A.real_s }
    [real_x; real_x; real_x]);
  (pow real_x (num 3), mul [real_x; real_x; real_x]);
  (pow x (num 4), mul [pow x (num 2); pow x (num 2)])
]
let equal_zero (e:expr) = App (C.eq_decl A.int_s) [e; num 0]
let zero_equal (e:expr) = App (C.eq_decl A.int_s) [num 0; e]
let zero_cases : list (expr & expr) = [
  (equal_zero (mul [x; x]), equal_zero x);
  (equal_zero (mul (copies 5 x)), equal_zero x);
  (equal_zero (mul (copies 64 x)), equal_zero x);
  (equal_zero x, equal_zero (mul [x; x; x]));
  (zero_equal (mul [x; x; x; x]), zero_equal x);
  (equal_zero (mul [x; x; x]), zero_equal x);
  (equal_zero (mul [sum; sum; sum]), equal_zero sum);
  (equal_zero (mul [function_base; function_base]), equal_zero function_base)
]
let real_zero =
  App { decl_name = "num"; domain = []; range = A.real_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [0; 1] } []
let zero_bad_cases : list (expr & expr) = [
  (equal_zero (mul [x; x; y]), equal_zero x);
  (equal_zero (mul [x; x; x]), equal_zero y);
  (App (C.eq_decl A.int_s) [mul [x; x; x]; num 1], equal_zero x);
  (equal_zero (mul (copies 65 x)), equal_zero x);
  (App (C.eq_decl A.real_s)
     [App { (mul_decl [real_x; real_x]) with range = A.real_s } [real_x; real_x];
      real_zero],
   App (C.eq_decl A.real_s) [real_x; real_zero]);
  (equal_zero (App (mul_decl [x; x]) [x; x; x]), equal_zero x);
  (equal_zero (App { (mul_decl [x; x; x]) with interp = None } [x; x; x]), equal_zero x);
  (App { (C.eq_decl A.int_s) with int_params = [1] } [mul [x; x; x]; num 0], equal_zero x)
]
let nonnegative (e:expr) =
  App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
        interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] } [e; num 0]
let sign_cases : list (expr & expr) = [
  (nonnegative (pow x (num 3)), nonnegative x);
  (nonnegative (pow x (num 11)), nonnegative x);
  (nonnegative x, nonnegative (pow x (num 3)));
  (nonnegative (pow x (num 63)), nonnegative x);
  (nonnegative (pow sum (num 3)), nonnegative sum);
  (nonnegative (pow function_base (num 3)), nonnegative function_base)
]
let sign_bad_cases : list (expr & expr) = [
  (nonnegative (pow x (num 4)), nonnegative x);
  (nonnegative (pow x (num 65)), nonnegative x);
  (nonnegative (pow x (num (-3))), nonnegative x);
  (nonnegative (pow x y), nonnegative x);
  (nonnegative (pow x (num 3)), nonnegative y);
  (App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
     [pow x (num 3); num 1], nonnegative x);
  (App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [1] }
     [pow x (num 3); num 0], nonnegative x);
  (App { decl_name = ">="; domain = [A.real_s; A.real_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
     [App { O.int_power_decl with domain = [A.real_s; A.real_s];
            range = A.real_s; decl_name = "^" } [real_x; real_three]; real_zero],
   App { decl_name = ">="; domain = [A.real_s; A.real_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] } [real_x; real_zero])
]

let binary_mul (a b:expr) =
  App { (mul_decl [a; b]) with interp = Some Z3.Ast.Tags.op_mul } [a; b]
let product_sign_cases : list (expr & expr) = [
  (nonnegative (binary_mul y (pow x (num 3))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow x (num 11))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y x), nonnegative (binary_mul y (pow x (num 3))));
  (nonnegative (binary_mul y (pow x (num 63))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul (num 0) (pow x (num 3))), nonnegative (binary_mul (num 0) x));
  (nonnegative (binary_mul (num (-1)) (pow x (num 3))), nonnegative (binary_mul (num (-1)) x));
  (nonnegative (binary_mul y (pow sum (num 3))), nonnegative (binary_mul y sum));
  (nonnegative (binary_mul y (pow function_base (num 3))), nonnegative (binary_mul y function_base));
  (nonnegative (binary_mul (num (-1)) (pow (num (-2)) (num 3))),
   nonnegative (binary_mul (num (-1)) (num (-2))));
  (nonnegative (binary_mul y (pow (num 0) (num 3))), nonnegative (binary_mul y (num 0)))
]
let product_sign_bad_cases : list (expr & expr) = [
  (nonnegative (binary_mul y (pow x (num 4))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow x (num 65))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow x (num (-3)))), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow x y)), nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow x (num 3))), nonnegative (binary_mul y y));
  (nonnegative (binary_mul y (pow x (num 3))), nonnegative (binary_mul x x));
  (nonnegative (binary_mul y (pow x (num 3))), nonnegative x);
  (nonnegative (App { (mul_decl [y; pow x (num 3)]) with interp = None } [y; pow x (num 3)]),
   nonnegative (binary_mul y x));
  (nonnegative (App { (mul_decl [y; pow x (num 3)]) with int_params = [1] } [y; pow x (num 3)]),
   nonnegative (binary_mul y x));
  (nonnegative (App (mul_decl [y; x; x]) [y; pow x (num 3)]),
   nonnegative (binary_mul y x));
  (App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] }
     [binary_mul y (pow x (num 3)); num 1], nonnegative (binary_mul y x));
  (nonnegative (binary_mul y (pow real_x (num 3))), nonnegative (binary_mul y real_x))
]

let or_pair (a b:expr) = App (C.or_decl [a; b]) [a; b]
let product_ge_result (a b zero:expr) =
  or_pair (PS.same_signs a b zero)
    (or_pair (C.mk_eq_expr a zero) (C.mk_eq_expr b zero))
let real_y = atom A.real_s "power-product.real-y"
let product_ge_cases : list (expr & expr) = [
  (nonnegative (binary_mul y x), product_ge_result y x (num 0));
  (nonnegative (binary_mul x y), product_ge_result x y (num 0));
  (nonnegative (binary_mul (num 0) x), product_ge_result (num 0) x (num 0));
  (PS.nonnegative
     (App { (mul_decl [real_x; real_y]) with range = A.real_s } [real_x; real_y]) real_zero,
   product_ge_result real_x real_y real_zero)
]
let product_ge_bad_cases : list (expr & expr) = [
  (nonnegative (binary_mul y x), PS.same_signs y x (num 0));
  (nonnegative (binary_mul y x),
   or_pair (PS.different_signs y x (num 0)) (or_pair (equal_zero y) (equal_zero x)));
  (PS.nonnegative (binary_mul y x) (num 1), product_ge_result y x (num 0));
  (nonnegative (binary_mul y x), product_ge_result y x (num 1));
  (nonnegative (binary_mul y x), product_ge_result y y (num 0));
  (App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
         interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [1] }
     [binary_mul y x; num 0], product_ge_result y x (num 0))
]

let e = atom A.int_s "power-product.exponent"
let common_power_product (a b exponent:expr) =
  binary_mul (pow a exponent) (pow b exponent)
let common_power_merged (a b exponent:expr) = pow (binary_mul a b) exponent
let common_exponent_cases : list (expr & expr) = [
  (common_power_product x y e, common_power_merged x y e);
  (common_power_merged x y e, common_power_product x y e);
  (common_power_product x y (num 0), common_power_merged x y (num 0));
  (common_power_product x y (num 1), common_power_merged x y (num 1));
  (common_power_product x y (num (-1)), common_power_merged x y (num (-1)));
  (common_power_product (num 0) (num 2) (num (-3)),
   common_power_merged (num 0) (num 2) (num (-3)));
  (common_power_product (num (-1)) (num (-1)) (num (-3)),
   common_power_merged (num (-1)) (num (-1)) (num (-3)));
  (common_power_product (num (-1)) (num 2) (num (-4)),
   common_power_merged (num (-1)) (num 2) (num (-4)));
  (common_power_product (num (-2)) (num (-2)) (num (-3)),
   common_power_merged (num (-2)) (num (-2)) (num (-3)));
  (common_power_product function_base y sum, common_power_merged function_base y sum)
]
let common_exponent_bad_cases : list (expr & expr) = [
  (binary_mul (pow x e) (pow y x), common_power_merged x y e);
  (common_power_product x y e, common_power_merged x x e);
  (common_power_product x y e, common_power_merged x y x);
  (common_power_product x y e, pow x e);
  (App { (mul_decl [pow x e; pow y e]) with interp = None } [pow x e; pow y e],
   common_power_merged x y e);
  (App { (mul_decl [pow x e; pow y e]) with int_params = [1] } [pow x e; pow y e],
   common_power_merged x y e);
  (binary_mul (App { O.int_power_decl with interp = None } [x; e]) (pow y e),
   common_power_merged x y e);
  (binary_mul (App { O.int_power_decl with int_params = [1] } [x; e]) (pow y e),
   common_power_merged x y e);
  (common_power_product x y e,
   App { O.int_power_decl with decl_name = "other" } [binary_mul x y; e]);
  (common_power_product x y e,
   pow (App { (mul_decl [x; y]) with interp = None } [x; y]) e);
  (common_power_product real_x real_y e, common_power_merged real_x real_y e);
  (common_power_product x y real_three, common_power_merged x y real_three)
]

let binary_add (a b:expr) =
  App { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_plus; int_params = [] } [a; b]
let less_than (a b:expr) =
  App { decl_name = "<"; domain = [A.int_s; A.int_s]; range = bool_sort;
        interp = Some Z3.Ast.Tags.op_arith_lt; int_params = [] } [a; b]
let and_pair (a b:expr) = App (C.and_decl [a; b]) [a; b]
let choose (c a b:expr) = App (T.ite_decl A.int_s) [c; a; b]
let nonunit (base:expr) =
  C.mk_not_expr (or_pair (C.mk_eq_expr base (num 1)) (C.mk_eq_expr base (num (-1))))
let negative_exponents (a b:expr) = or_pair (less_than a (num 0)) (less_than b (num 0))
let common_base_guard (base a b:expr) = and_pair (nonunit base) (negative_exponents a b)
let common_base_product (base a b:expr) = binary_mul (pow base a) (pow base b)
let common_base_target (base a b:expr) =
  choose (common_base_guard base a b) (num 0) (pow base (binary_add a b))
let common_base_cases : list (expr & expr) = [
  (common_base_product (num 2) x y, common_base_target (num 2) x y);
  (common_base_product x e y, common_base_target x e y);
  (common_base_target (num 2) x y, common_base_product (num 2) x y);
  (common_base_product (num 1) x y, common_base_target (num 1) x y);
  (common_base_product (num (-1)) x y, common_base_target (num (-1)) x y);
  (common_base_product (num 0) x y, common_base_target (num 0) x y);
  (common_base_product (num 2) (num (-1)) (num 1), common_base_target (num 2) (num (-1)) (num 1));
  (common_base_product (num 2) (num (-1)) (num 2), common_base_target (num 2) (num (-1)) (num 2));
  (common_base_product (num (-1)) (num (-1)) (num 1),
   common_base_target (num (-1)) (num (-1)) (num 1));
  (common_base_product (num (-2)) (num 3) (num 4), common_base_target (num (-2)) (num 3) (num 4));
  (common_base_product (num (-2)) (num (-1)) (num (-2)),
   common_base_target (num (-2)) (num (-1)) (num (-2)));
  (common_base_product function_base sum e, common_base_target function_base sum e)
]
let common_base_bad_cases : list (expr & expr) = [
  (common_base_product x e y, pow x (binary_add e y));
  (common_base_product x e y,
   choose (negative_exponents e y) (num 0) (pow x (binary_add e y)));
  (common_base_product x e y,
   choose (and_pair (nonunit x) (and_pair (less_than e (num 0)) (less_than y (num 0))))
     (num 0) (pow x (binary_add e y)));
  (common_base_product x e y,
   choose (and_pair (C.mk_not_expr (C.mk_eq_expr x (num 1))) (negative_exponents e y))
     (num 0) (pow x (binary_add e y)));
  (common_base_product x e y,
   choose (and_pair
     (C.mk_not_expr (or_pair (C.mk_eq_expr x (num 2)) (C.mk_eq_expr x (num (-1)))))
     (negative_exponents e y)) (num 0) (pow x (binary_add e y)));
  (common_base_product x e y,
   choose (and_pair (nonunit x) (or_pair (less_than e (num 1)) (less_than y (num 0))))
     (num 0) (pow x (binary_add e y)));
  (common_base_product x e y,
   choose (common_base_guard x e y) (num 0) (pow x (binary_add e e)));
  (common_base_product x e y,
   choose (common_base_guard x e y) (num 0) (pow y (binary_add e y)));
  (common_base_product x e y,
   choose (common_base_guard x e y) (num 1) (pow x (binary_add e y)));
  (common_base_product x e y,
   App { (T.ite_decl A.int_s) with int_params = [1] }
     [common_base_guard x e y; num 0; pow x (binary_add e y)]);
  (common_base_product real_x e y, common_base_target real_x e y);
  (common_base_product x real_three y, common_base_target x real_three y)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 40000 && I.v index < 40012) {
    match L.nth positive_cases (I.v index - 40000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40100 && I.v index < 40114) {
    match L.nth bad_cases (I.v index - 40100) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 40200) {
    ArenaReplay.check (Rewrite (pow x (num 3)) (mul [x; x; x]))
      (pow x (num 3)) (mul [x; x; y])
  } else if (I.v index = 40201) {
    ArenaReplay.check
      (Trans (Rewrite (pow x (num 3)) (mul [x; x; x])) (Refl y))
      (pow x (num 3)) y
  } else if (I.v index = 40202) {
    let bad = Rewrite (pow x (num 3)) (mul [x; x; y]);
    ArenaReplay.check (Trans bad (Sym bad)) (pow x (num 3)) (pow x (num 3))
  } else if (I.v index >= 40300 && I.v index < 40308) {
    match L.nth zero_cases (I.v index - 40300) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40400 && I.v index < 40408) {
    match L.nth zero_bad_cases (I.v index - 40400) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40500 && I.v index < 40506) {
    match L.nth sign_cases (I.v index - 40500) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40600 && I.v index < 40608) {
    match L.nth sign_bad_cases (I.v index - 40600) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40700 && I.v index < 40710) {
    match L.nth product_sign_cases (I.v index - 40700) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40800 && I.v index < 40812) {
    match L.nth product_sign_bad_cases (I.v index - 40800) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 40900 && I.v index < 40904) {
    match L.nth product_ge_cases (I.v index - 40900) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 41000 && I.v index < 41006) {
    match L.nth product_ge_bad_cases (I.v index - 41000) {
      Some pair -> { let a, b = pair; if (PS.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 41100 && I.v index < 41110) {
    match L.nth common_exponent_cases (I.v index - 41100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 41200 && I.v index < 41212) {
    match L.nth common_exponent_bad_cases (I.v index - 41200) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 41300 && I.v index < 41312) {
    match L.nth common_base_cases (I.v index - 41300) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 41400 && I.v index < 41412) {
    match L.nth common_base_bad_cases (I.v index - 41400) {
      Some pair -> { let a, b = pair; if (P.check a b) { 1ul } else { 0ul } }
      None -> { 4294967294ul }
    }
  } else {
    4294967294ul
  }
}
