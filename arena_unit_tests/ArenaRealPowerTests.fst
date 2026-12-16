module ArenaRealPowerTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot
module P = Z3.Arith.Real.Power.Model
module RL = Z3.Arith.Real.Semantics
module T = Z3.Semantics.Core

let atom (name:string) =
  App { decl_name = name; domain = []; range = A.real_s; interp = None; int_params = [] } []
let rat (n:int) (d:pos) =
  App { decl_name = "num"; domain = []; range = A.real_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; d] } []
let num (n:int) = rat n 1
let x = atom "real-power.x"
let y = atom "real-power.y"
let pow (a b:expr) = App P.declaration [a; b]
let neg (a:expr) = App { RL.real_minus_decl with domain = [A.real_s] } [a]
let mul (xs:list expr) = App { RL.real_times_decl with domain = L.map get_sort xs } xs
let add (a b:expr) =
  App { decl_name = "+"; domain = [A.real_s; A.real_s]; range = A.real_s;
        interp = Some Z3.Ast.Tags.op_arith_add; int_params = [] } [a; b]
let conditional (e yes no:expr) =
  App (T.ite_decl A.real_s) [App (C.eq_decl A.real_s) [e; num 0]; yes; no]
let reciprocal (e:expr) = App RL.real_divide_decl [num 1; e]
let guarded_reciprocal (e:expr) = conditional e (num 0) (reciprocal e)
let ge_zero (e:expr) =
  App { decl_name = ">="; domain = [A.real_s; A.real_s]; range = bool_sort;
        interp = Some Z3.Ast.Tags.op_arith_ge; int_params = [] } [e; num 0]
let rec copies (n:nat) (a:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else a :: copies (n - 1) a
let positive_cases : list (expr & expr) = [
  (pow (num 1) x, num 1);
  (pow x (num 0), num 1);
  (pow x (num 1), x);
  (pow (num 0) (num 0), num 1);
  (pow (num 0) (num 2), num 0);
  (pow (num 0) (num (-2)), num 0);
  (pow (num 2) (num 3), num 8);
  (pow (num 2) (num (-3)), rat 1 8);
  (pow (num 2) (num (-1)), rat 1 2);
  (pow (num (-2)) (num 3), num (-8));
  (pow (num (-2)) (num (-3)), rat (-1) 8);
  (pow (num (-1)) (num (-3)), num (-1));
  (pow (num (-1)) (num (-2)), num 1);
  (pow (num 1) (num (-3)), num 1);
  (pow (num 0) x, conditional x (num 1) (num 0));
  (pow (num (-2)) (rat 1 2), num 0);
  (pow (num (-2)) (rat 1 4), num 0);
  (pow (rat (-3) 2) (rat 1 2), num 0);
  (pow x (num 2), mul [x; x]);
  (pow x (num 3), mul [x; x; x]);
  (mul [x; x; x], pow x (num 3));
  (pow (add x y) (num 3), mul [add x y; add x y; add x y]);
  (mul [pow x (num 2); pow x (num 3)], pow x (num 5));
  (pow x (num 5), mul [pow x (num 2); pow x (num 3)]);
  (ge_zero (pow (num 2) x), C.true_expr);
  (ge_zero (pow (rat 1 2) x), C.true_expr);
  (pow x (num 8), mul (copies 8 x));
  (pow x (num 3), mul [x; mul [x; x]]);
  (pow x (num 2), add (mul [x; x]) (num 0));
  (pow x (num 2), add (mul [x; x]) (mul [num 0; y]));
  (pow x (num (-1)), guarded_reciprocal x);
  (pow (num 2) (num (-1)), guarded_reciprocal (num 2));
  (pow (num 0) (num (-1)), guarded_reciprocal (num 0));
  (pow (num (-2)) (num (-1)), guarded_reciprocal (num (-2)))
]
let int_num (n:int) =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []
let negative_cases : list (expr & expr) = [
  (pow (num 1) x, num 0);
  (pow x (num 0), num 0);
  (pow x (num 1), y);
  (pow (num 0) (num 0), num 0);
  (pow (num 0) x, conditional x (num 0) (num 1));
  (pow (num 2) (num (-3)), num 0);
  (pow (num 2) (num (-3)), rat 1 2);
  (pow (num (-2)) (num 3), num 8);
  (pow (num (-2)) (rat 1 3), num 0);
  (pow (num (-2)) (rat 3 2), num 0);
  (App { P.declaration with decl_name = "spoofed-power" } [x; num 3], mul [x; x; x]);
  (App { P.declaration with decl_name = "**" } [x; num 3], mul [x; x; x]);
  (App { P.declaration with interp = None } [x; num 3], mul [x; x; x]);
  (App { P.declaration with int_params = [0] } [x; num 3], mul [x; x; x]);
  (App { P.declaration with domain = [A.int_s; A.int_s] } [int_num 2; int_num 3], num 8);
  (App { P.declaration with range = A.int_s } [x; num 3], int_num 3);
  (App { P.declaration with domain = [A.real_s] } [x], x);
  (pow x (num 3), mul [x; x]);
  (pow x (num 3), mul [x; x; y]);
  (pow x (num 65), mul (copies 65 x));
  (mul [pow x (num 2); pow y (num 3)], pow x (num 5));
  (mul [pow x (num 2); pow x (num 3)], pow x (num 6));
  (ge_zero (pow (num (-2)) x), C.true_expr);
  (ge_zero (pow (num 0) x), C.true_expr);
  (pow x (num (-2)), mul [x; x]);
  (pow (num 2) (num 65), num 36893488147419103232);
  (pow x (num (-1)), conditional y (num 0) (reciprocal x));
  (pow x (num (-1)), conditional x (num 1) (reciprocal x));
  (pow x (num (-1)), conditional x (num 0) (reciprocal y))
]
let guarded_power (e:expr) (n:pos) =
  conditional e (num 0) (pow (reciprocal e) (num n))
let composition_cases : list (expr & expr) = [
  (pow x (num (-2)), guarded_power x 2);
  (pow x (num (-64)), guarded_power x 64);
  (pow (num 0) (num (-2)), guarded_power (num 0) 2);
  (pow (num (-2)) (num (-3)), guarded_power (num (-2)) 3);
  (pow (pow x (num 2)) (num 3), pow x (num 6));
  (pow (pow x (num 2)) (num (-3)), pow x (num (-6)));
  (pow (pow x (num 1)) (num (-2)), pow x (num (-2)));
  (pow (pow x (num 8)) (num 8), pow x (num 64));
  (pow (pow x (num 8)) (num (-8)), pow x (num (-64)));
  (pow x (num 6), pow (pow x (num 2)) (num 3));
  (pow x (rat 3 2), pow (pow x (rat 1 2)) (num 3));
  (pow (num 0) (rat 3 2), pow (pow (num 0) (rat 1 2)) (num 3));
  (pow (num (-2)) (rat 3 2), pow (pow (num (-2)) (rat 1 2)) (num 3));
  (pow (num 4) (rat 1 2), num 2);
  (pow (num 8) (rat 1 3), num 2);
  (pow (num 81) (rat 1 4), num 3);
  (pow (num 0) (rat 1 2), num 0);
  (pow (num 65536) (rat 1 16), num 2)
]
let composition_negative_cases : list (expr & expr) = [
  (pow x (num (-2)), guarded_reciprocal x);
  (pow x (num (-2)), guarded_power x 3);
  (pow x (num (-2)), conditional y (num 0) (pow (reciprocal x) (num 2)));
  (pow x (num (-2)), conditional x (num 0)
    (pow (App RL.real_divide_decl [num 2; x]) (num 2)));
  (pow x (num (-65)), guarded_power x 65);
  (pow (pow x (num 2)) (num 3), pow x (num 5));
  (pow (pow x (num (-2))) (num 2), pow x (num (-4)));
  (pow (pow x (num 2)) (rat 1 2), x);
  (pow (pow x (num 9)) (num 8), pow x (num 72));
  (pow (pow x (num 2)) (num 3), pow y (num 6));
  (pow x (rat 3 2), pow (pow x (rat 1 2)) (num 2));
  (pow x (rat 3 2), pow (pow x (rat 1 3)) (num 3));
  (pow (num 4) (rat 1 2), num (-2));
  (pow (num 9) (rat 1 2), num 2);
  (pow (num (-8)) (rat 1 3), num (-2));
  (pow (num 131072) (rat 1 17), num 2);
  (pow (num 2) (rat 1 2), num 2);
  (pow x (num (-2)), conditional x (num 0)
    (pow (App { RL.real_divide_decl with int_params = [1] } [num 1; x]) (num 2)))
]
let algebraic_cases : list (expr & expr) = [
  (pow (neg (pow (num 2) (rat 1 2))) (rat 1 2), num 0);
  (pow (neg (pow (num 3) (rat 1 2))) (rat 1 4), num 0);
  (pow (neg (pow (num 2) x)) (rat 1 2), num 0);
  (pow (neg (pow (rat 1 2) x)) (rat 1 2), num 0)
]
let algebraic_negative_cases : list (expr & expr) = [
  (pow (pow (num 2) (rat 1 2)) (rat 1 2), num 0);
  (pow (neg (pow (num (-2)) (rat 1 2))) (rat 1 2), num 0);
  (pow (neg (pow (num 2) (rat 1 2))) (rat 1 3), num 0);
  (pow (neg (pow (num 2) (rat 1 2))) (rat 1 2), num 1);
  (pow (neg (pow (num 0) x)) (rat 1 2), num 0);
  (pow (neg (App { P.declaration with interp = None } [num 2; rat 1 2])) (rat 1 2), num 0);
  (pow (App { RL.real_minus_decl with domain = [A.real_s]; decl_name = "spoofed-minus" }
    [pow (num 2) (rat 1 2)]) (rat 1 2), num 0);
  (pow (App { RL.real_minus_decl with domain = [A.real_s]; int_params = [1] }
    [pow (num 2) (rat 1 2)]) (rat 1 2), num 0);
  (pow (atom "RootObject") (rat 1 2), num 0)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 43000 && I.v index < 43034) {
    match L.nth positive_cases (I.v index - 43000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 43100 && I.v index < 43129) {
    match L.nth negative_cases (I.v index - 43100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 43300 && I.v index < 43318) {
    match L.nth composition_cases (I.v index - 43300) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 43400 && I.v index < 43418) {
    match L.nth composition_negative_cases (I.v index - 43400) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 43500 && I.v index < 43504) {
    match L.nth algebraic_cases (I.v index - 43500) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 43600 && I.v index < 43609) {
    match L.nth algebraic_negative_cases (I.v index - 43600) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 43200) {
    let a = pow x (num 3);
    let b = mul [x; x; x];
    ArenaReplay.check (Rewrite a b) a (num 0)
  } else if (I.v index = 43201) {
    let a = pow x (num 3);
    let b = mul [x; x; x];
    let c = pow x (num 2);
    let d = mul [x; x];
    ArenaReplay.check (Trans (Rewrite a b) (Rewrite c d)) a d
  } else if (I.v index = 43202) {
    let a = pow x (num 3);
    let b = mul [x; x];
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else {
    4294967294ul
  }
}
