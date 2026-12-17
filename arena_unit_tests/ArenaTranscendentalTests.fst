module ArenaTranscendentalTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module U = Z3.Arith.Transcendental.InverseDispatch
module X = Z3.Arith.Transcendental.RewriteDispatch
module A = Z3.Arith.Linear.Syntax

let atom (name:string) : expr =
  App { decl_name = name; domain = []; range = A.real_s; interp = None; int_params = [] } []
let x = atom "trans-x"
let y = atom "trans-y"
let zero = X.number 0
let one = X.number 1
let expanded (e:expr) = X.division (X.unary X.Sin e) (X.unary X.Cos e)
let positive_cases : list (expr & expr) = [
  (X.unary X.Exp zero, one);
  (X.unary X.Log one, zero);
  (X.unary X.Log (X.unary X.Exp x), x);
  (X.unary X.Sin zero, zero);
  (X.unary X.Cos zero, one);
  (X.unary X.Tan zero, zero);
  (X.unary X.Tan x, expanded x);
  (expanded x, X.unary X.Tan x);
  (X.unary X.Log (X.unary X.Exp (X.number (-7))), X.number (-7));
  (X.unary X.Tan (X.unary X.Log x), expanded (X.unary X.Log x))
]
let rec wrapped (n:nat) (e:expr) : Tot expr (decreases n) =
  if n = 0 then e
  else App { decl_name = "opaque"; domain = [A.real_s]; range = A.real_s;
             interp = None; int_params = [] } [wrapped (n - 1) e]
let large = wrapped 130 x
let free = Var 0 A.real_s
let negative_cases : list (expr & expr) = [
  (X.unary X.Sin zero, one);
  (X.unary X.Cos zero, zero);
  (X.unary X.Exp zero, zero);
  (X.unary X.Log one, one);
  (X.unary X.Log (X.unary X.Exp x), y);
  (X.unary X.Exp (X.unary X.Log x), x);
  (X.unary X.Log zero, zero);
  (X.unary X.Log (X.number (-1)), zero);
  (X.unary X.Tan x, x);
  (X.unary X.Tan x, X.division (X.unary X.Sin x) (X.unary X.Sin x));
  (App { (X.declaration X.Sin) with decl_name = "spoofed" } [zero], zero);
  (App { (X.declaration X.Sin) with interp = None } [zero], zero);
  (App { (X.declaration X.Sin) with int_params = [1] } [zero], zero);
  (App { (X.declaration X.Sin) with domain = [A.int_s] } [zero], zero);
  (App { (X.declaration X.Sin) with range = A.int_s } [zero], zero);
  (App { (X.declaration X.Sin) with domain = [A.real_s; A.real_s] } [zero; zero], zero);
  (X.unary X.Log (X.unary X.Exp free), free);
  (X.unary X.Log (X.unary X.Exp large), large);
  (X.unary X.Log (App { (X.declaration X.Exp) with decl_name = "fake-exp" } [x]), x);
  (X.division one zero, zero)
]
let shifted = X.binary X.Subtract x X.two_pi
let phased = X.binary X.Subtract x X.half_pi
let pi_positive_cases : list (expr & expr) = [
  (X.unary X.Sin X.half_pi, one);
  (X.unary X.Cos X.half_pi, zero);
  (X.unary X.Sin X.pi_term, zero);
  (X.unary X.Cos X.pi_term, X.number (-1));
  (X.unary X.Tan X.pi_term, zero);
  (X.unary X.Sin X.two_pi, zero);
  (X.unary X.Cos X.two_pi, one);
  (X.unary X.Tan X.two_pi, zero);
  (X.unary X.Sin x, X.unary X.Sin shifted);
  (X.unary X.Cos x, X.unary X.Cos shifted);
  (X.unary X.Tan x, X.unary X.Tan shifted);
  (X.unary X.Sin x, X.unary X.Cos phased);
  (X.unary X.Cos x, X.binary X.Multiply (X.number (-1)) (X.unary X.Sin phased));
  (X.unary X.Cos phased, X.unary X.Sin x)
]
let pi_negative_cases : list (expr & expr) = [
  (X.unary X.Sin X.half_pi, zero);
  (X.unary X.Cos X.half_pi, one);
  (X.unary X.Sin X.pi_term, one);
  (X.unary X.Cos X.pi_term, one);
  (X.unary X.Tan X.pi_term, one);
  (X.unary X.Sin X.two_pi, one);
  (X.unary X.Tan X.half_pi, zero);
  (X.unary X.Sin (X.binary X.Multiply X.half (App { X.pi_decl with interp = None } [])), one);
  (X.unary X.Cos (App { X.pi_decl with int_params = [1] } []), X.number (-1));
  (X.unary X.Sin (X.binary X.Multiply X.half (App { X.pi_decl with range = A.int_s } [])), one);
  (X.unary X.Sin x, X.unary X.Sin (X.binary X.Subtract x X.pi_term));
  (X.unary X.Tan x, X.unary X.Tan (X.binary X.Subtract x X.pi_term));
  (X.unary X.Sin x, X.unary X.Cos shifted);
  (X.unary X.Cos x, X.unary X.Sin phased);
  (X.unary X.Sin free, X.unary X.Cos (X.binary X.Subtract free X.half_pi));
  (X.unary X.Sin large, X.unary X.Sin (X.binary X.Subtract large X.two_pi))
]
let inverse_positive_cases : list (expr & expr) = [
  (X.unary X.Asin zero, zero);
  (X.unary X.Acos zero, X.half_pi);
  (X.unary X.Acos one, zero);
  (X.unary X.Atan zero, zero);
  (X.unary X.Sin (X.unary X.Asin X.half), X.half);
  (X.unary X.Cos (X.unary X.Acos X.half), X.half);
  (X.unary X.Tan (X.unary X.Atan x), x);
  (X.unary X.Sinh (X.unary X.Asinh x), x);
  (X.unary X.Cosh (X.unary X.Acosh (X.number 2)), X.number 2);
  (X.unary X.Tanh (X.unary X.Atanh X.half), X.half);
  (X.unary X.Sinh zero, zero);
  (X.unary X.Cosh zero, one);
  (X.unary X.Tanh zero, zero);
  (X.unary X.Asinh zero, zero);
  (X.unary X.Acosh one, zero);
  (X.unary X.Atanh zero, zero)
]
let inverse_negative_cases : list (expr & expr) = [
  (X.unary X.Asin zero, one);
  (X.unary X.Acos zero, zero);
  (X.unary X.Sin (X.unary X.Asin (X.number 2)), X.number 2);
  (X.unary X.Cos (X.unary X.Acos (X.number (-2))), X.number (-2));
  (X.unary X.Cosh (X.unary X.Acosh zero), zero);
  (X.unary X.Tanh (X.unary X.Atanh one), one);
  (X.unary X.Tanh (X.unary X.Atanh (X.number (-1))), X.number (-1));
  (X.unary X.Sin (X.unary X.Atan x), x);
  (X.unary X.Tan (X.unary X.Asin x), x);
  (X.unary X.Sinh (X.unary X.Acosh (X.number 2)), X.number 2);
  (X.unary X.Cosh (X.unary X.Asinh x), x);
  (X.unary X.Tanh (X.unary X.Atan x), x);
  (App { (X.declaration X.Asin) with interp = None } [zero], zero);
  (App { (X.declaration X.Asin) with interp = Some 1207 } [zero], zero);
  (App { (X.declaration X.Asin) with int_params = [1] } [zero], zero);
  (App { (X.declaration X.Asin) with domain = [A.int_s] } [zero], zero);
  (App { (X.declaration X.Asin) with range = A.int_s } [zero], zero);
  (App { (X.declaration X.Asin) with domain = [A.real_s; A.real_s] } [zero; zero], zero);
  (X.unary X.Sin (X.unary X.Asin free), free);
  (X.unary X.Sinh (X.unary X.Asinh large), large);
  (X.unary X.Asin (X.number 2), zero);
  (X.unary X.Acos (X.number (-2)), X.pi_term);
  (X.unary X.Atanh one, zero);
  (X.unary X.Sin (App { (X.declaration X.Asin) with decl_name = "fake-asin" } [X.half]), X.half)
]

let negative (e:expr) = X.binary X.Multiply (X.number (-1)) e
let special_positive_cases : list (expr & expr) = [
  (X.unary X.Sin (X.scaled_pi 1 6), X.half);
  (X.unary X.Cos (X.scaled_pi 1 3), X.half);
  (X.unary X.Asin one, X.half_pi);
  (X.unary X.Acos (X.number (-1)), X.pi_term);
  (X.unary X.Atan one, X.scaled_pi 1 4);
  (X.unary X.Asin (negative x), negative (X.unary X.Asin x));
  (X.unary X.Atan (negative x), negative (X.unary X.Atan x));
  (X.unary X.Sinh (negative x), negative (X.unary X.Sinh x));
  (X.unary X.Cosh (negative x), X.unary X.Cosh x);
  (X.unary X.Tanh (negative x), negative (X.unary X.Tanh x));
  (X.unary X.Asin (negative x), X.negate (X.unary X.Asin x));
  (X.unary X.Atan (negative x), X.negate (X.unary X.Atan x));
  (X.unary X.Sinh (negative x), X.negate (X.unary X.Sinh x));
  (X.unary X.Tanh (negative x), X.negate (X.unary X.Tanh x))
]
let special_negative_cases : list (expr & expr) = [
  (X.unary X.Sin (X.scaled_pi 1 6), one);
  (X.unary X.Cos (X.scaled_pi 1 3), zero);
  (X.unary X.Asin one, zero);
  (X.unary X.Acos (X.number (-1)), zero);
  (X.unary X.Atan one, X.half_pi);
  (X.unary X.Sin (X.scaled_pi 1 5), X.half);
  (X.unary X.Tan (X.scaled_pi 1 4), one);
  (X.unary X.Tan (X.binary X.Add x X.pi_term), X.unary X.Tan x);
  (X.unary X.Asin (X.binary X.Multiply (X.number (-2)) x), negative (X.unary X.Asin x));
  (X.unary X.Cosh (negative x), negative (X.unary X.Cosh x));
  (X.unary X.Sinh (negative x), X.unary X.Sinh x);
  (X.unary X.Exp (negative x), negative (X.unary X.Exp x));
  (X.unary X.Asin (App { (X.arithmetic_decl X.Multiply) with interp = None }
    [X.number (-1); x]), negative (X.unary X.Asin x));
  (X.unary X.Asin (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [X.number (-1); x]), negative (X.unary X.Asin x));
  (X.unary X.Asin (negative free), negative (X.unary X.Asin free));
  (X.unary X.Asin (negative large), negative (X.unary X.Asin large));
  (X.unary X.Asin (negative x), App { X.negation_decl with decl_name = "fake-minus" }
    [X.unary X.Asin x]);
  (X.unary X.Asin (negative x), App { X.negation_decl with int_params = [1] }
    [X.unary X.Asin x]);
  (X.unary X.Asin (negative x), App { X.negation_decl with domain = [A.int_s] }
    [X.unary X.Asin x]);
  (X.unary X.Asin (negative x), X.negate (X.unary X.Atan x))
]

let negative_x = X.binary X.Multiply (X.number (-1)) x
let extension_positive_cases : list (expr & expr) = [
  (U.unary U.Asin zero, zero);
  (U.unary U.Acos zero, X.half_pi);
  (X.unary X.Sin (U.unary U.Asin X.half), X.half);
  (X.unary X.Cos (U.unary U.Acos X.half), X.half);
  (X.unary X.Sin (U.unary U.Acos X.half),
    U.root (X.binary X.Subtract one (X.binary X.Multiply X.half X.half)));
  (X.unary X.Tan (U.unary U.Atan x), x);
  (X.unary X.Sin (U.pi_multiple 1 6), X.half);
  (X.unary X.Tan (U.pi_multiple 1 4), X.division (U.root X.half) (U.root X.half));
  (U.unary U.Asin one, X.half_pi);
  (U.unary U.Acos (X.number (-1)), X.pi_term);
  (U.unary U.Atan one, U.pi_multiple 1 4);
  (U.unary U.Asin negative_x, U.negate (U.unary U.Asin x));
  (U.unary U.Atan negative_x, U.negate (U.unary U.Atan x));
  (U.unary U.Sinh (U.unary U.Asinh x), x);
  (U.unary U.Cosh (U.unary U.Acosh (X.number 2)), X.number 2);
  (U.unary U.Tanh (U.unary U.Atanh X.half), X.half);
  (U.unary U.Sinh negative_x, U.negate (U.unary U.Sinh x));
  (U.unary U.Cosh negative_x, U.unary U.Cosh x);
  (U.unary U.Cosh zero, one);
  (U.unary U.Acosh one, zero);
  (X.division (U.root X.half) (U.root X.half), one);
  (U.unary U.Asin (X.number (-2)), U.negate (U.unary U.Asin (X.number 2)));
  (U.unary U.Tanh negative_x, U.negate (U.unary U.Tanh x));
  (U.unary U.Asinh zero, zero);
  (U.unary U.Atanh zero, zero);
  (X.unary X.Cos (U.pi_multiple 1 12), U.sine_table 5)
]
let extension_negative_cases : list (expr & expr) = [
  (U.unary U.Asin zero, one);
  (U.unary U.Acos zero, zero);
  (X.unary X.Sin (U.unary U.Asin (X.number 2)), X.number 2);
  (X.unary X.Sin (U.unary U.Asin x), x);
  (X.unary X.Cos (U.unary U.Acos (X.number (-2))), X.number (-2));
  (X.unary X.Sin (U.unary U.Acos (X.number 2)), zero);
  (X.unary X.Tan (U.unary U.Atan x), y);
  (U.unary U.Sinh (U.unary U.Asinh x), y);
  (U.unary U.Cosh (U.unary U.Acosh zero), zero);
  (U.unary U.Tanh (U.unary U.Atanh one), one);
  (U.unary U.Tanh (U.unary U.Atanh (X.number (-1))), X.number (-1));
  (U.unary U.Tanh (U.unary U.Atanh (X.number 2)), X.number 2);
  (U.unary U.Cosh negative_x, U.negate (U.unary U.Cosh x));
  (U.unary U.Acos negative_x, U.negate (U.unary U.Acos x));
  (X.division (U.root zero) (U.root zero), one);
  (X.division (U.root (X.number (-1))) (U.root (X.number (-1))), one);
  (X.division (U.root X.half) (U.root X.half), zero);
  (X.unary X.Tan X.half_pi, zero);
  (X.unary X.Sin (U.pi_multiple 1 6), one);
  (U.unary U.Sinh (U.unary U.Asinh free), free);
  (U.unary U.Sinh (U.unary U.Asinh large), large);
  (App { (U.declaration U.Asin) with decl_name = "spoofed" } [zero], zero);
  (App { (U.declaration U.Asin) with interp = None } [zero], zero);
  (App { (U.declaration U.Asin) with int_params = [1] } [zero], zero);
  (App { (U.declaration U.Asin) with domain = [A.int_s] } [zero], zero);
  (App { (U.declaration U.Asin) with range = A.int_s } [zero], zero);
  (App (U.declaration U.Asin) [zero; zero], zero);
  (X.unary X.Tan (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x]), x);
  (U.unary U.Sinh (App { (U.declaration U.Asinh) with int_params = [7] } [x]), x);
  (U.unary U.Asin (App { (X.declaration X.Exp) with range = A.int_s } [zero]), zero)
]

fn run_retained (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 45000 && I.v index < 45010) {
    match L.nth positive_cases (I.v index - 45000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45100 && I.v index < 45120) {
    match L.nth negative_cases (I.v index - 45100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45300 && I.v index < 45314) {
    match L.nth pi_positive_cases (I.v index - 45300) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45400 && I.v index < 45416) {
    match L.nth pi_negative_cases (I.v index - 45400) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45500 && I.v index < 45516) {
    match L.nth inverse_positive_cases (I.v index - 45500) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45600 && I.v index < 45624) {
    match L.nth inverse_negative_cases (I.v index - 45600) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45800 && I.v index < 45828) {
    let offset = I.v index - 45800;
    match L.nth special_positive_cases (offset / 2) {
      Some pair -> {
        let a,b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45900 && I.v index < 45920) {
    match L.nth special_negative_cases (I.v index - 45900) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 45920) {
    ArenaReplay.check (Rewrite (X.unary X.Asin one) X.half_pi) (X.unary X.Asin one) zero
  } else if (I.v index = 45921) {
    ArenaReplay.check (Trans (Rewrite (X.unary X.Asin one) X.half_pi) (Refl zero))
      (X.unary X.Asin one) zero
  } else if (I.v index = 45922) {
    let bad = Rewrite (X.unary X.Tan (X.scaled_pi 1 4)) one;
    ArenaReplay.check (Trans bad (Sym bad))
      (X.unary X.Tan (X.scaled_pi 1 4)) (X.unary X.Tan (X.scaled_pi 1 4))
  } else if (I.v index = 45700) {
    ArenaReplay.check (Rewrite (X.unary X.Asin zero) zero) (X.unary X.Asin zero) one
  } else if (I.v index = 45701) {
    ArenaReplay.check (Trans (Rewrite (X.unary X.Asin zero) zero) (Refl one))
      (X.unary X.Asin zero) one
  } else if (I.v index = 45702) {
    let bad = Rewrite (X.unary X.Asin (X.number 2)) (X.number 2);
    ArenaReplay.check (Trans bad (Sym bad))
      (X.unary X.Asin (X.number 2)) (X.unary X.Asin (X.number 2))
  } else if (I.v index >= 47100 && I.v index < 47126) {
    match L.nth extension_positive_cases (I.v index - 47100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 47200 && I.v index < 47230) {
    match L.nth extension_negative_cases (I.v index - 47200) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 47300) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    ArenaReplay.check (Rewrite a x) a zero
  } else if (I.v index = 47301) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    ArenaReplay.check (Trans (Rewrite a x) (Refl zero)) a zero
  } else if (I.v index = 47302) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    let bad = Rewrite a y;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 45200) {
    ArenaReplay.check (Rewrite (X.unary X.Exp zero) one) (X.unary X.Exp zero) zero
  } else if (I.v index = 45201) {
    ArenaReplay.check (Trans (Rewrite (X.unary X.Exp zero) one) (Refl zero))
      (X.unary X.Exp zero) zero
  } else if (I.v index = 45202) {
    let bad = Rewrite (X.unary X.Exp zero) zero;
    ArenaReplay.check (Trans bad (Sym bad)) (X.unary X.Exp zero) (X.unary X.Exp zero)
  } else {
    4294967294ul
  }
}

let native_inverse_positive_cases : list (expr & expr) = [
  (U.unary U.Asin zero, zero);
  (U.unary U.Acos zero, X.half_pi);
  (X.unary X.Sin (U.unary U.Asin X.half), X.half);
  (X.unary X.Cos (U.unary U.Acos X.half), X.half);
  (X.unary X.Sin (U.unary U.Acos X.half),
    U.root (X.binary X.Subtract one (X.binary X.Multiply X.half X.half)));
  (X.unary X.Tan (U.unary U.Atan x), x);
  (X.unary X.Sin (U.pi_multiple 1 6), X.half);
  (X.unary X.Tan (U.pi_multiple 1 4), X.division (U.root X.half) (U.root X.half));
  (U.unary U.Asin one, X.half_pi);
  (U.unary U.Acos (X.number (-1)), X.pi_term);
  (U.unary U.Atan one, U.pi_multiple 1 4);
  (U.unary U.Asin negative_x, U.negate (U.unary U.Asin x));
  (U.unary U.Atan negative_x, U.negate (U.unary U.Atan x));
  (U.unary U.Sinh (U.unary U.Asinh x), x);
  (U.unary U.Cosh (U.unary U.Acosh (X.number 2)), X.number 2);
  (U.unary U.Tanh (U.unary U.Atanh X.half), X.half);
  (U.unary U.Sinh negative_x, U.negate (U.unary U.Sinh x));
  (U.unary U.Cosh negative_x, U.unary U.Cosh x);
  (U.unary U.Cosh zero, one);
  (U.unary U.Acosh one, zero);
  (X.division (U.root X.half) (U.root X.half), one);
  (U.unary U.Asin (X.number (-2)), U.negate (U.unary U.Asin (X.number 2)));
  (U.unary U.Tanh negative_x, U.negate (U.unary U.Tanh x));
  (U.unary U.Asinh zero, zero);
  (U.unary U.Atanh zero, zero);
  (X.unary X.Cos (U.pi_multiple 1 12), U.sine_table 5)
]
let native_inverse_negative_cases : list (expr & expr) = [
  (U.unary U.Asin zero, one);
  (U.unary U.Acos zero, zero);
  (X.unary X.Sin (U.unary U.Asin (X.number 2)), X.number 2);
  (X.unary X.Sin (U.unary U.Asin x), x);
  (X.unary X.Cos (U.unary U.Acos (X.number (-2))), X.number (-2));
  (X.unary X.Sin (U.unary U.Acos (X.number 2)), zero);
  (X.unary X.Tan (U.unary U.Atan x), y);
  (U.unary U.Sinh (U.unary U.Asinh x), y);
  (U.unary U.Cosh (U.unary U.Acosh zero), zero);
  (U.unary U.Tanh (U.unary U.Atanh one), one);
  (U.unary U.Tanh (U.unary U.Atanh (X.number (-1))), X.number (-1));
  (U.unary U.Tanh (U.unary U.Atanh (X.number 2)), X.number 2);
  (U.unary U.Cosh negative_x, U.negate (U.unary U.Cosh x));
  (U.unary U.Acos negative_x, U.negate (U.unary U.Acos x));
  (X.division (U.root zero) (U.root zero), one);
  (X.division (U.root (X.number (-1))) (U.root (X.number (-1))), one);
  (X.division (U.root X.half) (U.root X.half), zero);
  (X.unary X.Tan X.half_pi, zero);
  (X.unary X.Sin (U.pi_multiple 1 6), one);
  (U.unary U.Sinh (U.unary U.Asinh free), free);
  (U.unary U.Sinh (U.unary U.Asinh large), large);
  (App { (U.declaration U.Asin) with decl_name = "spoofed" } [zero], zero);
  (App { (U.declaration U.Asin) with interp = None } [zero], zero);
  (App { (U.declaration U.Asin) with int_params = [1] } [zero], zero);
  (App { (U.declaration U.Asin) with domain = [A.int_s] } [zero], zero);
  (App { (U.declaration U.Asin) with range = A.int_s } [zero], zero);
  (App (U.declaration U.Asin) [zero; zero], zero);
  (X.unary X.Tan (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x]), x);
  (U.unary U.Sinh (App { (U.declaration U.Asinh) with int_params = [7] } [x]), x);
  (U.unary U.Asin (App { (X.declaration X.Exp) with range = A.int_s } [zero]), zero)
]

let guarded_offsets : list int = [-9; -7; -5; -3; -1; 1; 3; 5; 7; 9]
let guarded_pair (base offset:expr) : (expr & expr) =
  let angle = X.binary X.Add base offset in
  X.unary X.Tan angle, X.unary X.Tan (X.binary X.Subtract angle offset)
let atan_x = U.unary U.Atan x
let guarded_a, guarded_b = guarded_pair atan_x X.pi_term
let guarded_negative_cases : list (expr & expr) = [
  guarded_pair x X.pi_term;
  guarded_pair (U.unary U.Atanh x) X.pi_term;
  guarded_pair (U.unary U.Asin x) X.pi_term;
  guarded_pair (U.unary U.Acos zero) X.pi_term;
  guarded_pair atan_x X.half_pi;
  guarded_pair atan_x (App { X.pi_decl with interp = None } []);
  guarded_pair atan_x (App { X.pi_decl with int_params = [1] } []);
  guarded_pair atan_x (U.pi_multiple 3 2);
  guarded_pair (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x]) X.pi_term;
  guarded_pair (App { (U.declaration U.Atan) with interp = None } [x]) X.pi_term;
  guarded_pair (App { (U.declaration U.Atan) with int_params = [1] } [x]) X.pi_term;
  guarded_pair (App { (U.declaration U.Atan) with domain = [A.int_s] } [x]) X.pi_term;
  guarded_pair (App { (U.declaration U.Atan) with range = A.int_s } [x]) X.pi_term;
  guarded_pair (App (U.declaration U.Atan) [x; y]) X.pi_term;
  (App { (X.declaration X.Tan) with interp = None }
     [X.binary X.Add atan_x X.pi_term], guarded_b);
  (guarded_a, y);
  (guarded_a, X.unary X.Tan (X.binary X.Subtract (X.binary X.Add atan_x X.pi_term) X.half_pi));
  guarded_pair (U.unary U.Atan free) X.pi_term;
  guarded_pair (U.unary U.Atan large) X.pi_term;
  (guarded_a, x)
]

let negative_atan_term (arg:expr) = X.binary X.Multiply (X.number (-1)) (U.unary U.Atan arg)
let negative_atan_x = negative_atan_term x
let negative_guarded_a, negative_guarded_b = guarded_pair negative_atan_x X.pi_term
let negative_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (X.number (-1)) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-2)) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair negative_atan_x X.half_pi;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with interp = None } [X.number (-1); atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" } [X.number (-1); atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] } [X.number (-1); atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] } [X.number (-1); atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s } [X.number (-1); atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (App { (U.declaration U.Atan) with int_params = [1] } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number (-1)) (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  (negative_guarded_a, y);
  (negative_guarded_a, X.unary X.Tan (X.binary X.Subtract (X.binary X.Add negative_atan_x X.pi_term) X.half_pi));
  guarded_pair (negative_atan_term free) X.pi_term;
  guarded_pair (negative_atan_term large) X.pi_term
]

let half_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 2) (U.unary U.Atan arg)
let half_atan_x = half_atan_term x
let half_guarded_a, half_guarded_b = guarded_pair half_atan_x X.pi_term
let half_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 2) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;2] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 2; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 2; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 2; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 2; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair half_atan_x X.half_pi;
  (half_guarded_a, y);
  guarded_pair (half_atan_term free) X.pi_term;
  guarded_pair (half_atan_term large) X.pi_term
]

let quarter_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 4) (U.unary U.Atan arg)
let quarter_atan_x = quarter_atan_term x
let quarter_guarded_a, quarter_guarded_b = guarded_pair quarter_atan_x X.pi_term
let quarter_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 4) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 4) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;4] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 4; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair quarter_atan_x X.half_pi;
  (quarter_guarded_a, y);
  guarded_pair (quarter_atan_term free) X.pi_term;
  guarded_pair (quarter_atan_term large) X.pi_term
]

let eighth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 8) (U.unary U.Atan arg)
let eighth_atan_x = eighth_atan_term x
let eighth_guarded_a, eighth_guarded_b = guarded_pair eighth_atan_x X.pi_term
let eighth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 8) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 8) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;8] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 8; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair eighth_atan_x X.half_pi;
  (eighth_guarded_a, y);
  guarded_pair (eighth_atan_term free) X.pi_term;
  guarded_pair (eighth_atan_term large) X.pi_term
]

let sixteenth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 16) (U.unary U.Atan arg)
let sixteenth_atan_x = sixteenth_atan_term x
let sixteenth_guarded_a, sixteenth_guarded_b = guarded_pair sixteenth_atan_x X.pi_term
let sixteenth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 16) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 16) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;16] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 16; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 16; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 16; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 16; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair sixteenth_atan_x X.half_pi;
  (sixteenth_guarded_a, y);
  guarded_pair (sixteenth_atan_term free) X.pi_term;
  guarded_pair (sixteenth_atan_term large) X.pi_term
]

let thirtysecond_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 32) (U.unary U.Atan arg)
let thirtysecond_atan_x = thirtysecond_atan_term x
let thirtysecond_guarded_a, thirtysecond_guarded_b = guarded_pair thirtysecond_atan_x X.pi_term
let thirtysecond_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 32) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 32) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;32] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 32; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 32; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 32; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 32; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair thirtysecond_atan_x X.half_pi;
  (thirtysecond_guarded_a, y);
  guarded_pair (thirtysecond_atan_term free) X.pi_term;
  guarded_pair (thirtysecond_atan_term large) X.pi_term
]

let sixtyfourth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 64) (U.unary U.Atan arg)
let sixtyfourth_atan_x = sixtyfourth_atan_term x
let sixtyfourth_guarded_a, sixtyfourth_guarded_b = guarded_pair sixtyfourth_atan_x X.pi_term
let sixtyfourth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 64) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 64) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;64] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 64; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 64; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 64; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 64; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 64)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair sixtyfourth_atan_x X.half_pi;
  (sixtyfourth_guarded_a, y);
  guarded_pair (sixtyfourth_atan_term free) X.pi_term;
  guarded_pair (sixtyfourth_atan_term large) X.pi_term
]

let hundredtwentyeighth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 128) (U.unary U.Atan arg)
let hundredtwentyeighth_atan_x = hundredtwentyeighth_atan_term x
let hundredtwentyeighth_guarded_a, hundredtwentyeighth_guarded_b = guarded_pair hundredtwentyeighth_atan_x X.pi_term
let hundredtwentyeighth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 128) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 128) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;128] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 128; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 128; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 128; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 128; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 128)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair hundredtwentyeighth_atan_x X.half_pi;
  (hundredtwentyeighth_guarded_a, y);
  guarded_pair (hundredtwentyeighth_atan_term free) X.pi_term;
  guarded_pair (hundredtwentyeighth_atan_term large) X.pi_term
]

let twohundredfiftysixth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 256) (U.unary U.Atan arg)
let twohundredfiftysixth_atan_x = twohundredfiftysixth_atan_term x
let twohundredfiftysixth_guarded_a, twohundredfiftysixth_guarded_b = guarded_pair twohundredfiftysixth_atan_x X.pi_term
let twohundredfiftysixth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 256) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 256) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;256] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 256; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 256; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 256; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 256; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 256)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twohundredfiftysixth_atan_x X.half_pi;
  (twohundredfiftysixth_guarded_a, y);
  guarded_pair (twohundredfiftysixth_atan_term free) X.pi_term;
  guarded_pair (twohundredfiftysixth_atan_term large) X.pi_term
]

let fivehundredtwelfth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 512) (U.unary U.Atan arg)
let fivehundredtwelfth_atan_x = fivehundredtwelfth_atan_term x
let fivehundredtwelfth_guarded_a, fivehundredtwelfth_guarded_b = guarded_pair fivehundredtwelfth_atan_x X.pi_term
let fivehundredtwelfth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 512) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 512) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;512] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 512; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 512; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 512; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 512; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 512)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fivehundredtwelfth_atan_x X.half_pi;
  (fivehundredtwelfth_guarded_a, y);
  guarded_pair (fivehundredtwelfth_atan_term free) X.pi_term;
  guarded_pair (fivehundredtwelfth_atan_term large) X.pi_term
]

let thousandtwentyfourth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 1024) (U.unary U.Atan arg)
let thousandtwentyfourth_atan_x = thousandtwentyfourth_atan_term x
let thousandtwentyfourth_guarded_a, thousandtwentyfourth_guarded_b = guarded_pair thousandtwentyfourth_atan_x X.pi_term
let thousandtwentyfourth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 1024) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;1024] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 1024; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 1024; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 1024; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 1024; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1024)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair thousandtwentyfourth_atan_x X.half_pi;
  (thousandtwentyfourth_guarded_a, y);
  guarded_pair (thousandtwentyfourth_atan_term free) X.pi_term;
  guarded_pair (thousandtwentyfourth_atan_term large) X.pi_term
]

let twothousandfortyeighth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 2048) (U.unary U.Atan arg)
let twothousandfortyeighth_atan_x = twothousandfortyeighth_atan_term x
let twothousandfortyeighth_guarded_a, twothousandfortyeighth_guarded_b = guarded_pair twothousandfortyeighth_atan_x X.pi_term
let twothousandfortyeighth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 2048) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;2048] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 2048; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 2048; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 2048; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 2048; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2048)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twothousandfortyeighth_atan_x X.half_pi;
  (twothousandfortyeighth_guarded_a, y);
  guarded_pair (twothousandfortyeighth_atan_term free) X.pi_term;
  guarded_pair (twothousandfortyeighth_atan_term large) X.pi_term
]

let fourthousandninetysixth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 4096) (U.unary U.Atan arg)
let fourthousandninetysixth_atan_x = fourthousandninetysixth_atan_term x
let fourthousandninetysixth_guarded_a, fourthousandninetysixth_guarded_b = guarded_pair fourthousandninetysixth_atan_x X.pi_term
let fourthousandninetysixth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 4096) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;4096] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 4096; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 4096; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 4096; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 4096; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 4096)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fourthousandninetysixth_atan_x X.half_pi;
  (fourthousandninetysixth_guarded_a, y);
  guarded_pair (fourthousandninetysixth_atan_term free) X.pi_term;
  guarded_pair (fourthousandninetysixth_atan_term large) X.pi_term
]

let eightthousandonehundredninetysecond_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 8192) (U.unary U.Atan arg)
let eightthousandonehundredninetysecond_atan_x = eightthousandonehundredninetysecond_atan_term x
let eightthousandonehundredninetysecond_guarded_a, eightthousandonehundredninetysecond_guarded_b = guarded_pair eightthousandonehundredninetysecond_atan_x X.pi_term
let eightthousandonehundredninetysecond_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 8192) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;8192] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 8192; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 8192; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 8192; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 8192; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 8192)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair eightthousandonehundredninetysecond_atan_x X.half_pi;
  (eightthousandonehundredninetysecond_guarded_a, y);
  guarded_pair (eightthousandonehundredninetysecond_atan_term free) X.pi_term;
  guarded_pair (eightthousandonehundredninetysecond_atan_term large) X.pi_term
]

let sixteenthousandthreehundredeightyfourth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 16384) (U.unary U.Atan arg)
let sixteenthousandthreehundredeightyfourth_atan_x = sixteenthousandthreehundredeightyfourth_atan_term x
let sixteenthousandthreehundredeightyfourth_guarded_a, sixteenthousandthreehundredeightyfourth_guarded_b = guarded_pair sixteenthousandthreehundredeightyfourth_atan_x X.pi_term
let sixteenthousandthreehundredeightyfourth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 16384) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;16384] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 16384; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 16384; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 16384; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 16384; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 16384)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair sixteenthousandthreehundredeightyfourth_atan_x X.half_pi;
  (sixteenthousandthreehundredeightyfourth_guarded_a, y);
  guarded_pair (sixteenthousandthreehundredeightyfourth_atan_term free) X.pi_term;
  guarded_pair (sixteenthousandthreehundredeightyfourth_atan_term large) X.pi_term
]

let thirtytwothousandsevenhundredsixtyeighth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 32768) (U.unary U.Atan arg)
let thirtytwothousandsevenhundredsixtyeighth_atan_x = thirtytwothousandsevenhundredsixtyeighth_atan_term x
let thirtytwothousandsevenhundredsixtyeighth_guarded_a, thirtytwothousandsevenhundredsixtyeighth_guarded_b = guarded_pair thirtytwothousandsevenhundredsixtyeighth_atan_x X.pi_term
let thirtytwothousandsevenhundredsixtyeighth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 32768) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;32768] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 32768; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 32768; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 32768; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 32768; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 32768)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair thirtytwothousandsevenhundredsixtyeighth_atan_x X.half_pi;
  (thirtytwothousandsevenhundredsixtyeighth_guarded_a, y);
  guarded_pair (thirtytwothousandsevenhundredsixtyeighth_atan_term free) X.pi_term;
  guarded_pair (thirtytwothousandsevenhundredsixtyeighth_atan_term large) X.pi_term
]

let sixtyfivethousandfivehundredthirtysixth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 65536) (U.unary U.Atan arg)
let sixtyfivethousandfivehundredthirtysixth_atan_x = sixtyfivethousandfivehundredthirtysixth_atan_term x
let sixtyfivethousandfivehundredthirtysixth_guarded_a, sixtyfivethousandfivehundredthirtysixth_guarded_b = guarded_pair sixtyfivethousandfivehundredthirtysixth_atan_x X.pi_term
let sixtyfivethousandfivehundredthirtysixth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 65536) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;65536] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 65536; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 65536; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 65536; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 65536; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 65536)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair sixtyfivethousandfivehundredthirtysixth_atan_x X.half_pi;
  (sixtyfivethousandfivehundredthirtysixth_guarded_a, y);
  guarded_pair (sixtyfivethousandfivehundredthirtysixth_atan_term free) X.pi_term;
  guarded_pair (sixtyfivethousandfivehundredthirtysixth_atan_term large) X.pi_term
]

let onehundredthirtyonethousandseventysecond_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 131072) (U.unary U.Atan arg)
let onehundredthirtyonethousandseventysecond_atan_x = onehundredthirtyonethousandseventysecond_atan_term x
let onehundredthirtyonethousandseventysecond_guarded_a, onehundredthirtyonethousandseventysecond_guarded_b = guarded_pair onehundredthirtyonethousandseventysecond_atan_x X.pi_term
let onehundredthirtyonethousandseventysecond_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 131072) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;131072] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 131072; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 131072; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 131072; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 131072; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 131072)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair onehundredthirtyonethousandseventysecond_atan_x X.half_pi;
  (onehundredthirtyonethousandseventysecond_guarded_a, y);
  guarded_pair (onehundredthirtyonethousandseventysecond_atan_term free) X.pi_term;
  guarded_pair (onehundredthirtyonethousandseventysecond_atan_term large) X.pi_term
]

let twohundredsixtytwothousandonehundredfortyfourth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 262144) (U.unary U.Atan arg)
let twohundredsixtytwothousandonehundredfortyfourth_atan_x = twohundredsixtytwothousandonehundredfortyfourth_atan_term x
let twohundredsixtytwothousandonehundredfortyfourth_guarded_a, twohundredsixtytwothousandonehundredfortyfourth_guarded_b = guarded_pair twohundredsixtytwothousandonehundredfortyfourth_atan_x X.pi_term
let twohundredsixtytwothousandonehundredfortyfourth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 262144) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;262144] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 262144; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 262144; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 262144; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 262144; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 262144)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twohundredsixtytwothousandonehundredfortyfourth_atan_x X.half_pi;
  (twohundredsixtytwothousandonehundredfortyfourth_guarded_a, y);
  guarded_pair (twohundredsixtytwothousandonehundredfortyfourth_atan_term free) X.pi_term;
  guarded_pair (twohundredsixtytwothousandonehundredfortyfourth_atan_term large) X.pi_term
]

let fivehundredtwentyfourthousandtwohundredeightyeighth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 524288) (U.unary U.Atan arg)
let fivehundredtwentyfourthousandtwohundredeightyeighth_atan_x = fivehundredtwentyfourthousandtwohundredeightyeighth_atan_term x
let fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a, fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_b = guarded_pair fivehundredtwentyfourthousandtwohundredeightyeighth_atan_x X.pi_term
let fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 524288) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;524288] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 524288; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 524288; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 524288; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 524288; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 524288)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fivehundredtwentyfourthousandtwohundredeightyeighth_atan_x X.half_pi;
  (fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a, y);
  guarded_pair (fivehundredtwentyfourthousandtwohundredeightyeighth_atan_term free) X.pi_term;
  guarded_pair (fivehundredtwentyfourthousandtwohundredeightyeighth_atan_term large) X.pi_term
]

let onemillionfortyeightthousandfivehundredseventysixth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 1048576) (U.unary U.Atan arg)
let onemillionfortyeightthousandfivehundredseventysixth_atan_x = onemillionfortyeightthousandfivehundredseventysixth_atan_term x
let onemillionfortyeightthousandfivehundredseventysixth_guarded_a, onemillionfortyeightthousandfivehundredseventysixth_guarded_b = guarded_pair onemillionfortyeightthousandfivehundredseventysixth_atan_x X.pi_term
let onemillionfortyeightthousandfivehundredseventysixth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 1048576) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;1048576] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 1048576; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 1048576; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 1048576; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 1048576; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 1048576)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair onemillionfortyeightthousandfivehundredseventysixth_atan_x X.half_pi;
  (onemillionfortyeightthousandfivehundredseventysixth_guarded_a, y);
  guarded_pair (onemillionfortyeightthousandfivehundredseventysixth_atan_term free) X.pi_term;
  guarded_pair (onemillionfortyeightthousandfivehundredseventysixth_atan_term large) X.pi_term
]

let twomillionninetyseventhousandonehundredfiftysecond_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 2097152) (U.unary U.Atan arg)
let twomillionninetyseventhousandonehundredfiftysecond_atan_x = twomillionninetyseventhousandonehundredfiftysecond_atan_term x
let twomillionninetyseventhousandonehundredfiftysecond_guarded_a, twomillionninetyseventhousandonehundredfiftysecond_guarded_b = guarded_pair twomillionninetyseventhousandonehundredfiftysecond_atan_x X.pi_term
let twomillionninetyseventhousandonehundredfiftysecond_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 2097152) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;2097152] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 2097152; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 2097152; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 2097152; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 2097152; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 2097152)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twomillionninetyseventhousandonehundredfiftysecond_atan_x X.half_pi;
  (twomillionninetyseventhousandonehundredfiftysecond_guarded_a, y);
  guarded_pair (twomillionninetyseventhousandonehundredfiftysecond_atan_term free) X.pi_term;
  guarded_pair (twomillionninetyseventhousandonehundredfiftysecond_atan_term large) X.pi_term
]

let fifth_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 1 5) (U.unary U.Atan arg)
let fifth_atan_x = fifth_atan_term x
let fifth_guarded_a, fifth_guarded_b = guarded_pair fifth_atan_x X.pi_term
let fifth_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 1 5) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-1) 5) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [1;5] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 1 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 1 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 1 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 1 5; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 5)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fifth_atan_x X.half_pi;
  (fifth_guarded_a, y);
  guarded_pair (fifth_atan_term free) X.pi_term;
  guarded_pair (fifth_atan_term large) X.pi_term
]

let twothirds_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 2 3) (U.unary U.Atan arg)
let twothirds_atan_x = twothirds_atan_term x
let twothirds_guarded_a, twothirds_guarded_b = guarded_pair twothirds_atan_x X.pi_term
let twothirds_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 2 3) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-2) 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [2;3] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 2 3; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 2 3; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 2 3; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 2 3; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 2 3)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twothirds_atan_x X.half_pi;
  (twothirds_guarded_a, y);
  guarded_pair (twothirds_atan_term free) X.pi_term;
  guarded_pair (twothirds_atan_term large) X.pi_term
]

let threequarters_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 3 4) (U.unary U.Atan arg)
let threequarters_atan_x = threequarters_atan_term x
let threequarters_guarded_a, threequarters_guarded_b = guarded_pair threequarters_atan_x X.pi_term
let threequarters_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 3 4) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-3) 4) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [3;4] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 3 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 3 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 3 4; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 3 4; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 3 4)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair threequarters_atan_x X.half_pi;
  (threequarters_guarded_a, y);
  guarded_pair (threequarters_atan_term free) X.pi_term;
  guarded_pair (threequarters_atan_term large) X.pi_term
]

let fourfifths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 4 5) (U.unary U.Atan arg)
let fourfifths_atan_x = fourfifths_atan_term x
let fourfifths_guarded_a, fourfifths_guarded_b = guarded_pair fourfifths_atan_x X.pi_term
let fourfifths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 4 5) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-4) 5) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [4;5] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 4 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 4 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 4 5; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 4 5; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 4 5)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fourfifths_atan_x X.half_pi;
  (fourfifths_guarded_a, y);
  guarded_pair (fourfifths_atan_term free) X.pi_term;
  guarded_pair (fourfifths_atan_term large) X.pi_term
]

let fivesixths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 5 6) (U.unary U.Atan arg)
let fivesixths_atan_x = fivesixths_atan_term x
let fivesixths_guarded_a, fivesixths_guarded_b = guarded_pair fivesixths_atan_x X.pi_term
let fivesixths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 5 6) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-5) 6) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [5;6] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 5 6; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 5 6; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 5 6; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 5 6; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 5 6)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fivesixths_atan_x X.half_pi;
  (fivesixths_guarded_a, y);
  guarded_pair (fivesixths_atan_term free) X.pi_term;
  guarded_pair (fivesixths_atan_term large) X.pi_term
]

let sixsevenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 6 7) (U.unary U.Atan arg)
let sixsevenths_atan_x = sixsevenths_atan_term x
let sixsevenths_guarded_a, sixsevenths_guarded_b = guarded_pair sixsevenths_atan_x X.pi_term
let sixsevenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 6 7) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-6) 7) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [6;7] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 6 7; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 6 7; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 6 7; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 6 7; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 6 7)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair sixsevenths_atan_x X.half_pi;
  (sixsevenths_guarded_a, y);
  guarded_pair (sixsevenths_atan_term free) X.pi_term;
  guarded_pair (sixsevenths_atan_term large) X.pi_term
]

let seveneighths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 7 8) (U.unary U.Atan arg)
let seveneighths_atan_x = seveneighths_atan_term x
let seveneighths_guarded_a, seveneighths_guarded_b = guarded_pair seveneighths_atan_x X.pi_term
let seveneighths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 7 8) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-7) 8) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [7;8] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 7 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 7 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 7 8; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 7 8; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 7 8)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair seveneighths_atan_x X.half_pi;
  (seveneighths_guarded_a, y);
  guarded_pair (seveneighths_atan_term free) X.pi_term;
  guarded_pair (seveneighths_atan_term large) X.pi_term
]

let eightninths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 8 9) (U.unary U.Atan arg)
let eightninths_atan_x = eightninths_atan_term x
let eightninths_guarded_a, eightninths_guarded_b = guarded_pair eightninths_atan_x X.pi_term
let eightninths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 8 9) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-8) 9) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [8;9] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 8 9; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 8 9; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 8 9; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 8 9; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 8 9)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair eightninths_atan_x X.half_pi;
  (eightninths_guarded_a, y);
  guarded_pair (eightninths_atan_term free) X.pi_term;
  guarded_pair (eightninths_atan_term large) X.pi_term
]

let ninetenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 9 10) (U.unary U.Atan arg)
let ninetenths_atan_x = ninetenths_atan_term x
let ninetenths_guarded_a, ninetenths_guarded_b = guarded_pair ninetenths_atan_x X.pi_term
let ninetenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 9 10) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-9) 10) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [9;10] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 9 10; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 9 10; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 9 10; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 9 10; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 9 10)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair ninetenths_atan_x X.half_pi;
  (ninetenths_guarded_a, y);
  guarded_pair (ninetenths_atan_term free) X.pi_term;
  guarded_pair (ninetenths_atan_term large) X.pi_term
]

let tenelevenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 10 11) (U.unary U.Atan arg)
let tenelevenths_atan_x = tenelevenths_atan_term x
let tenelevenths_guarded_a, tenelevenths_guarded_b = guarded_pair tenelevenths_atan_x X.pi_term
let tenelevenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 10 11) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-10) 11) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [10;11] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 10 11; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 10 11; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 10 11; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 10 11; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 10 11)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair tenelevenths_atan_x X.half_pi;
  (tenelevenths_guarded_a, y);
  guarded_pair (tenelevenths_atan_term free) X.pi_term;
  guarded_pair (tenelevenths_atan_term large) X.pi_term
]

let eleventwelfths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 11 12) (U.unary U.Atan arg)
let eleventwelfths_atan_x = eleventwelfths_atan_term x
let eleventwelfths_guarded_a, eleventwelfths_guarded_b = guarded_pair eleventwelfths_atan_x X.pi_term
let eleventwelfths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 11 12) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-11) 12) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [11;12] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 11 12; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 11 12; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 11 12; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 11 12; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 11 12)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair eleventwelfths_atan_x X.half_pi;
  (eleventwelfths_guarded_a, y);
  guarded_pair (eleventwelfths_atan_term free) X.pi_term;
  guarded_pair (eleventwelfths_atan_term large) X.pi_term
]

let twelvethirteenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 12 13) (U.unary U.Atan arg)
let twelvethirteenths_atan_x = twelvethirteenths_atan_term x
let twelvethirteenths_guarded_a, twelvethirteenths_guarded_b = guarded_pair twelvethirteenths_atan_x X.pi_term
let twelvethirteenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 12 13) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-12) 13) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [12;13] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 12 13; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 12 13; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 12 13; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 12 13; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 12 13)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair twelvethirteenths_atan_x X.half_pi;
  (twelvethirteenths_guarded_a, y);
  guarded_pair (twelvethirteenths_atan_term free) X.pi_term;
  guarded_pair (twelvethirteenths_atan_term large) X.pi_term
]

let thirteenfourteenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 13 14) (U.unary U.Atan arg)
let thirteenfourteenths_atan_x = thirteenfourteenths_atan_term x
let thirteenfourteenths_guarded_a, thirteenfourteenths_guarded_b = guarded_pair thirteenfourteenths_atan_x X.pi_term
let thirteenfourteenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 13 14) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-13) 14) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [13;14] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 13 14; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 13 14; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 13 14; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 13 14; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 13 14)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair thirteenfourteenths_atan_x X.half_pi;
  (thirteenfourteenths_guarded_a, y);
  guarded_pair (thirteenfourteenths_atan_term free) X.pi_term;
  guarded_pair (thirteenfourteenths_atan_term large) X.pi_term
]

let fourteenfifteenths_atan_term (arg:expr) = X.binary X.Multiply (U.fraction 14 15) (U.unary U.Atan arg)
let fourteenfifteenths_atan_x = fourteenfifteenths_atan_term x
let fourteenfifteenths_guarded_a, fourteenfifteenths_guarded_b = guarded_pair fourteenfifteenths_atan_x X.pi_term
let fourteenfifteenths_guarded_refusals : list (expr & expr) = [
  guarded_pair (X.binary X.Multiply (U.fraction 14 15) x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15) (U.unary U.Atanh x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15) (U.unary U.Asin x)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15) (U.unary U.Acos zero)) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 1 3) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction (-14) 15) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply (X.number 2) atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply zero atan_x) X.pi_term;
  guarded_pair (X.binary X.Multiply
    (App { decl_name = "Real"; domain = []; range = A.real_s; interp = None; int_params = [14;15] } [])
    atan_x) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with decl_name = "fake-mul" }
    [U.fraction 14 15; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with int_params = [1] }
    [U.fraction 14 15; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with domain = [A.int_s; A.real_s] }
    [U.fraction 14 15; atan_x]) X.pi_term;
  guarded_pair (App { (X.arithmetic_decl X.Multiply) with range = A.int_s }
    [U.fraction 14 15; atan_x]) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15)
    (App { (U.declaration U.Atan) with decl_name = "fake-atan" } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15)
    (App { (U.declaration U.Atan) with interp = None } [x])) X.pi_term;
  guarded_pair (X.binary X.Multiply (U.fraction 14 15)
    (App { (U.declaration U.Atan) with domain = [A.int_s] } [x])) X.pi_term;
  guarded_pair fourteenfifteenths_atan_x X.half_pi;
  (fourteenfifteenths_guarded_a, y);
  guarded_pair (fourteenfifteenths_atan_term free) X.pi_term;
  guarded_pair (fourteenfifteenths_atan_term large) X.pi_term
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 61600 && I.v index < 61620) {
    let slot = I.v index - 61600;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fourteenfifteenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 61620 && I.v index < 61640) {
    match L.nth fourteenfifteenths_guarded_refusals (I.v index - 61620) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 61640) {
    ArenaReplay.check (Rewrite fourteenfifteenths_guarded_a fourteenfifteenths_guarded_b) fourteenfifteenths_guarded_a zero
  } else if (I.v index = 61641) {
    ArenaReplay.check (Trans (Rewrite fourteenfifteenths_guarded_a fourteenfifteenths_guarded_b) (Refl zero)) fourteenfifteenths_guarded_a zero
  } else if (I.v index = 61642) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 14 15) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 61643 || I.v index = 61644) {
    let arg = if (I.v index = 61643) { free } else { large };
    let a,b = guarded_pair (fourteenfifteenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 61645 || I.v index = 61646) {
    let angle = X.binary X.Add X.pi_term fourteenfifteenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 61645) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 61300 && I.v index < 61320) {
    let slot = I.v index - 61300;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair thirteenfourteenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 61320 && I.v index < 61340) {
    match L.nth thirteenfourteenths_guarded_refusals (I.v index - 61320) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 61340) {
    ArenaReplay.check (Rewrite thirteenfourteenths_guarded_a thirteenfourteenths_guarded_b) thirteenfourteenths_guarded_a zero
  } else if (I.v index = 61341) {
    ArenaReplay.check (Trans (Rewrite thirteenfourteenths_guarded_a thirteenfourteenths_guarded_b) (Refl zero)) thirteenfourteenths_guarded_a zero
  } else if (I.v index = 61342) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 13 14) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 61343 || I.v index = 61344) {
    let arg = if (I.v index = 61343) { free } else { large };
    let a,b = guarded_pair (thirteenfourteenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 61345 || I.v index = 61346) {
    let angle = X.binary X.Add X.pi_term thirteenfourteenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 61345) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 61000 && I.v index < 61020) {
    let slot = I.v index - 61000;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twelvethirteenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 61020 && I.v index < 61040) {
    match L.nth twelvethirteenths_guarded_refusals (I.v index - 61020) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 61040) {
    ArenaReplay.check (Rewrite twelvethirteenths_guarded_a twelvethirteenths_guarded_b) twelvethirteenths_guarded_a zero
  } else if (I.v index = 61041) {
    ArenaReplay.check (Trans (Rewrite twelvethirteenths_guarded_a twelvethirteenths_guarded_b) (Refl zero)) twelvethirteenths_guarded_a zero
  } else if (I.v index = 61042) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 12 13) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 61043 || I.v index = 61044) {
    let arg = if (I.v index = 61043) { free } else { large };
    let a,b = guarded_pair (twelvethirteenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 61045 || I.v index = 61046) {
    let angle = X.binary X.Add X.pi_term twelvethirteenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 61045) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 60700 && I.v index < 60720) {
    let slot = I.v index - 60700;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair eleventwelfths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 60720 && I.v index < 60740) {
    match L.nth eleventwelfths_guarded_refusals (I.v index - 60720) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 60740) {
    ArenaReplay.check (Rewrite eleventwelfths_guarded_a eleventwelfths_guarded_b) eleventwelfths_guarded_a zero
  } else if (I.v index = 60741) {
    ArenaReplay.check (Trans (Rewrite eleventwelfths_guarded_a eleventwelfths_guarded_b) (Refl zero)) eleventwelfths_guarded_a zero
  } else if (I.v index = 60742) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 11 12) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 60743 || I.v index = 60744) {
    let arg = if (I.v index = 60743) { free } else { large };
    let a,b = guarded_pair (eleventwelfths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 60745 || I.v index = 60746) {
    let angle = X.binary X.Add X.pi_term eleventwelfths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 60745) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 60400 && I.v index < 60420) {
    let slot = I.v index - 60400;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair tenelevenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 60420 && I.v index < 60440) {
    match L.nth tenelevenths_guarded_refusals (I.v index - 60420) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 60440) {
    ArenaReplay.check (Rewrite tenelevenths_guarded_a tenelevenths_guarded_b) tenelevenths_guarded_a zero
  } else if (I.v index = 60441) {
    ArenaReplay.check (Trans (Rewrite tenelevenths_guarded_a tenelevenths_guarded_b) (Refl zero)) tenelevenths_guarded_a zero
  } else if (I.v index = 60442) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 10 11) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 60443 || I.v index = 60444) {
    let arg = if (I.v index = 60443) { free } else { large };
    let a,b = guarded_pair (tenelevenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 60445 || I.v index = 60446) {
    let angle = X.binary X.Add X.pi_term tenelevenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 60445) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 60100 && I.v index < 60120) {
    let slot = I.v index - 60100;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair ninetenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 60120 && I.v index < 60140) {
    match L.nth ninetenths_guarded_refusals (I.v index - 60120) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 60140) {
    ArenaReplay.check (Rewrite ninetenths_guarded_a ninetenths_guarded_b) ninetenths_guarded_a zero
  } else if (I.v index = 60141) {
    ArenaReplay.check (Trans (Rewrite ninetenths_guarded_a ninetenths_guarded_b) (Refl zero)) ninetenths_guarded_a zero
  } else if (I.v index = 60142) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 9 10) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 60143 || I.v index = 60144) {
    let arg = if (I.v index = 60143) { free } else { large };
    let a,b = guarded_pair (ninetenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 60145 || I.v index = 60146) {
    let angle = X.binary X.Add X.pi_term ninetenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 60145) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 59700 && I.v index < 59720) {
    let slot = I.v index - 59700;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair eightninths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 59720 && I.v index < 59740) {
    match L.nth eightninths_guarded_refusals (I.v index - 59720) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 59740) {
    ArenaReplay.check (Rewrite eightninths_guarded_a eightninths_guarded_b) eightninths_guarded_a zero
  } else if (I.v index = 59741) {
    ArenaReplay.check (Trans (Rewrite eightninths_guarded_a eightninths_guarded_b) (Refl zero)) eightninths_guarded_a zero
  } else if (I.v index = 59742) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 8 9) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 59743 || I.v index = 59744) {
    let arg = if (I.v index = 59743) { free } else { large };
    let a,b = guarded_pair (eightninths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 59745 || I.v index = 59746) {
    let angle = X.binary X.Add X.pi_term eightninths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 59745) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 59400 && I.v index < 59420) {
    let slot = I.v index - 59400;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair seveneighths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 59420 && I.v index < 59440) {
    match L.nth seveneighths_guarded_refusals (I.v index - 59420) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 59440) {
    ArenaReplay.check (Rewrite seveneighths_guarded_a seveneighths_guarded_b) seveneighths_guarded_a zero
  } else if (I.v index = 59441) {
    ArenaReplay.check (Trans (Rewrite seveneighths_guarded_a seveneighths_guarded_b) (Refl zero)) seveneighths_guarded_a zero
  } else if (I.v index = 59442) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 7 8) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 59443 || I.v index = 59444) {
    let arg = if (I.v index = 59443) { free } else { large };
    let a,b = guarded_pair (seveneighths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 59445 || I.v index = 59446) {
    let angle = X.binary X.Add X.pi_term seveneighths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 59445) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 59100 && I.v index < 59120) {
    let slot = I.v index - 59100;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair sixsevenths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 59120 && I.v index < 59140) {
    match L.nth sixsevenths_guarded_refusals (I.v index - 59120) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 59140) {
    ArenaReplay.check (Rewrite sixsevenths_guarded_a sixsevenths_guarded_b) sixsevenths_guarded_a zero
  } else if (I.v index = 59141) {
    ArenaReplay.check (Trans (Rewrite sixsevenths_guarded_a sixsevenths_guarded_b) (Refl zero)) sixsevenths_guarded_a zero
  } else if (I.v index = 59142) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 6 7) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 59143 || I.v index = 59144) {
    let arg = if (I.v index = 59143) { free } else { large };
    let a,b = guarded_pair (sixsevenths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 59145 || I.v index = 59146) {
    let angle = X.binary X.Add X.pi_term sixsevenths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 59145) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 58800 && I.v index < 58820) {
    let slot = I.v index - 58800;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fivesixths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 58820 && I.v index < 58840) {
    match L.nth fivesixths_guarded_refusals (I.v index - 58820) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 58840) {
    ArenaReplay.check (Rewrite fivesixths_guarded_a fivesixths_guarded_b) fivesixths_guarded_a zero
  } else if (I.v index = 58841) {
    ArenaReplay.check (Trans (Rewrite fivesixths_guarded_a fivesixths_guarded_b) (Refl zero)) fivesixths_guarded_a zero
  } else if (I.v index = 58842) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 5 6) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 58843 || I.v index = 58844) {
    let arg = if (I.v index = 58843) { free } else { large };
    let a,b = guarded_pair (fivesixths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 58845 || I.v index = 58846) {
    let angle = X.binary X.Add X.pi_term fivesixths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 58845) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 58500 && I.v index < 58520) {
    let slot = I.v index - 58500;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fourfifths_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 58520 && I.v index < 58540) {
    match L.nth fourfifths_guarded_refusals (I.v index - 58520) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 58540) {
    ArenaReplay.check (Rewrite fourfifths_guarded_a fourfifths_guarded_b) fourfifths_guarded_a zero
  } else if (I.v index = 58541) {
    ArenaReplay.check (Trans (Rewrite fourfifths_guarded_a fourfifths_guarded_b) (Refl zero)) fourfifths_guarded_a zero
  } else if (I.v index = 58542) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 4 5) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 58543 || I.v index = 58544) {
    let arg = if (I.v index = 58543) { free } else { large };
    let a,b = guarded_pair (fourfifths_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 58545 || I.v index = 58546) {
    let angle = X.binary X.Add X.pi_term fourfifths_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 58545) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 58200 && I.v index < 58220) {
    let slot = I.v index - 58200;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair threequarters_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 58220 && I.v index < 58240) {
    match L.nth threequarters_guarded_refusals (I.v index - 58220) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 58240) {
    ArenaReplay.check (Rewrite threequarters_guarded_a threequarters_guarded_b) threequarters_guarded_a zero
  } else if (I.v index = 58241) {
    ArenaReplay.check (Trans (Rewrite threequarters_guarded_a threequarters_guarded_b) (Refl zero)) threequarters_guarded_a zero
  } else if (I.v index = 58242) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 3 4) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 58243 || I.v index = 58244) {
    let arg = if (I.v index = 58243) { free } else { large };
    let a,b = guarded_pair (threequarters_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 58245 || I.v index = 58246) {
    let angle = X.binary X.Add X.pi_term threequarters_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 58245) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 57900 && I.v index < 57920) {
    let slot = I.v index - 57900;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twothirds_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 57920 && I.v index < 57940) {
    match L.nth twothirds_guarded_refusals (I.v index - 57920) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 57940) {
    ArenaReplay.check (Rewrite twothirds_guarded_a twothirds_guarded_b) twothirds_guarded_a zero
  } else if (I.v index = 57941) {
    ArenaReplay.check (Trans (Rewrite twothirds_guarded_a twothirds_guarded_b) (Refl zero)) twothirds_guarded_a zero
  } else if (I.v index = 57942) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 2 3) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 57943 || I.v index = 57944) {
    let arg = if (I.v index = 57943) { free } else { large };
    let a,b = guarded_pair (twothirds_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 57945 || I.v index = 57946) {
    let angle = X.binary X.Add X.pi_term twothirds_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 57945) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 57600 && I.v index < 57620) {
    let slot = I.v index - 57600;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fifth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 57620 && I.v index < 57640) {
    match L.nth fifth_guarded_refusals (I.v index - 57620) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 57640) {
    ArenaReplay.check (Rewrite fifth_guarded_a fifth_guarded_b) fifth_guarded_a zero
  } else if (I.v index = 57641) {
    ArenaReplay.check (Trans (Rewrite fifth_guarded_a fifth_guarded_b) (Refl zero)) fifth_guarded_a zero
  } else if (I.v index = 57642) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 5) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 57643 || I.v index = 57644) {
    let arg = if (I.v index = 57643) { free } else { large };
    let a,b = guarded_pair (fifth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 57645 || I.v index = 57646) {
    let angle = X.binary X.Add X.pi_term fifth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 57645) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 57300 && I.v index < 57320) {
    let slot = I.v index - 57300;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twomillionninetyseventhousandonehundredfiftysecond_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 57320 && I.v index < 57340) {
    match L.nth twomillionninetyseventhousandonehundredfiftysecond_guarded_refusals (I.v index - 57320) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 57340) {
    ArenaReplay.check (Rewrite twomillionninetyseventhousandonehundredfiftysecond_guarded_a twomillionninetyseventhousandonehundredfiftysecond_guarded_b) twomillionninetyseventhousandonehundredfiftysecond_guarded_a zero
  } else if (I.v index = 57341) {
    ArenaReplay.check (Trans (Rewrite twomillionninetyseventhousandonehundredfiftysecond_guarded_a twomillionninetyseventhousandonehundredfiftysecond_guarded_b) (Refl zero)) twomillionninetyseventhousandonehundredfiftysecond_guarded_a zero
  } else if (I.v index = 57342) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 2097152) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 57343 || I.v index = 57344) {
    let arg = if (I.v index = 57343) { free } else { large };
    let a,b = guarded_pair (twomillionninetyseventhousandonehundredfiftysecond_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 57345 || I.v index = 57346) {
    let angle = X.binary X.Add X.pi_term twomillionninetyseventhousandonehundredfiftysecond_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 57345) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 57000 && I.v index < 57020) {
    let slot = I.v index - 57000;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair onemillionfortyeightthousandfivehundredseventysixth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 57020 && I.v index < 57040) {
    match L.nth onemillionfortyeightthousandfivehundredseventysixth_guarded_refusals (I.v index - 57020) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 57040) {
    ArenaReplay.check (Rewrite onemillionfortyeightthousandfivehundredseventysixth_guarded_a onemillionfortyeightthousandfivehundredseventysixth_guarded_b) onemillionfortyeightthousandfivehundredseventysixth_guarded_a zero
  } else if (I.v index = 57041) {
    ArenaReplay.check (Trans (Rewrite onemillionfortyeightthousandfivehundredseventysixth_guarded_a onemillionfortyeightthousandfivehundredseventysixth_guarded_b) (Refl zero)) onemillionfortyeightthousandfivehundredseventysixth_guarded_a zero
  } else if (I.v index = 57042) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 1048576) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 57043 || I.v index = 57044) {
    let arg = if (I.v index = 57043) { free } else { large };
    let a,b = guarded_pair (onemillionfortyeightthousandfivehundredseventysixth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 57045 || I.v index = 57046) {
    let angle = X.binary X.Add X.pi_term onemillionfortyeightthousandfivehundredseventysixth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 57045) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 56700 && I.v index < 56720) {
    let slot = I.v index - 56700;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fivehundredtwentyfourthousandtwohundredeightyeighth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 56720 && I.v index < 56740) {
    match L.nth fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_refusals (I.v index - 56720) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 56740) {
    ArenaReplay.check (Rewrite fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_b) fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a zero
  } else if (I.v index = 56741) {
    ArenaReplay.check (Trans (Rewrite fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_b) (Refl zero)) fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_a zero
  } else if (I.v index = 56742) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 524288) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 56743 || I.v index = 56744) {
    let arg = if (I.v index = 56743) { free } else { large };
    let a,b = guarded_pair (fivehundredtwentyfourthousandtwohundredeightyeighth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 56745 || I.v index = 56746) {
    let angle = X.binary X.Add X.pi_term fivehundredtwentyfourthousandtwohundredeightyeighth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 56745) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 56400 && I.v index < 56420) {
    let slot = I.v index - 56400;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twohundredsixtytwothousandonehundredfortyfourth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 56420 && I.v index < 56440) {
    match L.nth twohundredsixtytwothousandonehundredfortyfourth_guarded_refusals (I.v index - 56420) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 56440) {
    ArenaReplay.check (Rewrite twohundredsixtytwothousandonehundredfortyfourth_guarded_a twohundredsixtytwothousandonehundredfortyfourth_guarded_b) twohundredsixtytwothousandonehundredfortyfourth_guarded_a zero
  } else if (I.v index = 56441) {
    ArenaReplay.check (Trans (Rewrite twohundredsixtytwothousandonehundredfortyfourth_guarded_a twohundredsixtytwothousandonehundredfortyfourth_guarded_b) (Refl zero)) twohundredsixtytwothousandonehundredfortyfourth_guarded_a zero
  } else if (I.v index = 56442) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 262144) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 56443 || I.v index = 56444) {
    let arg = if (I.v index = 56443) { free } else { large };
    let a,b = guarded_pair (twohundredsixtytwothousandonehundredfortyfourth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 56445 || I.v index = 56446) {
    let angle = X.binary X.Add X.pi_term twohundredsixtytwothousandonehundredfortyfourth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 56445) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 56100 && I.v index < 56120) {
    let slot = I.v index - 56100;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair onehundredthirtyonethousandseventysecond_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 56120 && I.v index < 56140) {
    match L.nth onehundredthirtyonethousandseventysecond_guarded_refusals (I.v index - 56120) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 56140) {
    ArenaReplay.check (Rewrite onehundredthirtyonethousandseventysecond_guarded_a onehundredthirtyonethousandseventysecond_guarded_b) onehundredthirtyonethousandseventysecond_guarded_a zero
  } else if (I.v index = 56141) {
    ArenaReplay.check (Trans (Rewrite onehundredthirtyonethousandseventysecond_guarded_a onehundredthirtyonethousandseventysecond_guarded_b) (Refl zero)) onehundredthirtyonethousandseventysecond_guarded_a zero
  } else if (I.v index = 56142) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 131072) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 56143 || I.v index = 56144) {
    let arg = if (I.v index = 56143) { free } else { large };
    let a,b = guarded_pair (onehundredthirtyonethousandseventysecond_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 56145 || I.v index = 56146) {
    let angle = X.binary X.Add X.pi_term onehundredthirtyonethousandseventysecond_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 56145) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 55800 && I.v index < 55820) {
    let slot = I.v index - 55800;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair sixtyfivethousandfivehundredthirtysixth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 55820 && I.v index < 55840) {
    match L.nth sixtyfivethousandfivehundredthirtysixth_guarded_refusals (I.v index - 55820) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 55840) {
    ArenaReplay.check (Rewrite sixtyfivethousandfivehundredthirtysixth_guarded_a sixtyfivethousandfivehundredthirtysixth_guarded_b) sixtyfivethousandfivehundredthirtysixth_guarded_a zero
  } else if (I.v index = 55841) {
    ArenaReplay.check (Trans (Rewrite sixtyfivethousandfivehundredthirtysixth_guarded_a sixtyfivethousandfivehundredthirtysixth_guarded_b) (Refl zero)) sixtyfivethousandfivehundredthirtysixth_guarded_a zero
  } else if (I.v index = 55842) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 65536) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 55843 || I.v index = 55844) {
    let arg = if (I.v index = 55843) { free } else { large };
    let a,b = guarded_pair (sixtyfivethousandfivehundredthirtysixth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 55845 || I.v index = 55846) {
    let angle = X.binary X.Add X.pi_term sixtyfivethousandfivehundredthirtysixth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 55845) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 55500 && I.v index < 55520) {
    let slot = I.v index - 55500;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair thirtytwothousandsevenhundredsixtyeighth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 55520 && I.v index < 55540) {
    match L.nth thirtytwothousandsevenhundredsixtyeighth_guarded_refusals (I.v index - 55520) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 55540) {
    ArenaReplay.check (Rewrite thirtytwothousandsevenhundredsixtyeighth_guarded_a thirtytwothousandsevenhundredsixtyeighth_guarded_b) thirtytwothousandsevenhundredsixtyeighth_guarded_a zero
  } else if (I.v index = 55541) {
    ArenaReplay.check (Trans (Rewrite thirtytwothousandsevenhundredsixtyeighth_guarded_a thirtytwothousandsevenhundredsixtyeighth_guarded_b) (Refl zero)) thirtytwothousandsevenhundredsixtyeighth_guarded_a zero
  } else if (I.v index = 55542) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 32768) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 55543 || I.v index = 55544) {
    let arg = if (I.v index = 55543) { free } else { large };
    let a,b = guarded_pair (thirtytwothousandsevenhundredsixtyeighth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 55545 || I.v index = 55546) {
    let angle = X.binary X.Add X.pi_term thirtytwothousandsevenhundredsixtyeighth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 55545) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 55200 && I.v index < 55220) {
    let slot = I.v index - 55200;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair sixteenthousandthreehundredeightyfourth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 55220 && I.v index < 55240) {
    match L.nth sixteenthousandthreehundredeightyfourth_guarded_refusals (I.v index - 55220) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 55240) {
    ArenaReplay.check (Rewrite sixteenthousandthreehundredeightyfourth_guarded_a sixteenthousandthreehundredeightyfourth_guarded_b) sixteenthousandthreehundredeightyfourth_guarded_a zero
  } else if (I.v index = 55241) {
    ArenaReplay.check (Trans (Rewrite sixteenthousandthreehundredeightyfourth_guarded_a sixteenthousandthreehundredeightyfourth_guarded_b) (Refl zero)) sixteenthousandthreehundredeightyfourth_guarded_a zero
  } else if (I.v index = 55242) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 16384) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 55243 || I.v index = 55244) {
    let arg = if (I.v index = 55243) { free } else { large };
    let a,b = guarded_pair (sixteenthousandthreehundredeightyfourth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 55245 || I.v index = 55246) {
    let angle = X.binary X.Add X.pi_term sixteenthousandthreehundredeightyfourth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 55245) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 54900 && I.v index < 54920) {
    let slot = I.v index - 54900;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair eightthousandonehundredninetysecond_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 54920 && I.v index < 54940) {
    match L.nth eightthousandonehundredninetysecond_guarded_refusals (I.v index - 54920) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 54940) {
    ArenaReplay.check (Rewrite eightthousandonehundredninetysecond_guarded_a eightthousandonehundredninetysecond_guarded_b) eightthousandonehundredninetysecond_guarded_a zero
  } else if (I.v index = 54941) {
    ArenaReplay.check (Trans (Rewrite eightthousandonehundredninetysecond_guarded_a eightthousandonehundredninetysecond_guarded_b) (Refl zero)) eightthousandonehundredninetysecond_guarded_a zero
  } else if (I.v index = 54942) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 8192) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 54943 || I.v index = 54944) {
    let arg = if (I.v index = 54943) { free } else { large };
    let a,b = guarded_pair (eightthousandonehundredninetysecond_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 54945 || I.v index = 54946) {
    let angle = X.binary X.Add X.pi_term eightthousandonehundredninetysecond_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 54945) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 54600 && I.v index < 54620) {
    let slot = I.v index - 54600;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fourthousandninetysixth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 54620 && I.v index < 54640) {
    match L.nth fourthousandninetysixth_guarded_refusals (I.v index - 54620) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 54640) {
    ArenaReplay.check (Rewrite fourthousandninetysixth_guarded_a fourthousandninetysixth_guarded_b) fourthousandninetysixth_guarded_a zero
  } else if (I.v index = 54641) {
    ArenaReplay.check (Trans (Rewrite fourthousandninetysixth_guarded_a fourthousandninetysixth_guarded_b) (Refl zero)) fourthousandninetysixth_guarded_a zero
  } else if (I.v index = 54642) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 4096) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 54643 || I.v index = 54644) {
    let arg = if (I.v index = 54643) { free } else { large };
    let a,b = guarded_pair (fourthousandninetysixth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 54645 || I.v index = 54646) {
    let angle = X.binary X.Add X.pi_term fourthousandninetysixth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 54645) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 54300 && I.v index < 54320) {
    let slot = I.v index - 54300;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twothousandfortyeighth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 54320 && I.v index < 54340) {
    match L.nth twothousandfortyeighth_guarded_refusals (I.v index - 54320) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 54340) {
    ArenaReplay.check (Rewrite twothousandfortyeighth_guarded_a twothousandfortyeighth_guarded_b) twothousandfortyeighth_guarded_a zero
  } else if (I.v index = 54341) {
    ArenaReplay.check (Trans (Rewrite twothousandfortyeighth_guarded_a twothousandfortyeighth_guarded_b) (Refl zero)) twothousandfortyeighth_guarded_a zero
  } else if (I.v index = 54342) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 2048) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 54343 || I.v index = 54344) {
    let arg = if (I.v index = 54343) { free } else { large };
    let a,b = guarded_pair (twothousandfortyeighth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 54345 || I.v index = 54346) {
    let angle = X.binary X.Add X.pi_term twothousandfortyeighth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 54345) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 54000 && I.v index < 54020) {
    let slot = I.v index - 54000;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair thousandtwentyfourth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 54020 && I.v index < 54040) {
    match L.nth thousandtwentyfourth_guarded_refusals (I.v index - 54020) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 54040) {
    ArenaReplay.check (Rewrite thousandtwentyfourth_guarded_a thousandtwentyfourth_guarded_b) thousandtwentyfourth_guarded_a zero
  } else if (I.v index = 54041) {
    ArenaReplay.check (Trans (Rewrite thousandtwentyfourth_guarded_a thousandtwentyfourth_guarded_b) (Refl zero)) thousandtwentyfourth_guarded_a zero
  } else if (I.v index = 54042) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 1024) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 54043 || I.v index = 54044) {
    let arg = if (I.v index = 54043) { free } else { large };
    let a,b = guarded_pair (thousandtwentyfourth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 54045 || I.v index = 54046) {
    let angle = X.binary X.Add X.pi_term thousandtwentyfourth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 54045) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 53700 && I.v index < 53720) {
    let slot = I.v index - 53700;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair fivehundredtwelfth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 53720 && I.v index < 53740) {
    match L.nth fivehundredtwelfth_guarded_refusals (I.v index - 53720) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 53740) {
    ArenaReplay.check (Rewrite fivehundredtwelfth_guarded_a fivehundredtwelfth_guarded_b) fivehundredtwelfth_guarded_a zero
  } else if (I.v index = 53741) {
    ArenaReplay.check (Trans (Rewrite fivehundredtwelfth_guarded_a fivehundredtwelfth_guarded_b) (Refl zero)) fivehundredtwelfth_guarded_a zero
  } else if (I.v index = 53742) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 512) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 53743 || I.v index = 53744) {
    let arg = if (I.v index = 53743) { free } else { large };
    let a,b = guarded_pair (fivehundredtwelfth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 53745 || I.v index = 53746) {
    let angle = X.binary X.Add X.pi_term fivehundredtwelfth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 53745) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 53400 && I.v index < 53420) {
    let slot = I.v index - 53400;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair twohundredfiftysixth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 53420 && I.v index < 53440) {
    match L.nth twohundredfiftysixth_guarded_refusals (I.v index - 53420) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 53440) {
    ArenaReplay.check (Rewrite twohundredfiftysixth_guarded_a twohundredfiftysixth_guarded_b) twohundredfiftysixth_guarded_a zero
  } else if (I.v index = 53441) {
    ArenaReplay.check (Trans (Rewrite twohundredfiftysixth_guarded_a twohundredfiftysixth_guarded_b) (Refl zero)) twohundredfiftysixth_guarded_a zero
  } else if (I.v index = 53442) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 256) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 53443 || I.v index = 53444) {
    let arg = if (I.v index = 53443) { free } else { large };
    let a,b = guarded_pair (twohundredfiftysixth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 53445 || I.v index = 53446) {
    let angle = X.binary X.Add X.pi_term twohundredfiftysixth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 53445) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 53100 && I.v index < 53120) {
    let slot = I.v index - 53100;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair hundredtwentyeighth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 53120 && I.v index < 53140) {
    match L.nth hundredtwentyeighth_guarded_refusals (I.v index - 53120) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 53140) {
    ArenaReplay.check (Rewrite hundredtwentyeighth_guarded_a hundredtwentyeighth_guarded_b) hundredtwentyeighth_guarded_a zero
  } else if (I.v index = 53141) {
    ArenaReplay.check (Trans (Rewrite hundredtwentyeighth_guarded_a hundredtwentyeighth_guarded_b) (Refl zero)) hundredtwentyeighth_guarded_a zero
  } else if (I.v index = 53142) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 128) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 53143 || I.v index = 53144) {
    let arg = if (I.v index = 53143) { free } else { large };
    let a,b = guarded_pair (hundredtwentyeighth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 53145 || I.v index = 53146) {
    let angle = X.binary X.Add X.pi_term hundredtwentyeighth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 53145) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 52800 && I.v index < 52820) {
    let slot = I.v index - 52800;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair sixtyfourth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 52820 && I.v index < 52840) {
    match L.nth sixtyfourth_guarded_refusals (I.v index - 52820) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 52840) {
    ArenaReplay.check (Rewrite sixtyfourth_guarded_a sixtyfourth_guarded_b) sixtyfourth_guarded_a zero
  } else if (I.v index = 52841) {
    ArenaReplay.check (Trans (Rewrite sixtyfourth_guarded_a sixtyfourth_guarded_b) (Refl zero)) sixtyfourth_guarded_a zero
  } else if (I.v index = 52842) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 64) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 52843 || I.v index = 52844) {
    let arg = if (I.v index = 52843) { free } else { large };
    let a,b = guarded_pair (sixtyfourth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 52845 || I.v index = 52846) {
    let angle = X.binary X.Add X.pi_term sixtyfourth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 52845) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 52500 && I.v index < 52520) {
    let slot = I.v index - 52500;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair thirtysecond_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 52520 && I.v index < 52540) {
    match L.nth thirtysecond_guarded_refusals (I.v index - 52520) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 52540) {
    ArenaReplay.check (Rewrite thirtysecond_guarded_a thirtysecond_guarded_b) thirtysecond_guarded_a zero
  } else if (I.v index = 52541) {
    ArenaReplay.check (Trans (Rewrite thirtysecond_guarded_a thirtysecond_guarded_b) (Refl zero)) thirtysecond_guarded_a zero
  } else if (I.v index = 52542) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 32) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 52543 || I.v index = 52544) {
    let arg = if (I.v index = 52543) { free } else { large };
    let a,b = guarded_pair (thirtysecond_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 52545 || I.v index = 52546) {
    let angle = X.binary X.Add X.pi_term thirtysecond_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 52545) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 52200 && I.v index < 52220) {
    let slot = I.v index - 52200;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair sixteenth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 52220 && I.v index < 52240) {
    match L.nth sixteenth_guarded_refusals (I.v index - 52220) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 52240) {
    ArenaReplay.check (Rewrite sixteenth_guarded_a sixteenth_guarded_b) sixteenth_guarded_a zero
  } else if (I.v index = 52241) {
    ArenaReplay.check (Trans (Rewrite sixteenth_guarded_a sixteenth_guarded_b) (Refl zero)) sixteenth_guarded_a zero
  } else if (I.v index = 52242) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 16) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 52243 || I.v index = 52244) {
    let arg = if (I.v index = 52243) { free } else { large };
    let a,b = guarded_pair (sixteenth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 52245 || I.v index = 52246) {
    let angle = X.binary X.Add X.pi_term sixteenth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 52245) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 51900 && I.v index < 51920) {
    let slot = I.v index - 51900;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair eighth_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 51920 && I.v index < 51940) {
    match L.nth eighth_guarded_refusals (I.v index - 51920) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 51940) {
    ArenaReplay.check (Rewrite eighth_guarded_a eighth_guarded_b) eighth_guarded_a zero
  } else if (I.v index = 51941) {
    ArenaReplay.check (Trans (Rewrite eighth_guarded_a eighth_guarded_b) (Refl zero)) eighth_guarded_a zero
  } else if (I.v index = 51942) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 8) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 51943 || I.v index = 51944) {
    let arg = if (I.v index = 51943) { free } else { large };
    let a,b = guarded_pair (eighth_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 51945 || I.v index = 51946) {
    let angle = X.binary X.Add X.pi_term eighth_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 51945) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 51600 && I.v index < 51620) {
    let slot = I.v index - 51600;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair quarter_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 51620 && I.v index < 51640) {
    match L.nth quarter_guarded_refusals (I.v index - 51620) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 51640) {
    ArenaReplay.check (Rewrite quarter_guarded_a quarter_guarded_b) quarter_guarded_a zero
  } else if (I.v index = 51641) {
    ArenaReplay.check (Trans (Rewrite quarter_guarded_a quarter_guarded_b) (Refl zero)) quarter_guarded_a zero
  } else if (I.v index = 51642) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 4) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 51643 || I.v index = 51644) {
    let arg = if (I.v index = 51643) { free } else { large };
    let a,b = guarded_pair (quarter_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 51645 || I.v index = 51646) {
    let angle = X.binary X.Add X.pi_term quarter_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 51645) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 51300 && I.v index < 51320) {
    let slot = I.v index - 51300;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair half_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 51320 && I.v index < 51340) {
    match L.nth half_guarded_refusals (I.v index - 51320) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 51340) {
    ArenaReplay.check (Rewrite half_guarded_a half_guarded_b) half_guarded_a zero
  } else if (I.v index = 51341) {
    ArenaReplay.check (Trans (Rewrite half_guarded_a half_guarded_b) (Refl zero)) half_guarded_a zero
  } else if (I.v index = 51342) {
    let a,b = guarded_pair (X.binary X.Multiply (U.fraction 1 2) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 51343 || I.v index = 51344) {
    let arg = if (I.v index = 51343) { free } else { large };
    let a,b = guarded_pair (half_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 51345 || I.v index = 51346) {
    let angle = X.binary X.Add X.pi_term half_atan_x;
    let a = X.unary X.Tan angle;
    let b = X.unary X.Tan (X.binary X.Subtract angle X.pi_term);
    if (I.v index = 51345) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 51000 && I.v index < 51020) {
    let slot = I.v index - 51000;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair negative_atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 51020 && I.v index < 51040) {
    match L.nth negative_guarded_refusals (I.v index - 51020) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 51040) {
    ArenaReplay.check (Rewrite negative_guarded_a negative_guarded_b) negative_guarded_a zero
  } else if (I.v index = 51041) {
    ArenaReplay.check (Trans (Rewrite negative_guarded_a negative_guarded_b) (Refl zero)) negative_guarded_a zero
  } else if (I.v index = 51042) {
    let a,b = guarded_pair (X.binary X.Multiply (X.number (-1)) x) X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 51043 || I.v index = 51044) {
    let arg = if (I.v index = 51043) { free } else { large };
    let a,b = guarded_pair (negative_atan_term arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 50700 && I.v index < 50720) {
    let slot = I.v index - 50700;
    match L.nth guarded_offsets (slot / 2) {
      Some k -> {
        let offset = if (k = 1) { X.pi_term } else { U.pi_multiple k 1 };
        let a,b = guarded_pair atan_x offset;
        if (slot % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 50720 && I.v index < 50740) {
    match L.nth guarded_negative_cases (I.v index - 50720) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 50740) {
    ArenaReplay.check (Rewrite guarded_a guarded_b) guarded_a zero
  } else if (I.v index = 50741) {
    ArenaReplay.check (Trans (Rewrite guarded_a guarded_b) (Refl zero)) guarded_a zero
  } else if (I.v index = 50742) {
    let a,b = guarded_pair x X.pi_term;
    let bad = Rewrite a b;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else if (I.v index = 50743 || I.v index = 50744) {
    let arg = if (I.v index = 50743) { free } else { large };
    let a,b = guarded_pair (U.unary U.Atan arg) X.pi_term;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 45500 && I.v index < 45526) {
    match L.nth native_inverse_positive_cases (I.v index - 45500) {
      Some pair -> {
        let a,b = pair;
        let current = ArenaReplay.check (Rewrite a b) a b;
        if (I.v index < 45516) {
          let previous = run_retained index;
          if (previous = 0ul) { current } else { 4294967294ul }
        } else { current }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45600 && I.v index < 45630) {
    match L.nth native_inverse_negative_cases (I.v index - 45600) {
      Some pair -> {
        let a,b = pair;
        let current = ArenaReplay.check (Rewrite a b) a b;
        if (I.v index < 45624) {
          let previous = run_retained index;
          if (previous = 1ul) { current } else { 4294967294ul }
        } else { current }
      }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 45700) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    let current = ArenaReplay.check (Rewrite a x) a zero;
    let previous = run_retained index;
    if (previous = 4294967295ul) { current } else { 4294967294ul }
  } else if (I.v index = 45701) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    let current = ArenaReplay.check (Trans (Rewrite a x) (Refl zero)) a zero;
    let previous = run_retained index;
    if (previous = 4294967295ul) { current } else { 4294967294ul }
  } else if (I.v index = 45702) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    let bad = Rewrite a y;
    let current = ArenaReplay.check (Trans bad (Sym bad)) a a;
    let previous = run_retained index;
    if (previous = 2ul) { current } else { 4294967294ul }
  } else {
    run_retained index
  }
}
