module ArenaTranscendentalTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module X = Z3.Arith.Transcendental.RewriteDispatch
module U = Z3.Arith.Transcendental.InverseDispatch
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
let negative_x = X.binary X.Multiply (X.number (-1)) x
let inverse_positive_cases : list (expr & expr) = [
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
let inverse_negative_cases : list (expr & expr) = [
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

fn run (index:I.t)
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
  } else if (I.v index >= 45500 && I.v index < 45526) {
    match L.nth inverse_positive_cases (I.v index - 45500) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 45600 && I.v index < 45630) {
    match L.nth inverse_negative_cases (I.v index - 45600) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 45700) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    ArenaReplay.check (Rewrite a x) a zero
  } else if (I.v index = 45701) {
    let a = U.unary U.Sinh (U.unary U.Asinh x);
    ArenaReplay.check (Trans (Rewrite a x) (Refl zero)) a zero
  } else if (I.v index = 45702) {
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
