module ArenaTranscendentalTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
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
