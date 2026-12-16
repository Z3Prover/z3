module ArenaComplexTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module X = Z3.Complex.Syntax

let atom (name:string) (s:sort) : expr =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let r = atom "r" X.real_s
let s = atom "s" X.real_s
let t = atom "t" X.real_s
let u = atom "u" X.real_s
let z = atom "z" X.complex_s
let w = atom "w" X.complex_s
let a = X.make r s
let b = X.make t u
let binary (o:X.operation) (x y:expr) : expr =
  App (X.binary_decl o (get_sort x) (get_sort y) X.complex_s) [x; y]
let add (x y:expr) = X.real_binary X.Add x y
let sub (x y:expr) = X.real_binary X.Subtract x y
let mul (x y:expr) = X.real_binary X.Multiply x y
let div (x y:expr) = X.real_binary X.Divide x y
let negative (x:expr) = App X.negative_decl [x]
let eq (x y:expr) = App (R.eq_decl (get_sort x)) [x; y]
let conjunction (x y:expr) = App (R.and_decl [x; y]) [x; y]
let sum = X.make (add r t) (add s u)
let product = X.make (sub (mul r t) (mul s u)) (add (mul r u) (mul s t))
let denominator = add (mul t t) (mul u u)
let quotient = X.make (div (add (mul r t) (mul s u)) denominator)
                      (div (sub (mul s t) (mul r u)) denominator)
let equality = conjunction (eq (X.project false a) (X.project false b))
                           (eq (X.project true a) (X.project true b))
let zero = X.make X.real_zero X.real_zero
let zero_denominator = add (mul X.real_zero X.real_zero) (mul X.real_zero X.real_zero)
let zero_quotient =
  X.make (div (add (mul r X.real_zero) (mul s X.real_zero)) zero_denominator)
         (div (sub (mul s X.real_zero) (mul r X.real_zero)) zero_denominator)

let positive_cases : list (expr & expr) = [
  (binary X.Add a b, sum);
  (binary X.Subtract a b, X.make (sub r t) (sub s u));
  (binary X.Multiply a b, product);
  (binary X.Divide a b, quotient);
  (negative a, X.make (X.real_negative r) (X.real_negative s));
  (X.project false a, r);
  (X.project true a, s);
  (eq a b, equality);
  (binary X.Add z w,
   X.make (add (X.project false z) (X.project false w)) (add (X.project true z) (X.project true w)));
  (negative z, X.make (X.real_negative (X.project false z)) (X.real_negative (X.project true z)));
  (binary X.Add r b, X.make (add r t) (add X.real_zero u));
  (binary X.Multiply a t,
   X.make (sub (mul r t) (mul s X.real_zero)) (add (mul r X.real_zero) (mul s t)));
  (binary X.Divide a zero, zero_quotient);
  (r, X.project false a)
]

let rec wrapped (n:nat) (e:expr) : Tot expr (decreases n) =
  if n = 0 then e
  else App { decl_name = "opaque"; domain = [X.complex_s]; range = X.complex_s;
             interp = None; int_params = [] } [wrapped (n - 1) e]
let big = wrapped 130 z
let free = Var 0 X.complex_s
let negative_cases : list (expr & expr) = [
  (binary X.Multiply a b, X.make (sub (mul r t) (mul s u)) (sub (mul r u) (mul s t)));
  (binary X.Divide a b,
   X.make (div (add (mul r t) (mul s u)) (add (mul r r) (mul s s)))
          (div (sub (mul s t) (mul r u)) (add (mul r r) (mul s s))));
  (negative a, X.make (X.real_negative r) s);
  (X.project false a, s);
  (eq a b, eq r t);
  (X.project false (App { X.make_decl with interp = None } [r; s]), r);
  (App { (X.projection_decl false) with interp = None } [a], r);
  (App { (X.projection_decl false) with int_params = [1] } [a], r);
  (X.project false (App { X.make_decl with int_params = [1] } [r; s]), r);
  (X.project false (App { X.make_decl with decl_name = "spoofed" } [r; s]), r);
  (App { (X.binary_decl X.Add X.complex_s X.complex_s X.complex_s) with decl_name = "spoofed" } [a; b], sum);
  (App { (X.binary_decl X.Add X.complex_s X.complex_s X.complex_s) with int_params = [1] } [a; b], sum);
  (App { decl_name = "+"; domain = [X.complex_s; X.complex_s; X.complex_s];
         range = X.complex_s; interp = Some 23; int_params = [] } [a; b; a], sum);
  (binary X.Divide a b,
   X.make (div (add (mul r t) (mul s u)) denominator)
          (div (sub (mul r u) (mul s t)) denominator));
  (binary X.Divide a zero, zero);
  (X.project false r, r);
  (X.project false (App { X.make_decl with range = X.real_s } [r; s]), r);
  (negative free,
   X.make (X.real_negative (X.project false free)) (X.real_negative (X.project true free)));
  (negative big,
   X.make (X.real_negative (X.project false big)) (X.real_negative (X.project true big)));
  (z, X.make (X.project false z) (X.project true z))
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 44000 && I.v index < 44014) {
    match L.nth positive_cases (I.v index - 44000) {
      Some pair -> { let x, y = pair; ArenaReplay.check (Rewrite x y) x y }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 44100 && I.v index < 44120) {
    match L.nth negative_cases (I.v index - 44100) {
      Some pair -> { let x, y = pair; ArenaReplay.check (Rewrite x y) x y }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 44200) {
    ArenaReplay.check (Rewrite (binary X.Add a b) sum) (binary X.Add a b) a
  } else if (I.v index = 44201) {
    ArenaReplay.check (Trans (Rewrite (binary X.Add a b) sum) (Refl a)) (binary X.Add a b) a
  } else if (I.v index = 44202) {
    let bad = Rewrite (binary X.Multiply a b) a;
    ArenaReplay.check (Trans bad (Sym bad)) (binary X.Multiply a b) (binary X.Multiply a b)
  } else {
    4294967294ul
  }
}
