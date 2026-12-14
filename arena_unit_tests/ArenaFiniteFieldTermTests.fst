module ArenaFiniteFieldTermTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.FiniteField.Soundness
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (p:int) (name:string) =
  App { decl_name = name; domain = []; range = F.ff_sort p;
        interp = None; int_params = [] } []
let num (p n:int) =
  App { decl_name = "ff"; domain = []; range = F.ff_sort p;
        interp = Some 300; int_params = [p; n] } []
let op (p:int) (tag:decl_kind) (args:list expr) =
  App { decl_name = "field-op"; domain = F.repeat_sort p (L.length args);
        range = F.ff_sort p; interp = Some tag; int_params = [p] } args
let neg (x:expr) = op 7 303 [x]
let mul (x y:expr) = op 7 302 [x; y]
let x = atom 7 "x"
let y = atom 7 "y"
let scaled = mul (num 7 6) x
let fake = App { decl_name = "ff.neg"; domain = [F.ff_sort 7]; range = F.ff_sort 7;
                 interp = None; int_params = [] } [x]
let parameterized =
  App { decl_name = "ff.neg"; domain = [F.ff_sort 7]; range = F.ff_sort 7;
        interp = Some 303; int_params = [7; 1] } [x]

let positive_cases : list (expr & expr) = [
  (neg x, scaled);
  (neg scaled, x);
  (neg (neg x), x);
  (neg (num 7 6), num 7 1)
]
let negative_cases : list (expr & expr) = [
  (neg x, x);
  (neg x, mul (num 7 5) x);
  (neg x, mul (num 7 6) y);
  (neg x, op 5 302 [num 5 4; atom 5 "x"]);
  (fake, scaled);
  (parameterized, scaled);
  (neg x, mul (num 7 7) x);
  (neg (Var 0 (F.ff_sort 7)), mul (num 7 6) (Var 0 (F.ff_sort 7)))
]
let cases = L.append positive_cases negative_cases

let cases_length () : Lemma (L.length cases == 12) =
  assert_norm (L.length cases == 12)

let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> F.term_equivalent a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (F.term_equivalent a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  cases_length ();
  if (I.v index >= 9500 && I.v index < 9512) {
    let a, b = L.index cases (I.v index - 9500);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
