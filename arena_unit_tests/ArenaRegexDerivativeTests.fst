module ArenaRegexDerivativeTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module D = Z3.Regex.DerivativeDispatch
module S = Z3.Regex.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.GroundDispatch

let text (xs:list int) =
  App { (S.decl 422 "String" [] Q.string_sort) with int_params=xs } []
let singleton (xs:list int) = M.to_re (text xs)
let none = S.empty_expr D.regex_sort
let source = D.derivative (Q.character 97) (singleton [97; 98; 99])
let target = singleton [98; 99]
let rec repeat (n:nat) (x:int) : Tot (list int) (decreases n) =
  if n = 0 then [] else x::repeat (n-1) x
let positive_cases : list (expr & expr) = [
  (source, target);
  (target, source);
  (D.derivative (Q.character 98) (singleton [97; 98; 99]), none);
  (D.derivative (Q.character 97) (singleton []), none);
  (D.derivative (Q.character 97) (singleton [97]), singleton []);
  (D.derivative (Q.character 0) (singleton [0; 97]), singleton [97]);
  (D.derivative (Q.character 196607) (singleton [196607; 0]), singleton [0]);
  (D.derivative (Q.character 97) (singleton (repeat 32 97)), singleton (repeat 31 97))
]
let declaration = S.decl 449 "re.derivative" [Q.char_sort; D.regex_sort] D.regex_sort
let changed (d:func_decl) = App d [Q.character 97; singleton [97; 98; 99]]
let opaque_regex = App { decl_name="opaque"; domain=[]; range=D.regex_sort;
                   interp=None; int_params=[] } []
let negative_cases : list (expr & expr) = [
  (source, singleton [97; 99]);
  (source, none);
  (changed { declaration with interp=None }, target);
  (changed { declaration with interp=Some 437 }, target);
  (changed { declaration with decl_name="spoofed" }, target);
  (changed { declaration with int_params=[1] }, target);
  (changed { declaration with domain=[D.regex_sort; Q.char_sort] }, target);
  (changed { declaration with range=Q.string_sort }, target);
  (D.derivative (Q.character 97) (text [97; 98; 99]), target);
  (D.derivative (Q.character 97) opaque_regex, target);
  (D.derivative (Q.character 196608) (singleton [196608; 97]), singleton [97]);
  (D.derivative (Q.character 97) (singleton (repeat 33 97)), singleton (repeat 32 97));
  (D.derivative (Var 0 Q.char_sort) (singleton [97; 98; 99]), target);
  (D.derivative (Q.character 97) (singleton [97]), none);
  (D.derivative (Q.character 98) (singleton [97; 98; 99]), target);
  (D.derivative (Q.character 97) (singleton []), singleton [])
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 61000 && I.v index < 61008) {
    match L.nth positive_cases (I.v index - 61000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 61100 && I.v index < 61116) {
    match L.nth negative_cases (I.v index - 61100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 61200) {
    ArenaReplay.check (Rewrite source target) source none
  } else if (I.v index = 61201) {
    ArenaReplay.check (Trans (Rewrite source target) (Refl none)) source none
  } else if (I.v index = 61202) {
    let bad = Rewrite source none;
    ArenaReplay.check (Trans bad (Sym bad)) source source
  } else {
    4294967294ul
  }
}
