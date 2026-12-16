module ArenaFloatingIntegerTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module F = Z3.FloatingPoint.IntegerDispatch
module E = Z3.FloatingPoint.Encoding
module A = Z3.Arith.Linear.Syntax
module R = Z3.Proof.Clause
module T = Z3.Ast.Tags

let x = App {decl_name="integer-fp-x";domain=[];range=A.int_s;interp=None;int_params=[]} []
let source (rm:nat) (normal:bool) (i:expr) =
  App (F.predicate_decl (if normal then 915 else 913)) [F.cast rm i]
let target (rm:nat) (normal:bool) (i:expr) =
  if normal then F.normal rm i else F.overflow rm i
let forged_mode = App {
  decl_name="roundTowardZero";domain=[];range=Z3.FloatingPoint.RewriteDispatch.rounding_sort;
  interp=Some 921;int_params=[0];
} []
let bad_cast (declaration:func_decl) (args:list expr) =
  App (F.predicate_decl 913) [App declaration args]
let real_x = App F.to_real_decl [x]
let negatives : list (expr & expr) = [
  (source 0 false x,F.upper x);
  (source 2 false x,F.lower x);
  (source 3 false x,F.upper x);
  (source 4 false x,F.overflow 0 x);
  (source 0 true x,F.negate (App (R.eq_decl A.int_s) [x;F.numeral 0]));
  (source 2 true x,F.normal 3 x);
  (source 3 true x,F.normal 2 x);
  (source 0 false x,App (F.comparison_decl true) [x;F.numeral 15]);
  (bad_cast {F.cast_decl with interp=None} [F.mode_expr 0;real_x],F.overflow 0 x);
  (bad_cast {F.cast_decl with int_params=[4;3]} [F.mode_expr 0;real_x],F.overflow 0 x);
  (bad_cast {F.cast_decl with decl_name="fake-to-fp"} [F.mode_expr 0;real_x],F.overflow 0 x);
  (bad_cast F.cast_decl [forged_mode;real_x],F.overflow 0 x);
  (bad_cast F.cast_decl [F.mode_expr 5;real_x],F.overflow 0 x);
  (bad_cast F.cast_decl [F.mode_expr 0;x],F.overflow 0 x);
  (bad_cast F.cast_decl [F.mode_expr 0;App {F.to_real_decl with interp=None} [x]],F.overflow 0 x);
  (App {(F.predicate_decl 913) with decl_name="fake-is-infinite"} [F.cast 0 x],F.overflow 0 x)
]
let inputs : list int = [-16; -15; -1; 0; 1; 15; 16]
let encodings : list (list int) = [
  [120;119;88;0;24;55;56];
  [120;119;88;0;24;55;56];
  [119;119;88;0;24;55;56];
  [120;119;88;0;24;55;55];
  [119;119;88;0;24;55;55]
]
let rec deep (n:nat) : Tot expr (decreases n) =
  if n = 0 then x else
  App {decl_name="deep-integer";domain=[A.int_s];range=A.int_s;interp=None;int_params=[]} [deep (n-1)]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 49040 && I.v index < 49060) {
    let offset = I.v index - 49040;
    let rm = offset / 4;
    let normal = offset % 4 >= 2;
    let a = source rm normal x;
    let b = target rm normal x;
    if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 49060 && I.v index < 49076) {
    match L.nth negatives (I.v index - 49060) {
      Some pair -> { let a,b = pair; if (F.check a b) { 0ul } else { 1ul } }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 49080 && I.v index < 49115) {
    let offset = I.v index - 49080;
    match (L.nth inputs (offset % 7),L.nth encodings (offset / 7)) {
      (Some n,Some values) -> {
        match L.nth values (offset % 7) {
          Some bits -> {
            if (E.encode 3 4 (F.round_integer (offset / 7) n) = Some bits) { 0ul }
            else { 1ul }
          }
          None -> { 4294967295ul }
        }
      }
      (_,_) -> { 4294967295ul }
    }
  } else if (I.v index >= 49120 && I.v index < 49151) {
    let n = (I.v index - 49120) - 15;
    if (E.ratio 3 4 (F.round_integer 0 n) = Some (n,1)) { 0ul } else { 1ul }
  } else if (I.v index = 49160) {
    ArenaReplay.check (Rewrite (source 0 false x) (F.overflow 0 x)) (source 0 false x) R.false_expr
  } else if (I.v index = 49161) {
    ArenaReplay.check
      (Trans (Rewrite (source 0 false x) (F.overflow 0 x)) (Refl R.false_expr))
      (source 0 false x) R.false_expr
  } else if (I.v index = 49162) {
    let a,b = source 0 false x,F.upper x;
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  } else if (I.v index = 49163) {
    if (F.check (source 0 false (Var 0 A.int_s)) (F.overflow 0 (Var 0 A.int_s))) { 0ul } else { 1ul }
  } else if (I.v index = 49164) {
    let e = deep 80;
    if (F.check (source 0 false e) (F.overflow 0 e)) { 0ul } else { 1ul }
  } else {
    ArenaPrimitiveTests.run index
  }
}
