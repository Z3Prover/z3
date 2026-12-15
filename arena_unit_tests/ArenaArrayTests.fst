module ArenaArrayTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.Array.RewriteDispatch
module Primitive = ArenaArrayPrimitiveTests
module BooleanArrays = ArenaArrayBooleanTests
module R = Z3.Proof.Clause
module I = FStar.UInt32

let atom (name:string) (s:sort) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let number (n:int) =
  App { decl_name = "Int"; domain = []; range = F.integer_sort;
        interp = Some 22; int_params = [n; 1] } []
let a = atom "a" F.array_sort
let i = atom "i" F.integer_sort
let j = atom "j" F.integer_sort
let v = atom "v" F.integer_sort
let w = atom "w" F.integer_sort
let c = App F.constant_decl [v]
let stored = F.write a i v
let source = F.read stored i
let other = F.read a i
let nested = F.write (F.write a (number 1) v) (number 2) w
let wrong = F.write (F.write a (number 2) v) (number 1) w
let shadowed = F.write nested (number 1) w
let squashed = F.write (F.write a (number 2) w) (number 1) w

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    7200 -> { ArenaReplay.check (Rewrite source v) source v }
    7201 -> { ArenaReplay.check (Rewrite source w) source w }
    7202 -> {
      let x = F.read stored j;
      let y = F.read a j;
      ArenaReplay.check (Rewrite x y) x y
    }
    7203 -> {
      let f = { F.read_decl with interp = None };
      let x = App f [stored; i];
      ArenaReplay.check (Rewrite x v) x v
    }
    7204 -> {
      let f = { F.read_decl with int_params = [1] };
      let x = App f [stored; i];
      ArenaReplay.check (Rewrite x v) x v
    }
    7205 -> {
      let s = ArraySort [bool_sort] F.integer_sort;
      let b = atom "b" s;
      let f = { decl_name = "store"; domain = [s; bool_sort; F.integer_sort];
                range = s; interp = Some 4; int_params = [] };
      let g = { decl_name = "select"; domain = [s; bool_sort]; range = F.integer_sort;
                interp = Some 3; int_params = [] };
      let x = App g [App f [b; R.true_expr; v]; R.true_expr];
      ArenaReplay.check (Rewrite x v) x v
    }
    7206 -> { ArenaReplay.check (Rewrite source v) source w }
    7207 -> { ArenaReplay.check (Trans (Rewrite source v) (Refl w)) source w }
    7208 -> {
      let q = Rewrite source w;
      ArenaReplay.check (Trans q (Sym q)) source source
    }
    7209 -> { ArenaReplay.check (Rewrite nested wrong) nested wrong }
    7210 -> {
      let x = F.write (F.write a i v) j w;
      let y = F.write (F.write a j w) i v;
      ArenaReplay.check (Rewrite x y) x y
    }
    7211 -> { ArenaReplay.check (Rewrite shadowed squashed) shadowed squashed }
    7212 -> {
      let x = F.write nested (number 3) w;
      ArenaReplay.check (Rewrite x squashed) x squashed
    }
    7213 -> {
      let x = R.mk_eq_expr c (App F.constant_decl [w]);
      ArenaReplay.check (Rewrite x R.true_expr) x R.true_expr
    }
    7214 -> {
      let x = R.mk_eq_expr stored a;
      let y = R.mk_eq_expr other w;
      ArenaReplay.check (Rewrite x y) x y
    }
    7215 -> {
      let x = F.read stored j;
      let y = App F.choose_decl [R.mk_eq_expr i i; v; F.read a j];
      ArenaReplay.check (Rewrite x y) x y
    }
    _ -> {
      if (I.v index >= 16000 && I.v index < 16203) {
        BooleanArrays.run index
      } else {
        Primitive.run index
      }
    }
  }
}
