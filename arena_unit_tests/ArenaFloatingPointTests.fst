module ArenaFloatingPointTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module L = FStar.List.Tot
module I = FStar.UInt32
module R = Z3.Proof.Clause
module F = Z3.FloatingPoint.RewriteDispatch

let s = SortApp (FloatSymbol 8 24) []
let wide = SortApp (FloatSymbol 11 53) []
let atom (name:string) (t:sort) =
  App {decl_name=name; domain=[]; range=t; interp=None; int_params=[]} []
let x = atom "fp-x" s
let y = atom "fp-y" s
let app (op:nat) (t:sort) (xs:list expr) =
  App {decl_name="fp"; domain=L.map get_sort xs; range=t; interp=Some op; int_params=[]} xs
let nan = app 900 s []
let pinf = app 901 s []
let ninf = app 902 s []
let pzero = app 903 s []
let nzero = app 904 s []
let neg (a:expr) = app 905 (get_sort a) [a]
let abs (a:expr) = app 906 (get_sort a) [a]
let compare (op:nat) (a b:expr) = app op bool_sort [a; b]
let pred (op:nat) (a:expr) = app op bool_sort [a]
let minimum (a b:expr) = app 919 (get_sort a) [a; b]
let maximum (a b:expr) = app 920 (get_sort a) [a; b]
let rm (n:int) =
  App {decl_name="rounding"; domain=[]; range=F.rounding_sort; interp=Some 921; int_params=[n]} []
let positives : list (expr & expr) = [
  (neg pzero, nzero);
  (neg (neg x), x);
  (abs (abs x), abs x);
  (compare 911 pzero nzero, R.true_expr);
  (compare 907 nan x, R.false_expr);
  (compare 911 nan x, R.false_expr);
  (compare 907 x x, R.false_expr);
  (pred 915 pinf, R.false_expr);
  (R.mk_eq_expr pzero nzero, R.false_expr);
  (R.mk_eq_expr (rm 0) (rm 4), R.false_expr);
  (maximum nan x, x);
  (compare 909 x y, compare 907 y x);
  (compare 910 x y, compare 908 y x);
  (minimum x nan, x);
  (maximum x nan, x);
  (minimum nan x, x);
  (pred 912 nan, R.true_expr);
  (pred 917 nzero, R.true_expr);
  (pred 917 pzero, R.false_expr);
  (compare 911 nan nan, R.false_expr);
  (R.mk_eq_expr nan nan, R.true_expr);
  (compare 907 ninf pinf, R.true_expr)
]
let opaque_neg (a:expr) =
  App {decl_name="fp.neg"; domain=[get_sort a]; range=get_sort a; interp=None; int_params=[]} [a]
let parameterized_neg (a:expr) =
  App {decl_name="fp.neg"; domain=[get_sort a]; range=get_sort a; interp=Some 905; int_params=[0]} [a]
let negatives : list (expr & expr) = [
  (neg (neg x), y);
  (abs (abs x), x);
  (compare 911 nan x, R.true_expr);
  (compare 907 x x, R.true_expr);
  (R.mk_eq_expr pzero nzero, R.true_expr);
  (compare 911 pzero nzero, R.false_expr);
  (pred 915 pinf, R.true_expr);
  (compare 909 x y, compare 907 x y);
  (maximum nan x, y);
  (R.mk_eq_expr (rm 0) (rm 4), R.true_expr);
  (opaque_neg (opaque_neg x), x);
  (parameterized_neg (parameterized_neg x), x);
  (compare 907 nan (atom "wide" wide), R.false_expr);
  (R.mk_eq_expr (rm 0) (rm 5), R.false_expr);
  (R.mk_eq_expr nan nan, R.false_expr);
  (minimum pzero nzero, pzero)
]
let rec chain (n:nat) : Tot expr (decreases n) =
  if n = 0 then pzero else neg (chain (n - 1))

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 24000 && I.v index < 24044) {
    let offset = I.v index - 24000;
    match L.nth positives (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 24100 && I.v index < 24116) {
    match L.nth negatives (I.v index - 24100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 24200) {
    ArenaReplay.check (Rewrite (neg (neg x)) x) (neg (neg x)) y
  } else if (I.v index = 24201) {
    ArenaReplay.check (Trans (Rewrite (neg (neg x)) x) (Refl y)) (neg (neg x)) y
  } else if (I.v index = 24202) {
    let bad = Rewrite (neg (neg x)) y;
    ArenaReplay.check (Trans bad (Sym bad)) (neg (neg x)) (neg (neg x))
  } else if (I.v index = 24210 || I.v index = 24211) {
    let e = chain (if I.v index = 24210 then 127 else 128);
    if (F.check e e) { 0ul } else { 1ul }
  } else if (I.v index = 24212) {
    let e = neg (neg (Var 0 s));
    if (F.check e (Var 0 s)) { 0ul } else { 1ul }
  } else { 4294967295ul }
}
