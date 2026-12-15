module ArenaFloatingPointTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module L = FStar.List.Tot
module I = FStar.UInt32
module R = Z3.Proof.Clause
module F = Z3.FloatingPoint.RewriteDispatch
module A = Z3.FloatingPoint.ArithmeticDispatch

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

let arithmetic (op:nat) (xs:list expr) = app op s xs
let add (a b:expr) = arithmetic 922 [rm 0; a; b]
let sub (a b:expr) = arithmetic 923 [rm 0; a; b]
let fma (a b c:expr) = arithmetic 926 [rm 0; a; b; c]
let arithmetic_positives : list (expr & expr) = [
  (add pinf pinf, pinf);
  (sub pinf pinf, nan);
  (arithmetic 924 [rm 0; pinf; pinf], pinf);
  (arithmetic 925 [rm 0; pinf; pinf], nan);
  (fma pzero pzero pinf, pinf);
  (arithmetic 927 [rm 0; pzero], pzero);
  (arithmetic 928 [rm 0; nzero], nzero);
  (arithmetic 929 [pinf; pzero], nan);
  (sub x y, add x (neg y));
  (fma pzero x nan, nan);
  (add ninf pinf, nan);
  (arithmetic 922 [rm 3; pzero; nzero], nzero);
  (add pzero nzero, pzero);
  (arithmetic 924 [rm 0; nzero; ninf], nan);
  (arithmetic 925 [rm 4; nzero; pinf], nzero);
  (arithmetic 927 [rm 2; ninf], nan);
  (arithmetic 928 [rm 1; ninf], ninf);
  (fma nan x y, nan)
]
let arithmetic_negatives : list (expr & expr) = [
  (add pinf pinf, ninf);
  (sub pinf pinf, pinf);
  (arithmetic 924 [rm 0; pinf; pinf], nan);
  (arithmetic 925 [rm 0; pinf; pinf], pinf);
  (fma pzero pzero pinf, nan);
  (arithmetic 927 [rm 0; pzero], nzero);
  (arithmetic 928 [rm 0; nzero], pzero);
  (arithmetic 929 [pinf; pzero], pzero);
  (sub x y, add x y);
  (fma pzero x nan, pinf);
  (arithmetic 922 [rm 0; x; y], arithmetic 922 [rm 0; y; x]);
  (arithmetic 922 [rm 5; pinf; pinf], pinf);
  (App {decl_name="fp.add"; domain=[F.rounding_sort; s; s]; range=s;
        interp=None; int_params=[]} [rm 0; pinf; pinf], pinf);
  (App {decl_name="fp.add"; domain=[F.rounding_sort; s; s]; range=s;
        interp=Some 922; int_params=[0]} [rm 0; pinf; pinf], pinf);
  (arithmetic 922 [rm 0; pinf; app 901 wide []], pinf);
  (sub (Var 0 s) y, add (Var 0 s) (neg y))
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 24044 && I.v index < 24080) {
    let offset = I.v index - 24044;
    match L.nth arithmetic_positives (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 24080 && I.v index < 24096) {
    match L.nth arithmetic_negatives (I.v index - 24080) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 24096) {
    ArenaReplay.check (Rewrite (sub x y) (add x (neg y))) (sub x y) x
  } else if (I.v index = 24097) {
    ArenaReplay.check (Trans (Rewrite (sub x y) (add x (neg y))) (Refl x)) (sub x y) x
  } else if (I.v index = 24098) {
    let bad = Rewrite (sub x y) (add x y);
    ArenaReplay.check (Trans bad (Sym bad)) (sub x y) (sub x y)
  } else if (I.v index = 24203 || I.v index = 24204) {
    let e = chain (if I.v index = 24203 then 127 else 128);
    if (A.check e e) { 0ul } else { 1ul }
  } else if (I.v index = 24205) {
    let target = arithmetic 922 [rm 4; x; neg y];
    ArenaReplay.check (Rewrite (sub x y) target) (sub x y) target
  } else if (I.v index >= 24000 && I.v index < 24044) {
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
