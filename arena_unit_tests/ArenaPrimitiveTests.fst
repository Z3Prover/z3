module ArenaPrimitiveTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module A = Z3.Arith.Real.AlgebraicDispatch
module F = Z3.FloatingPoint.PrimitiveDispatch
module V = Z3.FloatingPoint.Value
module D = Z3.FloatingPoint.RewriteDispatch
module N = Z3.Arith.Linear.Syntax
module J = Z3.FloatingPoint.IntegerDispatch

let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let num (n:int) = A.fraction n 1
let square_root (n:int) = A.root (num n)
let root2 = square_root 2
let mul (a b:expr) = App A.times [a;b]
let div (a b:expr) = App A.divide [a;b]
let s = SortApp (FloatSymbol 3 4) []
let wide = SortApp (FloatSymbol 8 24) []
let x = atom "primitive-fx" s
let y = atom "primitive-fy" s
let z = atom "primitive-fz" s
let rm (n:int) =
  App {decl_name="rounding"; domain=[]; range=D.rounding_sort; interp=Some 921; int_params=[n]} []
let fp (name:string) (op:nat) (parameters:list int) =
  App {decl_name=name; domain=[]; range=s; interp=Some op; int_params=parameters} []
let pzero = fp "+zero" 903 []
let nzero = fp "-zero" 904 []
let one = fp "fp.numeral" 950 [24]
let negative_one = fp "fp.numeral" 950 [88]
let nan = fp "NaN" 900 []
let inf = fp "+oo" 901 []
let add (mode a b:expr) = App (F.add_decl (get_sort a)) [mode;a;b]
let fused (a b c:expr) = App (F.fma_decl s) [rm 0;a;b;c]
let inf_test (a:expr) =
  App F.and_decl [F.negative_equality a inf;F.negative_equality a nan]
let to_float_decl : func_decl = {
  decl_name="to_fp"; domain=[D.rounding_sort;N.real_s]; range=s;
  interp=Some 953; int_params=[3;4];
}
let real_atom = atom "primitive-real" N.real_s
let converted = App to_float_decl [rm 0;real_atom]
let is_nan (e:expr) = App (F.nan_decl (get_sort e)) [e]
let positives : list (expr & expr) = [
  (mul root2 root2,num 2);
  (App A.le [num 2;root2],R.false_expr);
  (div root2 (num 2),A.root (A.fraction 1 2));
  (div (num 2) root2,root2);
  (div (square_root 8) root2,num 2);
  (App A.power [root2;num 2],num 2);
  (mul (square_root 3) (square_root 3),num 3);
  (div (square_root 12) (square_root 3),num 2);
  (add (rm 0) x y,add (rm 0) y x);
  (add (rm 3) x y,add (rm 3) y x);
  (add (atom "primitive-mode" D.rounding_sort) x y,
   add (atom "primitive-mode" D.rounding_sort) y x);
  (fused pzero one x,add (rm 0) pzero x);
  (fused nzero one x,add (rm 0) nzero x);
  (fused pzero negative_one x,add (rm 0) nzero x);
  (fused nzero negative_one x,add (rm 0) pzero x);
  (fused pzero one x,add (rm 0) x pzero);
  (App (F.less_decl s) [x;inf],inf_test x);
  (is_nan converted,R.false_expr)
]
let negatives : list (expr & expr) = [
  (mul root2 root2,num 3);
  (mul (square_root (-2)) (square_root (-2)),num (-2));
  (div root2 (num 0),root2);
  (div root2 (num 2),root2);
  (div (num 2) root2,num 2);
  (div (square_root 8) root2,num 3);
  (App A.le [num 1;root2],R.false_expr);
  (mul (A.root (Var 0 N.real_s)) (A.root (Var 0 N.real_s)),Var 0 N.real_s);
  (add (rm 0) x y,add (rm 1) y x);
  (add (rm 0) x y,add (rm 0) y z);
  (App {(F.add_decl s) with interp=None} [rm 0;x;y],add (rm 0) y x);
  (add (rm 0) x (atom "wrong-width" wide),add (rm 0) (atom "wrong-width" wide) x);
  (fused pzero nan x,add (rm 0) pzero x);
  (fused pzero inf x,add (rm 0) pzero x);
  (fused pzero y x,add (rm 0) pzero x);
  (fused pzero negative_one x,add (rm 0) pzero x);
  (fused pzero one x,add (rm 0) pzero y);
  (App (F.less_decl s) [x;inf],F.negative_equality x inf);
  (App (F.less_decl s) [x;fp "-oo" 902 []],inf_test x);
  (is_nan (App {to_float_decl with interp=None} [rm 0;real_atom]),R.false_expr)
]
let rec deep (n:nat) : Tot expr (decreases n) =
  if n = 0 then x else add (rm 0) x (deep (n - 1))
let guarded_source (mode:expr) (negative:bool) (factor addend:expr) =
  App (F.fma_decl s) [mode;F.zero_literal s negative;factor;addend]
let guarded_a = guarded_source (rm 0) false x y
let guarded_b = F.guarded_target false (rm 0) x y
let guarded_choice = F.selected_zero false x
let guarded_sum = add (rm 0) guarded_choice y
let nonfinite = App F.or_decl [is_nan x;App (F.infinite_decl s) [x]]
let guarded_bad : list (expr & expr) = [
  (guarded_a,guarded_sum);
  (guarded_a,App (F.ite_decl s) [nonfinite;guarded_sum;nan]);
  (guarded_a,App (F.ite_decl s) [F.finite_guard x;guarded_sum;inf]);
  (guarded_a,F.guarded_target true (rm 0) x y);
  (guarded_a,F.guarded_target false (rm 1) x y);
  (guarded_a,F.guarded_target false (rm 0) y x);
  (guarded_a,F.guarded_target false (rm 0) x z);
  (guarded_a,App (F.ite_decl s) [F.finite_guard x;add (rm 0) y guarded_choice;nan]);
  (App {(F.fma_decl s) with interp=None} [rm 0;pzero;x;y],guarded_b);
  (guarded_source (num 0) false x y,guarded_b);
  (guarded_source (rm 0) false (atom "wide-factor" wide) y,guarded_b);
  (guarded_source (rm 0) false x (atom "wide-addend" wide),guarded_b);
  (App (F.fma_decl s) [rm 0;fp "NaN" 903 [];x;y],guarded_b);
  (App (F.fma_decl s) [rm 0;App {(App?.decl pzero) with interp=None} [];x;y],guarded_b);
  (guarded_a,App (F.ite_decl s)
    [App F.not_decl [App F.or_decl [is_nan x;App {(F.infinite_decl s) with interp=None} [x]]];
     guarded_sum;nan]);
  (guarded_source (rm 0) false (Var 0 s) y,F.guarded_target false (rm 0) (Var 0 s) y);
  (guarded_a,App {(F.ite_decl s) with decl_name="ite"} [F.finite_guard x;guarded_sum;nan]);
  (App {(F.fma_decl s) with int_params=[0]} [rm 0;pzero;x;y],guarded_b);
  (App (F.fma_decl wide) [rm 0;F.zero_literal wide false;atom "wide-x" wide;atom "wide-y" wide],guarded_b);
  (guarded_a,y)
]
let exact_a = guarded_source (J.mode_expr 0) false x one
let exact_b = F.exact_target x
let exact_bad : list (expr & expr) = [
  (exact_a,one);
  (exact_a,App (F.ite_decl s) [nonfinite;one;nan]);
  (exact_a,App (F.ite_decl s) [F.finite_guard x;one;inf]);
  (exact_a,F.exact_target y);
  (guarded_source (J.mode_expr 0) false x negative_one,exact_b);
  (exact_a,App (F.ite_decl s) [F.finite_guard x;negative_one;nan]);
  (guarded_source (J.mode_expr 0) false x (fp "fp.numeral" 950 [32]),exact_b);
  (guarded_source (rm 0) false x one,exact_b);
  (guarded_source (J.mode_expr 5) false x one,exact_b);
  (guarded_source (atom "exact-symbolic-mode" D.rounding_sort) false x one,exact_b);
  (App {(F.fma_decl s) with interp=None} [J.mode_expr 0;pzero;x;one],exact_b);
  (App {(F.fma_decl s) with decl_name="fma"} [J.mode_expr 0;pzero;x;one],exact_b);
  (App (F.fma_decl s) [J.mode_expr 0;fp "NaN" 903 [];x;one],exact_b);
  (App (F.fma_decl s) [J.mode_expr 0;pzero;x;fp "+zero" 950 [24]],exact_b);
  (App (F.fma_decl s) [J.mode_expr 0;pzero;atom "exact-wide" wide;one],exact_b);
  (exact_a,App {(F.ite_decl s) with decl_name="ite"} [F.finite_guard x;one;nan]);
  (exact_a,App (F.ite_decl s)
    [App F.not_decl [App F.or_decl [is_nan x;App {(F.infinite_decl s) with interp=None} [x]]];
     one;nan]);
  (App (F.fma_decl s) [J.mode_expr 0;pzero;Var 0 s;one],F.exact_target (Var 0 s));
  (App {(F.fma_decl s) with int_params=[0]} [J.mode_expr 0;pzero;x;one],exact_b);
  (exact_a,y)
]
fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 50300 && I.v index < 50320) {
    let offset = I.v index - 50300;
    let entry = offset / 2;
    let a = guarded_source (J.mode_expr (entry / 2)) (entry % 2 = 1) x one;
    let b = F.exact_target x;
    if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 50320 && I.v index < 50340) {
    match L.nth exact_bad (I.v index - 50320) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 50340) {
    ArenaReplay.check (Rewrite exact_a exact_b) exact_a y
  } else if (I.v index = 50341) {
    ArenaReplay.check (Trans (Rewrite exact_a exact_b) (Refl y)) exact_a y
  } else if (I.v index = 50342) {
    let bad = Rewrite exact_a one;
    ArenaReplay.check (Trans bad (Sym bad)) exact_a exact_a
  } else if (I.v index = 50343) {
    let a = guarded_source (J.mode_expr 0) false (Var 0 s) one;
    if (F.exact_check a (F.exact_target (Var 0 s))) { 0ul } else { 1ul }
  } else if (I.v index = 50344) {
    let e = deep 80;
    let a = guarded_source (J.mode_expr 0) false e one;
    if (F.exact_check a (F.exact_target e)) { 0ul } else { 1ul }
  } else if (I.v index = 50345) {
    if (F.check exact_a exact_b) { 0ul } else { 1ul }
  } else if (I.v index >= 50200 && I.v index < 50220) {
    let offset = I.v index - 50200;
    let entry = offset / 2;
    let negative = entry % 2 = 1;
    let mode = rm (entry / 2);
    let a = guarded_source mode negative x y;
    let b = F.guarded_target negative mode x y;
    if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
    else { ArenaReplay.check (Rewrite b a) b a }
  } else if (I.v index >= 50220 && I.v index < 50240) {
    match L.nth guarded_bad (I.v index - 50220) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 50240) {
    ArenaReplay.check (Rewrite guarded_a guarded_b) guarded_a y
  } else if (I.v index = 50241) {
    ArenaReplay.check (Trans (Rewrite guarded_a guarded_b) (Refl y)) guarded_a y
  } else if (I.v index = 50242) {
    let bad = Rewrite guarded_a guarded_sum;
    ArenaReplay.check (Trans bad (Sym bad)) guarded_a guarded_a
  } else if (I.v index = 50243) {
    let a = guarded_source (rm 0) false (Var 0 s) y;
    let b = F.guarded_target false (rm 0) (Var 0 s) y;
    if (F.check a b) { 0ul } else { 1ul }
  } else if (I.v index = 50244) {
    let e = deep 80;
    let a = guarded_source (rm 0) false e y;
    let b = F.guarded_target false (rm 0) e y;
    if (F.check a b) { 0ul } else { 1ul }
  } else if (I.v index = 50245) {
    let mode = atom "guarded-symbolic-mode" D.rounding_sort;
    let a = guarded_source mode false x y;
    let b = F.guarded_target false mode x y;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 48000 && I.v index < 48036) {
    let offset = I.v index - 48000;
    match L.nth positives (offset / 2) {
      Some pair -> {
        let a,b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 48040 && I.v index < 48060) {
    match L.nth negatives (I.v index - 48040) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 48060) {
    ArenaReplay.check (Rewrite (mul root2 root2) (num 2)) (mul root2 root2) (num 3)
  } else if (I.v index = 48061) {
    ArenaReplay.check (Trans (Rewrite (mul root2 root2) (num 2)) (Refl (num 3))) (mul root2 root2) (num 3)
  } else if (I.v index = 48062) {
    let bad = Rewrite (div root2 (num 0)) root2;
    ArenaReplay.check (Trans bad (Sym bad)) (div root2 (num 0)) (div root2 (num 0))
  } else if (I.v index = 48063) {
    let a = add (rm 0) (Var 0 s) y;
    let b = add (rm 0) y (Var 0 s);
    if (F.check a b) { 0ul } else { 1ul }
  } else if (I.v index = 48064) {
    let e = deep 80;
    if (F.check (add (rm 0) e y) (add (rm 0) y e)) { 0ul } else { 1ul }
  } else if (I.v index >= 48065 && I.v index < 48068) {
    let bad = if I.v index = 48065 then fp "NaN" 903 []
              else if I.v index = 48066 then fp "+zero" 950 [24]
              else fp "fp.numeral" 904 [];
    let a = if I.v index = 48066 then pzero else bad;
    let b = if I.v index = 48066 then bad else one;
    let zero = if I.v index = 48067 then nzero else pzero;
    if (F.check (fused a b x) (add (rm 0) zero x)) { 0ul } else { 1ul }
  } else {
    ArenaFloatingPointTests.run index
  }
}
