module ArenaModelValueTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.Semantics.FiniteContext
module R = Z3.Proof.Clause
module A = Z3.Proof.Distinct
module I = FStar.UInt32
module L = FStar.List.Tot

let carrier = BaseSort "model-value-control"
let point (n:int) : func_decl = {
  decl_name = "model.value"; domain = []; range = carrier;
  interp = Some F.model_value_tag; int_params = [n];
}
let zero = App (point 0) []
let one = App (point 1) []
let equal = R.mk_eq_expr zero one
let distinct = A.mk_distinct_expr carrier [zero; one]
let wrong = Rewrite equal R.true_expr

let rec points (n:nat) : Tot (list expr) (decreases n) =
  if n = 0 then [] else App (point n) [] :: points (n - 1)

let packed (n:nat) : expr =
  App { decl_name = "decl!model-value-control.pack";
        domain = A.repeat_sort carrier n; range = bool_sort;
        interp = None; int_params = [] } (points n)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    22000 -> { ArenaContextReplay.check (Rewrite equal R.false_expr) equal R.false_expr }
    22001 -> { ArenaContextReplay.check (Rewrite R.false_expr equal) R.false_expr equal }
    22002 -> { ArenaContextReplay.check (Rewrite distinct R.true_expr) distinct R.true_expr }
    22003 -> {
      let a = R.mk_not_expr equal;
      let b = R.mk_not_expr R.false_expr;
      let p = Congr R.not_decl [equal] [R.false_expr] [Rewrite equal R.false_expr];
      ArenaContextReplay.check p a b
    }
    22004 -> { ArenaContextReplay.check wrong equal R.true_expr }
    22005 -> {
      let a = R.mk_eq_expr zero zero;
      ArenaContextReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    22006 -> {
      let a = R.mk_eq_expr (App (point (-1)) []) one;
      ArenaContextReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    22007 -> {
      let a = R.mk_eq_expr (App { point 0 with interp = None } []) one;
      ArenaContextReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    22008 -> {
      ArenaContextReplay.check (Trans wrong (Sym wrong)) equal equal
    }
    22009 -> {
      ArenaContextReplay.check (Rewrite equal R.false_expr) equal R.true_expr
    }
    22010 -> {
      let a = R.mk_not_expr equal;
      let b = R.mk_not_expr R.false_expr;
      ArenaContextReplay.check (Congr R.not_decl [equal] [R.false_expr] []) a b
    }
    22011 -> {
      let a = R.mk_eq_expr (App (point 0) [one]) one;
      ArenaContextReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    22012 -> {
      let a = R.mk_eq_expr zero (App (point 4294967295) []);
      ArenaContextReplay.check (Rewrite a R.false_expr) a R.false_expr
    }
    22013 -> {
      let bad = App { point 0 with range = SortApp IntSymbol [] } [];
      let a = R.mk_eq_expr bad bad;
      ArenaContextReplay.check (Refl a) a a
    }
    22014 -> { ArenaReplay.check (Rewrite equal R.false_expr) equal R.false_expr }
    22015 -> {
      let a = packed 17;
      ArenaContextReplay.check (Refl a) a a
    }
    22016 -> {
      let a = packed 16;
      ArenaContextReplay.check (Refl a) a a
    }
    _ -> { 4294967295ul }
  }
}
