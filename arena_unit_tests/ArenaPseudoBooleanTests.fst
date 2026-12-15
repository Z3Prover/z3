module ArenaPseudoBooleanTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.PseudoBoolean.ExhaustiveDispatch
module R = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (name:string) =
  App { decl_name=name; domain=[]; range=bool_sort; interp=None; int_params=[] } []
let p = atom "p"
let q = atom "q"
let r = atom "r"
let s = atom "s"
let pb (tag:int) (parameters:list int) (args:list expr) =
  App { decl_name="native.pb"; domain=L.map get_sort args; range=bool_sort;
        interp=Some tag; int_params=parameters } args
let native_pb (name:string) (tag:int) (parameters:list int) (args:list expr) =
  App { decl_name=name; domain=L.map get_sort args; range=bool_sort;
        interp=Some tag; int_params=parameters } args
let source = pb 551 [3; 2; 2] [R.true_expr; p]
let wrong = pb 551 [3; 2; 2] [p; q]
let refused (a b:expr) = if F.check a b then 0ul else 1ul
let rec nested (n:nat) : Tot expr (decreases n) =
  if n = 0 then p else R.mk_not_expr (nested (n - 1))

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    7900 -> { ArenaReplay.check (Rewrite source p) source p }
    7901 -> { ArenaReplay.check (Rewrite source q) source q }
    7902 -> {
      let a = pb 551 [0; -2; 1] [p; q];
      let b = R.mk_not_expr p;
      ArenaReplay.check (Rewrite a b) a b
    }
    7903 -> {
      let a = pb 550 [1; 1; 1] [p; q];
      let b = pb 551 [1; 1; 1] [R.mk_not_expr p; R.mk_not_expr q];
      ArenaReplay.check (Rewrite a b) a b
    }
    7904 -> {
      let a = pb 552 [0; 3] [p];
      let b = R.mk_not_expr p;
      ArenaReplay.check (Rewrite a b) a b
    }
    7905 -> {
      let a = pb 551 [2; 1; 1; 1] [p; p; q];
      ArenaReplay.check (Rewrite a p) a p
    }
    7906 -> {
      let a = pb 551 [2; 3; 2] [R.mk_not_expr p; q];
      let b = pb 551 [-1; -3; 2] [p; q];
      ArenaReplay.check (Rewrite a b) a b
    }
    7907 -> { refused (pb 551 [2; 2] [p; q]) p }
    7908 -> { ArenaReplay.check (Rewrite source p) source q }
    7909 -> { ArenaReplay.check (Trans (Rewrite source p) (Refl q)) source q }
    7910 -> {
      let proof = Rewrite source q;
      ArenaReplay.check (Trans proof (Sym proof)) source source
    }
    7911 -> { refused (pb 551 [0; 1; 1; 1; 1] [p; q; r; s]) R.true_expr }
    7912 -> { refused (pb 551 [1; 129] [p]) p }
    7913 -> { refused (pb 551 [129; 129] [p]) p }
    7914 -> { refused (pb 551 [0; -129] [p]) (R.mk_not_expr p) }
    7915 -> { refused (pb 551 [1; 1; 1] [p]) p }
    7916 -> { refused (pb 551 [] [p]) p }
    7917 -> { refused (pb 553 [1; 1] [p]) p }
    7918 -> {
      let a = App { decl_name="pbge"; domain=[bool_sort]; range=bool_sort;
                    interp=None; int_params=[] } [p];
      refused a p
    }
    7919 -> {
      let a = App { decl_name="native.pb"; domain=[SortApp IntSymbol []]; range=bool_sort;
                    interp=Some 551; int_params=[1; 1] } [p];
      refused a p
    }
    7920 -> {
      let a = App { decl_name="native.pb"; domain=[bool_sort]; range=SortApp IntSymbol [];
                    interp=Some 551; int_params=[1; 1] } [p];
      refused a p
    }
    7921 -> { refused (pb 551 [1; 1] [Var 0 bool_sort]) p }
    7922 -> {
      let a = pb 551 [9; 1; 1; 1; 1; 1; 1; 1; 1; 1] [p; p; p; p; p; p; p; p; p];
      refused a p
    }
    7923 -> { refused (nested 129) (nested 129) }
    7924 -> {
      let a = pb 551 [2; 1; 1; 1] [p; q; r];
      let b = pb 550 [1; 1; 1; 1] [R.mk_not_expr p; R.mk_not_expr q; R.mk_not_expr r];
      ArenaReplay.check (Rewrite a b) a b
    }
    7925 -> {
      let a = pb 551 [2; 1; 1; 1] [p; q; r];
      let b = pb 550 [2; 1; 1; 1] [R.mk_not_expr p; R.mk_not_expr q; R.mk_not_expr r];
      ArenaReplay.check (Rewrite a b) a b
    }
    7926 -> {
      let a = pb 551 [2; 0; 2; 3] [p; R.false_expr; q];
      ArenaReplay.check (Rewrite a q) a q
    }
    7927 -> {
      let a = pb 551 [2; 5; 1] [p; q];
      ArenaReplay.check (Rewrite a p) a p
    }
    7928 -> { ArenaReplay.check (Rewrite wrong p) wrong p }
    7929 -> {
      let a = native_pb "pbge" 500 [3; 2; 2] [R.true_expr; p];
      ArenaReplay.check (Rewrite a p) a p
    }
    7930 -> {
      let a = native_pb "at-most" 504 [0] [p; p; p; p; p];
      let b = R.mk_not_expr p;
      ArenaReplay.check (Rewrite a b) a b
    }
    7931 -> { refused (native_pb "at-most" 504 [0; 1] [p]) R.true_expr }
    7932 -> { refused (native_pb "pbge" 500 [3; 2; 2] [R.true_expr; p]) q }
    7933 -> {
      let a = nested 5;
      let b = R.mk_not_expr p;
      ArenaReplay.check (Rewrite a b) a b
    }
    _ -> { ArenaPbTests.run index }
  }
}
