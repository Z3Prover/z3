module ArenaFiniteFieldTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.FiniteField.RewriteDispatch
module R = Z3.Proof.Clause
module I = FStar.UInt32

let field (p:int) = SortApp (FiniteFieldSymbol p) []
let atom (name:string) (p:int) =
  App { decl_name = name; domain = []; range = field p; interp = None; int_params = [] } []
let op (p:int) (tag:int) (args:list expr) =
  App { decl_name = "field"; domain = FStar.List.Tot.map get_sort args;
        range = field p; interp = Some tag; int_params = [] } args
let lit (p n:int) =
  App { decl_name = "field.literal"; domain = []; range = field p;
        interp = Some 500; int_params = [n] } []
let add (a b:expr) = op 7 501 [a; b]
let mul (a b:expr) = op 7 502 [a; b]
let a = atom "a" 7
let b = atom "b" 7
let c = atom "c" 7
let d = atom "d" 7
let source = mul (lit 7 3) (add a b)
let target = add (mul (lit 7 3) a) (mul (lit 7 3) b)
let wrong = add (mul (lit 7 3) a) b
let native_lit (p n:int) =
  App { decl_name = "native.field.literal"; domain = []; range = field p;
        interp = Some 300; int_params = [p; n] } []
let native_op (p:int) (tag:int) (parameters:list int) (args:list expr) =
  App { decl_name = "native.field"; domain = FStar.List.Tot.map get_sort args;
        range = field p; interp = Some tag; int_params = parameters } args

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    7100 -> { ArenaReplay.check (Rewrite source target) source target }
    7101 -> { ArenaReplay.check (Rewrite source wrong) source wrong }
    7102 -> {
      let x = add (lit 7 5) (lit 7 4);
      let y = lit 7 3;
      ArenaReplay.check (Rewrite x y) x y
    }
    7103 -> {
      let x = App { decl_name = "ff.add"; domain = [field 7; field 7]; range = field 7;
                    interp = None; int_params = [] } [a; lit 7 0];
      ArenaReplay.check (Rewrite x a) x a
    }
    7104 -> {
      let x = App { decl_name = "ff.add"; domain = [field 7; field 7]; range = field 7;
                    interp = Some 501; int_params = [1] } [a; lit 7 0];
      ArenaReplay.check (Rewrite x a) x a
    }
    7105 -> {
      let x = atom "a" 5;
      ArenaReplay.check (Rewrite a x) a x
    }
    7106 -> {
      let x = op 4 501 [atom "a" 4; lit 4 0];
      let y = atom "a" 4;
      ArenaReplay.check (Rewrite x y) x y
    }
    7107 -> {
      let x = op 11 501 [atom "a" 11; lit 11 0];
      let y = atom "a" 11;
      ArenaReplay.check (Rewrite x y) x y
    }
    7108 -> {
      let x = add (add (add a b) c) d;
      let y = add a (add b (add c d));
      ArenaReplay.check (Rewrite x y) x y
    }
    7109 -> { ArenaReplay.check (Rewrite source target) source a }
    7110 -> { ArenaReplay.check (Trans (Rewrite source target) (Refl a)) source a }
    7111 -> {
      let q = Rewrite source wrong;
      ArenaReplay.check (Trans q (Sym q)) source source
    }
    7112 -> {
      let x = op 7 504 [a; b; c];
      let y = add (add a (mul (lit 7 2) b)) (mul (lit 7 4) c);
      ArenaReplay.check (Rewrite x y) x y
    }
    7113 -> {
      let x = op 7 504 [a; b];
      let y = add a b;
      ArenaReplay.check (Rewrite x y) x y
    }
    7114 -> {
      let x = R.mk_eq_expr (add a (lit 7 1)) a;
      ArenaReplay.check (Rewrite x R.true_expr) x R.true_expr
    }
    7115 -> {
      let x = add a (lit 7 7);
      ArenaReplay.check (Rewrite x a) x a
    }
    7116 -> {
      let x = op 2 501 [atom "a" 2; op 2 503 [atom "a" 2]];
      let y = lit 2 0;
      ArenaReplay.check (Rewrite x y) x y
    }
    7117 -> {
      let x = op 3 501 [atom "a" 3; op 3 503 [atom "a" 3]];
      let y = lit 3 0;
      ArenaReplay.check (Rewrite x y) x y
    }
    7118 -> {
      let x = op 5 501 [atom "a" 5; op 5 503 [atom "a" 5]];
      let y = lit 5 0;
      ArenaReplay.check (Rewrite x y) x y
    }
    7119 -> {
      let x = native_op 7 301 [7] [a; native_lit 7 0];
      let result = if F.check x a then 0ul else 1ul;
      result
    }
    7120 -> {
      let x = native_op 7 301 [5] [a; native_lit 7 0];
      let result = if F.check x a then 0ul else 1ul;
      result
    }
    7121 -> {
      let x = native_op 7 301 [] [a; native_lit 7 0];
      let result = if F.check x a then 0ul else 1ul;
      result
    }
    7122 -> {
      let x = native_op 7 301 [7] [a; native_lit 5 0];
      let result = if F.check x a then 0ul else 1ul;
      result
    }
    7123 -> {
      let x = native_op 7 301 [7] [a; native_lit 7 7];
      let result = if F.check x a then 0ul else 1ul;
      result
    }
    7124 -> {
      let x = native_op 7 304 [7] [a; b];
      let y = native_op 7 301 [7] [a; native_op 7 302 [7] [native_lit 7 2; b]];
      let result = if F.check x y then 0ul else 1ul;
      result
    }
    _ -> { 4294967295ul }
  }
}
