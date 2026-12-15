module ArenaIndexedIntegerTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let num (n:int) =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []
let x = atom A.int_s "indexed.x"
let r = atom A.real_s "indexed.r"
let lshr_decl : func_decl = {
  decl_name = "int.lshr"; domain = [A.int_s; A.int_s]; range = A.int_s;
  interp = Some 43; int_params = [8];
}
let invalid : list (expr & expr) = [
  (App { lshr_decl with interp = None } [x; num 0], x);
  (App { lshr_decl with decl_name = "spoofed.lshr" } [x; num 0], x);
  (App { lshr_decl with int_params = [] } [x; num 0], x);
  (App { lshr_decl with int_params = [8; 0] } [x; num 0], x);
  (App { lshr_decl with int_params = [-1] } [x; num 0], x);
  (App { lshr_decl with int_params = [4097] } [x; num 0], x);
  (App { lshr_decl with domain = [bool_sort; A.int_s] } [C.true_expr; num 0], x);
  (App { lshr_decl with range = A.real_s } [x; num 0], r);
  (App { lshr_decl with domain = [A.int_s] } [x], x);
  (App lshr_decl [num 259; num 0], num 259);
  (App lshr_decl [x; num 0], x);
  (App { lshr_decl with decl_name = "int.band"; interp = Some 41 } [x; num 0], x);
  (App { lshr_decl with decl_name = "int.shl"; interp = Some 42 } [x; num 0], x);
  (App { lshr_decl with decl_name = "int.ashr"; interp = Some 44 } [x; num 0], x)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 42000 && I.v index < 42014) {
    match L.nth invalid (I.v index - 42000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 42014) {
    let a = App lshr_decl [x; num 0];
    ArenaReplay.check (Rewrite a x) a (num 0)
  } else if (I.v index = 42015) {
    let a = App lshr_decl [x; num 0];
    let bad = Rewrite a x;
    ArenaReplay.check (Trans bad (Sym bad)) a a
  } else {
    4294967294ul
  }
}
