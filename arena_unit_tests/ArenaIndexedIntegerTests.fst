module ArenaIndexedIntegerTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module DV = Z3.Arith.Integer.DivisionSoundness
module IX = Z3.Arith.Integer.Indexed
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let num (n:int) =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []
let x = atom A.int_s "indexed.x"
let y = atom A.int_s "indexed.y"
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
let indexed (width:nat) (op:IX.operation) (a b:expr) = App (IX.declaration width op) [a; b]
let modulo (a:expr) (n:int) = App DV.remainder_decl [a; num n]
let mul (a b:expr) =
  App { decl_name = "*"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_arith_mul; int_params = [] } [a; b]
let positive_cases : list (expr & expr) = [
  (indexed 8 IX.BitAnd (num 259) (num 5), num 1);
  (indexed 8 IX.BitAnd x (num 0), num 0);
  (indexed 8 IX.BitAnd x (num 15), modulo x 16);
  (indexed 8 IX.ShiftLeft (num 3) (num 2), num 12);
  (indexed 8 IX.ShiftLeft x (num 2), modulo (mul x (num 4)) 256);
  (indexed 8 IX.ShiftLeft (num 0) x, num 0);
  (indexed 8 IX.LogicalRight (num 16) (num 2), num 4);
  (indexed 8 IX.LogicalRight x (num 0), modulo x 256);
  (indexed 8 IX.ArithmeticRight (num 240) (num 2), num 252);
  (indexed 8 IX.BitAnd (num 0) x, num 0);
  (indexed 8 IX.BitAnd (num (-1)) (num 5), num 5);
  (indexed 8 IX.LogicalRight (num 259) (num 0), num 3);
  (indexed 8 IX.ShiftLeft (num (-1)) (num 1), num 254);
  (indexed 8 IX.LogicalRight (num (-1)) (num 1), num 127);
  (indexed 8 IX.ArithmeticRight (num (-1)) (num (-1)), num 255);
  (indexed 8 IX.ShiftLeft (num 1) (num (-1)), num 0);
  (indexed 8 IX.LogicalRight (num 1) (num (-1)), num 0);
  (indexed 8 IX.ArithmeticRight (num 127) (num (-1)), num 0);
  (indexed 0 IX.BitAnd x y, num 0);
  (indexed 0 IX.ShiftLeft x y, num 0);
  (indexed 0 IX.LogicalRight x y, num 0);
  (indexed 0 IX.ArithmeticRight x y, num 0);
  (indexed 1 IX.BitAnd (num 1) (num 3), num 1);
  (indexed 1 IX.ShiftLeft (num 3) (num 2), num 1);
  (indexed 1 IX.LogicalRight (num 3) (num 2), num 1);
  (indexed 1 IX.ArithmeticRight (num 1) (num 1), num 1);
  (indexed 8 IX.ShiftLeft x (num 2), modulo (mul (num 4) x) 256);
  (modulo x 256, indexed 8 IX.LogicalRight x (num 0));
  (indexed 64 IX.ShiftLeft (num 1) (num 63), num 9223372036854775808);
  (indexed 64 IX.BitAnd (num (-1)) (num 18446744073709551615), num 18446744073709551615)
]
let negative_cases : list (expr & expr) = [
  (indexed 65 IX.LogicalRight (num 1) (num 0), num 1);
  (indexed 8 IX.BitAnd x (num 15), modulo x 8);
  (indexed 8 IX.ShiftLeft x (num 2), modulo (mul x (num 4)) 8);
  (indexed 8 IX.ShiftLeft x (num 2), modulo (mul x (num (-4))) 256);
  (indexed 8 IX.ArithmeticRight (num 240) (num 2), num 60);
  (indexed 8 IX.LogicalRight (num 240) (num 2), num 252);
  (indexed 8 IX.ShiftLeft (num 3) (num 2), num 6);
  (indexed 8 IX.BitAnd (num 259) (num 5), num 5);
  (indexed 8 IX.LogicalRight (num 16) (num 258), num 8);
  (indexed 8 IX.ShiftLeft x (num 8), modulo (mul x (num 256)) 256);
  (indexed 8 IX.BitAnd x (num 14), modulo x 15);
  (indexed 8 IX.ArithmeticRight x (num 0), x)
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
  } else if (I.v index >= 42100 && I.v index < 42130) {
    match L.nth positive_cases (I.v index - 42100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 42200 && I.v index < 42212) {
    match L.nth negative_cases (I.v index - 42200) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else {
    4294967294ul
  }
}
