module ArenaArrayTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Array.PrimitiveDispatch
module N = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let aa = atom "array.a" A.int_array
let ab = atom "array.b" A.int_array
let x = atom "array.x" N.int_s
let y = atom "array.y" N.int_s
let z = atom "array.z" N.int_s
let k = atom "array.k" N.int_s
let j = atom "array.j" N.int_s
let lit (n:int) =
  App { decl_name = "Int"; domain = []; range = N.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []
let constant (v:expr) =
  App { decl_name = "const"; domain = [N.int_s]; range = A.int_array;
        interp = Some Z3.Ast.Tags.op_const_array; int_params = [] } [v]
let ite (c t u:expr) = App (Z3.Array.Syntax.term_ite_decl N.int_s) [c; t; u]
let s = A.store aa k x
let read_s = A.select s k
let expanded = ite (C.mk_eq_expr k j) x (A.select aa j)
let cases : list (expr & expr) = [
  (read_s, x);
  (A.select (A.store aa (lit 1) x) (lit 2), A.select aa (lit 2));
  (A.select (A.store aa (lit (-4)) x) (lit 2), A.select aa (lit 2));
  (A.select s j, expanded);
  (A.select s j, ite (C.mk_eq_expr j k) x (A.select aa j));
  (A.select (constant x) k, x);
  (A.store s k y, A.store aa k y);
  (A.store (A.store aa (lit 2) y) (lit 1) x,
   A.store (A.store aa (lit 1) x) (lit 2) y);
  (A.store (A.store s j z) k y, A.store (A.store aa j z) k y);
  (A.store (constant x) k x, constant x);
  (A.store aa k (A.select aa k), aa);
  (C.mk_eq_expr (constant x) (constant y), C.mk_eq_expr x y);
  (C.mk_eq_expr s aa, C.mk_eq_expr (A.select aa k) x)
]

let retag (e:expr) (tag:option int) (parameters:list int) : expr =
  match e with App f args -> App { f with interp = tag; int_params = parameters } args | _ -> e
let rerange (e:expr) (s:sort) : expr =
  match e with App f args -> App { f with range = s } args | _ -> e
let redomain (e:expr) (ss:list sort) : expr =
  match e with App f args -> App { f with domain = ss } args | _ -> e
let rename (e:expr) : expr =
  match e with App f args -> App { f with decl_name = "forged" } args | _ -> e
let rec stores (n:nat) (base:expr) : Tot expr (decreases n) =
  if n = 0 then base else A.store (stores (n - 1) base) j z
let negatives : list (expr & expr) = [
  (read_s, y);
  (A.select (A.store aa (lit 1) x) (lit 1), A.select aa (lit 1));
  (A.select s j, A.select aa j);
  (A.select s j, ite (C.mk_eq_expr k j) (A.select aa j) x);
  (A.select s j, ite (C.mk_eq_expr k j) x (A.select ab j));
  (A.select s j, ite (C.mk_eq_expr k z) x (A.select aa j));
  (A.store (A.store aa j y) k x, A.store (A.store aa k x) j y);
  (A.store s k y, A.store aa k x);
  (A.store (constant x) k y, constant x);
  (A.store aa k (A.select ab k), aa);
  (C.mk_eq_expr (constant x) (constant y), C.mk_eq_expr x z);
  (C.mk_eq_expr s aa, C.mk_eq_expr (A.select aa j) x);
  (retag read_s None [], x);
  (retag read_s (Some Z3.Ast.Tags.op_select) [1], x);
  (rename read_s, x);
  (rerange read_s bool_sort, x);
  (redomain read_s [A.int_array; bool_sort], x);
  (A.select (retag s None []) k, x);
  (A.select (retag (constant x) (Some Z3.Ast.Tags.op_const_array) [1]) k, x);
  (A.select (A.store aa (Var 0 N.int_s) x) (Var 0 N.int_s), x);
  (A.select (stores 170 aa) j, z);
  (A.store (stores 65 s) k y, A.store (stores 65 aa) k y)
]

let bool_array = ArraySort [bool_sort] N.int_s
let bool_base = atom "array.bool-index" bool_array
let bool_store =
  App { decl_name = "store"; domain = [bool_array; bool_sort; N.int_s];
        range = bool_array; interp = Some Z3.Ast.Tags.op_store; int_params = [] }
      [bool_base; C.true_expr; x]
let bool_read =
  App { decl_name = "select"; domain = [bool_array; bool_sort]; range = N.int_s;
        interp = Some Z3.Ast.Tags.op_select; int_params = [] } [bool_store; C.true_expr]
let nested = A.store (A.store aa (lit 1) x) (lit 2) y
let squashed = A.store (A.store aa (lit 2) y) (lit 1) y
let integration_cases : list (expr & expr) = [
  (read_s, x);
  (read_s, y);
  (A.select s j, A.select aa j);
  (retag read_s None [], x);
  (retag read_s (Some Z3.Ast.Tags.op_select) [1], x);
  (bool_read, x);
  (read_s, y);
  (read_s, y);
  (read_s, y);
  (nested, A.store (A.store aa (lit 2) x) (lit 1) y);
  (A.store (A.store aa k x) j y, A.store (A.store aa j y) k x);
  (A.store nested (lit 1) y, squashed);
  (A.store nested (lit 3) y, squashed);
  (C.mk_eq_expr (constant x) (constant y), C.true_expr);
  (C.mk_eq_expr s aa, C.mk_eq_expr (A.select aa k) y);
  (A.select s j, ite (C.mk_eq_expr k k) x (A.select aa j))
]

fn run (input:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  let index = if I.v input >= 7200 && I.v input < 7216
              then I.add input 6100ul else input;
  if (I.v index = 13306) {
    ArenaReplay.check (Rewrite read_s x) read_s y
  } else if (I.v index = 13307) {
    ArenaReplay.check (Trans (Rewrite read_s x) (Refl y)) read_s y
  } else if (I.v index = 13308) {
    let q = Rewrite read_s y;
    ArenaReplay.check (Trans q (Sym q)) read_s read_s
  } else if (I.v index >= 13300 && I.v index < 13316) {
    match L.nth integration_cases (I.v index - 13300) {
      Some pair -> {
        let a, b = pair;
        ArenaReplay.check (Rewrite a b) a b
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 13200) {
    ArenaReplay.check (Rewrite read_s x) read_s y
  } else if (I.v index = 13201) {
    ArenaReplay.check (Trans (Rewrite read_s x) (Refl y)) read_s y
  } else if (I.v index = 13202) {
    let q = Rewrite read_s y;
    ArenaReplay.check (Trans q (Sym q)) read_s read_s
  } else if (I.v index >= 13000 && I.v index < 13026) {
    let offset = I.v index - 13000;
    match L.nth cases (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) {
          ArenaReplay.check (Rewrite a b) a b
        } else {
          ArenaReplay.check (Rewrite b a) b a
        }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 13100 && I.v index < 13122) {
    match L.nth negatives (I.v index - 13100) {
      Some pair -> {
        let a, b = pair;
        ArenaReplay.check (Rewrite a b) a b
      }
      None -> { 4294967295ul }
    }
  } else { 4294967295ul }
}
