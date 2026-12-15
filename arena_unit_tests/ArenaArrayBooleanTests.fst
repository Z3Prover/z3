module ArenaArrayBooleanTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module A = Z3.Array.BooleanDispatch
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let a = atom "boolean-array.a" A.bool_array
let b = atom "boolean-array.b" A.bool_array
let c = atom "boolean-array.c" A.bool_array
let d = atom "boolean-array.d" A.bool_array
let operation (tag:int) (name:string) (range:sort) (args:list expr) =
  App {decl_name=name; domain=L.map get_sort args; range=range;
       interp=Some tag; int_params=[]} args
let neg (x:expr) = operation 700 "array.map.not" A.bool_array [x]
let both (x y:expr) = operation 701 "array.map.and" A.bool_array [x; y]
let either (x y:expr) = operation 702 "array.map.or" A.bool_array [x; y]
let union (xs:list expr) = operation 703 "array.set.union" A.bool_array xs
let difference (x y:expr) = operation 704 "array.set.difference" A.bool_array [x; y]
let subset (x y:expr) = operation 705 "array.set.subset" bool_sort [x; y]
let constant (b:bool) =
  App {decl_name="const"; domain=[bool_sort]; range=A.bool_array;
       interp=Some Z3.Ast.Tags.op_const_array; int_params=[]}
      [if b then C.true_expr else C.false_expr]
let rec negations (n:nat) : Tot expr (decreases n) =
  if n = 0 then a else neg (negations (n - 1))
let source = neg (neg a)
let cases : list (expr & expr) = [
  (source, a);
  (both a (both a b), both a b);
  (both a (neg a), constant false);
  (both a (neg (both a b)), both a (neg b));
  (union [a], a);
  (union [a; b], either a b);
  (difference a b, both a (neg b));
  (subset a b, C.mk_eq_expr (both a b) a);
  (negations 126, a)
]
let retag (e:expr) (tag:option int) (parameters:list int) =
  match e with App f args -> App {f with interp=tag; int_params=parameters} args | _ -> e
let rename (e:expr) =
  match e with App f args -> App {f with decl_name="forged"} args | _ -> e
let domain (e:expr) (ss:list sort) =
  match e with App f args -> App {f with domain=ss} args | _ -> e
let range (e:expr) (s:sort) =
  match e with App f args -> App {f with range=s} args | _ -> e
let negatives : list (expr & expr) = [
  (source, b);
  (both a (neg b), constant false);
  (both a (neg a), constant true);
  (both a (both a b), a);
  (difference a b, either a b);
  (subset a b, C.mk_eq_expr a b);
  (retag source None [], a);
  (rename source, a);
  (retag source (Some 700) [1], a);
  (retag source (Some 701) [], a);
  (domain source [bool_sort], a);
  (range source bool_sort, a);
  (operation 701 "array.map.and" A.bool_array [a], a);
  (operation 700 "array.map.not" A.bool_array [a; b], a);
  (neg (rename (neg a)), a);
  (both a (neg a), rename (constant false));
  (both a (neg a), retag (constant false) None []);
  (subset a b, C.mk_eq_expr (either a b) a);
  (negations 126, union [a]);
  (union [a; b; c; d], operation 702 "array.map.or" A.bool_array [a; b; c; d]);
  (neg (neg (Var 0 A.bool_array)), Var 0 A.bool_array)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index = 16200) {
    ArenaReplay.check (Rewrite source a) source b
  } else if (I.v index = 16201) {
    ArenaReplay.check (Trans (Rewrite source a) (Refl b)) source b
  } else if (I.v index = 16202) {
    let bad = Rewrite source b;
    ArenaReplay.check (Trans bad (Sym bad)) source source
  } else if (I.v index >= 16000 && I.v index < 16018) {
    let offset = I.v index - 16000;
    match L.nth cases (offset / 2) {
      Some pair -> {
        let x, y = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite x y) x y }
        else { ArenaReplay.check (Rewrite y x) y x }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 16100 && I.v index < 16121) {
    match L.nth negatives (I.v index - 16100) {
      Some pair -> { let x, y = pair; ArenaReplay.check (Rewrite x y) x y }
      None -> { 4294967295ul }
    }
  } else { 4294967295ul }
}
