module ArenaDatatypeTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module D = Z3.Datatype.RewriteDispatch
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let pair : D.schema = {owner=600; first=2; second=None}
let choice : D.schema = {owner=601; first=1; second=Some 0}
let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let x = atom "dt.x" D.integer_sort
let y = atom "dt.y" D.integer_sort
let z = atom "dt.z" D.integer_sort
let p = atom "dt.pair" (D.carrier pair)
let q = atom "dt.choice" (D.carrier choice)
let constructor (s:D.schema) (c:int) (args:list expr) =
  App {decl_name="dt.constructor"; domain=D.domains (D.arity s c); range=D.carrier s;
       interp=Some 800; int_params=[c; 0]} args
let recognize (symbolic:bool) (s:D.schema) (c:int) (d:expr) =
  App {decl_name=(if symbolic then "dt.symbolic-is" else "dt.is");
       domain=[D.carrier s]; range=bool_sort;
       interp=Some (if symbolic then 801 else 802); int_params=[c; 0]} [d]
let read (s:D.schema) (c:int) (n:nat) (d:expr) =
  App {decl_name="dt.accessor"; domain=[D.carrier s]; range=D.integer_sort;
       interp=Some 803; int_params=[c; n]} [d]
let write (s:D.schema) (c:int) (n:nat) (d v:expr) =
  App {decl_name="dt.update"; domain=[D.carrier s; D.integer_sort]; range=D.carrier s;
       interp=Some 804; int_params=[c; n]} [d; v]
let make_pair (a b:expr) = constructor pair 0 [a; b]
let some (a:expr) = constructor choice 0 [a]
let none = constructor choice 1 []
let conjunction (a b:expr) =
  App (C.and_decl [a; b]) [a; b]
let source = read pair 0 0 (make_pair x y)
let rec updates (n:nat) : Tot expr (decreases n) =
  if n = 0 then p else write pair 0 0 (updates (n - 1)) x
let positives : list (expr & expr) = [
  (recognize true choice 0 q, recognize false choice 0 q);
  (recognize false pair 0 p, C.true_expr);
  (recognize false choice 0 (write choice 0 0 q x), recognize false choice 0 q);
  (recognize false choice 0 none, C.false_expr);
  (source, x);
  (read pair 0 0 (write pair 0 0 p x), x);
  (read pair 0 1 (write pair 0 0 p x), read pair 0 1 p);
  (write pair 0 0 (make_pair x y) z, make_pair z y);
  (write choice 0 0 none x, none);
  (C.mk_eq_expr (some x) none, C.false_expr);
  (C.mk_eq_expr (make_pair x y) (make_pair y z),
   conjunction (C.mk_eq_expr x y) (C.mk_eq_expr y z));
  (C.mk_eq_expr (some x) (some y), C.mk_eq_expr x y);
  (write pair 0 1 (make_pair x y) z, make_pair x z);
  (read pair 0 1 (updates 30), read pair 0 1 p)
]
let retag (e:expr) (tag:option int) (parameters:list int) =
  match e with App f args -> App {f with interp=tag; int_params=parameters} args | _ -> e
let rename (e:expr) =
  match e with App f args -> App {f with decl_name="forged"} args | _ -> e
let negatives : list (expr & expr) = [
  (source, y);
  (recognize false choice 0 (some x), C.false_expr);
  (recognize false choice 0 none, C.true_expr);
  (recognize true choice 0 q, recognize false choice 1 q);
  (recognize false choice 0 (write choice 0 0 q x), C.true_expr);
  (read pair 0 1 (write pair 0 0 p x), x);
  (read pair 0 0 (write pair 0 0 p x), read pair 0 0 p);
  (read choice 0 0 (write choice 0 0 q x), x);
  (write pair 0 0 (make_pair x y) z, make_pair y z);
  (write choice 0 0 none x, some x);
  (C.mk_eq_expr (make_pair x y) (make_pair y z), C.mk_eq_expr x y);
  (retag source None [], x);
  (retag source (Some 803) [0; 2], x);
  (retag source (Some 803) [1; 0], x);
  (retag source (Some 803) [0; 0; 1], x);
  (rename source, x);
  (read pair 0 0 (retag (make_pair x y) None []), x);
  (read pair 0 0 (rename (make_pair x y)), x);
  (read pair 0 0 (retag (make_pair x y) (Some 800) [0; 1]), x);
  (read pair 0 0 (write pair 0 1 p y), x);
  (read pair 0 0 (updates 31), x);
  (read pair 0 0 (make_pair (Var 0 D.integer_sort) y), Var 0 D.integer_sort);
  (retag source (Some 603) [0; 0], x);
  (retag (recognize false pair 0 p) (Some 602) [0; 0], C.true_expr)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index = 15200) {
    ArenaReplay.check (Rewrite source x) source y
  } else if (I.v index = 15201) {
    ArenaReplay.check (Trans (Rewrite source x) (Refl y)) source y
  } else if (I.v index = 15202) {
    let bad = Rewrite source y;
    ArenaReplay.check (Trans bad (Sym bad)) source source
  } else if (I.v index >= 15000 && I.v index < 15028) {
    let offset = I.v index - 15000;
    match L.nth positives (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 15100 && I.v index < 15124) {
    match L.nth negatives (I.v index - 15100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else { 4294967295ul }
}
