module ArenaArrayFunctionTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.Array.FunctionDispatch
module Carrier = Z3.Array.CarrierDispatch
module P = Z3.Array.PrimitiveDispatch
module N = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module I = FStar.UInt32
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let x = atom "function.x" N.int_s
let y = atom "function.y" N.int_s
let z = atom "function.z" N.int_s
let a = atom "function.a" F.int_array
let b = atom "function.b" F.int_array
let variable = Var 0 N.int_s
let operation (name:string) (tag:int) (parameters:list int) (range:sort) (xs:list expr) =
  App {decl_name=name; domain=L.map get_sort xs; range=range;
       interp=Some tag; int_params=parameters} xs
let call (i:int) (xs:list expr) = operation "int.function" 708 [i] N.int_s xs
let mapped (i:int) (xs:list expr) = operation "array.map.function" 706 [i] F.int_array xs
let as_array (i:int) = operation "array.as-function" 707 [i] F.int_array []
let constant (e:expr) = operation "const" 32 [] F.int_array [e]
let numeral (n:int) = operation "Int" 22 [n; 1] N.int_s []
let plus (e f:expr) = operation "+" 2 [] N.int_s [e; f]
let choose (p t u:expr) = operation "if" 19 [] N.int_s [p; t; u]
let lambda (body:expr) = Quantifier Lambda_k [N.int_s] F.int_array body
let all_indices (body:expr) = Quantifier Forall_k [N.int_s] bool_sort body
let eq = C.mk_eq_expr
let read_map = P.select (mapped 11 [a]) x
let read_call = call 11 [P.select a x]
let stores = P.store (P.store (P.store a (numeral 0) x) (numeral 1) y) (numeral 2) z
let expanded = choose (eq variable (numeral 2)) z
                 (choose (eq variable (numeral 1)) y
                   (choose (eq variable (numeral 0)) x (P.select a variable)))
let cases : list (expr & expr) = [
  (read_map, read_call);
  (P.select (as_array 11) x, call 11 [x]);
  (mapped 11 [constant x], constant (call 11 [x]));
  (mapped 12 [P.store a x y; constant z],
   P.store (mapped 12 [a; constant z]) x (call 12 [y; z]));
  (mapped 11 [lambda (plus variable (numeral 1))],
   lambda (call 11 [plus variable (numeral 1)]));
  (eq (constant x) (lambda (call 11 [variable])),
   all_indices (eq (call 11 [variable]) x));
  (eq (lambda (call 11 [variable])) (lambda (plus (numeral 1) variable)),
   all_indices (eq (call 11 [variable]) (plus (numeral 1) variable)));
  (eq stores b, eq (lambda expanded) b);
  (lambda x, constant x);
  (lambda (P.select a variable), a);
  (P.select (lambda (call 11 [variable])) (P.select (as_array 11) x),
   call 11 [call 11 [x]]);
  (lambda (plus x (numeral 1)), constant (plus x (numeral 1)))
]
let change (e:expr) (name:string) (tag:option int) (ps:list int) =
  match e with App f xs -> App {f with decl_name=name; interp=tag; int_params=ps} xs | _ -> e
let wrong_map = mapped 19 [a]
let negatives : list (expr & expr) = [
  (read_map, call 19 [P.select a x]);
  (P.select (as_array 19) x, call 11 [x]);
  (mapped 11 [constant x], constant (call 19 [x]));
  (mapped 12 [P.store a x y; constant z],
   P.store (mapped 12 [a; constant z]) x (call 12 [z; y]));
  (mapped 11 [lambda variable], lambda (call 19 [variable]));
  (eq (constant x) (lambda (call 11 [variable])),
   all_indices (eq (call 11 [variable]) y));
  (eq (lambda (call 11 [variable])) (lambda (plus (numeral 1) variable)),
   all_indices (eq (call 19 [variable]) (plus (numeral 1) variable)));
  (eq stores b, eq (lambda (P.select a variable)) b);
  (lambda variable, constant x);
  (lambda (P.select b variable), a);
  (P.select (mapped (-1) [a]) x, call 11 [P.select a x]);
  (P.select (change wrong_map "array.map.function" None []) x, read_call);
  (P.select (change wrong_map "forged" (Some 706) [11]) x, read_call);
  (P.select (change wrong_map "array.map.function" (Some 700) [11]) x, read_call);
  (P.select (change wrong_map "array.map.function" (Some 706) []) x, read_call);
  (read_map, change read_call "int.function" (Some 708) []);
  (read_map, change read_call "int.function" (Some 708) [11; 1]);
  (read_map, change read_call "forged" (Some 708) [11]);
  (read_map, call 11 [P.select b x]);
  (P.select (mapped 11 [a; b]) x, call 11 [P.select a x]);
  (P.select (mapped 11 []) x, call 11 [x]);
  (P.select (as_array 11) variable, call 11 [variable]);
  (lambda (Var 1 N.int_s), constant x);
  (eq (constant x) (lambda (call 11 [variable])),
   Quantifier Exists_k [N.int_s] bool_sort (eq (call 11 [variable]) x));
  (mapped 12 [P.store a x y; P.store b z y],
   P.store (mapped 12 [a; b]) x (call 12 [y; y]))
]
let rec doubling (n:nat) : Tot expr (decreases n) =
  if n = 0 then numeral 1
  else P.select (lambda (plus variable variable)) (doubling (n - 1))

let u = BaseSort "carrier.U"
let ua = Carrier.array_sort u
let ui = atom "carrier.index" u
let uj = atom "carrier.other" u
let uv = Var 0 u
let uconst (e:expr) = operation "const" 32 [] ua [e]
let ustore (a k v:expr) = operation "store" 4 [] ua [a; k; v]
let uselect (a k:expr) = operation "select" 3 [] N.int_s [a; k]
let ulambda (e:expr) = Quantifier Lambda_k [u] ua e
let uforall (e:expr) = Quantifier Forall_k [u] bool_sort e
let ux = uconst x
let uz = uconst z
let us = ustore ux ui y
let ub = choose (eq uv ui) y x
let usource = eq us uz
let utarget = uforall (eq ub z)
let uread = uselect ux uv
let uf = App {decl_name="carrier.function"; domain=[N.int_s]; range=N.int_s;
              interp=None; int_params=[]} [x]
let carrier_cases : list (expr & expr) = [
  (usource, utarget);
  (ulambda x, ux);
  (us, ulambda ub);
  (eq uz (ulambda ub), utarget);
  (usource, eq (ulambda (uselect uz uv))
              (ulambda (choose (eq uv ui) y (uselect ux uv))));
  (uselect ux ui, x);
  (uselect us uj, choose (eq uj ui) y x);
  (uselect (uconst uf) ui, uf);
  (uselect (uconst (call 11 [x])) ui, call 11 [x])
]
let carrier_negatives : list (expr & expr) = [
  (usource, uforall (eq ub y));
  (usource, uforall (eq (choose (eq uv ui) x y) z));
  (usource, uforall (eq (choose (eq uv uj) y x) z));
  (usource, Quantifier Exists_k [u] bool_sort (eq ub z));
  (usource, Quantifier Forall_k [N.int_s] bool_sort (eq ub z));
  (ulambda x, uconst y);
  (Quantifier Lambda_k [N.int_s] ua x, ux);
  (ulambda (uselect ux (Var 1 u)), ux);
  (uselect (change ux "forged" (Some 32) []) ui, x);
  (uselect (change ux "const" None []) ui, x);
  (uselect (change ux "const" (Some 32) [0]) ui, x);
  (change (uselect ux ui) "forged" (Some 3) [], x);
  (change (uselect ux ui) "select" None [], x);
  (change (uselect ux ui) "select" (Some 3) [0], x);
  (uselect (change us "forged" (Some 4) []) uj, choose (eq uj ui) y x);
  (uselect (change us "store" None []) uj, choose (eq uj ui) y x);
  (uselect (change us "store" (Some 4) [0]) uj, choose (eq uj ui) y x);
  (us, ulambda (change ub "forged" (Some 19) []));
  (us, ulambda (change ub "if" None []));
  (usource, uforall (change (eq ub z) "forged" (Some 7) []));
  (usource, operation "and" 13 [] bool_sort [eq x z; eq y z]);
  (ulambda x, Quantifier Lambda_k [BaseSort "carrier.V"] ua x);
  (uselect (uconst (operation "Int" 22 [1; 2] N.int_s [])) ui, numeral 1);
  (us, ulambda (choose (eq uv ui) y uf))
]
let rec carrier_deep (n:nat) : Tot expr (decreases n) =
  if n = 0 then x else uselect (uconst (carrier_deep (n - 1))) ui

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 50500 && I.v index < 50518) {
    let offset = I.v index - 50500;
    match L.nth carrier_cases (offset / 2) {
      Some pair -> {
        let s, t = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite s t) s t }
        else { ArenaReplay.check (Rewrite t s) t s }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 50520 && I.v index < 50544) {
    match L.nth carrier_negatives (I.v index - 50520) {
      Some pair -> { let s, t = pair; ArenaReplay.check (Rewrite s t) s t }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 50550) {
    ArenaReplay.check (Rewrite usource utarget) usource (uforall (eq ub y))
  } else if (I.v index = 50551) {
    ArenaReplay.check (Trans (Rewrite usource utarget) (Refl (eq x y))) usource (eq x y)
  } else if (I.v index = 50552) {
    let bad = Rewrite usource (uforall (eq ub y));
    ArenaReplay.check (Trans bad (Sym bad)) usource usource
  } else if (I.v index = 50553) {
    ArenaReplay.check (QuantIntro Lambda_k [u] (Rewrite uread x)) (ulambda uread) (ulambda x)
  } else if (I.v index = 50554 || I.v index = 50555 || I.v index = 50556) {
    let accepted =
      if I.v index = 50554 then Carrier.check uread x
      else if I.v index = 50555 then Carrier.check_in [N.int_s] uread x
      else Carrier.check (carrier_deep 90) x;
    if (accepted) { 0ul } else { 1ul }
  } else if (I.v index >= 50560 && I.v index < 50564) {
    let f = call 11 [x];
    let bad =
      if I.v index = 50560 then change f "forged" (Some 708) [11]
      else if I.v index = 50561 then change f "int.function" (Some 708) []
      else if I.v index = 50562 then change f "int.function" (Some 708) [-1]
      else change f "int.function" (Some 709) [11];
    if (Carrier.check (uselect (uconst bad) ui) bad) { 0ul } else { 1ul }
  } else if (I.v index = 18200) {
    ArenaReplay.check (Rewrite read_map read_call) read_map y
  } else if (I.v index = 18201) {
    ArenaReplay.check (Trans (Rewrite read_map read_call) (Refl y)) read_map y
  } else if (I.v index = 18202) {
    let bad = Rewrite read_map y;
    ArenaReplay.check (Trans bad (Sym bad)) read_map read_map
  } else if (I.v index = 18210 || I.v index = 18211) {
    let e = doubling (if I.v index = 18210 then 7 else 8);
    if (F.check e e) { 0ul } else { 1ul }
  } else if (I.v index >= 18000 && I.v index < 18024) {
    let offset = I.v index - 18000;
    match L.nth cases (offset / 2) {
      Some pair -> {
        let s, t = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite s t) s t }
        else { ArenaReplay.check (Rewrite t s) t s }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 18100 && I.v index < 18125) {
    match L.nth negatives (I.v index - 18100) {
      Some pair -> { let s, t = pair; ArenaReplay.check (Rewrite s t) s t }
      None -> { 4294967295ul }
    }
  } else { 4294967295ul }
}
