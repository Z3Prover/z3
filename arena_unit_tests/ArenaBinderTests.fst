module ArenaBinderTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module Q = Z3.Quantifier.RewriteDispatch
module A = Z3.Arith.Linear.Syntax
module R = Z3.Proof.Clause
module BR = Z3.Bool.Rewrite
module I = FStar.UInt32
module L = FStar.List.Tot

let app (name:string) (s:sort) (xs:list expr) =
  App {decl_name=name; domain=L.map get_sort xs; range=s; interp=None; int_params=[]} xs
let p = app "decl!binder.p" bool_sort []
let q = app "decl!binder.q" bool_sort []
let x = app "decl!binder.x" A.int_s []
let carrier = BaseSort "sort!binder.U"
let u = app "decl!binder.u" carrier []
let v = app "decl!binder.v" carrier []
let i0 = Var 0 A.int_s
let i1 = Var 1 A.int_s
let b0 = Var 0 bool_sort
let u0 = Var 0 carrier
let u1 = Var 1 carrier
let bp (e:expr) = app "decl!binder.bp" bool_sort [e]
let bq (e:expr) = app "decl!binder.bq" bool_sort [e]
let br (a b:expr) = app "decl!binder.br" bool_sort [a; b]
let up (e:expr) = app "decl!binder.up" bool_sort [e]
let ur (a b:expr) = app "decl!binder.ur" bool_sort [a; b]
let next (e:expr) = app "decl!binder.next" carrier [e]
let both (xs:list expr) = App (BR.connective_decl BR.Conjunction xs) xs
let either (xs:list expr) = App (BR.connective_decl BR.Disjunction xs) xs
let all (ss:list sort) (body:expr) = Quantifier Forall_k ss bool_sort body
let some (ss:list sort) (body:expr) = Quantifier Exists_k ss bool_sort body
let neg = R.mk_not_expr
let eq = R.mk_eq_expr
let lambda = Quantifier Lambda_k [A.int_s] (ArraySort [A.int_s] bool_sort) (all [A.int_s] (br i1 i0))
let beta = App (Z3.Semantics.Lambda.select_decl [A.int_s] bool_sort) [lambda; x]
let dependent = some [carrier; carrier]
  (both [eq u1 (next u0); eq u0 u; ur u1 u0])
let cases : list (expr & expr) = [
  (all [A.int_s; A.int_s; A.int_s] (br (Var 2 A.int_s) i0),
   all [A.int_s; A.int_s] (br i1 i0));
  (all [A.int_s] p, p);
  (beta, all [A.int_s] (br x i0));
  (all [A.int_s] (all [A.int_s] (br i1 i0)),
   all [A.int_s; A.int_s] (br i1 i0));
  (all [bool_sort] (both [b0; p]), R.false_expr);
  (all [A.int_s] (both [bp i0; bq i0]), both [all [A.int_s] (bp i0); all [A.int_s] (bq i0)]);
  (all [A.int_s] (neg (either [bp i0; bq i0])),
   both [all [A.int_s] (neg (bp i0)); all [A.int_s] (neg (bq i0))]);
  (some [carrier] (both [eq u0 u; up u0]), up u);
  (all [carrier] (either [neg (eq u0 u); up u0]), up u);
  (some [bool_sort] (both [eq b0 p; b0]), p);
  (dependent, ur (next u) u);
  (some [bool_sort] (either [neg b0; p]), R.true_expr);
  (some [A.int_s] (either [bp i0; bq i0]), either [some [A.int_s] (bp i0); some [A.int_s] (bq i0)]);
  (some [A.int_s] (neg (both [bp i0; bq i0])),
   either [some [A.int_s] (neg (bp i0)); some [A.int_s] (neg (bq i0))]);
  (all [carrier] (either [up u0; neg (eq u u0)]), up u);
  (some [carrier] (both [up u0; eq u u0]), up u)
]
let bad_eq = App {decl_name="="; domain=[carrier; carrier]; range=bool_sort;
                 interp=None; int_params=[]} [u0; u]
let negatives : list (expr & expr) = [
  (all [A.int_s] p, q);
  (all [A.int_s; A.int_s; A.int_s] (br (Var 2 A.int_s) i0),
   all [A.int_s; A.int_s] (app "decl!binder.other" bool_sort [i1; i0]));
  (beta, all [A.int_s] (br i0 i0));
  (all [A.int_s] (some [A.int_s] (br i1 i0)),
   all [A.int_s; A.int_s] (br i1 i0));
  (all [bool_sort] (both [b0; p]), R.true_expr);
  (some [bool_sort] (either [b0; p]), R.false_expr);
  (all [bool_sort] (either [b0; p]), R.false_expr);
  (all [A.int_s] (both [bp i0; bq i0]),
   either [all [A.int_s] (bp i0); all [A.int_s] (bq i0)]);
  (all [A.int_s] (neg (either [bp i0; bq i0])),
   both [all [A.int_s] (bp i0); all [A.int_s] (neg (bq i0))]);
  (some [carrier] (both [eq u0 u; up u0]), up v);
  (all [carrier] (either [neg (eq u0 u); up u0]), up v);
  (some [bool_sort] (both [eq b0 p; b0]), q);
  (dependent, ur (next v) u);
  (some [carrier] (both [eq u0 (next u0); up u0]), up u);
  (some [carrier; carrier] (both [eq u1 (next u0); eq u0 (next u1); ur u1 u0]), ur (next u) u);
  (some [carrier] (both [bad_eq; up u0]), up u);
  (all [carrier] (both [eq u0 u; up u0]), up u);
  (some [carrier] (both [eq (Var 0 A.int_s) u; up u0]), up u);
  (some [carrier] (both [eq u0 (Var 1 carrier); up u0]), up u);
  (some [carrier] (both [eq u0 u; up u0]), up u0);
  (all [A.int_s] (bp i0), all [bool_sort] (app "decl!binder.bp" bool_sort [b0]))
]
let rec chain (n:nat) (body:expr) : Tot expr (decreases n) =
  if n = 0 then body else neg (chain (n - 1) body)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 23000 && I.v index < 23019) {
    ArenaBoundedBinderTests.run index
  } else if (I.v index >= 19000 && I.v index < 19032) {
    let offset = I.v index - 19000;
    match L.nth cases (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 19100 && I.v index < 19121) {
    match L.nth negatives (I.v index - 19100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 19200) {
    ArenaReplay.check (Rewrite dependent (ur (next u) u)) dependent p
  } else if (I.v index = 19201) {
    ArenaReplay.check (Trans (Rewrite dependent (ur (next u) u)) (Refl p)) dependent p
  } else if (I.v index = 19202) {
    let bad = Rewrite dependent p;
    ArenaReplay.check (Trans bad (Sym bad)) dependent dependent
  } else if (I.v index = 19210 || I.v index = 19211) {
    let e = chain (if I.v index = 19210 then 127 else 128) p;
    if (Q.check e e) { 0ul } else { 1ul }
  } else { 4294967295ul }
}
