module ArenaBvAcceptanceTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module D = ArenaBvDivisionTests
module G = ArenaBvGapTests
module I = FStar.UInt32

let x = D.variable 8 "x"
let y = D.variable 8 "y"

let scoped_case (n:nat) : proof & expr & expr =
  let a, b = G.scoped_pair (if n = 2 || n = 3 || n = 6 || n = 7 then 1 else 0) in
  let b = if n = 8 then
    (match b with
     | App f [App eq1 [h; hi]; App eq2 [l; lo]] ->
       App f [App eq1 [h; lo]; App eq2 [l; hi]]
     | _ -> b)
    else b in
  let p = Rewrite a b in
  let qk = if n = 1 then Exists_k else Forall_k in
  if n = 4 then p, a, b
  else if n = 3 then
    QuantIntro Forall_k [Z3.Bv.Syntax.bv_sort 8]
      (QuantIntro Exists_k [Z3.Bv.Syntax.bv_sort 4] p),
    Quantifier Forall_k [Z3.Bv.Syntax.bv_sort 8] bool_sort
      (Quantifier Exists_k [Z3.Bv.Syntax.bv_sort 4] bool_sort a),
    Quantifier Forall_k [Z3.Bv.Syntax.bv_sort 8] bool_sort
      (Quantifier Exists_k [Z3.Bv.Syntax.bv_sort 4] bool_sort b)
  else
    let bs = if n = 2 then [Z3.Bv.Syntax.bv_sort 8; Z3.Bv.Syntax.bv_sort 4]
             else if n = 7 then [Z3.Bv.Syntax.bv_sort 4; Z3.Bv.Syntax.bv_sort 8]
             else [Z3.Bv.Syntax.bv_sort (if n = 5 then 4 else 8)] in
    QuantIntro qk bs p, Quantifier qk bs bool_sort a, Quantifier qk bs bool_sort b

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 20000 && I.v index < 20040) {
    let a, b = G.positive_pair (I.v index - 20000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 20100 && I.v index < 20124) {
    let a, b = G.negative_pair (I.v index - 20100);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 20200 && I.v index < 20209) {
    let p, a, b = scoped_case (I.v index - 20200);
    ArenaReplay.check p a b
  } else if (I.v index >= 2600 && I.v index < 2690) {
    let a, b = D.positive_pair (I.v index - 2600);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 2700 && I.v index < 2724) {
    let a, b = D.negative_pair (I.v index - 2700);
    ArenaReplay.check (Rewrite a b) a b
  } else {
    match I.v index {
      7800 -> { ArenaReplay.check (Refl x) x y }
      7801 -> { ArenaReplay.check (Trans (Refl x) (Refl y)) x y }
      7802 -> {
        let q = Rewrite x y;
        ArenaReplay.check (Trans q (Sym q)) x x
      }
      7803 -> { ArenaReplay.check (Refl x) x x }
      _ -> { 4294967295ul }
    }
  }
}
