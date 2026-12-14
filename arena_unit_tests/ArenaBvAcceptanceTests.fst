module ArenaBvAcceptanceTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module D = ArenaBvDivisionTests
module I = FStar.UInt32

let x = D.variable 8 "x"
let y = D.variable 8 "y"

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 2600 && I.v index < 2690) {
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
