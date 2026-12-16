module ArenaIndexedLegacyTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module Legacy = Z3.Bv.LegacyDiv0Tests
module Indexed = Z3.Arith.Integer.IndexedBitwiseTests
module W = Z3.Bv.LegacyDiv0

let selected (i:nat) = (40000 <= i && i < 40014) || (40100 <= i && i < 40121) ||
  (40300 <= i && i < 40320)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 40000 && I.v index < 40014) {
    Indexed.cases_length ();
    let a, b = L.index Indexed.cases (I.v index - 40000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 40100 && I.v index < 40116) {
    Legacy.cases_length ();
    let a, b = L.index Legacy.cases (I.v index - 40100);
    ArenaLegacyBvReplay.check (Rewrite a b) a b
  } else if (I.v index >= 40300 && I.v index < 40320) {
    Legacy.smod_cases_length ();
    let a, b = L.index Legacy.smod_cases (I.v index - 40300);
    ArenaLegacyBvReplay.check (Rewrite a b) a b
  } else {
    let a, b = L.index Legacy.cases 0;
    let p = Rewrite a b;
    if (I.v index = 40116) {
      ArenaLegacyBvReplay.check p a (W.literal 0)
    } else if (I.v index = 40117) {
      ArenaLegacyBvReplay.check (Trans p p) a b
    } else if (I.v index = 40118) {
      let bad = Rewrite a (W.literal 0);
      ArenaLegacyBvReplay.check (Trans bad (Sym bad)) a a
    } else if (I.v index = 40119) {
      ArenaReplay.check p a b
    } else {
      ArenaLegacyBvReplay.check (Refl a) a a
    }
  }
}
