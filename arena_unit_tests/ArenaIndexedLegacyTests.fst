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

let selected (i:nat) = (29000 <= i && i < 29014) || (29100 <= i && i < 29121)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 29000 && I.v index < 29014) {
    Indexed.cases_length ();
    let a, b = L.index Indexed.cases (I.v index - 29000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 29100 && I.v index < 29116) {
    Legacy.cases_length ();
    let a, b = L.index Legacy.cases (I.v index - 29100);
    ArenaLegacyBvReplay.check (Rewrite a b) a b
  } else {
    let a, b = L.index Legacy.cases 0;
    let p = Rewrite a b;
    if (I.v index = 29116) {
      ArenaLegacyBvReplay.check p a (W.literal 0)
    } else if (I.v index = 29117) {
      ArenaLegacyBvReplay.check (Trans p p) a b
    } else if (I.v index = 29118) {
      let bad = Rewrite a (W.literal 0);
      ArenaLegacyBvReplay.check (Trans bad (Sym bad)) a a
    } else if (I.v index = 29119) {
      ArenaReplay.check p a b
    } else {
      ArenaLegacyBvReplay.check (Refl a) a a
    }
  }
}
