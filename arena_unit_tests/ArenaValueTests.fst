module ArenaValueTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot

let selected (index:nat) =
  (index >= 22000 && index < 22017) ||
  (index >= 28000 && index < 28018) ||
  (index >= 29000 && index < 29015) ||
  (index >= 26000 && index < 26016) ||
  (index >= 27000 && index < 27016)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 27000 && I.v index < 27016) {
    Z3.PseudoBoolean.RationalTests.cases_length ();
    let a, b = L.index Z3.PseudoBoolean.RationalTests.cases (I.v index - 27000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 26000 && I.v index < 26016) {
    Z3.Proof.FiniteDomainRewriteTests.cases_length ();
    let a, b = L.index Z3.Proof.FiniteDomainRewriteTests.cases (I.v index - 26000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 29000 && I.v index < 29015) {
    Z3.Proof.ValueIteTests.cases_length ();
    let a, b = L.index Z3.Proof.ValueIteTests.cases (I.v index - 29000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 28000 && I.v index < 28018) {
    Z3.Proof.DistinctRewriteTests.cases_length ();
    let a, b = L.index Z3.Proof.DistinctRewriteTests.cases (I.v index - 28000);
    ArenaReplay.check (Rewrite a b) a b
  } else {
    ArenaModelValueTests.run index
  }
}
