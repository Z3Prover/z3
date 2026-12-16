module ArenaSequenceNumericTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Seq.NumericDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module BV = Z3.Bv.Syntax

let text (cs:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params=cs } []
let x = App (S.decl 0 "x" [] S.int_sort) []
let b = App (S.decl 0 "b" [] (BV.bv_sort 8)) []
let zero = C.numeral 0
let fail = C.numeral (-1)
let first =
  [(N.from_bv false 8 (BV.literal 8 255),text [50;53;53]);
   (N.from_bv true 8 (BV.literal 8 255),text [45;49]);
   (N.from_int (C.numeral 123),text [49;50;51]);
   (N.to_int (text [48;49;50;51]),C.numeral 123);
   (N.to_int (N.from_int x),H.choose (B.relation B.Ge x zero) x fail)]
let second =
  [(N.to_int (N.from_bv false 8 b),N.unsigned_int 8 b);
   (N.to_int (App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [G.char_sort] G.string_sort)
     [G.character 55]),C.numeral 7);
   (C.equal (N.from_int x) (S.empty_expr G.string_sort),B.relation B.Lt x zero);
   (C.equal (N.from_int x) (text [49;50;51]),C.equal x (C.numeral 123));
   (C.equal (N.from_int x) (text [48;49;50;51]),C.truth false)]
let edges =
  [(N.from_int fail,S.empty_expr G.string_sort);
   (N.from_int zero,text [48]);
   (N.to_int (S.empty_expr G.string_sort),fail);
   (N.to_int (text [45;49]),fail);
   (N.to_int (text [48;48]),zero);
   (N.from_bv true 8 (BV.literal 8 128),text [45;49;50;56]);
   (N.from_bv true 1 (BV.literal 1 1),text [45;49]);
   (N.from_bv false 1 (BV.literal 1 1),text [49])]
let originals = L.append first (L.append second edges)
let positive = L.append originals (L.map (fun (a,b) -> b,a) originals)
let bad (e out:expr) =
  match e with
  | App d es ->
    [(App {d with decl_name="forged"} es,out);
     (App {d with interp=None} es,out);
     (App {d with int_params=[99]} es,out);
     (App {d with domain=[]} es,out);
     (App {d with range=bool_sort} es,C.truth true);
     (App d [] ,out)]
  | _ -> []
let wrong (p:expr & expr) =
  let e,out = p in
  e, (if get_sort out=G.string_sort then text [120]
      else if get_sort out=S.int_sort then C.numeral 99 else C.truth true)
let rec zeros (n:nat) : list int = if n=0 then [] else 48::zeros (n-1)
let negative =
  L.append (L.map wrong (L.append first second))
    (L.append (bad (N.from_bv false 8 b) (text [48]))
      (L.append (bad (N.from_int x) (text [48]))
       [(N.to_int (text (zeros 33)),zero);
        (N.from_int (C.numeral 1000000001),text [49]);
        (N.from_bv false 8 (BV.literal 8 256),text [48]);
        (N.from_int (Var 0 S.int_sort),text [48]);
        (N.to_int (Var 0 G.string_sort),zero);
        (N.from_bv false 4097 (BV.literal 4097 0),text [48]);
        (N.to_int (text (zeros 33)),C.numeral 1)]))
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==65 /\ L.length negative==29) =
  assert_norm (L.length cases==65 /\ L.length negative==29)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (a,b) -> N.check a b) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (a,b) -> N.check a b) second)
let edge_positive () : Lemma True = assert_norm (L.for_all (fun (a,b) -> N.check a b) edges)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> not (N.check a b)) negative)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index=41058) {
    cases_length ();
    let a,b = L.index negative 22;
    let whole = ArenaReplay.check (Rewrite a b) a b;
    if (N.check a b) { 0ul } else {
      if (whole=0ul) { 1ul } else { 0ul }
    }
  } else if (I.v index>=41000 && I.v index<41065) {
    cases_length ();
    let a,b = L.index cases (I.v index-41000);
    let whole = ArenaReplay.check (Rewrite a b) a b;
    if (N.check a b) {
      if (whole=0ul) { 0ul } else { 4294967295ul }
    } else {
      if (whole=1ul) { 1ul } else { 4294967295ul }
    }
  } else if (I.v index=41065) {
    cases_length ();
    let a,b = L.index negative 22;
    if (N.check a b) { ArenaReplay.check (Rewrite a b) a b } else { 1ul }
  } else if (I.v index=41069) {
    cases_length ();
    let a,b = L.index negative 22;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index=41070) {
    let source,target = L.index first 0;
    ArenaReplay.check (Rewrite source target) source zero
  } else if (I.v index=41071) {
    let source,target = L.index first 0;
    ArenaReplay.check (Trans (Rewrite source target) (Refl zero)) source zero
  } else if (I.v index=41072) {
    let p = Rewrite (N.from_int x) (text [48]);
    ArenaReplay.check (Trans p (Sym p)) (N.from_int x) (N.from_int x)
  } else {
    ArenaSequenceSearchExtendedTests.run index
  }
}
