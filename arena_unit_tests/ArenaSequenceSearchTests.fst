module ArenaSequenceSearchTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Seq.SearchDispatch
module T = Z3.Seq.TraversalDispatch
module I = FStar.UInt32
module L = FStar.List.Tot

let text (ns:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params = ns } []
let unknown (s:sort) (name:string) = App (S.decl 0 name [] s) []
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let positive_cases : list (expr & expr) =
  let s = G.string_sort in let num = C.numeral in
  let x = unknown s "x" in let y = unknown s "y" in let empty = S.empty_expr s in
  let banana = text [98; 97; 110; 97; 110; 97] in let ana = text [97; 110; 97] in
  let ix a b n = R.index a b (num n) in
  let is = SortApp SeqSymbol [S.int_sort] in
  let u = unit is (unknown S.int_sort "a") in
  let v = unit is (unknown S.int_sort "b") in let uv = S.concat_expr is [u; v] in
  [(R.index_zero x y, ix x y 0);
   (ix banana ana 0, num 1);
   (ix banana ana 2, num 3);
   (ix banana ana 4, num (-1));
   (ix banana ana 7, num (-1));
   (ix x y (-1), num (-1));
   (ix banana empty 6, num 6);
   (ix banana empty 7, num (-1));
   (ix x x 0, num 0);
   (ix x x 1, num (-1));
   (ix x x (-2147483648), num (-1));
   (R.last x x, num 0);
   (R.last x empty, C.length x);
   (R.last banana ana, num 3);
   (R.last banana empty, num 6);
   (R.index u uv (num 0), num (-1));
   (R.last u uv, num (-1));
   (ix (T.extract x (unknown S.int_sort "i") (num 2)) y 3, num (-1));
   (ix (text [0; 196607; 0]) (text [196607]) 0, num 1);
   (R.last (text [0; 196607; 0]) (text [0]), num 2);
   (ix empty empty 0, num 0);
   (ix x empty 0, num 0);
   (R.last empty (text [97]), num (-1));
   (ix (text [55296; 65536]) (text [65536]) 0, num 1)]

let negative_cases : list (expr & expr) =
  let s = G.string_sort in let num = C.numeral in
  let x = unknown s "x" in let y = unknown s "y" in
  let ab = text [97; 98] in let a = text [97] in let empty = S.empty_expr s in
  let ix a b n = R.index a b (num n) in
  let bad (name:string) (tag:option int) (ss:list sort) (range:sort) (ns:list int) (args:list expr) =
    App { decl_name = name; domain = ss; range = range; interp = tag; int_params = ns } args in
  let domains = [s; s; S.int_sort] in
  [(ix ab a 0, num 1);
   (ix ab a 1, num 0);
   (ix x y (-1), num 0);
   (ix x x 1, num 1);
   (ix x empty 0, num (-1));
   (R.last ab a, num 1);
   (R.last x x, num (-1));
   (R.last x empty, num 0);
   (ix x y 0, num 0);
   (ix ab (text [99]) 0, num 0);
   (ix ab empty 3, num 3);
   (ix ab empty (-1), num 0);
   (bad "str.Indexof" (Some R.op_index) domains S.int_sort [] [ab; a; num 0], num 0);
   (bad "str.indexof" None domains S.int_sort [] [ab; a; num 0], num 0);
   (bad "str.indexof" (Some R.op_last) domains S.int_sort [] [ab; a; num 0], num 0);
   (bad "str.indexof" (Some R.op_index) domains S.int_sort [1] [ab; a; num 0], num 0);
   (bad "str.indexof" (Some R.op_index) [s; s] S.int_sort [] [ab; a; num 0], num 0);
   (bad "str.indexof" (Some R.op_index) domains bool_sort [] [ab; a; num 0], C.truth true);
   (bad "str.indexof" (Some R.op_index) [s; s; s] S.int_sort [] [ab; a; empty], num 0);
   (R.index (Var 0 s) (Var 0 s) (num 0), num 0);
   (ix (text [-1]) (text [-1; 97]) 0, num 0);
   (ix (text [196608]) a 0, num (-1));
   (ix (S.power_expr s a (num 513)) a 0, num 0);
   (R.index ab (unit (SortApp SeqSymbol [S.int_sort]) (num 97)) (num 0), num 0);
   (bad "str.last_indexof" (Some R.op_last) [s; s] S.int_sort [] [ab; a], num 0)]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 49) =
  assert_norm (L.length cases == 49)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> R.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (R.check a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  cases_length ();
  if (I.v index >= 9800 && I.v index < 9849) {
    let a, b = L.index cases (I.v index - 9800);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
