module ArenaSequenceGroundTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module T = Z3.Seq.TraversalDispatch
module I = FStar.UInt32
module L = FStar.List.Tot

let text (ns:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params = ns } []
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let positive_cases : list (expr & expr) =
  let s = G.string_sort in let num = C.numeral in
  let ab = text [97; 98] in let abc = text [97; 98; 99] in
  let empty = S.empty_expr s in let power x n = S.power_expr s x (num n) in
  let cat xs = S.concat_expr s xs in let at x n = S.at_expr s x (num n) in
  let ext x p n = T.extract x (num p) (num n) in
  let is = SortApp SeqSymbol [S.int_sort] in
  let u = unit is (num 7) in let v = unit is (num 9) in
  [(unit s (G.character 97), text [97]);
   (ab, cat [unit s (G.character 97); unit s (G.character 98)]);
   (cat [ab; text [99; 100]], text [97; 98; 99; 100]);
   (power ab 2, text [97; 98; 97; 98]);
   (ext (power abc 9) 2 8, text [99; 97; 98; 99; 97; 98; 99; 97]);
   (ext (text [97; 98; 99; 100; 101]) 2 9, text [99; 100; 101]);
   (ext abc 3 2, empty);
   (ext abc (-1) 2, empty);
   (ext abc 0 0, empty);
   (at abc 1, text [98]);
   (at abc (-1), empty);
   (at abc 3, empty);
   (at (power ab 9) 11, text [98]);
   (C.length (cat [power ab 7; text [99]]), num 15);
   (power empty 2147483647, empty);
   (power ab (-2), empty);
   (C.length (text [0; 65536; 196607]), num 3);
   (text [65536], unit s (G.character 65536));
   (S.power_expr is u (num 3), S.concat_expr is [u; u; u]);
   (T.extract (S.concat_expr is [u; v; u]) (num 1) (num 1), v);
   (S.at_expr is u (num 0), u);
   (C.length (S.power_expr is u (num 3)), num 3);
   (ext abc 0 2147483647, abc);
   (text [], empty);
   (text [0], unit s (G.character 0));
   (text [196607], unit s (G.character 196607))]

let negative_cases : list (expr & expr) =
  let s = G.string_sort in let num = C.numeral in
  let ab = text [97; 98] in let empty = S.empty_expr s in
  let bad (name:string) (tag:option int) (ss:list sort) (range:sort) (ns:list int) (xs:list expr) =
    App { decl_name = name; domain = ss; range = range; interp = tag; int_params = ns } xs in
  let unknown = App (S.decl 0 "unknown" [] s) [] in
  [(ab, text [98; 97]);
   (unit s (G.character 97), text [98]);
   (S.concat_expr s [ab; ab], text [97; 98]);
   (S.power_expr s ab (num 2), text [97; 98; 97]);
   (T.extract ab (num 1) (num 9), text [97]);
   (S.at_expr s ab (num 1), text [97]);
   (C.length ab, num 3);
   (text [-1], unit s (G.character (-1)));
   (text [196608], unit s (G.character 196608));
   (bad "string" (Some G.op_string_literal) [] s [97] [], text [97]);
   (bad "String" None [] s [97] [], text [97]);
   (bad "String" (Some G.op_character) [] s [97] [], text [97]);
   (bad "String" (Some G.op_string_literal) [S.int_sort] s [97] [num 0], text [97]);
   (bad "String" (Some G.op_string_literal) [] S.int_sort [97] [], num 1);
   (bad "String" (Some G.op_string_literal) [] (SortApp SeqSymbol [S.int_sort]) [97] [],
    unit (SortApp SeqSymbol [S.int_sort]) (num 97));
   (unit s (bad "Char" (Some G.op_character) [] G.char_sort [97; 98] []), text [97]);
   (unit s (bad "char" (Some G.op_character) [] G.char_sort [97] []), text [97]);
   (unit s (bad "Char" None [] G.char_sort [97] []), text [97]);
   (S.power_expr s (text [97]) (num 513), empty);
   (unknown, empty);
   (S.concat_expr s [unknown; ab], ab);
   (S.concat_expr s [unit s (Var 0 G.char_sort); ab], ab);
   (ab, unit (SortApp SeqSymbol [S.int_sort]) (num 97));
   (S.power_expr s ab (num 257), text [97; 98])]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 50) =
  assert_norm (L.length cases == 50)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> G.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (G.check a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  cases_length ();
  if (I.v index >= 9700 && I.v index < 9750) {
    let a, b = L.index cases (I.v index - 9700);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
