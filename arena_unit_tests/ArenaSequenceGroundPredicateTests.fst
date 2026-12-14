module ArenaSequenceGroundPredicateTests
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Seq.GroundPredicateDispatch
module L = FStar.List.Tot

let text (ns:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params = ns } []
let unknown (s:sort) (name:string) = App (S.decl 0 name [] s) []
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let positive_cases : list (expr & expr) =
  let s = G.string_sort in let num = C.numeral in
  let a = text [97] in let ab = text [97; 98] in let abc = text [97; 98; 99] in
  let x = unknown s "x" in let y = unknown s "y" in
  let cat xs = S.concat_expr s xs in let power z n = S.power_expr s z (num n) in
  let contains = C.predicate C.op_contains in let prefix = C.predicate C.op_prefix in
  let yes e = (e, C.truth true) in let no e = (e, C.truth false) in
  let is = SortApp SeqSymbol [S.int_sort] in
  let u = unit is (unknown S.int_sort "a") in let empty = S.empty_expr is in
  [yes (contains abc (text [98; 99]));
   no (contains abc (text [122]));
   yes (prefix ab abc);
   no (prefix abc ab);
   no (prefix (text [98; 97]) ab);
   no (C.equal ab abc);
   yes (C.equal ab ab);
   no (C.equal ab (text [98; 97]));
   no (C.equal empty u);
   no (C.equal u empty);
   no (C.equal (power ab 7) (power abc 7));
   yes (C.equal (text [97; 98; 97; 98]) (power ab 2));
   no (C.equal (power ab 9) (power (text [97; 99]) 9));
   yes (C.equal (power ab 12) (power (text [97; 98; 97; 98]) 6));
   no (C.equal (cat [power ab 7; text [99]]) (cat [a; power (text [98; 97]) 7]));
   yes (contains (cat [x; cat [abc; y]]) (text [98; 99]));
   yes (prefix ab (cat [text [97; 98; 99; 100]; x]));
   yes (contains (text [0; 196607; 55296; 65536]) (text [55296; 65536]));
   yes (C.equal (text [0; 196607]) (text [0; 196607]));
   yes (prefix (text []) ab);
   no (C.equal empty (unit is (num 1)));
   no (C.equal (unit is (num 1)) empty);
   yes (contains (cat [ab; x]) a);
   yes (prefix ab (cat [ab; x]))]

let negative_cases : list (expr & expr) =
  let s = G.string_sort in let a = text [97] in let ab = text [97; 98] in
  let x = unknown s "x" in let cat xs = S.concat_expr s xs in
  let contains = C.predicate C.op_contains in let prefix = C.predicate C.op_prefix in
  let yes e = (e, C.truth true) in let no e = (e, C.truth false) in
  let bad (name:string) (tag:option int) (ss:list sort) (range:sort) (ns:list int) (args:list expr) =
    App { decl_name = name; domain = ss; range = range; interp = tag; int_params = ns } args in
  [no (contains ab a);
   yes (contains ab (text [99]));
   no (prefix a ab);
   yes (prefix ab a);
   yes (C.equal ab a);
   no (C.equal ab ab);
   yes (C.equal ab (text [98; 97]));
   no (contains (cat [x; ab]) a);
   no (prefix a (cat [ab; x]));
   no (contains x a);
   yes (contains x a);
   no (prefix a x);
   yes (prefix a x);
   yes (contains (text [-1]) a);
   no (contains (text [196608]) a);
   yes (C.equal (S.power_expr s a (C.numeral 513)) (text []));
   yes (contains (unit s (Var 0 G.char_sort)) a);
   yes (bad "str.Contains" (Some C.op_contains) [s; s] bool_sort [] [ab; a]);
   yes (bad "str.contains" None [s; s] bool_sort [] [ab; a]);
   yes (bad "str.contains" (Some C.op_prefix) [s; s] bool_sort [] [ab; a]);
   yes (bad "str.contains" (Some C.op_contains) [s; s] bool_sort [1] [ab; a]);
   yes (bad "str.contains" (Some C.op_contains) [s] bool_sort [] [ab; a]);
   yes (bad "str.contains" (Some C.op_contains) [s; s] S.int_sort [] [ab; a]);
   yes (bad "str.contains" (Some C.op_contains) [s; S.int_sort] bool_sort [] [ab; C.numeral 1])]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 48) =
  assert_norm (L.length cases == 48)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> R.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (R.check a b)) negative_cases)
