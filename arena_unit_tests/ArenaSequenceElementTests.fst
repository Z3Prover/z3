module ArenaSequenceElementTests

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.ConditionalDispatch
module E = Z3.Seq.ElementDispatch
module Q = Z3.Seq.Semantics
module L = FStar.List.Tot

let text (ns:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params = ns } []
let unknown (s:sort) (name:string) = App (S.decl 0 name [] s) []
let seq_sort = SortApp SeqSymbol [S.int_sort]
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let check (a b:expr) = H.check a b || E.check a b
let positive_cases : list (expr & expr) =
  let x = unknown S.int_sort "x" in let y = unknown S.int_sort "y" in
  let z = unknown S.int_sort "z" in let p = unknown bool_sort "p" in
  let a = unknown seq_sort "A" in let i = unknown S.int_sort "i" in
  let ux = unit seq_sort x in let uy = unit seq_sort y in
  let branch = H.choose p ux uy in let empty = S.empty_expr seq_sort in
  let num = C.numeral in let nth = E.nth E.Public in let at = E.nth E.Interpreted in
  let out = E.nth E.Uninterpreted in let cat = S.concat_expr seq_sort in
  let window s n = App (S.decl S.op_seq_at "seq.at" [seq_sort; S.int_sort] seq_sort) [s; num n] in
  let slice s n count =
    App (S.decl S.op_seq_extract "seq.extract" [seq_sort; S.int_sort; S.int_sort] seq_sort)
        [s; num n; count] in
  [(C.length branch, num 1);
   (slice branch 2 z, empty);
   (H.choose p ux ux, ux);
   (slice branch 1 z, empty);
   (window branch 1, empty);
   (C.length (H.choose p empty empty), num 0);
   (nth ux (num 0), x);
   (at ux (num 0), x);
   (nth (text [97; 98; 99]) (num 1), G.character 98);
   (at (S.power_expr G.string_sort (text [97; 98]) (num 9)) (num 10), G.character 97);
   (nth branch (num 2), out branch (num 2));
   (nth a i, H.choose (E.guard a i) (at a i) (out a i));
   (at (window a 0) (num 0), at a (num 0));
   (at (cat [ux; uy; a]) (num 1), y);
   (at (cat [branch; unit seq_sort z]) (num 1), z);
   (at branch (num 0), H.choose p x y);
   (nth a (num (-1)), out a (num (-1)));
   (nth empty (num 0), out empty (num 0));
   (at (text [0; 196607; 55296; 65536]) (num 2), G.character 55296);
   (nth ux (num (-1)), out ux (num (-1)));
   (at (cat [cat [empty; ux]; uy; a]) (num 1), y);
   (nth branch (num 0), H.choose p x y);
   (at (unit (SortApp SeqSymbol [bool_sort]) p) (num 0), p);
   (at (unit G.string_sort (G.character 196607)) (num 0), G.character 196607);
   (out branch (num 2), H.choose p (out ux (num 2)) (out uy (num 2)));
   (cat [branch; unit seq_sort z],
    H.choose p (cat [ux; unit seq_sort z]) (cat [uy; unit seq_sort z]))]

let negative_cases : list (expr & expr) =
  let x = unknown S.int_sort "x" in let y = unknown S.int_sort "y" in
  let z = unknown S.int_sort "z" in let p = unknown bool_sort "p" in
  let a = unknown seq_sort "A" in let i = unknown S.int_sort "i" in
  let ux = unit seq_sort x in let uy = unit seq_sort y in
  let branch = H.choose p ux uy in let empty = S.empty_expr seq_sort in
  let num = C.numeral in let nth = E.nth E.Public in let at = E.nth E.Interpreted in
  let out = E.nth E.Uninterpreted in let cat = S.concat_expr seq_sort in
  let window s n = App (S.decl S.op_seq_at "seq.at" [seq_sort; S.int_sort] seq_sort) [s; num n] in
  let slice s n count =
    App (S.decl S.op_seq_extract "seq.extract" [seq_sort; S.int_sort; S.int_sort] seq_sort)
        [s; num n; count] in
  let bad (name:string) (tag:option int) (ss:list sort) (range:sort) (ns:list int) (args:list expr) =
    App { decl_name = name; domain = ss; range = range; interp = tag; int_params = ns } args in
  [(C.length branch, num 0);
   (C.length (H.choose p empty ux), num 1);
   (slice branch 0 z, empty);
   (window branch 0, empty);
   (nth ux (num 0), y);
   (at ux (num 0), y);
   (at (text [97; 98; 99]) (num 1), G.character 97);
   (at (S.power_expr G.string_sort (text [97; 98]) (num 9)) (num 10), G.character 98);
   (nth branch (num 2), x);
   (out ux (num 0), x);
   (at ux (num 1), x);
   (nth a i, H.choose (E.guard a i) (out a i) (at a i));
   (at (window a 0) (num 0), out a (num 0));
   (at (cat [ux; uy; a]) (num 1), x);
   (at (cat [branch; unit seq_sort z]) (num 1), x);
   (at branch (num 0), H.choose p y x);
   (nth a (num (-1)), x);
   (nth empty (num 0), num 0);
   (at a (num 0), x);
   (at (window a 1) (num 0), at a (num 0));
   (bad "Seq.nth_i" (Some 427) [seq_sort; S.int_sort] S.int_sort [] [ux; num 0], x);
   (bad "seq.nth_i" None [seq_sort; S.int_sort] S.int_sort [] [ux; num 0], x);
   (bad "seq.nth_i" (Some 427) [seq_sort; S.int_sort] S.int_sort [1] [ux; num 0], x);
   (at (unit seq_sort (Var 0 S.int_sort)) (num 0), Var 0 S.int_sort);
   (bad "seq.nth_i" (Some 426) [seq_sort; S.int_sort] S.int_sort [] [ux; num 0], x);
   (bad "seq.nth_i" (Some 427) [seq_sort] S.int_sort [] [ux; num 0], x);
   (bad "seq.nth_i" (Some 427) [seq_sort; S.int_sort] bool_sort [] [ux; num 0], p);
   (bad "seq.nth_i" (Some 427) [seq_sort; bool_sort] S.int_sort [] [ux; p], x);
   (bad "seq.nth_i" (Some 427) [seq_sort; S.int_sort] S.int_sort [] [ux], x);
   (at ux (bad "Int" (Some Z3.Ast.Tags.op_num_rational) [] S.int_sort [0; 2] []), x);
   (at (cat (Q.power [ux] 257)) (num 0), x);
   (at (text (Q.power [97] 513)) (num 0), G.character 97);
   (out branch (num 2), H.choose p (at ux (num 2)) (at uy (num 2)));
   (cat [branch; unit seq_sort z],
    H.choose p (cat [uy; unit seq_sort z]) (cat [ux; unit seq_sort z]))]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 60) =
  assert_norm (L.length cases == 60)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (check a b)) negative_cases)
