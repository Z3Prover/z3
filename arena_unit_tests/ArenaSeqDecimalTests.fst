module ArenaSeqDecimalTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module R = Z3.Seq.DecimalDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp=None } []
let text (cs:list int) =
  if cs = [] then App (S.decl 400 "seq.empty" [] G.string_sort) []
  else App { (S.decl 422 "String" [] G.string_sort) with int_params=cs } []
let number (n:int) =
  App { (S.decl 22 "Int" [] S.int_sort) with int_params=[n; 1] } []
let from_int (n:expr) =
  App (S.decl 443 "str.from_int" [S.int_sort] G.string_sort) [n]
let to_int (s:expr) =
  App (S.decl 444 "str.to_int" [G.string_sort] S.int_sort) [s]
let unit (c:int) =
  App (S.decl 12 "seq.unit" [G.char_sort] G.string_sort) [G.character c]
let choose (b x y:expr) =
  App (S.decl 19 "if" [bool_sort; get_sort x; get_sort x] (get_sort x)) [b; x; y]
let ge (x y:expr) =
  App (S.decl 29 ">=" [S.int_sort; S.int_sort] bool_sort) [x; y]
let lt (x y:expr) =
  App (S.decl 28 "<" [S.int_sort; S.int_sort] bool_sort) [x; y]
let digits (s:expr) (cs:list int) =
  let xs = L.map (fun c -> C.equal s (text [c])) cs in
  App (S.decl 14 "or" (L.map (fun _ -> bool_sort) xs) bool_sort) xs
let append (s:expr) (c:int) =
  let n = to_int s in
  let t = to_int (unit c) in
  let product = App (S.decl 17 "*" [S.int_sort; S.int_sort] S.int_sort) [number 10; n] in
  let sum = App (S.decl 2 "+" [S.int_sort; S.int_sort] S.int_sort) [product; t] in
  choose (C.equal s (text [])) t
    (choose (ge t (number 0)) (choose (ge n (number 0)) sum (number (-1))) t)
let s = atom "s" G.string_sort
let x = atom "x" S.int_sort
let at = S.at_expr G.string_sort s x
let all_digits = [48; 49; 50; 51; 52; 53; 54; 55; 56; 57]
let printed = text [49; 50; 51]
let leading = text [48; 49; 50; 51]
let join (a b:expr) = S.concat_expr G.string_sort [a; b]
let positive_cases : list (expr & expr) =
  [(from_int (number 123), printed);
   (from_int (number (-4)), text []);
   (from_int (number 0), text [48]);
   (to_int leading, number 123);
   (to_int (text []), number (-1));
   (to_int (text [45; 49]), number (-1));
   (to_int (text [1639]), number (-1));
   (to_int (unit 55), number 7);
   (to_int (from_int x), choose (ge x (number 0)) x (number (-1)));
   (from_int (to_int at), choose (digits at all_digits) at (text []));
   (to_int (join s (text [55])), append s 55);
   (to_int (join (text [48]) s), choose (C.equal s (text [])) (number 0) (to_int s));
   (C.equal (from_int x) (text []), lt x (number 0));
   (C.equal (from_int x) printed, C.equal x (number 123));
   (C.equal (from_int x) leading, C.truth false);
   (C.equal (text [48; 48]) (from_int x), C.truth false);
   (from_int (number 2147483647), text [50; 49; 52; 55; 52; 56; 51; 54; 52; 55]);
   (to_int (join s (text [48])), append s 48);
   (to_int (text [48; 48; 48]), number 0);
   (from_int (number 2), text [50])]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with App f xs -> App { f with decl_name=name; interp=tag; int_params=params } xs | _ -> e
let forged_sequence_parse =
  let q = SortApp SeqSymbol [S.int_sort] in
  App (S.decl 444 "str.to_int" [q] S.int_sort) [S.empty_expr q]
let negative_cases : list (expr & expr) =
  [(from_int (number 123), text [49; 50; 52]);
   (from_int (number (-4)), text [48]);
   (from_int (number 0), text []);
   (to_int leading, number 124);
   (to_int (text []), number 0);
   (to_int (text [45; 49]), number 1);
   (to_int (text [1639]), number 7);
   (to_int (unit 55), number 8);
   (to_int (from_int x), choose (lt (number 0) x) x (number (-1)));
   (from_int (to_int at), choose (digits at [48; 49; 50; 51; 52; 53; 54; 55; 56]) at (text []));
   (to_int (join s (text [55])), append s 56);
   (to_int (join (text [48]) s), to_int s);
   (C.equal (from_int x) (text []), ge (number 0) x);
   (C.equal (from_int x) printed, C.equal x (number 124));
   (C.equal (from_int x) leading, C.equal x (number 123));
   (forged_sequence_parse, number (-1));
   (from_int (number 2147483648), text [50; 49; 52; 55; 52; 56; 51; 54; 52; 56]);
   (mutate (from_int (number (-4))) "str.itos" (Some 443) [], text []);
   (mutate (from_int (number (-4))) "str.from_int" None [], text []);
   (mutate (to_int (text [])) "str.to_int" (Some 444) [1], number (-1));
   (mutate (from_int (number (-4))) "str.from_int" (Some 444) [], text []);
   (mutate (to_int (text [])) "str.to_int" (Some 445) [], number (-1))]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 42) =
  assert_norm (L.length cases == 42)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> R.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (R.check a b)) negative_cases)
