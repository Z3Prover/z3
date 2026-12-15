module ArenaSequenceCharacterTests

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module K = Z3.Seq.CharacterDispatch
module Q = Z3.Seq.Semantics
module L = FStar.List.Tot

let text (ns:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params = ns } []
let unknown (s:sort) (name:string) = App (S.decl 0 name [] s) []
let positive_cases : list (expr & expr) =
  let x = unknown G.string_sort "X" in let y = unknown G.string_sort "Y" in
  let c = unknown G.char_sort "c" in let num = C.numeral in
  let t = C.truth true in let f = C.truth false in
  let empty = S.empty_expr G.string_sort in
  [(K.less (text [97]) (text [98]), t);
   (K.less_equal (text [97]) (text [97]), t);
   (K.less_equal x y, K.negate (K.less y x));
   (K.less x empty, f);
   (K.less empty x, K.negate (C.equal empty x));
   (K.less x x, f);
   (K.less_equal x x, t);
   (K.from_code (num 97), text [97]);
   (K.from_code (K.character_code c), K.unit c);
   (K.to_code (text [97]), num 97);
   (K.digit (text [55]), t);
   (K.less (text [97]) (text [97; 98]), t);
   (K.less (text [98]) (text [97]), f);
   (K.less_equal (text [98]) (text [97]), f);
   (K.from_code (num 0), text [0]);
   (K.from_code (num 196607), text [196607]);
   (K.from_code (num (-1)), text []);
   (K.from_code (num 196608), text []);
   (K.from_code (num 55296), text [55296]);
   (K.to_code (text []), num (-1));
   (K.to_code (text [97; 98]), num (-1));
   (K.digit (text [48]), t);
   (K.digit (text [57]), t);
   (K.digit (text [47]), f);
   (K.digit (text [58]), f);
   (K.digit (text [55; 55]), f);
   (K.digit (text []), f);
   (K.character_code (G.character 196607), num 196607);
   (K.less_equal empty x, t);
   (K.from_code (K.character_code (G.character 55296)), K.unit (G.character 55296))]

let rec deep (n:nat) (e:expr) : Tot expr (decreases n) =
  if n = 0 then e else
  App (S.decl S.op_seq_concat "str.++" [G.string_sort] G.string_sort)
      [deep (n - 1) e]
let negative_cases : list (expr & expr) =
  let x = unknown G.string_sort "X" in let y = unknown G.string_sort "Y" in
  let c = unknown G.char_sort "c" in let d = unknown G.char_sort "d" in
  let num = C.numeral in let t = C.truth true in let f = C.truth false in
  let empty = S.empty_expr G.string_sort in
  let bad (name:string) (tag:option int) (ss:list sort) (range:sort) (ns:list int) (args:list expr) =
    App { decl_name = name; domain = ss; range = range; interp = tag; int_params = ns } args in
  let other = SortApp SeqSymbol [S.int_sort] in let a = unknown other "A" in
  [(K.less (text [97]) (text [98]), f);
   (K.less_equal (text [97]) (text [97]), f);
   (K.less_equal x y, K.negate (K.less x y));
   (K.less empty x, f);
   (K.less x x, t);
   (K.less_equal x x, f);
   (K.from_code (num 97), text [98]);
   (K.to_code (text [97]), num 98);
   (K.digit (text [97]), t);
   (K.from_code (num 196608), text [196607]);
   (K.from_code (num (-1)), text [0]);
   (K.to_code (text [97; 98]), num 97);
   (K.digit (text [1633]), t);
   (K.digit (text [55; 55]), t);
   (K.from_code (K.character_code c), K.unit d);
   (bad "str.<" None [G.string_sort; G.string_sort] bool_sort [] [x; x], f);
   (bad "str.<" (Some 429) [G.string_sort; G.string_sort] bool_sort [1] [x; x], f);
   (bad "Str.<" (Some 429) [G.string_sort; G.string_sort] bool_sort [] [x; x], f);
   (bad "str.<" (Some 430) [G.string_sort; G.string_sort] bool_sort [] [x; x], f);
   (bad "str.<" (Some 429) [other; other] bool_sort [] [a; a], f);
   (bad "str.<" (Some 429) [G.string_sort] bool_sort [] [x; x], f);
   (bad "str.<" (Some 429) [G.string_sort; G.string_sort] S.int_sort [] [x; x], num 0);
   (bad "str.<" (Some 429) [G.string_sort; G.string_sort] bool_sort [] [x], f);
   (bad "str.from_code" None [S.int_sort] G.string_sort [] [num 97], text [97]);
   (bad "str.to_code" (Some 432) [G.string_sort] S.int_sort [1] [text [97]], num 97);
   (bad "str.is_digit" (Some 431) [other] bool_sort [] [a], f);
   (K.character_code (G.character (-1)), num (-1));
   (K.character_code (G.character 196608), num 196608);
   (K.from_code (K.character_code (Var 0 G.char_sort)), K.unit (Var 0 G.char_sort));
   (K.to_code (text (Q.power [97] 513)), num (-1));
   (K.to_code (deep 40 (text [97])), num 97);
   (K.digit (text [196608]), f);
   (K.less (text [-1]) (text [0]), t);
   (K.from_code (bad "Int" (Some Z3.Ast.Tags.op_num_rational) [] S.int_sort [97; 2] []),
    text [97]);
   (K.to_code (S.concat_expr G.string_sort (Q.power [text []] 513)), num (-1))]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 65) =
  assert_norm (L.length cases == 65)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> K.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (K.check a b)) negative_cases)
