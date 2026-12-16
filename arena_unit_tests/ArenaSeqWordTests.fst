module ArenaSeqWordTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module W = Z3.Seq.WordDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module P = Z3.Seq.PredicateDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp=None } []
let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let unit (a:expr) =
  App (S.decl op_seq_unit "seq.unit" [get_sort a] (SortApp SeqSymbol [get_sort a])) [a]
let word (a b:expr) = S.concat_expr (get_sort a) [a; b]
let number (n:int) =
  App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params=[n; 1] } []
let s = atom "s" G.string_sort
let t = atom "t" G.string_sort
let u = atom "u" G.string_sort
let ints = SortApp SeqSymbol [S.int_sort]
let a = atom "a" ints
let b = atom "b" ints
let d = atom "d" ints
let x = atom "x" S.int_sort
let y = atom "y" S.int_sort
let ch = atom "ch" G.char_sort
let ab = text [97; 98]
let abc = text [97; 98; 99]
let one = unit (number 1)
let two = unit (number 2)
let head = C.equal (word (unit x) a) (word (unit y) b)
let heads = P.both (C.equal x y) (C.equal a b)
let positive_cases : list (expr & expr) =
  [(word ab (word (text [99; 100]) s), word (text [97; 98; 99; 100]) s);
   (P.prefix (word ab s) (word abc t), P.prefix s (word (text [99]) t));
   (P.prefix (word ab s) (word (text [97; 99]) t), C.truth false);
   (P.prefix (word one a) (word two b), C.truth false);
   (C.equal (word a b) (word a d), C.equal b d);
   (head, heads);
   (C.equal (word one a) (word two b), C.truth false);
   (C.equal (word (unit ch) s) abc,
      P.both (C.equal ch (G.character 97)) (C.equal s (text [98; 99])));
   (C.equal (word abc s) (word ab t), C.equal (word (text [99]) s) t);
   (C.equal (word abc s) (word (text [97; 98; 100]) t), C.truth false);
   (C.equal (word a (word one b)) (word a b), C.truth false);
   (C.equal (word a b) (word a (word d b)), C.equal d (S.empty_expr ints));
   (C.equal (word a b) (word a (word (unit x) b)), C.truth false);
   (C.equal (word s u) (word t u), C.equal s t);
   (C.equal (word a b) (word a d), C.equal d b);
   (C.equal (word (unit (number (-1))) a) (word (unit (number 0)) b), C.truth false);
   (C.equal (unit x) (unit y), C.equal y x);
   (head, P.both (C.equal b a) (C.equal y x));
   (C.equal (unit (G.character 196607)) (text [196607]), C.truth true);
   (P.prefix (word (unit x) a) (word (unit y) b),
      P.both (C.equal x y) (P.prefix a b))]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App f xs -> App { f with decl_name=name; interp=tag; int_params=params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain=[bool_sort; bool_sort] } xs | _ -> e
let negative_cases : list (expr & expr) =
  [(word ab (word (text [99; 100]) s), word (text [97; 98; 100; 99]) s);
   (P.prefix (word ab s) (word abc t), P.prefix t (word (text [99]) s));
   (P.prefix (word ab s) (word (text [97; 99]) t), C.truth true);
   (P.prefix (word one a) (word two b), C.truth true);
   (C.equal (word a b) (word a d), C.equal a d);
   (head, P.both (C.equal x y) (C.equal a d));
   (C.equal (word one a) (word two b), C.truth true);
   (C.equal (word (unit ch) s) abc,
      P.both (C.equal ch (G.character 98)) (C.equal s (text [98; 99])));
   (C.equal (word abc s) (word ab t), C.equal (word (text [100]) s) t);
   (C.equal (word abc s) (word (text [97; 98; 100]) t), C.truth true);
   (C.equal (word a (word one b)) (word a b), C.truth true);
   (C.equal (word a b) (word a (word d b)), C.equal d one);
   (C.equal (word a b) (word a (word (unit x) b)), C.truth true);
   (C.equal (word s u) (word t u), C.equal s u);
   (C.equal (unit x) (unit y), C.truth false);
   (C.equal (unit (number 196608)) (unit (number 196607)), C.truth true);
   (C.equal (unit (G.character (-1))) (text [-1]), C.truth true);
   (mutate head "equals" (Some op_eq) [], heads);
   (mutate head "=" None [], heads);
   (wrong_domain head, heads)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> W.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (W.check a b)) negative_cases)
