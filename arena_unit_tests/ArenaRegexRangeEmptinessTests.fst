module ArenaRegexRangeEmptinessTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module T = Z3.Regex.RangeEmptinessDispatch
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp = None } []
let literal (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params = ns } []
let native_range (x y:expr) =
  App (S.decl 438 "re.range" [G.string_sort; G.string_sort] T.regex_sort) [x; y]
let a = literal [97]
let z = literal [122]
let r = atom "r" T.regex_sort
let q = atom "q" T.regex_sort
let v = atom "v" T.regex_sort
let word = atom "word" G.string_sort
let empty = S.empty_expr T.regex_sort
let eq_empty (x:expr) = C.equal x empty
let union (x y:expr) = S.binary_expr T.regex_sort op_re_union "re.union" x y
let inter (x y:expr) = S.binary_expr T.regex_sort op_re_inter "re.inter" x y
let concat (x y:expr) = S.binary_expr T.regex_sort op_re_concat "re.++" x y
let star (x:expr) = S.unary_expr T.regex_sort op_re_star "re.*" x
let unit (x:expr) =
  App (S.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort) [x]
let two_units =
  Q.concat_expr G.string_sort
    [unit (atom "ch" G.char_sort); unit (atom "dh" G.char_sort)]
let positive_cases : list (expr & expr) =
  [(native_range z a, empty);
   (native_range a a, M.to_re a);
   (native_range two_units word, empty);
   (native_range (literal []) word, empty);
   (native_range word (literal [97; 98]), empty);
   (eq_empty (union r q), M.connective true [eq_empty r; eq_empty q]);
   (eq_empty (concat r q), M.connective false [eq_empty r; eq_empty q]);
   (eq_empty (star r), C.truth false);
   (eq_empty (M.to_re word), C.truth false);
   (eq_empty (H.allchar_expr T.regex_sort), C.truth false);
   (eq_empty (S.full_expr T.regex_sort), C.truth false);
   (eq_empty (native_range a z), C.truth false);
   (eq_empty (native_range z a), C.truth true);
   (eq_empty (native_range (literal [97; 98]) z), C.truth true);
   (eq_empty (inter (union r q) v),
      eq_empty (union (inter r v) (inter q v)));
   (eq_empty (inter v (union r q)),
      eq_empty (union (inter r v) (inter q v)));
   (C.equal empty (star r), C.truth false);
   (eq_empty empty, C.truth true);
   (native_range (literal [196607]) (literal [196607]), M.to_re (literal [196607]));
   (eq_empty (M.to_re (literal [])), C.truth false)]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App f xs -> App { f with decl_name = name; interp = tag; int_params = params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain = [bool_sort; bool_sort] } xs | _ -> e
let int_word = SortApp SeqSymbol [Q.int_sort]
let int_regex = SortApp ReSymbol [int_word]
let int_atom = atom "ints" int_word
let negative_cases : list (expr & expr) =
  [(native_range a z, empty);
   (native_range z a, M.to_re z);
   (native_range a a, empty);
   (mutate (native_range z a) "re.range" (Some 438) [1], empty);
   (mutate (native_range z a) "range" (Some 438) [], empty);
   (mutate (native_range z a) "re.range" None [], empty);
   (wrong_domain (native_range z a), empty);
   (native_range int_atom int_atom, empty);
   (native_range (Var 0 G.string_sort) (literal []), empty);
   (native_range (literal [196608]) a, empty);
   (eq_empty (union r q), M.connective false [eq_empty r; eq_empty q]);
   (eq_empty (concat r q), M.connective true [eq_empty r; eq_empty q]);
   (eq_empty (star r), C.truth true);
   (eq_empty r, C.truth false);
   (eq_empty (mutate (M.to_re word) "singleton" (Some op_seq_to_re) []), C.truth false);
   (mutate (eq_empty (star r)) "=" None [], C.truth false);
   (mutate (eq_empty (star r)) "=" (Some op_eq) [1], C.truth false);
   (eq_empty (star r), empty);
   (eq_empty (inter (union r q) v), eq_empty (union (inter r v) (inter q r)));
   (C.equal (H.allchar_expr int_regex) (S.empty_expr int_regex), C.truth false)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (x, y) -> T.check x y) positive_cases);
  assert_norm (L.for_all (fun (x, y) -> not (T.check x y)) negative_cases)
