module ArenaRegexLoopTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.ReverseDispatch
module N = Z3.Regex.LoopDispatch
module L = FStar.List.Tot

let s = R.string_regex_sort
let atom (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let r = atom "R"
let q = atom "Q"
let empty = S.empty_expr s
let epsilon = S.epsilon_expr s
let concat = R.binary op_re_concat "re.++"
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App d xs -> App { d with decl_name = name; interp = tag; int_params = params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App d xs -> App { d with domain = [bool_sort] } xs | _ -> e
let wrong_arity (e:expr) =
  match e with App d xs -> App d (q :: xs) | _ -> e

let positive_cases : list (expr & expr) =
  [(N.bounded r 4 2, empty);
   (N.bounded empty 0 4, epsilon);
   (N.bounded empty 2 4, empty);
   (N.bounded r 0 0, epsilon);
   (N.unbounded r 0, R.star r);
   (N.bounded r 1 1, r);
   (N.bounded (N.bounded r 2 2) 3 3, N.bounded r 6 6);
   (N.expression_bounds r (N.numeral 2) (N.numeral 4), N.bounded r 2 4);
   (N.expression_lower r (N.numeral 2), N.unbounded r 2);
   (N.power r 3, N.bounded r 3 3);
   (R.reverse_expr (concat r (R.star r)), concat (R.reverse_expr r) (R.star (R.reverse_expr r)));
   (R.reverse_expr (N.bounded r 2 4), N.bounded (R.reverse_expr r) 2 4);
   (R.reverse_expr (N.unbounded r 2), N.unbounded (R.reverse_expr r) 2);
   (N.bounded (N.bounded r 0 0) 3 3, N.bounded r 0 0);
   (N.power r 0, N.bounded r 0 0);
   (N.bounded empty 4 2, empty)]

let negative_cases : list (expr & expr) =
  [(N.bounded r 4 2, epsilon);
   (N.bounded r 2 4, r);
   (N.bounded empty 2 4, epsilon);
   (N.bounded r 0 0, empty);
   (N.unbounded r 1, R.star r);
   (N.bounded r 1 1, q);
   (N.bounded (N.bounded r 2 2) 3 3, N.bounded r 5 5);
   (N.expression_bounds r (N.numeral (-1)) (N.numeral 4), N.bounded r 0 4);
   (N.expression_lower r (N.numeral (-1)), N.unbounded r 0);
   (N.power r 3, N.bounded r 4 4);
   (R.reverse_expr (concat r (R.star q)), concat (R.reverse_expr r) (R.star (R.reverse_expr q)));
   (mutate (N.bounded r 0 0) "loop" (Some 440) [0; 0], epsilon);
   (mutate (N.bounded r 0 0) "re.loop" (Some 441) [0; 0], epsilon);
   (wrong_domain (N.bounded r 0 0), epsilon);
   (wrong_arity (N.bounded r 0 0), epsilon);
   (N.bounded (Var 0 s) 1 1, Var 0 s)]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 32) =
  assert_norm (L.length cases == 32)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> N.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (N.check a b)) negative_cases)
