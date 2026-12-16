module ArenaRegexRepetitionTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module T = Z3.Regex.RepetitionDispatch
module S = Z3.Regex.RewriteDispatch
module B = Z3.Regex.LoopDispatch
module H = Z3.Regex.ReverseDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let regex = SortApp ReSymbol [G.string_sort]
let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp = None } []
let r = atom "r" regex
let q = atom "q" regex
let concat (x y:expr) = H.binary op_re_concat "re.++" x y
let plus (x:expr) = S.unary_expr (get_sort x) op_re_plus "re.+" x
let ints = SortApp ReSymbol [SortApp SeqSymbol [B.int_sort]]
let ir = atom "ir" ints
let first = concat (B.bounded r 2 4) (B.bounded r 3 6)
let first_out = B.bounded r 5 10
let positive_cases : list (expr & expr) =
  [(first, first_out);
   (concat (B.unbounded r 2) (B.unbounded r 3), B.unbounded r 5);
   (concat (B.bounded r 2 4) (B.unbounded r 3), B.unbounded r 5);
   (concat (B.bounded r 2 4) (H.star r), B.unbounded r 2);
   (concat (B.unbounded r 2) (H.star r), B.unbounded r 2);
   (concat (B.bounded r 2 4) r, B.bounded r 3 5);
   (B.bounded (plus r) 2 4, B.unbounded r 2);
   (B.unbounded (B.unbounded r 2) 3, B.unbounded r 6);
   (T.is_empty (B.bounded r 0 4), C.truth false);
   (T.is_empty (B.bounded r 2 4), T.is_empty r);
   (C.equal (S.empty_expr regex) (B.bounded r 0 4), C.truth false);
   (C.equal (S.empty_expr regex) (B.bounded r 2 4), T.is_empty r);
   (concat (B.bounded ir 2 4) (B.unbounded ir 3), B.unbounded ir 5);
   (T.is_empty (B.bounded ir 0 4), C.truth false);
   (B.bounded (concat r (H.star r)) 2 4, B.unbounded r 2);
   (T.is_empty (B.unbounded r 0), C.truth false);
   (T.is_empty (B.unbounded r 3), T.is_empty r);
   (concat (B.bounded r 0 4294967295) (B.bounded r 0 0), B.bounded r 0 4294967295);
   (first_out, first);
   (B.unbounded (B.unbounded r 0) 1, B.unbounded r 0)]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App f xs -> App { f with decl_name=name; interp=tag; int_params=params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain=[bool_sort; bool_sort] } xs | _ -> e
let negative_cases : list (expr & expr) =
  [(concat (B.bounded r 2 4) (B.bounded q 3 6), first_out);
   (concat (B.bounded r 5 4) (B.bounded r 3 6), B.bounded r 8 10);
   (concat (B.bounded r 2 4294967295) (B.bounded r 3 6), B.bounded r 5 4294967301);
   (concat (B.unbounded r 4294967295) (B.unbounded r 1), B.unbounded r 4294967296);
   (B.unbounded (B.unbounded r 4294967295) 2, B.unbounded r 8589934590);
   (B.unbounded (B.unbounded r 2) 0, B.unbounded r 0);
   (B.bounded (plus r) 0 4, B.unbounded r 0);
   (B.bounded (plus r) 4 2, B.unbounded r 4);
   (T.is_empty (B.bounded r 4 2), T.is_empty r);
   (T.is_empty (B.bounded r 2 4), C.truth false);
   (T.is_empty (B.bounded r 0 4), C.truth true);
   (mutate first "concat" (Some op_re_concat) [], first_out);
   (mutate first "re.++" None [], first_out);
   (mutate first "re.++" (Some op_re_concat) [1], first_out);
   (wrong_domain first, first_out);
   (concat (B.bounded (Var 0 regex) 2 4) (B.bounded (Var 0 regex) 3 6),
      B.bounded (Var 0 regex) 5 10);
   (mutate (T.is_empty (B.bounded r 0 4)) "=" None [], C.truth false);
   (concat (B.bounded r 2 4) (B.unbounded ir 3), B.unbounded r 5);
   (concat (mutate (B.bounded r 2 4) "re.loop" (Some 440) [2; 4; 5])
      (B.bounded r 3 6), first_out);
   (B.bounded (concat r (H.star q)) 2 4, B.unbounded r 2)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (x, y) -> T.check x y) positive_cases);
  assert_norm (L.for_all (fun (x, y) -> not (T.check x y)) negative_cases)
