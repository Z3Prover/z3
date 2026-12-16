module ArenaRegexSingletonClassTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Regex.SingletonDispatch
module B = Z3.Regex.CharacterClassDispatch
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let regex = H.string_regex_sort
let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp=None } []
let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let range (lo hi:int) = H.range_expr (text [lo]) (text [hi])
let concat (a b:expr) = H.binary op_re_concat "re.++" a b
let union (a b:expr) = H.binary op_re_union "re.union" a b
let inter (a b:expr) = H.binary op_re_inter "re.inter" a b
let diff (a b:expr) = H.binary op_re_diff "re.diff" a b
let comp (a:expr) = S.complement_expr (get_sort a) a
let word (a b:expr) = Q.concat_expr (get_sort a) [a; b]
let unit (a:expr) =
  let s = SortApp SeqSymbol [get_sort a] in
  App (Q.decl op_seq_unit "seq.unit" [get_sort a] s) [a]
let s = atom "s" G.string_sort
let t = atom "t" G.string_sort
let c = atom "c" bool_sort
let d = atom "d" bool_sort
let ch = atom "ch" G.char_sort
let integer = SortApp IntSymbol []
let is = atom "is" (SortApp SeqSymbol [integer])
let it = atom "it" (get_sort is)
let n = atom "n" integer
let cat = concat (M.to_re s) (M.to_re t)
let cat_out = M.to_re (word s t)
let conditional = concat (H.choose c (M.to_re s) (M.to_re t))
    (H.choose d (M.to_re s) (M.to_re (text [120])))
let conditional_out = M.to_re
    (word (H.choose c s t) (H.choose d s (text [120])))
let reverse_concat = H.reverse_expr (M.to_re (word s t))
let reverse_concat_out = concat (H.reverse_expr (M.to_re t)) (H.reverse_expr (M.to_re s))
let h = H.allchar_expr regex
let class_source = union (inter h (comp (range 97 122))) (range 109 110)
let class_out = union (range 109 110) (union (range 0 96) (range 123 196607))
let positive_cases : list (expr & expr) =
  [(cat, cat_out);
   (conditional, conditional_out);
   (H.reverse_expr (M.to_re (text [97; 98; 99])), M.to_re (text [99; 98; 97]));
   (H.reverse_expr (M.to_re (unit ch)), M.to_re (unit ch));
   (reverse_concat, reverse_concat_out);
   (cat_out, cat);
   (concat (H.choose c (H.choose d (M.to_re s) (M.to_re t)) (M.to_re s)) (M.to_re t),
      M.to_re (word (H.choose c (H.choose d s t) s) t));
   (concat (M.to_re is) (M.to_re it), M.to_re (word is it));
   (H.reverse_expr (M.to_re (unit n)), M.to_re (unit n));
   (H.reverse_expr (M.to_re (Q.empty_expr (get_sort is))), M.to_re (Q.empty_expr (get_sort is)));
   (union (range 97 98) (range 97 122), range 97 122);
   (union (range 97 99) (range 100 102), range 97 102);
   (inter (range 97 102) (range 100 122), range 100 102);
   (class_source, class_out);
   (diff (range 97 122) (range 97 109), range 110 122);
   (union (range 0 0) (range 1 196607), h);
   (comp (union (range 97 100) (range 120 122)),
      inter (comp (range 97 100)) (comp (range 120 122)));
   (range 3 2, S.empty_expr regex);
   (H.binary op_re_xor "re.xor" (range 1 2) (range 2 3),
      union (range 1 1) (range 3 3));
   (class_out, class_source)]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App f xs -> App { f with decl_name=name; interp=tag; int_params=params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain=[bool_sort; bool_sort] } xs | _ -> e
let negative_cases : list (expr & expr) =
  [(cat, M.to_re (word t s));
   (conditional, M.to_re (word (H.choose d s t) (H.choose d s (text [120]))));
   (H.reverse_expr (M.to_re (text [97; 98; 99])), M.to_re (text [99; 97; 98]));
   (H.reverse_expr (M.to_re (unit ch)), M.to_re (unit (atom "other" G.char_sort)));
   (reverse_concat, concat (H.reverse_expr (M.to_re s)) (H.reverse_expr (M.to_re t)));
   (mutate cat "concat" (Some op_re_concat) [], cat_out);
   (mutate cat "re.++" None [], cat_out);
   (mutate cat "re.++" (Some op_re_concat) [1], cat_out);
   (wrong_domain cat, cat_out);
   (concat (M.to_re (Var 0 G.string_sort)) (M.to_re t),
      M.to_re (word (Var 0 G.string_sort) t));
   (union (range 97 99) (range 101 102), range 97 102);
   (inter (range 97 102) (range 100 122), range 99 102);
   (comp (range 97 122), inter h (comp (range 97 122)));
   (S.full_expr regex, h);
   (range 0 196608, h);
   (range (-1) 196607, h);
   (mutate (range 97 122) "range" (Some 438) [], range 97 122);
   (wrong_domain (range 97 122), range 97 122);
   (union (range 0 96) (range 98 196607), h);
   (union (atom "r" regex) (range 0 196607), h)]
let check (x y:expr) = A.check x y || B.check x y
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (x, y) -> check x y) positive_cases);
  assert_norm (L.for_all (fun (x, y) -> not (check x y)) negative_cases)
