module ArenaRegexMembershipTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Regex.ReverseDispatch
module N = Z3.Regex.MembershipDispatch
module L = FStar.List.Tot

let word_sort = SortApp SeqSymbol [SortApp CharSymbol []]
let regex_sort = SortApp ReSymbol [word_sort]
let atom (name:string) (ty:sort) =
  App { decl_name = name; domain = []; range = ty; interp = None; int_params = [] } []
let x = atom "x" word_sort
let y = atom "y" word_sort
let r = atom "R" regex_sort
let s = atom "S" regex_sort
let empty = Q.empty_expr word_sort
let star = H.star
let option_re (r:expr) = S.unary_expr (get_sort r) op_re_option "re.opt" r
let compl (r:expr) = S.complement_expr (get_sort r) r
let union (r s:expr) = S.binary_expr (get_sort r) op_re_union "re.union" r s
let inter (r s:expr) = S.binary_expr (get_sort r) op_re_inter "re.inter" r s
let p = N.member x r
let q = N.member x s
let both (p q:expr) = N.connective true [p; q]
let either (p q:expr) = N.connective false [p; q]
let int_word = SortApp SeqSymbol [Q.int_sort]
let a = atom "a" int_word
let b = atom "b" int_word
let ir = atom "IR" (SortApp ReSymbol [int_word])
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with App f xs -> App { f with decl_name = name; interp = tag; int_params = params } xs | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain = [bool_sort; regex_sort] } xs | _ -> e

let positive_cases : list (expr & expr) =
  [(N.member x (S.empty_expr regex_sort), C.truth false);
   (N.member x (S.full_expr regex_sort), C.truth true);
   (N.member x (N.to_re y), C.equal x y);
   (N.member empty (star r), C.truth true);
   (N.member empty (option_re r), C.truth true);
   (N.negate (N.member x (compl r)), p);
   (both p q, N.member x (inter r s));
   (either p q, N.member x (union r s));
   (both (N.negate p) (N.negate q), N.member x (compl (union r s)));
   (either (N.negate p) (N.negate q), N.member x (compl (inter r s)));
   (both p (N.negate q), N.member x (inter r (compl s)));
   (either p (N.negate q), N.member x (union r (compl s)));
   (both (N.negate p) q, N.member x (inter (compl r) s));
   (either (N.negate p) q, N.member x (union (compl r) s));
   (both p q, N.connective true [N.member x (inter r s)]);
   (either p q, N.connective false [N.member x (union r s)]);
   (N.member a (S.empty_expr (get_sort ir)), C.truth false);
   (N.member a (S.full_expr (get_sort ir)), C.truth true);
   (N.member a (N.to_re b), C.equal a b);
   (N.member (Q.empty_expr int_word) (star ir), C.truth true)]
let negative_cases : list (expr & expr) =
  [(N.member x (S.empty_expr regex_sort), C.truth true);
   (N.member x (S.full_expr regex_sort), C.truth false);
   (N.member x (N.to_re y), C.equal x x);
   (N.member x (star r), C.truth true);
   (N.member empty (S.unary_expr regex_sort op_re_plus "re.+" r), C.truth true);
   (N.negate (N.member x (compl r)), q);
   (both p q, N.member x (union r s));
   (either p q, N.member x (inter r s));
   (both (N.negate p) (N.negate q), N.member x (compl (inter r s)));
   (either (N.negate p) (N.negate q), N.member x (compl (union r s)));
   (both p (N.negate q), N.member x (inter (compl r) s));
   (both p (N.member y s), N.member x (inter r s));
   (mutate (N.member x (S.empty_expr regex_sort)) "str.in_re" None [], C.truth false);
   (mutate (N.member x (S.empty_expr regex_sort)) "in_re" (Some 442) [], C.truth false);
   (mutate (N.member x (S.empty_expr regex_sort)) "str.in_re" (Some 442) [0], C.truth false);
   (wrong_domain (N.member x (S.empty_expr regex_sort)), C.truth false);
   (N.member (Var 0 word_sort) (S.full_expr regex_sort), C.truth true);
   (N.member a (S.full_expr regex_sort), C.truth true);
   (both p q, N.connective false [p; q]);
   (N.member empty (star r), C.truth false)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> N.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (N.check a b)) negative_cases)
