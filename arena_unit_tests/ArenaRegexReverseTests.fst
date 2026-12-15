module ArenaRegexReverseTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.ReverseDispatch
module L = FStar.List.Tot

let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let s = R.string_regex_sort
let r = atom s "R"
let q = atom s "Q"
let c = atom bool_sort "c"
let d = atom bool_sort "d"
let lo = atom R.string_sort "lo"
let hi = atom R.string_sort "hi"
let empty = S.empty_expr s
let full = S.full_expr s
let epsilon = S.epsilon_expr s
let reverse = R.reverse_expr
let star = R.star
let plus (x:expr) = S.unary_expr s op_re_plus "re.+" x
let option (x:expr) = S.unary_expr s op_re_option "re.opt" x
let concat = R.binary op_re_concat "re.++"
let union = R.binary op_re_union "re.union"
let inter = R.binary op_re_inter "re.inter"
let diff = R.binary op_re_diff "re.diff"
let xor = R.binary op_re_xor "re.xor"
let complement = S.complement_expr s
let range = R.range_expr lo hi
let allchar = R.allchar_expr s
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App decl xs -> App { decl with decl_name = name; interp = tag; int_params = params } xs
  | _ -> e

let positive_cases : list (expr & expr) =
  [(plus r, concat r (star r));
   (option r, union epsilon r);
   (reverse (concat r q), concat (reverse q) (reverse r));
   (reverse (star r), star (reverse r));
   (reverse (plus r), plus (reverse r));
   (reverse (option r), option (reverse r));
   (reverse (union r q), union (reverse r) (reverse q));
   (reverse (inter r q), inter (reverse r) (reverse q));
   (reverse (diff r q), diff (reverse r) (reverse q));
   (reverse (xor r q), xor (reverse r) (reverse q));
   (reverse (complement r), complement (reverse r));
   (reverse (R.choose c r q), R.choose c (reverse r) (reverse q));
   (reverse (reverse r), r);
   (reverse range, range);
   (reverse allchar, allchar);
   (reverse empty, empty);
   (reverse full, full);
   (reverse epsilon, epsilon);
   (reverse (union epsilon r), union epsilon (reverse r));
   (reverse (inter r (complement q)), inter (reverse r) (complement (reverse q)))]

let negative_cases : list (expr & expr) =
  [(reverse (concat r q), concat (reverse r) (reverse q));
   (reverse (star r), star q);
   (reverse (reverse r), q);
   (reverse range, R.range_expr hi lo);
   (reverse (R.choose c r q), R.choose d (reverse r) (reverse q));
   (mutate (reverse (reverse r)) "reverse" (Some 437) [], r);
   (mutate (reverse (reverse r)) "re.reverse" (Some 438) [], r);
   (mutate (reverse (reverse r)) "re.reverse" (Some 437) [1], r);
   (mutate (reverse (reverse r)) "re.reverse" None [], r);
   (reverse (reverse c), c);
   (reverse (reverse (Var 0 s)), Var 0 s);
   (plus r, concat q (star r));
   (option r, union epsilon q);
   (reverse allchar, q);
   (reverse empty, full);
   (reverse (mutate range "range" (Some 438) []), range);
   (reverse (mutate allchar "allchar" (Some 439) []), allchar);
   (reverse (R.choose c r q), R.choose c (reverse q) (reverse r));
   (c, d);
   (reverse (reverse r), atom (SortApp ReSymbol [SortApp SeqSymbol [bool_sort]]) "other")]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> R.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (R.check a b)) negative_cases)
