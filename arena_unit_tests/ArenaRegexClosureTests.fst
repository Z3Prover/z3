module ArenaRegexClosureTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module N = Z3.Regex.ClosureDispatch
module L = FStar.List.Tot

let s = H.string_regex_sort
let atom (name:string) (ty:sort) =
  App { decl_name = name; domain = []; range = ty; interp = None; int_params = [] } []
let r = atom "R" s
let q = atom "Q" s
let p = atom "p" bool_sort
let allchar = H.allchar_expr s
let full = S.full_expr s
let epsilon = S.epsilon_expr s
let star = H.star
let plus (e:expr) = S.unary_expr (get_sort e) op_re_plus "re.+" e
let union = N.union
let concat = H.binary op_re_concat "re.++"
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App d xs -> App { d with decl_name = name; interp = tag; int_params = params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App d xs -> App { d with domain = [bool_sort] } xs | _ -> e
let wrong_arity (e:expr) =
  match e with App d xs -> App d (q :: xs) | _ -> e

let positive_cases : list (expr & expr) =
  [(star allchar, full);
   (star (plus allchar), full);
   (star (union (star r) q), star (union r q));
   (star (union (plus r) q), star (union r q));
   (star (union epsilon r), star r);
   (star (concat (star r) (star q)), star (union r q));
   (star (concat full r), union epsilon (concat full r));
   (star (H.choose p allchar full), full);
   (star (H.choose p r q), H.choose p (star r) (star q));
   (plus (plus allchar), plus allchar);
   (star (plus r), star r);
   (star (H.choose p full allchar), full);
   (star (union epsilon q), star q);
   (star (union (star q) r), star (union q r));
   (star (union (plus q) r), star (union q r));
   (star (concat (star q) (star r)), star (union q r));
   (star (concat full (S.empty_expr s)), union epsilon (concat full (S.empty_expr s)));
   (plus (plus r), plus r);
   (plus (plus q), plus q);
   (plus r, plus (plus r))]

let negative_cases : list (expr & expr) =
  [(star allchar, epsilon);
   (star (plus allchar), epsilon);
   (star (union (star r) q), star (union r r));
   (star (union (plus r) q), star r);
   (star (union epsilon r), r);
   (star (concat (star r) (star q)), star (concat r q));
   (star (concat full r), r);
   (star (H.choose p allchar full), allchar);
   (star (H.choose p r q), H.choose p (star r) (star r));
   (plus (plus r), r);
   (mutate (star allchar) "star" (Some op_re_star) [], full);
   (star (mutate allchar "allchar" (Some 439) []), full);
   (mutate (star allchar) "re.*" (Some op_re_star) [0], full);
   (wrong_domain (star allchar), full);
   (wrong_arity (star allchar), full);
   (plus (plus (Var 0 s)), plus (Var 0 s));
   (star (H.allchar_expr bool_sort), S.full_expr bool_sort);
   (star (mutate allchar "re.allchar" None []), full);
   (star (mutate allchar "re.allchar" (Some 438) []), full);
   (star (mutate allchar "re.allchar" (Some 439) [1]), full)]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> N.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (N.check a b)) negative_cases)
