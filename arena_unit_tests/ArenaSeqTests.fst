module ArenaSeqTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module R = Z3.Regex.RewriteDispatch
module L = FStar.List.Tot

let string_re = SortApp ReSymbol [SortApp SeqSymbol [SortApp CharSymbol []]]
let integer_re = SortApp ReSymbol [SortApp SeqSymbol [SortApp IntSymbol []]]
let atom (s:sort) = App { decl_name = "R"; domain = []; range = s; interp = None; int_params = [] } []
let unary (s:sort) (tag:int) (name:string) (x:expr) = App (R.decl tag name [s] s) [x]
let star s x = unary s op_re_star "re.*" x
let plus s x = unary s op_re_plus "re.+" x
let opt s x = unary s op_re_option "re.opt" x
let concat s x y = App (R.decl op_re_concat "re.++" [s; s] s) [x; y]

let cases (s:sort) : list (expr & expr) =
  let r = atom s in let n = R.empty_expr s in let e = R.epsilon_expr s in
  let all = App (R.decl op_re_full "re.all" [] s) [] in let st = star s r in
  [(concat s n r, n); (concat s r n, n);
   (concat s e r, r); (concat s r e, r);
   (star s st, st); (star s all, all); (star s n, e); (star s e, e);
   (plus s n, n); (plus s e, e); (plus s st, st); (plus s all, all);
   (opt s n, e); (opt s e, e); (opt s st, st); (opt s all, all)]

let controls : list (expr & expr) =
  let s = string_re in let r = atom s in
  let n = R.empty_expr s in let e = R.epsilon_expr s in
  let f = R.decl op_re_star "re.*" [s] s in
  [(star s r, r); (star s n, n); (plus s n, e); (opt s r, r);
   (App { f with interp = None } [n], e);
   (App { f with int_params = [1] } [n], e);
   (App { f with interp = Some op_re_plus } [n], e);
   (star s n, R.epsilon_expr integer_re)]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun pair -> R.check (fst pair) (snd pair)) (cases string_re))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun pair -> R.check (fst pair) (snd pair)) (cases integer_re))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun pair -> not (R.check (fst pair) (snd pair))) controls)

let boolean_cases (s:sort) : list (expr & expr) =
  let r = atom s in
  let q = App { decl_name = "Q"; domain = []; range = s; interp = None; int_params = [] } [] in
  let n = R.empty_expr s in let all = R.full_expr s in
  let un = R.binary_expr s op_re_union "re.union" in
  let it = R.binary_expr s op_re_inter "re.inter" in
  let df = R.binary_expr s op_re_diff "re.diff" in
  let xr = R.binary_expr s op_re_xor "re.xor" in
  let co = R.complement_expr s in
  [(un r r, r); (un n r, r); (un r n, r); (un all r, all); (un r all, all);
   (it r r, r); (it n r, n); (it r n, n); (it all r, r); (it r all, r);
   (un r (co r), all); (it r (co r), n);
   (co (co r), r); (co n, all); (co all, n);
   (co (it r q), un (co r) (co q)); (co (un r q), it (co r) (co q));
   (df r r, n); (df r n, r); (df r q, it r (co q));
   (xr r r, n); (xr r n, r); (xr r all, co r);
   (xr (co r) (co q), xr r q); (xr r q, xr q r)]

let boolean_controls : list (expr & expr) =
  let s = string_re in let r = atom s in
  let q = App { decl_name = "Q"; domain = []; range = s; interp = None; int_params = [] } [] in
  let f = R.decl op_re_union "re.union" [s; s] s in
  [(R.binary_expr s op_re_union "re.union" r q, r);
   (R.binary_expr s op_re_inter "re.inter" r q, r);
   (R.complement_expr s r, r);
   (R.binary_expr s op_re_diff "re.diff" r q, r);
   (R.binary_expr s op_re_xor "re.xor" r q, r);
   (App { f with interp = None } [r; r], r);
   (App { f with int_params = [1] } [r; r], r);
   (App { f with interp = Some op_re_diff } [r; r], r)]

let lemma_boolean_string () : Lemma True =
  assert_norm (L.for_all (fun pair -> R.check (fst pair) (snd pair)) (boolean_cases string_re))
let lemma_boolean_integer () : Lemma True =
  assert_norm (L.for_all (fun pair -> R.check (fst pair) (snd pair)) (boolean_cases integer_re))
let lemma_boolean_controls () : Lemma True =
  assert_norm (L.for_all (fun pair -> not (R.check (fst pair) (snd pair))) boolean_controls)

let rec at (index:nat) (xs:list (expr & expr)) : Tot (expr & expr) (decreases xs) =
  match xs with
  | [] -> (R.empty_expr string_re, R.epsilon_expr string_re)
  | x :: rest -> if index = 0 then x else at (index - 1) rest
