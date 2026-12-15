module ArenaRegexStructuralTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module Q = Z3.Seq.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module C = Z3.Seq.ScalarDispatch
module N = Z3.Regex.StructuralDispatch
module Previous = ArenaRegexAlgebraTests

let atom (name:string) (s:sort) =
  App { decl_name=name; domain=[]; range=s; interp=None; int_params=[] } []
let strings = H.string_regex_sort
let integer = SortApp ReSymbol [SortApp SeqSymbol [SortApp IntSymbol []]]
let r = atom "R" strings
let q = atom "Q" strings
let t = atom "T" strings
let c = atom "condition" bool_sort
let concat = H.binary op_re_concat "re.++"
let inter = H.binary op_re_inter "re.inter"
let complement (x:expr) = S.complement_expr (get_sort x) x
let pairs (s:sort) =
  let a = atom "A" s in
  let b = atom "B" s in
  let d = atom "D" s in
  let epsilon = S.epsilon_expr s in
  let empty = S.empty_expr s in
  let word = atom "word" (S.sequence_sort s) in
  let unary_union = if s = strings then op_re_union else op_re_inter in
  let unary_difference = if s = strings then op_re_diff else op_re_xor in
  [(N.nary op_re_concat s [a], a);
   (concat (S.full_expr s) (H.star a), S.full_expr s);
   (concat (H.choose c a b) d, H.choose c (concat a d) (concat b d));
   (N.nary unary_union s [a], a);
   (inter epsilon (H.star a), epsilon);
   (inter epsilon (concat (H.allchar_expr s) a), empty);
   (inter epsilon (M.to_re word),
      H.choose (C.equal (Q.empty_expr (get_sort word)) word) epsilon empty);
   (complement epsilon, S.unary_expr s op_re_plus "re.+" (H.allchar_expr s));
   (complement (H.choose c a b), H.choose c (complement a) (complement b));
   (N.nary unary_difference s [a], a)]
let positive_cases = L.append (pairs strings) (pairs integer)
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with
  | App f xs -> App {f with decl_name=name; interp=tag; int_params=parameters} xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App {f with domain=[]} xs | _ -> e
let bad_guard =
  H.choose (atom "not_bool" (SortApp IntSymbol [])) r q
let unary = N.nary op_re_concat strings [r]
let epsilon = S.epsilon_expr strings
let empty = S.empty_expr strings
let word = atom "word" H.string_sort
let negative_cases =
  [(mutate unary "named-concat" (Some op_re_concat) [], r);
   (mutate unary "re.++" None [], r);
   (mutate unary "re.++" (Some op_re_concat) [1], r);
   (wrong_domain unary, r);
   (N.nary op_re_concat bool_sort [c], c);
   (N.nary op_re_concat strings [c], r);
   (concat bad_guard t, H.choose c (concat r t) (concat q t));
   (concat (H.choose c r q) t, H.choose c (concat q t) (concat r t));
   (inter epsilon r, epsilon);
   (inter epsilon (S.unary_expr strings op_re_plus "re.+" r), epsilon);
   (inter epsilon (concat (H.allchar_expr strings) r), epsilon);
   (inter epsilon (M.to_re word), epsilon);
   (complement epsilon, S.full_expr strings);
   (concat (S.full_expr strings) r, S.full_expr strings);
   (complement (H.choose c r q), H.choose c (complement q) (complement r));
   (concat (H.choose c r q) t, H.choose c (concat r r) (concat q r));
   (H.binary op_re_diff "re.diff" r q, r);
   (N.nary op_re_concat strings [], r);
   (N.nary op_re_concat strings [Var 0 strings], Var 0 strings);
   (unary, atom "other-sort" integer)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let positive_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> N.check a b) positive_cases)
let refusal_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> not (N.check a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 33000 && I.v index < 33040) {
    cases_length ();
    let a,b = L.index cases (I.v index-33000);
    ArenaReplay.check (Rewrite a b) a b
  } else {
    Previous.run index
  }
}
