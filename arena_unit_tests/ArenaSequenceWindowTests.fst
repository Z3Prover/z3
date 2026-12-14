module ArenaSequenceWindowTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module W = Z3.Seq.WindowDispatch
module T = Z3.Seq.TraversalDispatch
module I = FStar.UInt32
module L = FStar.List.Tot

let integer_seq = SortApp SeqSymbol [S.int_sort]
let string_seq = SortApp SeqSymbol [SortApp CharSymbol []]
let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]

let positive_cases (s:sort) : list (expr & expr) =
  let a = atom s "A" in let b = atom s "B" in
  let k = atom S.int_sort "k" in let n = atom S.int_sort "n" in
  let u = unit s (atom (S.element_sort s) "x") in
  let w = unit s (atom (S.element_sort s) "y") in
  let z = unit s (atom (S.element_sort s) "z") in
  let cat x y = S.concat_expr s [x; y] in
  let num = C.numeral in let ext = T.extract in let at = S.at_expr s in
  let empty = S.empty_expr s in
  [(ext (ext a (num 0) (num 8)) (num 2) (num 3), ext a (num 2) (num 3));
   (ext (ext a (num 3) (num 6)) (num 2) (num 9), ext a (num 5) (num 4));
   (at (ext a (num 0) (num 8)) (num 3), at a (num 3));
   (ext a (S.multiply_expr (num 2) (C.length a)) n, empty);
   (ext a (S.multiply_expr (C.length a) (num 3)) n, empty);
   (ext (cat u a) k k, ext a (C.subtract k (num 1)) k);
   (ext (cat u (cat w (cat z a))) (num 1) (num 2), cat w z);
   (ext (cat u (cat w a)) (num 0) (num 2), cat u w);
   (ext (cat a b) (num 0) (C.sum [C.length a; num 2]), cat a (ext b (num 0) (num 2)));
   (ext (cat a b) (num 0) (C.sum [num 2; C.length a]), cat a (ext b (num 0) (num 2)));
   (ext a k (C.sum [num (-1); S.multiply_expr (num (-1)) (C.length b)]), empty);
   (ext a k (C.negate (C.length b)), empty);
   (ext (ext a (num 3) (num 6)) (num 6) (num 9), empty);
   (at (ext a (num 0) (num 8)) (num (-1)), empty);
   (C.length (cat u (cat a u)), C.sum [C.length u; C.length (cat a u)]);
   (C.length (cat u (cat a u)), C.sum [C.length u; C.length a; C.length u])]

let negative_cases : list (expr & expr) =
  let s = integer_seq in let a = atom s "A" in let b = atom s "B" in
  let k = atom S.int_sort "k" in let n = atom S.int_sort "n" in
  let u = unit s (atom S.int_sort "x") in
  let cat x y = S.concat_expr s [x; y] in
  let num = C.numeral in let ext = T.extract in let at = S.at_expr s in
  let empty = S.empty_expr s in
  let source = ext (ext a (num 3) (num 6)) (num 2) (num 9) in
  let target = ext a (num 5) (num 4) in
  let malformed name tag params =
    match source with
    | App f xs -> App { f with decl_name = name; interp = tag; int_params = params } xs
    | _ -> source in
  [(source, ext a (num 5) (num 5));
   (source, ext a (num 4) (num 4));
   (ext (ext a (num (-1)) (num 6)) (num 2) (num 3), ext a (num 1) (num 3));
   (ext (ext a (num 3) (num (-6))) (num 2) (num 9), ext a (num 5) (num 4));
   (at (ext a (num 0) (num 8)) (num 8), at a (num 8));
   (at (ext a (num 0) (num 0)) (num 1), at a (num 1));
   (ext a (S.multiply_expr (num 0) (C.length a)) n, empty);
   (ext a (S.multiply_expr (num (-1)) (C.length a)) n, a);
   (ext a (S.multiply_expr (num 3) (C.length b)) n, empty);
   (ext a (S.multiply_expr k (C.length a)) n, empty);
   (ext (cat u a) k n, ext a (C.subtract k (num 1)) n);
   (ext (cat u a) k k, ext a (C.subtract k (num 2)) k);
   (ext (cat a b) (num 0) (C.sum [C.length b; num 2]), cat a (ext b (num 0) (num 2)));
   (ext (cat a b) (num 0) (C.sum [C.length a; num (-1)]), a);
   (ext a k (C.sum [num (-1); S.multiply_expr (num 1) (C.length b)]), empty);
   (ext a k (C.sum [num 1; S.multiply_expr (num (-1)) (C.length b)]), empty);
   (malformed "str.substr" (Some S.op_seq_extract) [], target);
   (malformed "seq.extract" (Some S.op_seq_at) [], target);
   (malformed "seq.extract" (Some S.op_seq_extract) [1], target);
   (source, S.empty_expr string_seq);
   (ext (ext (Var 0 s) (num 0) (num 8)) (num 2) (num 3),
    ext (Var 0 s) (num 2) (num 3));
   (App (S.decl S.op_seq_extract "seq.extract" [s; S.int_sort] s) [a; num 2], target);
   (ext (cat u a) k k, ext a (C.sum [k; num 1]) k);
   (C.length (cat u (cat a u)), C.sum [C.numeral 3; C.length a])]

let cases = L.append (positive_cases string_seq)
              (L.append (positive_cases integer_seq) negative_cases)
let cases_length () : Lemma (L.length cases == 56) =
  assert_norm (L.length cases == 56)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> W.check a b || C.check a b) (positive_cases string_seq));
  assert_norm (L.for_all (fun (a, b) -> W.check a b || C.check a b) (positive_cases integer_seq));
  assert_norm (L.for_all (fun (a, b) -> not (W.check a b || C.check a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  cases_length ();
  if (I.v index >= 9600 && I.v index < 9656) {
    let a, b = L.index cases (I.v index - 9600);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
