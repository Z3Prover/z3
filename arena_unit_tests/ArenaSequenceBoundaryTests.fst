module ArenaSequenceBoundaryTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module H = Z3.Seq.ConditionalDispatch
module B = Z3.Seq.BoundaryDispatch
module I = FStar.UInt32
module L = FStar.List.Tot

let integer_seq = SortApp SeqSymbol [S.int_sort]
let string_seq = SortApp SeqSymbol [SortApp CharSymbol []]
let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let unit (s:sort) (x:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let power_equality (a n m:expr) =
  let zero = C.numeral 0 in
  B.junction false [C.equal a (S.empty_expr (get_sort a));
    B.junction true [B.relation B.Le n zero; B.relation B.Le m zero];
    B.junction true [B.relation B.Lt zero n; B.relation B.Lt zero m; C.equal n m]]

let positive_cases (s:sort) : list (expr & expr) =
  let a = atom s "A" in let i = atom S.int_sort "i" in
  let n = atom S.int_sort "n" in let m = atom S.int_sort "m" in
  let num = C.numeral in let len = C.length in let ext = T.extract in
  let trim x k = C.sum [num (-k); len x] in
  let suffix = ext a (num 2) (trim a 2) in
  let suffix_sub = ext a (num 2) (C.subtract (len a) (num 2)) in
  let prefix = ext a (num 0) (trim a 2) in
  let window = ext a (num 3) (num 6) in
  let first = unit s (atom (S.element_sort s) "x") in
  let second = unit s (atom (S.element_sort s) "y") in
  let pair = S.concat_expr s [first; second] in
  let empty = S.empty_expr s in
  let clipped k = H.choose (B.relation B.Le (len a) k) (len a) k in
  [(len (ext a (num 0) (num 5)), clipped (num 5));
   (len (ext a (num 0) (num 0)), clipped (num 0));
   (len (ext a (num 0) (num 2147483648)), clipped (num 2147483648));
   (ext suffix (num 3) (trim suffix 3),
    ext a (C.sum [num 2; num 3]) (C.subtract (trim a 2) (num 3)));
   (ext suffix_sub (num 3) (C.subtract (len suffix_sub) (num 3)),
    ext a (C.sum [num 2; num 3]) (C.subtract (C.subtract (len a) (num 2)) (num 3)));
   (ext prefix (num 0) (trim prefix 3),
    ext a (num 0) (C.subtract (trim a 2) (C.subtract (len prefix) (trim prefix 3))));
   (ext suffix (num 0) (trim suffix 3),
    ext a (num 2) (C.sum [C.subtract (len a) (num 2);
      C.subtract (trim suffix 3) (len suffix)]));
   (ext window (num 2) (trim window 2),
    ext a (C.sum [num 2; num 3]) (C.subtract (num 6) (num 2)));
   (ext pair (num 0) n,
    H.choose (B.relation B.Ge n (num 2)) pair
      (H.choose (B.relation B.Ge n (num 1)) first empty));
   (C.equal (ext a i n) empty,
    B.junction false [B.relation B.Lt i (num 0); C.equal a empty;
      B.relation B.Le n (num 0); B.relation B.Le (len a) i]);
   (C.equal (S.power_expr s a n) empty,
    B.junction false [B.relation B.Le n (num 0); C.equal a empty]);
   (C.equal (S.at_expr s a i) empty,
    B.junction false [B.relation B.Le (len a) i; B.relation B.Lt i (num 0)]);
   (C.equal (S.power_expr s a n) (S.power_expr s a m), power_equality a n m);
   (C.equal (S.power_expr s a (num (-2))) (S.power_expr s a m),
    power_equality a (num (-2)) m)]

let negative_cases : list (expr & expr) =
  let s = integer_seq in let a = atom s "A" in let b = atom s "B" in
  let n = atom S.int_sort "n" in let m = atom S.int_sort "m" in
  let num = C.numeral in let len = C.length in let ext = T.extract in
  let empty = S.empty_expr s in
  let source = len (ext a (num 0) (num 5)) in
  let target = H.choose (B.relation B.Le (len a) (num 5)) (len a) (num 5) in
  let malformed name tag params =
    match source with
    | App f xs -> App { f with decl_name = name; interp = tag; int_params = params } xs
    | _ -> source in
  [(source, H.choose (B.relation B.Le (len a) (num 5)) (len a) (num 6));
   (len (ext a (num 1) (num 5)), target);
   (len (ext a (num 0) (num (-5))), target);
   (len (ext a (num 0) n), target);
   (C.equal (S.power_expr s a n) (S.power_expr s b m), power_equality a n m);
   (C.equal (ext a n m) empty,
    B.junction false [B.relation B.Le m (num 0); B.relation B.Le (len a) n]);
   (C.equal (S.at_expr s a n) empty,
    B.junction false [B.relation B.Le n (len a); B.relation B.Lt n (num 0)]);
   (malformed "str.len" (Some S.op_seq_length) [], target);
   (malformed "seq.len" None [], target);
   (malformed "seq.len" (Some S.op_seq_length) [1], target);
   (len (ext (Var 0 s) (num 0) (num 5)),
    H.choose (B.relation B.Le (len (Var 0 s)) (num 5)) (len (Var 0 s)) (num 5));
   (ext (ext a (num 3) (num 6)) (num 2)
      (C.subtract (len (ext a (num 3) (num 6))) (num 2)),
    ext a (C.sum [num 2; num 3]) (num 5))]

let cases = L.append (positive_cases string_seq)
              (L.append (positive_cases integer_seq) negative_cases)
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> B.check a b) (positive_cases string_seq));
  assert_norm (L.for_all (fun (a, b) -> B.check a b) (positive_cases integer_seq));
  assert_norm (L.for_all (fun (a, b) -> not (B.check a b)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  cases_length ();
  if (I.v index >= 10200 && I.v index < 10240) {
    let a, b = L.index cases (I.v index - 10200);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
