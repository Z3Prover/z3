module ArenaSequenceTraversalTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Seq.TraversalDispatch
module T = ArenaSequenceTests
module L = FStar.List.Tot

let cases (s:sort) : list (expr & expr) =
  let a = T.atom s "A" in let b = T.atom s "B" in
  let x = T.atom (S.element_sort s) "x" in
  let y = T.atom (S.element_sort s) "y" in
  let k = T.atom S.int_sort "k" in let n = T.atom S.int_sort "n" in
  let u = T.unit s x in let w = T.unit s y in
  let cat p q = T.cat s [p; q] in let num = C.numeral in
  let ext = R.extract in let at p i = S.at_expr s p i in
  let empty = S.empty_expr s in
  [(ext (cat a b) (C.length a) (num 3), ext b (num 0) (num 3));
   (ext (cat u a) (C.sum [num 1; C.length b]) n,
    ext a (C.sum [num 0; C.length b]) n);
   (ext (cat a b) (num 0) (C.sum [C.length a; C.length b]), cat a b);
   (ext (ext a k n) (num 0) (C.length a), ext a k n);
   (ext (ext a k n) (num 0) n, ext a k n);
   (ext (cat u w) (num 1) (num 7), w);
   (ext (cat u w) (num 2) n, empty);
   (ext (cat u a) (num 2) (num 3), ext a (num 1) (num 3));
   (at (cat a b) (C.length a), at b (num 0));
   (at (cat u a) (C.sum [num 1; C.length b]),
    at a (C.sum [num 0; C.length b]));
   (at (cat a (cat u b)) (C.length a), u);
   (at (cat a b) (C.sum [C.length a; C.length b]), empty);
   (ext (cat a b) (C.length a) (num (-1)), empty);
   (ext (ext a k (num (-2))) (num 0) (num (-2)), empty)]

let controls : list (expr & expr) =
  let s = T.integer_seq in let a = T.atom s "A" in let b = T.atom s "B" in
  let x = T.atom S.int_sort "x" in let n = T.atom S.int_sort "n" in
  let u = T.unit s x in let num = C.numeral in
  let cat p q = T.cat s [p; q] in let ext = R.extract in
  let at p i = S.at_expr s p i in let empty = S.empty_expr s in
  let source = ext (cat a b) (C.length a) (num 3) in
  let target = ext b (num 0) (num 3) in
  let malformed name tag params =
    match source with
    | App f xs -> App { f with decl_name = name; interp = tag; int_params = params } xs
    | _ -> source in
  [(source, ext a (num 0) (num 3));
   (source, ext b (num 1) (num 3));
   (source, ext b (num 0) (num 4));
   (ext (cat a b) (C.sum [C.length a; num (-1)]) n, ext b (num (-1)) n);
   (ext (cat a b) (C.sum [C.length a; x]) n, ext b x n);
   (ext (cat u a) (num 0) n, ext a (num (-1)) n);
   (ext (cat a b) (num 0) (C.length a), cat a b);
   (ext (ext a x n) (num 0) (C.length b), ext a x n);
   (ext (ext a x n) (num 0) x, ext a x n);
   (ext (cat u a) (num 2) n, ext a (num 0) n);
   (at (cat a b) (C.length b), at b (num 0));
   (at (cat a b) (C.length a), empty);
   (at (cat a (cat u b)) (C.length a), a);
   (at (cat u a) (C.sum [num 1; num (-1)]), at a (num (-1)));
   (malformed "str.substr" (Some S.op_seq_extract) [], target);
   (malformed "seq.extract" (Some S.op_seq_at) [], target);
   (malformed "seq.extract" (Some S.op_seq_extract) [1], target);
   (ext (cat (Var 0 s) b) (C.length (Var 0 s)) (num 3), target);
   (source, S.empty_expr T.string_seq);
   (App (S.decl S.op_seq_extract "seq.extract" [s; S.int_sort] s)
     [cat a b; C.length a], target)]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun p -> R.check (fst p) (snd p)) (cases T.string_seq))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun p -> R.check (fst p) (snd p)) (cases T.integer_seq))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun p -> not (R.check (fst p) (snd p))) controls)
