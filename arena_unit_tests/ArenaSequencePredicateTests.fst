module ArenaSequencePredicateTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module P = Z3.Seq.PredicateDispatch
module T = ArenaSequenceTests
module L = FStar.List.Tot

let cases (s:sort) : list (expr & expr) =
  let a = T.atom s "A" in let b = T.atom s "B" in let d = T.atom s "D" in
  let x = T.atom (S.element_sort s) "x" in
  let y = T.atom (S.element_sort s) "y" in
  let z = T.atom (S.element_sort s) "z" in
  let u = T.unit s x in let w = T.unit s y in let v = T.unit s z in
  let cat p q = T.cat s [p; q] in
  let eq = C.equal in let empty = S.empty_expr s in
  [(P.contains u a, P.either (eq a empty) (eq u a));
   (P.contains (cat a (cat b d)) (cat a b), C.truth true);
   (P.contains u (cat w v), P.either (eq (cat w v) empty) (eq u (cat w v)));
   (P.contains (cat u w) v, P.either (eq u v) (eq w v));
   (P.contains (cat a b) u, P.either (P.contains a u) (P.contains b u));
   (P.prefix (cat a b) (cat a d), P.prefix b d);
   (P.prefix (cat u a) (cat w b), P.both (eq u w) (P.prefix a b));
   (P.prefix (cat u a) (cat w (cat a b)), eq u w);
   (P.prefix (cat a b) a, eq b empty);
   (P.suffix (cat a b) (cat d b), P.suffix a d);
   (eq u w, eq x y);
   (P.contains u w, eq x y);
   (P.prefix (cat u a) (cat w a), eq x y);
   (eq x x, C.truth true);
   (eq u (cat w v), C.truth false);
   (eq (cat u w) empty, C.truth false)]

let controls : list (expr & expr) =
  let s = T.string_seq in let a = T.atom s "A" in
  let b = T.atom s "B" in let d = T.atom s "D" in
  let x = T.atom (S.element_sort s) "x" in
  let y = T.atom (S.element_sort s) "y" in
  let u = T.unit s x in let w = T.unit s y in
  let cat p q = T.cat s [p; q] in let yes = C.truth true in
  let f = S.decl C.op_prefix "str.prefixof" [s; s] bool_sort in
  let nested_sort = SortApp SeqSymbol [s] in
  [(P.contains (cat a (cat b d)) (cat a d), yes);
   (P.contains (cat a (cat b d)) (cat d b), yes);
   (P.contains u (cat a b), C.truth false);
   (P.contains (cat a b) u, P.contains a u);
   (P.prefix (cat a b) (cat d a), P.prefix b a);
   (P.suffix (cat a b) (cat d a), P.suffix a d);
   (P.prefix (cat u a) (cat w b), C.equal x y);
   (P.prefix (cat a b) a, yes);
   (C.equal u w, yes);
   (P.contains u w, yes);
   (P.prefix (cat u a) (cat w (cat b d)), C.equal x y);
   (P.contains u a, P.both (C.equal a (S.empty_expr s)) (C.equal u a));
   (App { f with interp = Some C.op_suffix } [cat a b; cat a d], P.prefix b d);
   (App { f with int_params = [1] } [cat a b; cat a d], P.prefix b d);
   (App { f with decl_name = "seq.prefixof" } [cat a b; cat a d], P.prefix b d);
   (App f [cat a b], P.prefix b d);
   (P.prefix (cat (Var 0 s) b) (cat (Var 0 s) d), P.prefix b d);
   (P.contains (cat a (cat b d)) (T.cat T.integer_seq [a; b]), yes);
   (C.equal (T.unit nested_sort a) (T.unit nested_sort b), C.equal a b);
   (P.suffix (cat a b) (cat d b), P.suffix d a)]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun p -> P.check (fst p) (snd p)) (cases T.string_seq))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun p -> P.check (fst p) (snd p)) (cases T.integer_seq))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun p -> not (P.check (fst p) (snd p))) controls)
