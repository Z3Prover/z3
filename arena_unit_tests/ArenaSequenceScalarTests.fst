module ArenaSequenceScalarTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = ArenaSequenceTests
module L = FStar.List.Tot

let cases (s:sort) : list (expr & expr) =
  let r = T.atom s "S" in let q = T.atom s "T" in
  let i = T.atom S.int_sort "i" in let n = T.atom S.int_sort "n" in
  let empty = S.empty_expr s in
  let u = T.unit s (T.atom (S.element_sort s) "x") in
  let len = C.length in let yes = C.truth true in
  let contains = C.predicate C.op_contains in
  let prefix = C.predicate C.op_prefix in let suffix = C.predicate C.op_suffix in
  let native_sum = App (S.decl 2 "+" [S.int_sort; S.int_sort] S.int_sort)
    [len r; len q] in
  let native_product = App (S.decl 17 "*" [S.int_sort; S.int_sort] S.int_sort)
    [C.numeral 7; len r] in
  [(len u, C.numeral 1);
   (len (T.cat s [r; q]), native_sum);
   (len (S.power_expr s r (C.numeral 7)), native_product);
   (len empty, C.numeral 0);
   (len (T.cat s []), C.sum []);
   (len (T.cat s [u]), C.sum [len u]);
   (len (S.power_expr s r (C.numeral 0)), S.multiply_expr (C.numeral 0) (len r));
   (contains r empty, yes); (contains r r, yes);
   (contains r (T.ext s r i n), yes);
   (contains empty r, C.equal r empty);
   (prefix empty r, yes); (prefix r r, yes); (prefix r empty, C.equal r empty);
   (suffix empty r, yes); (suffix r r, yes); (suffix r empty, C.equal r empty)]

let controls : list (expr & expr) =
  let s = T.string_seq in let r = T.atom s "S" in let q = T.atom s "T" in
  let empty = S.empty_expr s in let yes = C.truth true in
  let u = T.unit s (T.atom (S.element_sort s) "x") in
  let contains = C.predicate C.op_contains in
  let f = S.decl C.op_contains "str.contains" [s; s] bool_sort in
  [(C.length u, C.numeral 2); (C.length empty, C.numeral 1);
   (C.length (S.power_expr s r (C.numeral (-1))),
    S.multiply_expr (C.numeral (-1)) (C.length r));
   (C.length (T.cat s [r; q]), C.length r);
   (contains empty r, yes);
   (C.predicate C.op_prefix r empty, yes);
   (C.predicate C.op_suffix r empty, yes);
   (contains r q, yes); (C.predicate C.op_prefix r q, yes);
   (C.predicate C.op_suffix r q, yes);
   (App { f with decl_name = "seq.contains" } [r; empty], yes);
   (App f [r], yes);
   (App (S.decl S.op_seq_length "str.len" [s] bool_sort) [empty], C.numeral 0);
   (contains (Var 0 s) empty, yes);
   (App { f with interp = None } [r; empty], yes);
   (App { f with int_params = [0] } [r; empty], yes);
   (App { f with interp = Some C.op_prefix } [r; empty], yes);
   (contains r (S.empty_expr T.integer_seq), yes);
   (C.length (T.cat s [r; q]),
    App (S.decl 23 "+" [S.int_sort; S.int_sort] S.int_sort) [C.length r; C.length q]);
   (C.length (S.power_expr s r (C.numeral 7)),
    App (S.decl 24 "*" [S.int_sort; S.int_sort] S.int_sort) [C.numeral 7; C.length r])]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun p -> C.check (fst p) (snd p)) (cases T.string_seq))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun p -> C.check (fst p) (snd p)) (cases T.integer_seq))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun p -> not (C.check (fst p) (snd p))) controls)

let self_replacement_positive (s:sort) : list (expr & expr) =
  let a = T.atom s "S" in let b = T.atom s "T" in
  let replace x p r = App (S.decl S.op_seq_replace (S.seq_name s "str.replace" "seq.replace")
    [s; s; s] s) [x; p; r] in
  [(C.predicate C.op_prefix (replace a b a) b, C.predicate C.op_prefix a b);
   (C.predicate C.op_suffix (replace a b a) b, C.predicate C.op_suffix a b)]

let self_replacement_negative : list (expr & expr) =
  let s = T.string_seq in
  let a = T.atom s "S" in let b = T.atom s "T" in let c = T.atom s "U" in
  let replace x p r = App (S.decl S.op_seq_replace "str.replace" [s; s; s] s) [x; p; r] in
  let prefix = C.predicate C.op_prefix in let suffix = C.predicate C.op_suffix in
  [(prefix (replace a b c) b, prefix a b);
   (suffix (replace a b a) c, suffix a c);
   (prefix (replace a b a) b, suffix a b)]

let lemma_self_replacement () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> C.check e out) (self_replacement_positive T.string_seq));
  assert_norm (L.for_all (fun (e,out) -> C.check e out) (self_replacement_positive T.integer_seq));
  assert_norm (L.for_all (fun (e,out) -> not (C.check e out)) self_replacement_negative)
