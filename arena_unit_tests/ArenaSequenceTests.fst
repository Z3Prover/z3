module ArenaSequenceTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module L = FStar.List.Tot
module C = Z3.Proof.Clause
module Replay = ArenaReplay

let string_seq = SortApp SeqSymbol [SortApp CharSymbol []]
let integer_seq = SortApp SeqSymbol [SortApp IntSymbol []]
let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let num (n:int) = App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params = [n; 1] } []
let neg (e:expr) = App (S.decl op_arith_sub "-" [S.int_sort] S.int_sort) [e]
let cat (s:sort) (xs:list expr) =
  App (S.decl S.op_seq_concat (S.seq_name s "str.++" "seq.++") (L.map get_sort xs) s) xs
let unit (s:sort) (x:expr) = App (S.decl op_seq_unit "seq.unit" [S.element_sort s] s) [x]
let len (s:sort) (x:expr) =
  App (S.decl S.op_seq_length (S.seq_name s "str.len" "seq.len") [s] S.int_sort) [x]
let ext (s:sort) (x i n:expr) =
  App (S.decl S.op_seq_extract (S.seq_name s "str.substr" "seq.extract")
       [s; S.int_sort; S.int_sort] s) [x; i; n]

let cases (s:sort) : list (expr & expr) =
  let r = atom s "S" in let n = S.empty_expr s in
  let i = atom S.int_sort "i" in let k = atom S.int_sort "k" in
  let u = unit s (atom (S.element_sort s) "x") in
  let at = S.at_expr s in let ex = ext s in
  let wide = num 1208925819614629174706176 in
  [(cat s [r], r); (cat s [n; r], r); (cat s [r; n], r);
   (cat s [n; r; n], r); (cat s [n; n], n);
   (ex n i k, n); (ex r (num (-1)) (num 4), n);
   (ex r (num 1) (num 0), n); (ex r i (num (-2)), n);
   (ex r (num 0) (len s r), r); (ex u (num 0) (num 3), u);
   (ex u (num 1) (num 3), n); (at n i, n); (at n (len s r), n);
   (at r (num (-1)), n); (at u (num 0), u); (at u (num 1), n);
   (ex r i (num 1), at r i); (at (at r i) (num 0), at r i);
   (at (at r i) (num 1), n); (ex r (neg (num 1)) (num 4), n);
   (ex r (num 0) (neg (num 0)), n); (at u wide, n);
   (ex u (num 0) wide, u); (cat s [n; r; n; r; n], cat s [r; r])]

let controls : list (expr & expr) =
  let s = string_seq in let r = atom s "S" in let q = atom s "T" in
  let i = atom S.int_sort "i" in let n = S.empty_expr s in
  let u = unit s (atom (S.element_sort s) "x") in
  let at = S.at_expr s in let ex = ext s in
  let f = S.decl S.op_seq_extract "str.substr" [s; S.int_sort; S.int_sort] s in
  let bad = App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params = [-1; 2] } [] in
  [(ex r i (num 2), r); (ex r (num 0) (num 3), r);
   (ex u (num (-1)) (num 3), u); (at u (num 1), u);
   (at r (num 0), r); (at (at r i) (num 0), n);
   (cat s [r; q], r); (ex r (num 0) (len s r), atom integer_seq "A");
   (App { f with interp = None } [u; num 0; num 3], u);
   (App { f with int_params = [1] } [u; num 0; num 3], u);
   (App { f with interp = Some S.op_seq_at } [u; num 0; num 3], u);
   (ex r bad (num 3), n)]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun p -> S.check (fst p) (snd p)) (cases string_seq))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun p -> S.check (fst p) (snd p)) (cases integer_seq))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun p -> not (S.check (fst p) (snd p))) controls)

let equality_controls : list (expr & expr) =
  L.map (fun s ->
    let a = atom s "A" in let n = S.empty_expr s in
    (C.mk_eq_expr a n, C.mk_eq_expr n a)) [string_seq; integer_seq]

let lemma_equality_context () : Lemma True =
  assert_norm (L.for_all
    (fun p -> Replay.leaf_pending (fst p) (snd p) = 0) equality_controls)

let rec at (index:nat) (xs:list (expr & expr)) : Tot (expr & expr) (decreases xs) =
  match xs with
  | [] -> (atom string_seq "S", S.empty_expr string_seq)
  | x :: rest -> if index = 0 then x else at (index - 1) rest
