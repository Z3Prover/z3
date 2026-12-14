module ArenaSequenceAlgebraTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module L = FStar.List.Tot

let string_seq = SortApp SeqSymbol [SortApp CharSymbol []]
let integer_seq = SortApp SeqSymbol [SortApp IntSymbol []]
let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let num (n:int) = App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params = [n; 1] } []
let cat (s:sort) (xs:list expr) =
  App (S.decl S.op_seq_concat (S.seq_name s "str.++" "seq.++") (L.map get_sort xs) s) xs
let replace (s:sort) (x p r:expr) =
  App (S.decl S.op_seq_replace (S.seq_name s "str.replace" "seq.replace") [s; s; s] s) [x; p; r]
let unit (s:sort) =
  App (S.decl op_seq_unit "seq.unit" [S.element_sort s] s) [atom (S.element_sort s) "x"]

let cases (s:sort) : list (expr & expr) =
  let x = atom s "S" in let y = atom s "T" in let z = atom s "U" in
  let n = S.empty_expr s in let k = atom S.int_sort "k" in
  let power = S.power_expr s in let rep = replace s in
  [(cat s [cat s [x; y]; z], cat s [x; cat s [y; z]]);
   (cat s [n; cat s [x; n; cat s [y; z]]], cat s [x; y; z]);
   (power n k, n); (power x (num (-2)), n); (power x (num 0), n);
   (power x (num 1), x);
   (power (power x (num 3)) (num 4), power x (S.multiply_expr (num 3) (num 4)));
   (power x (num 2), cat s [x; x]);
   (power x (num 3), cat s [x; x; x]);
   (rep x y y, x); (rep x x y, y); (rep x n y, cat s [y; x]);
   (rep n y n, n); (rep n (unit s) y, n)]

let controls : list (expr & expr) =
  let s = integer_seq in let x = atom s "S" in let y = atom s "T" in
  let z = atom s "U" in let n = S.empty_expr s in
  let power = S.power_expr s in let rep = replace s in
  let bad_power = S.decl S.op_seq_power "seq.power" [s; S.int_sort] s in
  let bad_replace = S.decl S.op_seq_replace "seq.replace" [s; s; s] s in
  let malformed = App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params = [0; 2] } [] in
  [(cat s [x; y], cat s [y; x]); (cat s [x; y], x);
   (power x (num 2), x); (power x (num (-1)), x);
   (power (power x (num 3)) (num 4), power x (S.multiply_expr (num 3) (num 5)));
   (power x (num 129), cat s (S.repeat_expr x 129));
   (power x (num 1208925819614629174706176), cat s [x; x]);
   (power x malformed, n);
   (App { bad_power with interp = None } [x; num 1], x);
   (App { bad_power with int_params = [1] } [x; num 1], x);
   (rep x y z, x); (rep x n y, cat s [x; y]); (rep n x y, n);
   (App { bad_replace with interp = None } [x; y; y], x);
   (App { bad_replace with int_params = [1] } [x; y; y], x);
   (rep x y y, atom string_seq "S")]

let lemma_string () : Lemma True =
  assert_norm (L.for_all (fun p -> S.check (fst p) (snd p)) (cases string_seq))
let lemma_integer () : Lemma True =
  assert_norm (L.for_all (fun p -> S.check (fst p) (snd p)) (cases integer_seq))
let lemma_controls () : Lemma True =
  assert_norm (L.for_all (fun p -> not (S.check (fst p) (snd p))) controls)

let rec at (index:nat) (xs:list (expr & expr)) : Tot (expr & expr) (decreases xs) =
  match xs with
  | [] -> (atom integer_seq "S", S.empty_expr integer_seq)
  | x :: rest -> if index = 0 then x else at (index - 1) rest
