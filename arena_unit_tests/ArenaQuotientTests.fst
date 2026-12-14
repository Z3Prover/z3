module ArenaQuotientTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Checker
module D = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot
module S = Z3.Datatype.Signature
module U = Z3.Proof.Syntax

let schema : S.checked_schema =
  let s = { S.sorts = []; cases = [] } in
  assert_norm (S.valid s); s

let atom (name:string) : expr =
  App { decl_name = name; domain = []; range = A.int_s; interp = None; int_params = [] } []
let num (n:int) : expr =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some op_num_rational; int_params = [n; 1] } []
let binary (product:bool) (x y:expr) : expr =
  App { decl_name = (if product then "*" else "+"); domain = [A.int_s; A.int_s];
        range = A.int_s; int_params = [];
        interp = Some (if product then op_arith_mul else op_arith_add) } [x; y]
let quotient (x d:expr) : expr = App D.quotient_decl [x; d]

let checked (a b:expr) : bool =
  match C.check_node schema [] { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] } with
  | Some (_, 0) -> true
  | _ -> false

let pair (index:nat) : expr & expr =
  let x, y = atom "x", atom "y" in
  let plus = binary false in
  let times = binary true in
  let d = num (if index = 2 || index = 7 then -3 else 3) in
  let source = quotient (plus (times (num 6) x) y) d in
  let reduced = quotient y d in
  let factor = times (num (if index = 2 then -2 else 2)) x in
  match index with
  | 0 -> quotient (plus x (num 7)) d, plus (num 2) (quotient (plus x (num 1)) d)
  | 1 | 2 -> source, plus factor reduced
  | 3 -> quotient (times (num 6) x) (num 9), quotient (times (num 2) x) d
  | 4 -> quotient (plus (times (num 6) x) (num 12)) (num 9),
         quotient (plus (times (num 2) x) (num 4)) d
  | 5 -> source, plus reduced factor
  | 6 -> quotient (plus x (num 7)) (num (-3)),
         plus (num (-2)) (quotient (plus x (num 1)) (num (-3)))
  | 7 -> quotient (times (num 6) x) (num (-9)), quotient (times (num 2) x) d
  | 8 -> quotient (plus x (num 1)) (num 0), plus (num 2) (quotient (plus x (num 1)) (num 0))
  | 9 -> source, plus (times (num 3) x) reduced
  | 10 -> source, plus factor (quotient y (num 5))
  | 11 -> quotient (times (num 6) x) (num 9), quotient (times (num 3) x) d
  | 12 -> quotient (times (num 6) x) (num 9), quotient (times (num 2) x) (num 2)
  | 13 -> quotient (times (num 0) x) (num 0), quotient x (num 0)
  | 14 -> App { D.quotient_decl with interp = None } [plus (times (num 6) x) y; d],
          plus factor reduced
  | _ -> source, App { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
                      interp = Some op_arith_add; int_params = [1] } [factor; reduced]

let lemma_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = pair index in checked a b)
    [0; 1; 2; 3; 4; 5; 6; 7]);
  assert_norm (L.for_all (fun index -> let a, b = pair index in not (checked a b))
    [8; 9; 10; 11; 12; 13; 14; 15])
