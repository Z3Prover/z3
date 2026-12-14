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

let guarded_pair (index:nat) : expr & expr =
  let x, y, z = atom "x", atom "y", atom "z" in
  let plus = binary false in
  let times = binary true in
  let equal a b =
    App { decl_name = "="; domain = [A.int_s; A.int_s]; range = bool_sort;
          interp = Some op_eq; int_params = [] } [a; b] in
  let ite = { decl_name = "if"; domain = [bool_sort; A.int_s; A.int_s]; range = A.int_s;
              interp = Some op_ite; int_params = [] } in
  let choose c a b = App ite [c; a; b] in
  let n, d, q =
    if index = 1 then plus (times (num 2) x) (times (num 2) y), num 2, plus x y
    else if index = 2 then times (plus x y) z, plus x y, z
    else if index = 3 then times x y, y, x
    else times x y, x, y in
  let source = quotient n d in
  let guard = equal d (num 0) in
  let zero_branch = quotient n (num 0) in
  let target = choose guard zero_branch q in
  match index with
  | 0 | 1 | 2 | 3 -> source, target
  | 4 -> source, choose guard zero_branch (plus q (num 1))
  | 5 -> source, q
  | 6 -> source, choose guard (num 0) q
  | 7 -> source, choose guard (quotient y (num 0)) q
  | 8 -> source, choose (equal z (num 0)) zero_branch q
  | 9 -> App { D.quotient_decl with interp = None } [n; d], target
  | 10 -> source, App { ite with int_params = [1] } [guard; zero_branch; q]
  | 11 -> source, choose (equal d (num 1)) (quotient n (num 1)) q
  | 13 -> source, choose (equal (num 0) d) zero_branch q
  | 14 -> source, choose (equal (num 0) z) zero_branch q
  | _ -> quotient (times (num (-6)) x) (num (-9)), quotient (times (num 2) x) (num 3)

let lemma_guarded_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = guarded_pair index in checked a b) [0; 1; 2; 3; 13]);
  assert_norm (L.for_all (fun index -> let a, b = guarded_pair index in not (checked a b))
    [4; 5; 6; 7; 8; 9; 10; 11; 12; 14])

let expanded_pair (index:nat) : expr & expr =
  let x, y, z = atom "x", atom "y", atom "z" in
  let times = binary true in
  let q = if index = 1 then binary false y z else y in
  let d = if index = 1 then binary false x z else x in
  let n = if index = 3 then times q d else times d q in
  let zero, one = num 0, num 1 in
  let equal a b =
    App { decl_name = "="; domain = [A.int_s; A.int_s]; range = bool_sort;
          interp = Some op_eq; int_params = [] } [a; b] in
  let ite = { decl_name = "if"; domain = [bool_sort; A.int_s; A.int_s]; range = A.int_s;
              interp = Some op_ite; int_params = [] } in
  let choose c a b = App ite [c; a; b] in
  let negate a =
    App { decl_name = "-"; domain = [A.int_s]; range = A.int_s;
          interp = Some op_arith_sub; int_params = [] } [a] in
  let guard = if index = 2 then equal d zero else equal zero d in
  let sign =
    App { decl_name = ">="; domain = [A.int_s; A.int_s]; range = bool_sort;
          interp = Some op_arith_ge; int_params = [] } [d; zero] in
  let negative = if index = 4 then times (num (-1)) q else negate q in
  let minus_one = if index = 4 then num (-1) else negate one in
  let positive_quotient = quotient q (if index = 6 then num 2 else one) in
  let negative_quotient =
    quotient (if index = 8 then q else negative) (if index = 7 then one else minus_one) in
  let branch = choose sign positive_quotient negative_quotient in
  let inner_guard = if index = 5 then equal zero z else guard in
  let inner =
    App (if index = 11 then { ite with int_params = [1] } else ite)
      [inner_guard; quotient zero zero; branch] in
  let yes = if index = 10 then zero else quotient (if index = 9 then q else n) zero in
  quotient n d, choose guard yes inner

let lemma_expanded_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = expanded_pair index in checked a b) [0; 1; 2; 3; 4]);
  assert_norm (L.for_all (fun index -> let a, b = expanded_pair index in not (checked a b))
    [5; 6; 7; 8; 9; 10; 11])
