module Z3.Proof.DistinctRewriteTests

open Z3.Ast.Syntax
module A = Z3.Proof.Distinct
module C = Z3.Proof.DistinctRewrite
module R = Z3.Proof.Clause
module L = FStar.List.Tot

let int_sort = SortApp IntSymbol []
let term (s:sort) (name:string) : expr =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let number (n:int) : expr =
  App { decl_name = "numeral"; domain = []; range = int_sort;
        interp = Some 22; int_params = [n; 1] } []
let x = term int_sort "distinct.x"
let y = term int_sort "distinct.y"
let z = term int_sort "distinct.z"
let duplicate = A.mk_distinct_expr int_sort [x; y; x]
let triple = A.mk_distinct_expr int_sort [x; y; z]
let literals = A.mk_distinct_expr int_sort [number 1; number 2; number 3]
let modified (f:func_decl -> func_decl) : expr =
  match duplicate with App d args -> App (f d) args | _ -> duplicate
let carrier_sort = BaseSort "distinct.opaque"
let singleton = A.mk_distinct_expr carrier_sort [term carrier_sort "singleton"]
let rec repeated (n:nat) : Tot (list expr) (decreases n) =
  if n = 0 then [] else x :: repeated (n - 1)

let cases : list (expr & expr) = [
  (duplicate, R.false_expr);
  (R.false_expr, duplicate);
  (triple, R.false_expr);
  (literals, R.true_expr);
  (A.mk_distinct_expr int_sort [number (-1); number 0; number (-1)], R.false_expr);
  (literals, R.false_expr);
  (triple, A.expanded [x; y; z]);
  (A.expanded [x; y; z], triple);
  (triple, A.expanded [x; y; x]);
  (modified (fun d -> { d with decl_name = "distinct.lookalike" }), R.false_expr);
  (modified (fun d -> { d with interp = None }), R.false_expr);
  (modified (fun d -> { d with int_params = [1] }), R.false_expr);
  (A.mk_distinct_expr int_sort (repeated 16), R.false_expr);
  (A.mk_distinct_expr int_sort (repeated 17), R.false_expr);
  (singleton, R.true_expr);
  (singleton, R.false_expr);
  (A.mk_distinct_expr int_sort [number 1; number 2], R.true_expr);
  (A.mk_distinct_expr int_sort
    [number 1; App { decl_name = "numeral"; domain = []; range = int_sort;
                    interp = Some 22; int_params = [2; 0] } []], R.true_expr)
]

let expected : list bool = [
  true; true; false; true; true; false; true; true; false;
  false; false; false; true; false; true; false; true; false
]

let rec checks (pairs:list (expr & expr)) (results:list bool)
  : Tot bool (decreases pairs) =
  match pairs, results with
  | [], [] -> true
  | (a, b) :: rest, v :: tail -> C.check a b = v && checks rest tail
  | _, _ -> false

let lemma_cases () : Lemma True = assert_norm (checks cases expected)
let cases_length () : Lemma (L.length cases == 18) = assert_norm (L.length cases == 18)
