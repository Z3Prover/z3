module Z3.PseudoBoolean.RationalTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module P = Z3.PseudoBoolean.ExhaustiveDispatch
module R = Z3.Proof.Clause
module L = FStar.List.Tot

let variable (name:string) : expr =
  App { decl_name = name; domain = []; range = bool_sort;
        interp = None; int_params = [] } []
let args = [variable "p"; variable "q"; variable "c"]
let application (tag:nat) (name:string) (params:list int) (actuals:list expr) : expr =
  App { decl_name = name; domain = L.map get_sort actuals; range = bool_sort;
        interp = Some tag; int_params = params } actuals
let fractional (params:list int) = application 520 "pbge.rational" params args
let integral (params:list int) = application 500 "pbge" params args
let source = fractional [3; 2; 1; 2; 1; 1; 1; 1]
let target = integral [3; 1; 2; 2]
let cases : list (expr & expr) = [
  (source, target);
  (target, source);
  (application 521 "pble.rational" [3; 2; 1; 2; 1; 1; 1; 1] args,
   application 501 "pble" [3; 1; 2; 2] args);
  (application 522 "pbeq.rational" [3; 2; 1; 2; 1; 1; 1; 1] args,
   application 502 "pbeq" [3; 1; 2; 2] args);
  (fractional [1; 2; 1; 2; -1; 2; 1; 1], integral [1; 1; -1; 2]);
  (fractional [2; 3; 1; 3; 1; 3; 1; 1], integral [2; 1; 1; 3]);
  (source, integral [4; 1; 2; 2]);
  (fractional [3; 0; 1; 2; 1; 1; 1; 1], target);
  (fractional [3; -2; 1; 2; 1; 1; 1; 1], target);
  (fractional [3; 2; 1; 2; 1; 1; 1], target);
  (application 520 "pbge.lookalike" [3; 2; 1; 2; 1; 1; 1; 1] args, target);
  (App { decl_name = "pbge.rational"; domain = L.map get_sort args;
         range = bool_sort; interp = None; int_params = [3; 2; 1; 2; 1; 1; 1; 1] }
       args, target);
  (source, integral [3; 1; 3; 2]);
  (fractional [3; 129; 1; 2; 1; 1; 1; 1], target);
  (application 520 "pbge.rational" [3; 2] [], R.false_expr);
  (fractional [0; 2; 0; 2; 0; 1; 0; 1], R.true_expr)
]
let expected : list bool = [
  true; true; true; true; true; true;
  false; false; false; false; false; false; false; false;
  true; true
]
let rec checks (pairs:list (expr & expr)) (results:list bool)
  : Tot bool (decreases pairs) =
  match pairs, results with
  | [], [] -> true
  | (a, b) :: rest, v :: tail -> P.check a b = v && checks rest tail
  | _, _ -> false
let lemma_cases () : Lemma True = assert_norm (checks cases expected)
let cases_length () : Lemma (L.length cases == 16) = assert_norm (L.length cases == 16)

let lemma_native_scaling (env:P.assignment)
  : Lemma (P.evaluate env source == P.evaluate env target) =
  assert_norm (P.check source target);
  P.lemma_check source target env
