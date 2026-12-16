module Z3.Arith.Integer.IndexedBitwiseTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module W = Z3.Arith.Integer.IndexedBitwise
let int_sort = W.int_sort

let integer (n:int) : expr =
  App { decl_name = "Int"; domain = []; range = int_sort;
        interp = Some 22; int_params = [n; 1] } []
let x = App { decl_name = "indexed.x"; domain = []; range = int_sort;
              interp = None; int_params = [] } []
let application (w:int) (op:int) (a b:expr) : expr =
  App { decl_name = W.name op; domain = [int_sort; int_sort]; range = int_sort;
        interp = Some op; int_params = [w] } [a; b]
let cases : list (expr & expr) = [
  (application 8 41 (integer 259) (integer 5), integer 1);
  (application 8 41 x (integer 0), integer 0);
  (application 8 42 (integer 3) (integer 2), integer 12);
  (application 8 42 (integer 0) x, integer 0);
  (application 8 43 (integer 16) (integer 2), integer 4);
  (application 8 44 (integer 254) (integer 1), integer 255);
  (application 8 44 (integer 0) x, integer 0);
  (application 8 42 (integer 1) (integer 8), integer 0);
  (application 8 43 (integer 256) (integer 0), integer 0);
  (application 8 42 (integer 3) (integer 2), integer 11);
  (application 0 41 x (integer 0), integer 0);
  (application 65 41 x (integer 0), integer 0);
  (application 8 43 x (integer 0), x);
  (App { decl_name = "band"; domain = [int_sort; int_sort]; range = int_sort;
         interp = None; int_params = [8] } [x; integer 0], integer 0);
]
let cases_length () : Lemma (FStar.List.Tot.length cases == 14) =
  assert_norm (FStar.List.Tot.length cases == 14)
let test_cases () : Lemma (
  FStar.List.Tot.mapi (fun _ (a,b) -> W.check a b) cases ==
  FStar.List.Tot.mapi (fun i _ -> i < 9) cases) = assert_norm (
  FStar.List.Tot.mapi (fun _ (a,b) -> W.check a b) cases ==
  FStar.List.Tot.mapi (fun i _ -> i < 9) cases)
let witness () : Lemma (W.model W.evaluate) = W.lemma_model ()

module IX = Z3.Arith.Integer.Indexed

let test_typed_indexed_values () : Lemma (
  IX.value 0 IX.BitAnd (-1) 3 == 0 /\
  IX.value 0 IX.ShiftLeft 3 1 == 0 /\
  IX.value 0 IX.LogicalRight 3 1 == 0 /\
  IX.value 0 IX.ArithmeticRight (-1) 1 == 0 /\
  IX.value 8 IX.BitAnd (-1) 3 == 3 /\
  IX.value 8 IX.ShiftLeft (-1) 1 == 254 /\
  IX.value 8 IX.LogicalRight (-2) 1 == 127 /\
  IX.value 8 IX.ArithmeticRight (-2) 1 == 255 /\
  IX.value 8 IX.ArithmeticRight (-2) 8 == 255 /\
  IX.value 8 IX.ShiftLeft 3 256 == 3) =
  assert (
    IX.value 0 IX.BitAnd (-1) 3 == 0 /\
    IX.value 0 IX.ShiftLeft 3 1 == 0 /\
    IX.value 0 IX.LogicalRight 3 1 == 0 /\
    IX.value 0 IX.ArithmeticRight (-1) 1 == 0 /\
    IX.value 8 IX.BitAnd (-1) 3 == 3 /\
    IX.value 8 IX.ShiftLeft (-1) 1 == 254 /\
    IX.value 8 IX.LogicalRight (-2) 1 == 127 /\
    IX.value 8 IX.ArithmeticRight (-2) 1 == 255 /\
    IX.value 8 IX.ArithmeticRight (-2) 8 == 255 /\
    IX.value 8 IX.ShiftLeft 3 256 == 3) by
    (FStar.Tactics.V2.norm [nbe; delta; iota; zeta; primops]; FStar.Tactics.V2.trivial ())
