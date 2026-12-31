module Z3.Arith.Integer.RewritePowerChoice

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module I = Z3.Arith.Integer.Semantics
module DV = Z3.Arith.Integer.DivisionSoundness
module T = Z3.Semantics.Core
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module D = Z3.Ast.Scope

let equality_numeral (x:expr) (n:int) (guard:expr) : bool =
  match A.comparison guard with
  | Some (A.Eq, y, value) -> y = x && AR.int_numeral n value
  | _ -> false

let zero_result (y result:expr) : bool =
  match result with
  | App f [guard; yes; no] ->
    f = T.ite_decl A.int_s && equality_numeral y 0 guard &&
    AR.int_numeral 1 yes && AR.int_numeral 0 no
  | _ -> false

let negative_result (x:expr) (n:int) (result:expr) : bool =
  n < 0 &&
  (match result with
   | App f [guard; yes; App g [unit_guard; unit_yes; zero]] ->
     f = T.ite_decl A.int_s && g = T.ite_decl A.int_s &&
     equality_numeral x 1 guard && AR.int_numeral 1 yes &&
     equality_numeral x (-1) unit_guard &&
     AR.int_numeral (if n % 2 = 0 then 1 else -1) unit_yes &&
     AR.int_numeral 0 zero
   | _ -> false)

let parity_guard (y guard:expr) : bool =
  match A.comparison guard with
  | Some (A.Eq, App f [x; two], zero) ->
    DV.classify f = DV.Remainder && x = y &&
    AR.int_numeral 2 two && AR.int_numeral 0 zero
  | _ -> false

let minus_one_result (y result:expr) : bool =
  match result with
  | App f [guard; yes; no] ->
    f = T.ite_decl A.int_s && parity_guard y guard &&
    AR.int_numeral 1 yes && AR.int_numeral (-1) no
  | _ -> false

let negative_case (x y result:expr) : bool =
  match A.numeral y with
  | Some (n, d) -> d = 1 && negative_result x n result
  | _ -> false

[@@"opaque_to_smt"]
let conditional_result (x y result:expr) : bool =
  negative_case x y result ||
  (AR.int_numeral 0 x && zero_result y result) ||
  (AR.int_numeral (-1) x && minus_one_result y result)

[@@"opaque_to_smt"]
let leaf (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; y] -> I.classify f = I.Power && conditional_result x y b
   | _ -> false)

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (leaf a b || leaf b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\
                    D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
