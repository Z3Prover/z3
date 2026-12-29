module Z3.Arith.Integer.RewriteQuotient

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module R = Z3.Proof.Clause
module RM = Z3.Arith.Integer.RewriteModular
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let parts (e:expr) : option (expr & expr) =
  match e with
  | App f [n; d] -> if f = DV.quotient_decl then Some (n, d) else None
  | _ -> None

let sum_case (n d q tail:expr) : bool =
  match parts tail with
  | Some (r, e) -> d = e && AR.arithmetic_equivalent n (RM.witness_rhs r d q)
  | _ -> false

let shifted (a b:expr) : bool =
  match parts a, b with
  | Some (n, d), App f [x; y] ->
    I.classify f = I.Calculate A.Add &&
    (match A.numeral d with
     | Some (k, denominator) -> denominator = 1 && k <> 0 &&
       (sum_case n d x y || sum_case n d y x)
     | _ -> false)
  | _, _ -> false

let scale_factor (d e:expr) : option pos =
  match A.numeral d, A.numeral e with
  | Some (dv, dd), Some (ev, ed) ->
    if dd <> 1 || ed <> 1 || ev = 0 then None
    else
      let c = dv / ev in
      if c > 0 && dv = c * ev then Some c else None
  | _, _ -> None

let scaled (a b:expr) : bool =
  match parts a, parts b with
  | Some (n, d), Some (r, e) ->
    (match scale_factor d e with
     | Some c -> AR.arithmetic_equivalent n (RM.binary true (RM.literal c) r)
     | None -> false)
  | _, _ -> false

let guarded_test (reversed:bool) (d zero:expr) : expr =
  if reversed then R.mk_eq_expr zero d else R.mk_eq_expr d zero

let guarded_endpoint (reversed:bool) (n d q zero:expr) : expr =
  RM.choose (guarded_test reversed d zero) (App DV.quotient_decl [n; zero]) q

let factorization (n d q:expr) : bool =
  AR.arithmetic_equivalent n (RM.binary true d q) ||
  (match n with
   | App f [x; y] ->
     I.classify f = I.Calculate A.Mul &&
     ((AR.arithmetic_equivalent x d && AR.arithmetic_equivalent y q) ||
      (AR.arithmetic_equivalent y d && AR.arithmetic_equivalent x q))
   | _ -> false)

let guarded_case (reversed:bool) (a b:expr) : bool =
  match parts a, b with
  | Some (n, d), App _ [_; App _ [_; zero]; q] ->
    AR.int_numeral 0 zero && b = guarded_endpoint reversed n d q zero &&
    factorization n d q
  | _, _ -> false

let guarded (a b:expr) : bool = guarded_case false a b || guarded_case true a b

let expanded_endpoint (reversed:bool) (n d q zero one negative minus_one sign:expr) : expr =
  let branch = RM.choose sign (App DV.quotient_decl [q; one])
                              (App DV.quotient_decl [negative; minus_one]) in
  guarded_endpoint reversed n d (guarded_endpoint reversed zero d branch zero) zero

let expanded_case (reversed:bool) (a b:expr) : bool =
  match parts a, b with
  | Some (n, d),
    App _ [_; App _ [_; zero]; App _ [_; _; App _ [sign; App _ [q; one]; App _ [negative; minus_one]]]] ->
    AR.int_numeral 0 zero && AR.int_numeral 1 one &&
    AR.arithmetic_equivalent minus_one (RM.literal (-1)) &&
    AR.arithmetic_equivalent negative (RM.binary true (RM.literal (-1)) q) &&
    DV.sign_guard A.Ge d sign &&
    b = expanded_endpoint reversed n d q zero one negative minus_one sign &&
    factorization n d q
  | _, _ -> false

let expanded (a b:expr) : bool = expanded_case false a b || expanded_case true a b

let forward (a b:expr) : bool = shifted a b || scaled a b || guarded a b || expanded a b

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
