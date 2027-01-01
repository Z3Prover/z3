module Z3.Arith.Integer.RewriteDivision

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module RM = Z3.Arith.Integer.RewriteModular
module RQ = Z3.Arith.Integer.RewriteQuotient
module PW = Z3.Arith.Integer.RewritePowerChoice
module RI = Z3.Arith.Integer.RewriteIndexed
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let negative_operand (e:expr) : option expr =
  match e with
  | App f [x] -> if I.classify f = I.Calculate A.Sub then Some x else None
  | _ -> AR.negated_operand e

let divisibility (a b:expr) : bool =
  match a, b with
  | App f [x], App g [App h [y; d]; zero] ->
    (match I.classify f with
     | I.Divisible k ->
       x = y && g = R.eq_decl A.int_s && h = DV.remainder_decl &&
       AR.int_numeral k d && AR.int_numeral 0 zero
     | _ -> false)
  | _ -> false

let signed_remainder (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; d] ->
     DV.classify f = DV.SignedRemainder &&
     (match A.numeral d with
      | Some (k, 1) ->
        k <> 0 &&
        (if k = 1 || k = -1 then AR.int_numeral 0 b
         else match A.numeral x with
         | Some (n, 1) -> AR.int_numeral (DV.signed_remainder_of n k) b
         | _ ->
           let remainder = App DV.remainder_decl [x; d] in
           if k > 0 then b = remainder else negative_operand b = Some remainder)
      | _ -> false)
   | _ -> false)

let remainder_lowering (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; d] ->
     DV.classify f = DV.SignedRemainder &&
     (let modulo = App DV.remainder_decl [x; d] in
      (AR.int_numeral 0 d && b = modulo) ||
      (match b with
       | App g [guard; yes; no] ->
         g = T.ite_decl A.int_s && yes = modulo && negative_operand no = Some modulo &&
         DV.sign_guard A.Ge d guard
       | _ -> false))
   | _ -> false)

let leaf (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; d] ->
     (match A.numeral d with
      | Some (k, 1) ->
        k <> 0 &&
        (match DV.classify f with
         | DV.Quotient ->
           (match A.numeral x with
            | Some (n, 1) -> AR.int_numeral (n / k) b
            | _ -> (k = 1 && AR.equivalent x b) ||
                   (k = -1 && AR.negated_operand b = Some x))
         | DV.Remainder ->
           if k = 1 || k = -1 then AR.int_numeral 0 b
           else (match A.numeral x with
            | Some (n, 1) -> AR.int_numeral (n % k) b
            | _ -> b = x &&
               (match x with
                | App g [_; inner] -> DV.classify g = DV.Remainder && A.numeral inner = Some (k, 1)
                | _ -> false))
         | _ -> false)
      | _ -> false)
   | _ -> false)

let conditional (guard yes no:expr) : expr =
  App (T.ite_decl A.int_s) [guard; yes; no]

let self_endpoint (f:func_decl) (x zero result:expr) : expr =
  conditional (R.mk_eq_expr x zero) (App f [zero; zero]) result

let idempotent_endpoint (x d zero:expr) : expr =
  conditional (R.mk_eq_expr d zero)
    (App DV.remainder_decl [App DV.remainder_decl [x; zero]; zero])
    (App DV.remainder_decl [x; d])

let guarded_self (a b:expr) : bool =
  match a, b with
  | App f [x; y], App _ [_; App _ [zero; _]; result] ->
    x = y && (DV.classify f = DV.Quotient || DV.classify f = DV.Remainder) &&
    AR.int_numeral 0 zero &&
    AR.int_numeral (if DV.classify f = DV.Quotient then 1 else 0) result &&
    b = self_endpoint f x zero result
  | _ -> false

let guarded_idempotent (a b:expr) : bool =
  match a, b with
  | App f [App g [x; d]; k], App _ [_; App _ [App _ [_; zero]; _]; _] ->
    f = DV.remainder_decl && g = f && k = d && AR.int_numeral 0 zero &&
    b = idempotent_endpoint x d zero
  | _ -> false

let upper_bound (a b:expr) : bool =
  b = R.true_expr &&
  (match A.comparison a with
   | Some (r, App f [_; d], bound) ->
     (r = A.Lt || r = A.Le) &&
     DV.classify f = DV.Remainder &&
     (match A.numeral d with
      | Some (k, 1) ->
        k <> 0 &&
        (match A.numeral bound with
         | Some (limit, 1) -> (if k > 0 then k else -k) <= (if r = A.Lt then limit else limit + 1)
         | _ -> false)
      | _ -> false)
   | _ -> false)

let check (a b:expr) : bool =
  get_sort a = get_sort b &&
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (divisibility a b || divisibility b a ||
   signed_remainder a b || signed_remainder b a ||
   remainder_lowering a b || remainder_lowering b a ||
   upper_bound a b || upper_bound b a || leaf a b || leaf b a ||
   guarded_self a b || guarded_self b a ||
   guarded_idempotent a b || guarded_idempotent b a || RM.check a b || RQ.check a b ||
   PW.check a b || RI.check a b)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
