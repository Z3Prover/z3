module Z3.Arith.Integer.RewriteDivision

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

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

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (leaf a b || leaf b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
