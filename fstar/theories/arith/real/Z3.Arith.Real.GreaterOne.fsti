module Z3.Arith.Real.GreaterOne

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module R = Z3.Proof.Clause
module RP = Z3.Arith.Real.Product
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value
module RL = Z3.Arith.Real.Semantics

let one : expr = App (RL.real_numeral_decl 1 1) []
let above_one (e:expr) : expr = App RL.real_gt_decl [e; one]

let product (s:S.checked_schema) (facts:list expr) (p:expr) : bool =
  match p with
  | App f [x; y] ->
    RL.classify f = RL.Calculate A.Mul && D.scoped [] p &&
    LIN.refutes s facts (above_one x) && LIN.refutes s facts (above_one y) &&
    LIN.refutes s (above_one p :: facts) R.false_expr
  | _ -> false

let rec candidate (s:S.checked_schema) (facts:list expr) (fuel:nat) (rest:list expr)
  : Tot (p:option expr{Some? p ==> product s facts (Some?.v p)}) (decreases fuel) =
  if fuel = 0 then None
  else match rest with
  | [] -> None
  | p :: tail -> if product s facts p then Some p else candidate s facts (fuel - 1) tail

let witness (s:S.checked_schema) (facts:list expr) : option expr =
  candidate s facts 32 (L.concatMap (RP.products 16) facts)

let check (s:S.checked_schema) (facts:list expr) : bool =
  RL.real_primitive s && L.length facts <= 30 &&
  Some? (arguments_budget 4096 facts) && Some? (witness s facts)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
  (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
  (reals:RL.carrier base) (facts:list expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ T.truths s bc model other facts /\
                    check s facts)
          (ensures False)
