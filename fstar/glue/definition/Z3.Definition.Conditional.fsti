module Z3.Definition.Conditional

open Z3.Ast.Syntax
module A = Z3.Array.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let conjunction (a b:expr) : expr = App (R.and_decl [a; b]) [a; b]
let disjunction (a b:expr) : expr = App (R.or_decl [a; b]) [a; b]

let directional (premise choice name:expr) : bool =
  D.scoped [] premise && D.scoped [] choice && D.scoped [] name &&
  (match A.ite_parts choice with
  | Some (c, t, u) ->
    get_sort name = get_sort t &&
    premise = conjunction
      (disjunction (R.mk_not_expr c) (R.mk_eq_expr name t))
      (disjunction c (R.mk_eq_expr name u))
  | None -> false)

let check (premise left right:expr) : bool =
  directional premise left right || directional premise right left

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (premise left right:expr)
  : Lemma (requires T.truth s bc model other premise /\ check premise left right)
          (ensures T.truth s bc model other (R.mk_eq_expr left right))

type ite_branch = {
  condition: expr;
  choice: expr;
  then_value: expr;
  else_value: expr;
  positive: bool;
  guard: expr;
  equation: expr;
  left: expr;
  right: expr;
}

let branch_equation (condition:expr) (positive:bool) (guard equation:expr)
  : option ite_branch =
  match A.equality_parts equation with
  | Some (left, right) ->
    let matches (choice other:expr) : option (expr & expr & expr) =
      match A.ite_parts choice with
      | Some (c, t, u) ->
        if c = condition && other = (if positive then t else u)
        then Some (c, t, u)
        else None
      | _ -> None
    in
    (match matches left right with
     | Some (c, t, u) ->
       Some { condition = c; choice = left; then_value = t; else_value = u;
              positive = positive; guard = guard; equation = equation;
              left = left; right = right }
     | None ->
       (match matches right left with
        | Some (c, t, u) ->
          Some { condition = c; choice = right; then_value = t; else_value = u;
                 positive = positive; guard = guard; equation = equation;
                 left = left; right = right }
        | None -> None))
  | None -> None

let branch_of (formula:expr) : option ite_branch =
  if not (D.scoped [] formula) then None
  else
    match formula with
    | App f [guard; equation] ->
      if f <> R.or_decl [guard; equation] then None
      else
        (match guard with
         | App n [condition] ->
           if n = R.not_decl then
             (match branch_equation condition true guard equation with
              | Some branch -> Some branch
              | None -> branch_equation guard false guard equation)
           else branch_equation guard false guard equation
         | _ -> branch_equation guard false guard equation)
    | _ -> None

let branch_choice_scoped (formula:expr) : bool =
  match branch_of formula with
  | Some branch -> D.scoped [] branch.choice
  | None -> false

let ite_definition_axiom (formula:expr) : bool =
  D.scoped [] formula &&
  (match formula with
   | App f [first; second] ->
     f = R.and_decl [first; second] &&
     branch_choice_scoped first && branch_choice_scoped second
   | _ -> false)

val lemma_ite_definition_axiom (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (formula:expr)
  : Lemma (requires ite_definition_axiom formula)
          (ensures T.truth s bc model other formula)
