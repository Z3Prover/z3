module Z3.Arith.Real.Order

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

(* The Real equality/order atoms of the producer's arith_eq_adapter clauses
   (Z3.Proof.Checker.real_order): the Real mirror of the Int atoms of
   Z3.Proof.Checker (offset, implied_by_equation, bound over a pair (x, y)).
   A separate module on top of Z3.Arith.Real.Linear, so that the checks that
   only decide Real equations (Z3.Arith.Real.Linear.real_equivalent, read by
   Z3.Quantifier.NnfReplay) do not carry them. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module E = Z3.Arith.Polynomial
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module RL = Z3.Arith.Real.Semantics
module LIN = Z3.Arith.Real.Linear

(* ---------------------------------------------------------------------- *)
(* Real equality/order atoms over a pair (x, y)                             *)
(* ---------------------------------------------------------------------- *)

(* The Real mirror of the Int atoms of the producer's arith_eq_adapter
   clauses (Z3.Proof.Checker.order_clause): x and y are any Real terms (an
   opaque application, a nonlinear product, a quotient, a to_real, a sum),
   read only as their typed scalar values in the one Sorted interpretation
   and matched by expression identity, never linearized. Operators are the
   canonical Real ones, classified by their full declaration (RL.classify:
   interpretation tag, domain, range, numeral parameters), never by name. *)

(* The canonical Real numeral n (that is n/1). *)
let real_numeral (n:int) (e:expr) : bool =
  match e with App k [] -> RL.classify k = RL.Numeral n 1 | _ -> false

val lemma_numeric_at_real (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires get_sort e == A.real_s)
          (ensures RL.numeric_at s bc model other reals scope rho e ==
                   RL.real_at s bc model other reals scope rho e)

val lemma_real_numeral_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (scope:list sort)
                             (rho:V.environment base (S.signature s) scope) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_numeral n e)
          (ensures get_sort e == A.real_s /\ RL.real_at s bc model other reals scope rho e == of_int n)

let real_negated_operand (e:expr) : option expr =
  match e with
  | App g [k; y] -> if RL.classify g = RL.Calculate A.Mul && real_numeral (-1) k then Some y else None
  | _ -> None

val lemma_negative_one_times (x:real)
  : Lemma ((0.0R -. 1.0R) *. x == 0.0R -. x)

val lemma_real_negated_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (reals:RL.carrier base) (scope:list sort)
                               (rho:V.environment base (S.signature s) scope) (e y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_negated_operand e == Some y)
          (ensures D.scoped scope y /\ get_sort y == A.real_s /\ get_sort e == A.real_s /\
                   RL.real_at s bc model other reals scope rho e ==
                   0.0R -. RL.real_at s bc model other reals scope rho y)

let real_difference (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if RL.classify f <> RL.Calculate A.Add then None
    else (match real_negated_operand b with
          | Some y -> Some (a, y)
          | None -> (match real_negated_operand a with Some y -> Some (b, y) | None -> None))
  | _ -> None

val lemma_add_negated (x y:real)
  : Lemma (x +. (0.0R -. y) == x -. y /\ (0.0R -. y) +. x == x -. y)

val lemma_real_difference (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_difference e == Some (x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\ get_sort x == A.real_s /\ get_sort y == A.real_s /\
                   get_sort e == A.real_s /\
                   RL.real_at s bc model other reals scope rho e ==
                   RL.real_at s bc model other reals scope rho x -. RL.real_at s bc model other reals scope rho y)

let real_offset (x y l r:expr) : option bool =
  if l = x && r = y then Some true
  else if l = y && r = x then Some false
  else if not (real_numeral 0 r) then None
  else match real_difference l with
  | Some (a, b) ->
    if a = x && b = y then Some true
    else if a = y && b = x then Some false
    else None
  | None -> None

val lemma_subtract_zero (x:real) : Lemma (x -. 0.0R == x)

val lemma_real_offset (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (reals:RL.carrier base) (scope:list sort)
                      (rho:V.environment base (S.signature s) scope) (x y l r:expr) (sign:bool)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope l /\ D.scoped scope r /\
                    get_sort l == A.real_s /\ real_offset x y l r == Some sign)
          (ensures RL.real_at s bc model other reals scope rho l -. RL.real_at s bc model other reals scope rho r ==
                   (if sign then RL.real_at s bc model other reals scope rho x -. RL.real_at s bc model other reals scope rho y
                    else RL.real_at s bc model other reals scope rho y -. RL.real_at s bc model other reals scope rho x))

let real_implied_by_equation (x y c:expr) : bool =
  match A.comparison c with
  | Some (rel, l, r) ->
    get_sort l = A.real_s && (rel = A.Le || rel = A.Ge || rel = A.Eq) && Some? (real_offset x y l r)
  | None -> false

val lemma_real_implied_by_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (reals:RL.carrier base) (scope:list sort)
                                   (rho:V.environment base (S.signature s) scope) (x y c:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope c /\ real_implied_by_equation x y c /\
                    RL.real_at s bc model other reals scope rho x == RL.real_at s bc model other reals scope rho y)
          (ensures T.truth_at s bc model other scope rho c)

let real_bound (x y c:expr) : option bool =
  match A.comparison c with
  | Some (rel, l, r) ->
    if get_sort l <> A.real_s then None
    else (match real_offset x y l r with
          | Some sign -> if rel = A.Le then Some sign else if rel = A.Ge then Some (not sign) else None
          | None -> None)
  | None -> None

val lemma_real_bound_implied_by_equation (x y c:expr)
  : Lemma (requires Some? (real_bound x y c))
          (ensures real_implied_by_equation x y c)

val lemma_real_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (reals:RL.carrier base) (scope:list sort)
                     (rho:V.environment base (S.signature s) scope) (x y c:expr) (upper:bool)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope c /\ real_bound x y c == Some upper /\
                    T.truth_at s bc model other scope rho c)
          (ensures (if upper then RL.real_at s bc model other reals scope rho x <=. RL.real_at s bc model other reals scope rho y
                    else RL.real_at s bc model other reals scope rho y <=. RL.real_at s bc model other reals scope rho x))
