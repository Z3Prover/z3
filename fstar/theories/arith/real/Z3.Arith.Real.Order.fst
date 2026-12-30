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
let lemma_numeric_at_real (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires get_sort e == A.real_s)
          (ensures RL.numeric_at s bc model other reals scope rho e ==
                   RL.real_at s bc model other reals scope rho e) = ()

let lemma_real_numeral_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (scope:list sort)
                             (rho:V.environment base (S.signature s) scope) (n:int) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_numeral n e)
          (ensures get_sort e == A.real_s /\ RL.real_at s bc model other reals scope rho e == of_int n) =
  match e with
  | App k [] -> RL.lemma_real_numeral_at s bc model other reals scope rho k n 1
  | _ -> ()

(* (-1) * y: a canonical binary Real product of the numeral -1 and y. *)
let lemma_negative_one_times (x:real)
  : Lemma ((0.0R -. 1.0R) *. x == 0.0R -. x) = ()

let lemma_real_negated_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (reals:RL.carrier base) (scope:list sort)
                               (rho:V.environment base (S.signature s) scope) (e y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_negated_operand e == Some y)
          (ensures D.scoped scope y /\ get_sort y == A.real_s /\ get_sort e == A.real_s /\
                   RL.real_at s bc model other reals scope rho e ==
                   0.0R -. RL.real_at s bc model other reals scope rho y) =
  match e with
  | App g [k; _] ->
    assert (e == App g [k; y]);
    calc (==) {
      RL.real_at s bc model other reals scope rho e;
      == { RL.lemma_real_binary_at s bc model other reals scope rho g k y A.Mul }
      RL.real_at s bc model other reals scope rho k *. RL.real_at s bc model other reals scope rho y;
      == { lemma_real_numeral_value s bc model other reals scope rho (-1) k }
      (0.0R -. 1.0R) *. RL.real_at s bc model other reals scope rho y;
      == { lemma_negative_one_times (RL.real_at s bc model other reals scope rho y) }
      0.0R -. RL.real_at s bc model other reals scope rho y;
    }
  | _ -> ()

(* x - y as a canonical binary Real addition of x and (-1) * y, in either
   operand order (as Z3.Arith.Soundness.difference at Int). When both
   operands are negated products, the second is read as (-1) * y. *)
let lemma_add_negated (x y:real)
  : Lemma (x +. (0.0R -. y) == x -. y /\ (0.0R -. y) +. x == x -. y) = ()

let lemma_real_difference (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ real_difference e == Some (x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\ get_sort x == A.real_s /\ get_sort y == A.real_s /\
                   get_sort e == A.real_s /\
                   RL.real_at s bc model other reals scope rho e ==
                   RL.real_at s bc model other reals scope rho x -. RL.real_at s bc model other reals scope rho y) =
  match e with
  | App f [a; b] ->
    RL.lemma_real_binary_at s bc model other reals scope rho f a b A.Add;
    (match real_negated_operand b with
     | Some z ->
       assert (x == a /\ y == z);
       lemma_real_negated_operand s bc model other reals scope rho b z
     | None ->
       assert (x == b /\ real_negated_operand a == Some y);
       lemma_real_negated_operand s bc model other reals scope rho a y);
    lemma_add_negated (RL.real_at s bc model other reals scope rho x)
                      (RL.real_at s bc model other reals scope rho y)
  | _ -> ()

(* The operands l and r of a Real comparison read against the pair (x, y):
   l - r is x - y (Some true) or y - x (Some false), either directly or as a
   difference compared with the numeral 0. *)
let lemma_subtract_zero (x:real) : Lemma (x -. 0.0R == x) = ()

let lemma_real_offset (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (reals:RL.carrier base) (scope:list sort)
                      (rho:V.environment base (S.signature s) scope) (x y l r:expr) (sign:bool)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope l /\ D.scoped scope r /\
                    get_sort l == A.real_s /\ real_offset x y l r == Some sign)
          (ensures RL.real_at s bc model other reals scope rho l -. RL.real_at s bc model other reals scope rho r ==
                   (if sign then RL.real_at s bc model other reals scope rho x -. RL.real_at s bc model other reals scope rho y
                    else RL.real_at s bc model other reals scope rho y -. RL.real_at s bc model other reals scope rho x)) =
  if l = x && r = y then ()
  else if l = y && r = x then ()
  else (
    lemma_real_numeral_value s bc model other reals scope rho 0 r;
    lemma_subtract_zero (RL.real_at s bc model other reals scope rho l);
    match real_difference l with
    | Some (a, b) ->
      lemma_real_difference s bc model other reals scope rho l a b;
      if a = x && b = y then assert (sign == true)
      else assert (a == y /\ b == x /\ sign == false)
    | None -> ())

(* A Real comparison l <= r, l >= r or l = r with l - r = +-(x - y): every
   equal pair x, y satisfies it. *)
let lemma_real_implied_by_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (reals:RL.carrier base) (scope:list sort)
                                   (rho:V.environment base (S.signature s) scope) (x y c:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope c /\ real_implied_by_equation x y c /\
                    RL.real_at s bc model other reals scope rho x == RL.real_at s bc model other reals scope rho y)
          (ensures T.truth_at s bc model other scope rho c) =
  match A.comparison c with
  | Some (rel, l, r) ->
    LIN.lemma_comparison s bc model other reals scope rho c l r rel;
    lemma_numeric_at_real s bc model other reals scope rho l;
    lemma_numeric_at_real s bc model other reals scope rho r;
    lemma_real_offset s bc model other reals scope rho x y l r (Some?.v (real_offset x y l r))
  | None -> ()

(* A Real comparison read as a bound on x - y: Some true for x - y <= 0,
   Some false for x - y >= 0. Strict comparisons and equations are no bound. *)
let lemma_real_bound_implied_by_equation (x y c:expr)
  : Lemma (requires Some? (real_bound x y c))
          (ensures real_implied_by_equation x y c) =
  match A.comparison c with
  | Some _ -> ()
  | None -> ()

let lemma_real_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (reals:RL.carrier base) (scope:list sort)
                     (rho:V.environment base (S.signature s) scope) (x y c:expr) (upper:bool)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope c /\ real_bound x y c == Some upper /\
                    T.truth_at s bc model other scope rho c)
          (ensures (if upper then RL.real_at s bc model other reals scope rho x <=. RL.real_at s bc model other reals scope rho y
                    else RL.real_at s bc model other reals scope rho y <=. RL.real_at s bc model other reals scope rho x)) =
  match A.comparison c with
  | Some (rel, l, r) ->
    LIN.lemma_comparison s bc model other reals scope rho c l r rel;
    lemma_numeric_at_real s bc model other reals scope rho l;
    lemma_numeric_at_real s bc model other reals scope rho r;
    lemma_real_offset s bc model other reals scope rho x y l r (Some?.v (real_offset x y l r))
  | None -> ()
