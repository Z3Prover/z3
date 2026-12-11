module Z3.Arith.Soundness

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Linear.Semantics
module E = Z3.Arith.Polynomial
module R = Z3.Arith.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module D = Z3.Ast.Scope
module L = FStar.List.Tot

(* Typed-root G2: `integer` is a GHOST specification (T.evaluate_at is ghost).
   `valuation` stays a Tot `expr -> real`: FStar.Real.real is [@@erasable]
   (non-informative), so the ghost integer read-back is promoted to a Tot
   real-valued closure, as the polynomial denotation lemmas (E, P) expect.
   The executable checkers (A.linearize, integer_formula, equivalent) are
   unchanged. *)
let integer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
            (scope:list sort) (rho:V.environment base (S.signature s) scope)
            (e:expr) : GTot int =
  if D.scoped scope e && get_sort e = A.int_s
  then I.number s model.integers (T.evaluate_at s bc model other scope rho e)
  else 0

let valuation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
              (scope:list sort) (rho:V.environment base (S.signature s) scope) : expr -> real =
  fun e -> of_int (integer s bc model other scope rho e)

val lemma_evaluate_application (#base:sort -> Type0) (s:S.checked_schema)
                                (bc:S.boolean_carrier base) (model:T.scalar_model base)
                                (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ not (L.mem f (S.signature s)))
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
            T.application s bc model other f
              (T.evaluate_arguments_at s bc model other scope rho args f.domain))

val lemma_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ I.classify f <> I.Other)
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
            I.application s bc model.integers other f
              (T.evaluate_arguments_at s bc model other scope rho args f.domain))

val lemma_sum (xs:list int)
  : Lemma (of_int (I.sum xs) == E.numeric_sum (L.map of_int xs))


val lemma_product (xs:list int)
  : Lemma (of_int (I.product xs) == E.numeric_product (L.map of_int xs))


val lemma_calculation (op:A.operation{op = A.Add || op = A.Mul || op = A.Sub}) (xs:list int)
  : Lemma (of_int (I.calculate op xs) ==
    (match op with
     | A.Add -> E.numeric_sum (L.map of_int xs)
     | A.Mul -> E.numeric_product (L.map of_int xs)
     | A.Sub -> E.numeric_subtract (L.map of_int xs)
     | _ -> 0.0R))

val lemma_linearize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (fuel:nat) (e:expr) (p:A.poly)
  : Lemma (requires D.scoped scope e /\ get_sort e == A.int_s /\ A.linearize fuel e == Some p)
          (ensures E.denotes p (of_int (integer s bc model other scope rho e))
                     (valuation s bc model other scope rho))


val lemma_linearize_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (fuel:nat) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ I.integer_sorts ss /\
                    Some? (A.linearize_args fuel args))
          (ensures E.denotations (Some?.v (A.linearize_args fuel args))
            (L.map of_int (I.numbers s model.integers ss
              (T.evaluate_arguments_at s bc model other scope rho args ss)))
            (valuation s bc model other scope rho))


let rec integer_formula (fuel:nat) (e:expr) : Tot bool (decreases fuel) =
  if fuel = 0 then false
  else if e = Z3.Proof.Clause.true_expr || e = Z3.Proof.Clause.false_expr then true
  else match e with
  | App f [a] ->
    f = R.not_decl && get_sort a = bool_sort && integer_formula (fuel - 1) a
  | _ ->
    (match A.comparison e with
     | Some (_, a, _) -> get_sort a = A.int_s
     | None -> false)

val lemma_integer_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.int_s /\ get_sort b == A.int_s)
          (ensures integer s bc model other scope rho a == integer s bc model other scope rho b <==>
                   T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b)

val lemma_comparison (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (e a b:expr) (r:A.relation)
  : Lemma (requires D.scoped scope e /\ A.comparison e == Some (r, a, b) /\
                    get_sort a == A.int_s)
          (ensures T.truth_at s bc model other scope rho e <==>
            E.numeric_relation r (of_int (integer s bc model other scope rho a))
                                 (of_int (integer s bc model other scope rho b)))

val lemma_constraint_of_comparison (fuel:nat) (positive:bool) (e a b:expr) (r:A.relation)
                                   (p:A.contribution)
  : Lemma (requires ~(e = Z3.Proof.Clause.true_expr || e = Z3.Proof.Clause.false_expr) /\
                    A.comparison e == Some (r, a, b) /\ R.constraint_of fuel positive e == Some p)
          (ensures r <> A.Eq /\ Some? (A.linearize 64 a) /\ Some? (A.linearize 64 b) /\
                   p.P.poly == fst (A.oriented positive r (Some?.v (A.linearize 64 a))
                                                         (Some?.v (A.linearize 64 b))))

val lemma_oriented_constraint (positive:bool) (r:A.relation) (pa pb:A.poly) (p:A.contribution)
                              (x y:real) (v:expr -> real)
  : Lemma (requires p.P.poly == fst (A.oriented positive r pa pb) /\
                    E.denotes pa x v /\ E.denotes pb y v)
          (ensures P.value p.P.poly v == of_int p.P.poly.denom *. E.difference positive r x y)

val lemma_constraint (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (fuel:nat) (positive:bool) (e:expr) (p:A.contribution)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort /\
                    integer_formula fuel e /\ R.constraint_of fuel positive e == Some p)
          (ensures P.holds p (valuation s bc model other scope rho) <==>
            (if positive then T.truth_at s bc model other scope rho e
             else ~(T.truth_at s bc model other scope rho e)))


val lemma_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (e:expr) (p:A.poly)
  : Lemma (requires D.scoped scope e /\ integer_formula 16 e /\ R.equation_of e == Some p)
          (ensures T.truth_at s bc model other scope rho e <==>
                   P.value p (valuation s bc model other scope rho) == 0.0R)

val lemma_constant_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (scope:list sort) (rho:V.environment base (S.signature s) scope)
                            (e result:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope result /\
                    integer_formula 16 e /\ R.constant_equation e result)
          (ensures T.evaluate_at s bc model other scope rho e ==
                   T.evaluate_at s bc model other scope rho result)

let arithmetic_equivalent (a b:expr) : bool =
  let numeric = get_sort a = A.int_s && get_sort b = A.int_s in
  let boolean = get_sort a = bool_sort && get_sort b = bool_sort &&
    integer_formula 16 a && integer_formula 16 b in
  if not (numeric || boolean) then false
  else if not (Some? (expression_budget 256 a) && Some? (expression_budget 256 b)) then false
  else if numeric then R.integer_equivalent a b
  else R.boolean_equivalent a b || R.equation_equivalent a b ||
       R.constant_equation a b || R.constant_equation b a

val lemma_arithmetic_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ arithmetic_equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b)

let rec constant_boolean (fuel:nat) (e:expr) : Tot (option bool) (decreases %[fuel; 0]) =
  if fuel = 0 || get_sort e <> bool_sort then None
  else if arithmetic_equivalent e Z3.Proof.Clause.true_expr then Some true
  else if arithmetic_equivalent e Z3.Proof.Clause.false_expr then Some false
  else match e with
  | App f args ->
    (match T.classify f, args with
     | T.Negation, [a] ->
       (match constant_boolean (fuel - 1) a with Some v -> Some (not v) | _ -> None)
     | T.Implication, [a; b] ->
       (match constant_boolean (fuel - 1) a, constant_boolean (fuel - 1) b with
        | Some x, Some y -> Some (not x || y) | _, _ -> None)
     | T.Equality s, [a; b] ->
       if s <> bool_sort then None else
       (match constant_boolean (fuel - 1) a, constant_boolean (fuel - 1) b with
        | Some x, Some y -> Some (x = y) | _, _ -> None)
     | T.Choice s, [c; a; b] ->
       if s <> bool_sort then None else
       (match constant_boolean (fuel - 1) c, constant_boolean (fuel - 1) a,
              constant_boolean (fuel - 1) b with
        | Some v, Some x, Some y -> Some (if v then x else y) | _, _, _ -> None)
     | T.Nary op, _ ->
       (match constant_boolean_args (fuel - 1) args with
        | Some vs -> Some (T.combine op vs) | _ -> None)
     | _, _ -> None)
  | _ -> None

and constant_boolean_args (fuel:nat) (args:list expr)
  : Tot (option (list bool)) (decreases %[fuel; L.length args + 1]) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match constant_boolean fuel a, constant_boolean_args fuel rest with
     | Some v, Some vs -> Some (v :: vs) | _, _ -> None)

val lemma_constant_boolean (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (fuel:nat) (e:expr) (v:bool)
  : Lemma (requires D.scoped scope e /\ constant_boolean fuel e == Some v)
          (ensures T.truth_at s bc model other scope rho e == v)


val lemma_constant_boolean_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (fuel:nat) (args:list expr) (ss:list sort) (vs:list bool)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ T.boolean_sorts ss /\
                    constant_boolean_args fuel args == Some vs)
          (ensures T.boolean_values s bc ss
            (T.evaluate_arguments_at s bc model other scope rho args ss) == vs)


let equivalent (a b:expr) : bool =
  arithmetic_equivalent a b ||
  (get_sort a = bool_sort && get_sort b = bool_sort &&
   Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
   (match constant_boolean 64 a, constant_boolean 64 b with
    | Some x, Some y -> x = y | _, _ -> false))

val lemma_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b)

let satisfied (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
              (positive:bool) (e:expr) : GTot bool =
  if positive then T.truth s bc model other e else not (T.truth s bc model other e)

let rec assumptions_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (xs:list (bool & expr)) : GTot bool (decreases xs) =
  match xs with
  | [] -> true
  | (positive, e) :: rest ->
    satisfied s bc model other positive e && assumptions_hold s bc model other rest

let rec certificate_inputs (xs:list (bool & expr)) (cs:list A.coefficient)
  : Tot bool (decreases xs) =
  match xs, cs with
  | [], [] -> true
  | (_, e) :: rest, c :: tail ->
    D.scoped [] e && get_sort e = bool_sort &&
    (fst c = 0 || integer_formula 16 e) && certificate_inputs rest tail
  | _, _ -> false

let check_contradiction (xs:list (bool & expr)) (cs:list A.coefficient) : bool =
  if not (Some? (arguments_budget 4096 (L.map snd xs))) then false
  else if not (certificate_inputs xs cs) then false
  else match A.prepare xs cs with
  | Some ps -> P.accepts ps
  | None -> false

val lemma_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (fuel:nat) (positive:bool) (e:expr) (p:bool) (rel:A.relation) (a b:expr)
  : Lemma (requires D.scoped [] e /\ integer_formula fuel e /\
                    A.literal fuel positive e == Some (p, rel, a, b) /\
                    satisfied s bc model other positive e)
          (ensures D.scoped [] a /\ D.scoped [] b /\
                   get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   E.parsed_holds p rel
                     (of_int (integer s bc model other [] (T.empty_environment (S.signature s)) a))
                     (of_int (integer s bc model other [] (T.empty_environment (S.signature s)) b)))


val lemma_prepare_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (c:A.coefficient) (positive:bool) (e:expr) (out:A.contribution)
  : Lemma (requires D.scoped [] e /\ (fst c == 0 \/ integer_formula 16 e) /\
                    A.prepare_literal c positive e == Some out /\
                    satisfied s bc model other positive e)
          (ensures P.holds out (valuation s bc model other [] (T.empty_environment (S.signature s))))

val lemma_prepare (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (xs:list (bool & expr)) (cs:list A.coefficient) (ps:list A.contribution)
  : Lemma (requires certificate_inputs xs cs /\ A.prepare xs cs == Some ps /\
                    assumptions_hold s bc model other xs)
          (ensures P.all_hold ps (valuation s bc model other [] (T.empty_environment (S.signature s))))


val lemma_check_contradiction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (xs:list (bool & expr)) (cs:list A.coefficient)
  : Lemma (requires check_contradiction xs cs /\ assumptions_hold s bc model other xs)
          (ensures False)

let int_numeral (n:int) (e:expr) : bool =
  match e with App k [] -> I.classify k = I.Numeral n | _ -> false

(* (-1) * y: a canonical Int product of the numeral -1 and y. *)
let negated_operand (e:expr) : option expr =
  match e with
  | App g [k; y] -> if I.classify g = I.Calculate A.Mul && int_numeral (-1) k then Some y else None
  | _ -> None

(* x - y as a canonical Int addition of x and (-1) * y, in either operand
   order: x + (-1) * y as the producer builds it (arith_eq_adapter), and
   (-1) * y + x as the arithmetic solver writes its own unrewritten equality
   atoms (theory_lra coeffs2app, e.g. for nonlinear lemmas), whose bounds
   then give implied equalities. When both operands are negated products,
   the second is read as (-1) * y. *)
let difference (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if I.classify f <> I.Calculate A.Add then None
    else (match negated_operand b with
          | Some y -> Some (a, y)
          | None -> (match negated_operand a with Some y -> Some (b, y) | None -> None))
  | _ -> None

val lemma_int_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (n:int) (e:expr)
  : Lemma (requires D.scoped scope e /\ int_numeral n e)
          (ensures get_sort e == A.int_s /\ integer s bc model other scope rho e == n)

val lemma_int_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (f:func_decl) (a b:expr) (op:A.operation)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ I.classify f == I.Calculate op)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   (op == A.Add ==> integer s bc model other scope rho (App f [a; b]) ==
                                     integer s bc model other scope rho a + integer s bc model other scope rho b) /\
                   (op == A.Mul ==> integer s bc model other scope rho (App f [a; b]) ==
                                     integer s bc model other scope rho a * integer s bc model other scope rho b))

val lemma_negated_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (e y:expr)
  : Lemma (requires D.scoped scope e /\ negated_operand e == Some y)
          (ensures D.scoped scope y /\ get_sort y == A.int_s /\ get_sort e == A.int_s /\
                   integer s bc model other scope rho e == - (integer s bc model other scope rho y))

#push-options "--z3rlimit 40"
val lemma_difference (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (e x y:expr)
  : Lemma (requires D.scoped scope e /\ difference e == Some (x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\ get_sort x == A.int_s /\ get_sort y == A.int_s /\
                   get_sort e == A.int_s /\
                   integer s bc model other scope rho e ==
                   integer s bc model other scope rho x - integer s bc model other scope rho y)

#pop-options

(* A canonical Int comparison l REL r, read on the integer values. *)
val lemma_int_comparison (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (c:expr) (rel:A.relation) (l r:expr)
  : Lemma (requires D.scoped scope c /\ A.comparison c == Some (rel, l, r) /\ get_sort l == A.int_s)
          (ensures D.scoped scope l /\ D.scoped scope r /\ get_sort r == A.int_s /\
                   (T.truth_at s bc model other scope rho c <==>
                    I.compare rel (integer s bc model other scope rho l) (integer s bc model other scope rho r)))
