module Z3.Arith.Real.Linear

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Linear.Semantics
module E = Z3.Arith.Polynomial
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module AR = Z3.Arith.Soundness
module R = Z3.Proof.Clause
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module RL = Z3.Arith.Real.Semantics
module RW = Z3.Arith.Syntax
module PW = Z3.Arith.RewritePolynomial
module B = Z3.Bool.TruthTable

(* ---------------------------------------------------------------------- *)
(* Executable classification facts                                          *)
(* ---------------------------------------------------------------------- *)

val lemma_real_argument_sorts (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss)
          (ensures L.map get_sort args == ss /\ L.length args == L.length ss /\
                   A.same_sort A.real_s args == RL.real_sorts ss)


val lemma_real_dummy_sorts (ss:list sort)
  : Lemma (L.map get_sort (S.dummy_fields ss) == ss /\ L.length (S.dummy_fields ss) == L.length ss /\
           A.same_sort A.real_s (S.dummy_fields ss) == RL.real_sorts ss)


val lemma_real_operation (f:func_decl) (args:list expr) (op:A.operation)
  : Lemma (requires f.range == A.real_s /\ sorts_match args f.domain /\ A.operation_of f args == Some op)
          (ensures (op == A.Add \/ op == A.Mul \/ op == A.Sub ==>
                      RL.classify f == RL.Calculate op /\ RL.real_sorts f.domain) /\
                   (op == A.Div ==> RL.classify f == RL.Divide /\ f.domain == [A.real_s; A.real_s]) /\
                   (op == A.ToReal ==> RL.classify f == RL.ToReal /\ f.domain == [A.int_s]))

val lemma_real_numeral (f:func_decl) (n:int) (d:pos)
  : Lemma (requires f.range == A.real_s /\ A.numeral (App f []) == Some (n, d))
          (ensures RL.classify f == RL.Numeral n d)

val lemma_real_compare (f:func_decl) (a b:expr) (r:A.relation)
  : Lemma (requires A.comparison (App f [a; b]) == Some (r, a, b) /\ get_sort a == A.real_s /\ r <> A.Eq)
          (ensures RL.classify f == RL.Compare r)

val lemma_integer_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (reals:RL.carrier base) (scope:list sort)
                                (rho:V.environment base (S.signature s) scope)
                                (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ I.integer_sorts ss)
          (ensures L.map of_int (I.numbers s model.T.integers ss
                     (T.evaluate_arguments_at s bc model other scope rho args ss)) ==
                   L.map (RL.numeric_valuation s bc model other reals scope rho) args)


val lemma_real_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (scope:list sort)
                             (rho:V.environment base (S.signature s) scope)
                             (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ RL.real_sorts ss)
          (ensures RL.real_values s reals ss (T.evaluate_arguments_at s bc model other scope rho args ss) ==
                   L.map (RL.numeric_valuation s bc model other reals scope rho) args)


val lemma_rational (n:int) (d:pos) : Lemma (of_int d *. (of_int n /. of_int d) == of_int n)

val lemma_linearize_integer_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                        (reals:RL.carrier base) (scope:list sort)
                                        (rho:V.environment base (S.signature s) scope)
                                        (f:func_decl) (args:list expr) (op:A.operation) (ps:list A.poly) (p:A.poly)
  : Lemma (requires D.scoped scope (App f args) /\ f.range == A.int_s /\
                    A.operation_of f args == Some op /\ A.combine op ps (App f args) == Some p /\
                    E.denotations ps (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                      (RL.numeric_valuation s bc model other reals scope rho))
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho (App f args))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_linearize_real_calculation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                     (reals:RL.carrier base) (scope:list sort)
                                     (rho:V.environment base (S.signature s) scope)
                                     (f:func_decl) (args:list expr) (op:A.operation) (ps:list A.poly) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f args) /\ f.range == A.real_s /\
                    (op == A.Add \/ op == A.Mul \/ op == A.Sub) /\
                    A.operation_of f args == Some op /\ A.combine op ps (App f args) == Some p /\
                    E.denotations ps (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                      (RL.numeric_valuation s bc model other reals scope rho))
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho (App f args))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_quotient_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (reals:RL.carrier base) (scope:list sort)
                         (rho:V.environment base (S.signature s) scope)
                         (f:func_decl) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\
                    RL.classify f == RL.Divide)
          (ensures ~(RL.numeric_at s bc model other reals scope rho b == 0.0R) ==>
                   RL.numeric_at s bc model other reals scope rho (App f [a; b]) *.
                   RL.numeric_at s bc model other reals scope rho b ==
                   RL.numeric_at s bc model other reals scope rho a)

val lemma_quotient_denotes (pa pb p:A.poly) (e:expr) (x y:real) (v:expr -> real)
  : Lemma (requires A.combine A.Div [pa; pb] e == Some p /\ E.denotes pa x v /\ E.denotes pb y v /\
                    (~(y == 0.0R) ==> v e *. y == x))
          (ensures E.denotes p (v e) v)

val lemma_linearize_real_division (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (reals:RL.carrier base) (scope:list sort)
                                  (rho:V.environment base (S.signature s) scope)
                                  (f:func_decl) (args:list expr) (ps:list A.poly) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f args) /\ f.range == A.real_s /\
                    A.operation_of f args == Some A.Div /\ A.combine A.Div ps (App f args) == Some p /\
                    E.denotations ps (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                      (RL.numeric_valuation s bc model other reals scope rho))
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho (App f args))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_linearize_to_real (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (scope:list sort)
                            (rho:V.environment base (S.signature s) scope)
                            (f:func_decl) (args:list expr) (ps:list A.poly) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f args) /\ f.range == A.real_s /\
                    A.operation_of f args == Some A.ToReal /\ A.combine A.ToReal ps (App f args) == Some p /\
                    E.denotations ps (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                      (RL.numeric_valuation s bc model other reals scope rho))
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho (App f args))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_linearize_real_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                     (reals:RL.carrier base) (scope:list sort)
                                     (rho:V.environment base (S.signature s) scope)
                                     (f:func_decl) (args:list expr) (op:A.operation) (ps:list A.poly) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f args) /\ f.range == A.real_s /\
                    A.operation_of f args == Some op /\ A.combine op ps (App f args) == Some p /\
                    E.denotations ps (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                      (RL.numeric_valuation s bc model other reals scope rho))
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho (App f args))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_linearize_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (scope:list sort)
                            (rho:V.environment base (S.signature s) scope)
                            (f:func_decl) (n:int) (d:pos)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope (App f []) /\
                    A.numeral (App f []) == Some (n, d))
          (ensures E.denotes (P.constant n d) (RL.numeric_at s bc model other reals scope rho (App f []))
                     (RL.numeric_valuation s bc model other reals scope rho))

val lemma_linearize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (reals:RL.carrier base) (scope:list sort)
                        (rho:V.environment base (S.signature s) scope)
                        (fuel:nat) (e:expr) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ A.linearize fuel e == Some p)
          (ensures E.denotes p (RL.numeric_at s bc model other reals scope rho e)
                     (RL.numeric_valuation s bc model other reals scope rho))


val lemma_linearize_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (scope:list sort)
                              (rho:V.environment base (S.signature s) scope)
                              (fuel:nat) (args:list expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped_args scope args /\
                    Some? (A.linearize_args fuel args))
          (ensures E.denotations (Some?.v (A.linearize_args fuel args))
                     (L.map (RL.numeric_valuation s bc model other reals scope rho) args)
                     (RL.numeric_valuation s bc model other reals scope rho))


val lemma_comparison (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (reals:RL.carrier base) (scope:list sort)
                     (rho:V.environment base (S.signature s) scope)
                     (e a b:expr) (r:A.relation)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ A.comparison e == Some (r, a, b))
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b /\
                   (T.truth_at s bc model other scope rho e <==>
                    E.numeric_relation r (RL.numeric_at s bc model other reals scope rho a)
                                         (RL.numeric_at s bc model other reals scope rho b)))

val lemma_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (reals:RL.carrier base) (scope:list sort)
                      (rho:V.environment base (S.signature s) scope)
                      (fuel:nat) (positive:bool) (e:expr) (p:bool) (rel:A.relation) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    A.literal fuel positive e == Some (p, rel, a, b) /\
                    (if positive then T.truth_at s bc model other scope rho e
                     else ~(T.truth_at s bc model other scope rho e)))
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b /\
                   E.parsed_holds p rel (RL.numeric_at s bc model other reals scope rho a)
                                        (RL.numeric_at s bc model other reals scope rho b))


val lemma_prepare_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope)
                          (c:A.coefficient) (positive:bool) (e:expr) (out:A.contribution)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    A.prepare_literal c positive e == Some out /\
                    (if positive then T.truth_at s bc model other scope rho e
                     else ~(T.truth_at s bc model other scope rho e)))
          (ensures P.holds out (RL.numeric_valuation s bc model other reals scope rho))

val lemma_constraint_of_comparison (fuel:nat) (positive:bool) (e a b:expr) (r:A.relation)
                                   (p:A.contribution)
  : Lemma (requires ~(e = R.true_expr || e = R.false_expr) /\
                    A.comparison e == Some (r, a, b) /\ RW.constraint_of fuel positive e == Some p)
          (ensures r <> A.Eq /\ Some? (A.linearize 64 a) /\ Some? (A.linearize 64 b) /\
                   p.P.poly == fst (A.oriented positive r (Some?.v (A.linearize 64 a))
                                                         (Some?.v (A.linearize 64 b))) /\
                   p.P.strict == snd (A.oriented positive r (Some?.v (A.linearize 64 a))
                                                            (Some?.v (A.linearize 64 b))))

val lemma_oriented_constraint (positive:bool) (r:A.relation) (pa pb:A.poly) (p:A.contribution)
                              (x y:real) (v:expr -> real)
  : Lemma (requires p.P.poly == fst (A.oriented positive r pa pb) /\
                    E.denotes pa x v /\ E.denotes pb y v)
          (ensures P.value p.P.poly v == of_int p.P.poly.P.denom *. E.difference positive r x y)

val lemma_constraint (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (reals:RL.carrier base) (scope:list sort)
                         (rho:V.environment base (S.signature s) scope)
                         (fuel:nat) (positive:bool) (e:expr) (p:A.contribution)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ get_sort e == bool_sort /\
                    RW.constraint_of fuel positive e == Some p)
          (ensures P.holds p (RL.numeric_valuation s bc model other reals scope rho) <==>
                   (if positive then T.truth_at s bc model other scope rho e
                    else ~(T.truth_at s bc model other scope rho e)))


let real_equation (e:expr) : option (expr & expr) =
  match A.comparison e with
  | Some (A.Eq, x, y) -> if get_sort x = A.real_s then Some (x, y) else None
  | _ -> None

(* Two Real equations whose difference polynomials are the same, opposite or
   proportional by a nonzero factor (Z3.Arith.Syntax.equation_equivalent,
   read only on Real equations; atoms stay opaque, products of non-constants
   included), and a Real equation of constants decided as true or false
   (Z3.Arith.Syntax.constant_equation). *)
let real_equation_equivalent (a b:expr) : bool =
  Some? (real_equation a) && Some? (real_equation b) && RW.equation_equivalent a b

let real_constant_equation (e result:expr) : bool =
  Some? (real_equation e) && RW.constant_equation e result

let real_equivalent (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (PW.check a b ||
   (get_sort a = A.real_s && get_sort b = A.real_s &&
    (RW.numeric_equivalent a b || RW.commuted_product a = Some b)) ||
   RW.boolean_equivalent a b ||
   real_equation_equivalent a b || real_constant_equation a b || real_constant_equation b a ||
   RW.split_equation a b || RW.split_equation b a)

val lemma_commuted_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (reals:RL.carrier base) (scope:list sort)
                           (rho:V.environment base (S.signature s) scope)
                           (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.real_s /\ RW.commuted_product a == Some b)
          (ensures RL.real_at s bc model other reals scope rho a == RL.real_at s bc model other reals scope rho b)

val lemma_equation_zero (t:bool) (x y pv:real)
  : Lemma (requires (t <==> x == y) /\ (pv == 0.0R <==> x +. (0.0R -. y) == 0.0R))
          (ensures t <==> pv == 0.0R)

val lemma_real_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (reals:RL.carrier base) (scope:list sort)
                        (rho:V.environment base (S.signature s) scope)
                        (e:expr) (p:A.poly)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    RW.equation_of e == Some p)
          (ensures get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    P.value p (RL.numeric_valuation s bc model other reals scope rho) == 0.0R))

val lemma_real_equation_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (reals:RL.carrier base) (scope:list sort)
                                   (rho:V.environment base (S.signature s) scope)
                                   (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    real_equation_equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)

val lemma_real_constant_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (reals:RL.carrier base) (scope:list sort)
                                 (rho:V.environment base (S.signature s) scope)
                                 (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ D.scoped scope result /\
                    real_constant_equation e result)
          (ensures T.evaluate_at s bc model other scope rho e == T.evaluate_at s bc model other scope rho result)

val lemma_polynomial_primitive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (scope:list sort)
                              (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    A.numeric_sort (get_sort e))
          (ensures PW.primitive e (RL.numeric_valuation s bc model other reals scope rho))

val lemma_real_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope)
                          (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    real_equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)

let rec numeric_inputs (xs:list (bool & expr)) (cs:list A.coefficient) : Tot bool (decreases xs) =
  match xs, cs with
  | [], [] -> true
  | (_, e) :: rest, _ :: tail -> D.scoped [] e && get_sort e = bool_sort && numeric_inputs rest tail
  | _, _ -> false

let check_numeric_contradiction (s:S.checked_schema) (xs:list (bool & expr)) (cs:list A.coefficient) : bool =
  RL.real_primitive s && Some? (arguments_budget 4096 (L.map snd xs)) && numeric_inputs xs cs &&
  (match A.prepare xs cs with Some ps -> P.accepts ps | None -> false)

val lemma_prepare (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (reals:RL.carrier base) (xs:list (bool & expr)) (cs:list A.coefficient)
                      (ps:list A.contribution)
  : Lemma (requires RL.real_laws s bc model other reals /\ numeric_inputs xs cs /\ A.prepare xs cs == Some ps /\
                    AR.assumptions_hold s bc model other xs)
          (ensures P.all_hold ps (RL.numeric_valuation s bc model other reals [] (T.empty_environment (S.signature s))))


val lemma_check_numeric_contradiction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                      (reals:RL.carrier base) (xs:list (bool & expr)) (cs:list A.coefficient)
  : Lemma (requires RL.real_laws s bc model other reals /\ check_numeric_contradiction s xs cs /\
                    AR.assumptions_hold s bc model other xs)
          (ensures False)

let rec any_strict (ps:list A.contribution) : Tot bool (decreases ps) =
  match ps with [] -> false | p :: rest -> p.P.strict || any_strict rest

val lemma_combined_strict (ps:list A.contribution)
  : Lemma (snd (P.combined ps) == any_strict ps)

val lemma_zero_polynomial_needs_strict (ps:list A.contribution)
  : Lemma (requires P.accepts ps /\ (fst (P.combined ps)).P.cst <= 0)
          (ensures any_strict ps)

val lemma_zero_weight (d:pos) (positive:bool) (e:expr)
  : Lemma (A.prepare_literal (0, d) positive e == Some ({ P.poly = P.zero; P.strict = false }))

val lemma_strict_contribution (c:A.coefficient) (positive:bool) (e:expr) (out:A.contribution)
  : Lemma (requires A.prepare_literal c positive e == Some out /\ out.P.strict)
          (ensures fst c <> 0 /\ Some? (A.literal 16 positive e) /\
                   (let (p, rel, a, b) = Some?.v (A.literal 16 positive e) in
                    get_sort a <> A.int_s /\ rel <> A.Eq /\
                    snd (A.oriented p rel (Some?.v (A.linearize 256 a)) (Some?.v (A.linearize 256 b))) /\
                    out.P.poly == P.scale (if fst c > 0 then fst c else - (fst c)) (snd c)
                                    (fst (A.oriented p rel (Some?.v (A.linearize 256 a))
                                                           (Some?.v (A.linearize 256 b))))))

let strict_literal (c:A.coefficient) (positive:bool) (e:expr) : bool =
  fst c <> 0 &&
  (match A.literal 16 positive e with
   | Some (p, rel, a, _) ->
     get_sort a <> A.int_s && rel <> A.Eq && (if p then rel = A.Lt || rel = A.Gt else rel = A.Le || rel = A.Ge)
   | None -> false)

let rec strict_sources (xs:list (bool & expr)) (cs:list A.coefficient) : Tot bool (decreases xs) =
  match xs, cs with
  | (positive, e) :: rest, c :: tail -> strict_literal c positive e || strict_sources rest tail
  | _, _ -> false

val lemma_strict_sources (xs:list (bool & expr)) (cs:list A.coefficient) (ps:list A.contribution)
  : Lemma (requires A.prepare xs cs == Some ps /\ any_strict ps) (ensures strict_sources xs cs)

val lemma_zero_contradiction_needs_weighted_strict (xs:list (bool & expr)) (cs:list A.coefficient)
                                                   (ps:list A.contribution)
  : Lemma (requires A.prepare xs cs == Some ps /\ P.accepts ps /\ (fst (P.combined ps)).P.cst <= 0)
          (ensures strict_sources xs cs)

let refutes (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  let inputs = A.assumptions conclusion facts in
  if L.length inputs > 32 then false
  else if None? (arguments_budget 4096 (L.map snd inputs)) then false
  else match A.synthesize conclusion facts with
  | Some cs -> check_numeric_contradiction s inputs cs
  | None -> false

val lemma_synthesis_assumptions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (facts lits:list expr)
  : Lemma (requires T.truths s bc model other facts /\
                    not (B.geval_args (T.truth s bc model other) B.Or (L.map B.Atom lits)))
          (ensures AR.assumptions_hold s bc model other
            (L.append (L.map A.positive_literal facts) (L.map A.negative_literal lits)))


val lemma_refutes (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (reals:RL.carrier base) (facts:list expr) (conclusion:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ T.truths s bc model other facts /\
                    refutes s facts conclusion /\
                    not (B.geval_args (T.truth s bc model other) B.Or
                           (L.map B.Atom (R.formula_clause conclusion))))
          (ensures False)

let equality_bound (lower:bool) (a b:expr) : expr =
  App (if lower then RL.real_le_decl else RL.real_ge_decl) [a; b]

let implied_equality (s:S.checked_schema) (facts:list expr) (a b:expr) : bool =
  if not (RL.real_primitive s) || L.length facts > 30 then false
  else if None? (arguments_budget 4096 (a :: b :: facts)) then false
  else get_sort a = A.real_s && get_sort b = A.real_s && D.scoped [] a && D.scoped [] b &&
       refutes s facts (equality_bound true a b) && refutes s facts (equality_bound false a b)

val lemma_equality_bound (lower:bool) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == A.real_s /\ get_sort b == A.real_s)
          (ensures D.scoped [] (equality_bound lower a b) /\
                   A.comparison (equality_bound lower a b) == Some ((if lower then A.Le else A.Ge), a, b) /\
                   R.formula_clause (equality_bound lower a b) == [equality_bound lower a b])

val lemma_implied_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (reals:RL.carrier base) (facts:list expr) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ T.truths s bc model other facts /\
                    implied_equality s facts a b)
          (ensures T.truth s bc model other (R.mk_eq_expr a b))
