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
let lemma_evaluate_application (#base:sort -> Type0) (s:S.checked_schema)
                                (bc:S.boolean_carrier base) (model:T.scalar_model base)
                                (other:V.interpretation base (S.signature s))
                                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ not (L.mem f (S.signature s)))
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
            T.application s bc model other f
              (T.evaluate_arguments_at s bc model other scope rho args f.domain)) = ()

let lemma_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ I.classify f <> I.Other)
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
            I.application s bc model.integers other f
              (T.evaluate_arguments_at s bc model other scope rho args f.domain)) =
  if L.mem f (S.signature s) then (
    T.lemma_registered_constructor s f;
    assert (A.numeral (App f []) == None);
    assert (A.operation_of f (S.dummy_fields f.domain) == None);
    assert (A.comparison (App f [Var 0 A.int_s; Var 0 A.int_s]) == None);
    assert (I.divisibility_parameter f == None);
    assert (I.classify f == I.Other)
  );
  assert (T.classify f == T.Other);
  lemma_evaluate_application s bc model other scope rho f args

let rec lemma_sum (xs:list int)
  : Lemma (of_int (I.sum xs) == E.numeric_sum (L.map of_int xs))
          (decreases xs) =
  match xs with [] -> () | x :: rest ->
    lemma_sum rest;
    P.lemma_of_int_sum x (I.sum rest)

let rec lemma_product (xs:list int)
  : Lemma (of_int (I.product xs) == E.numeric_product (L.map of_int xs))
          (decreases xs) =
  match xs with [] -> () | x :: rest ->
    lemma_product rest;
    P.lemma_of_int_product x (I.product rest)

let lemma_calculation (op:A.operation{op = A.Add || op = A.Mul || op = A.Sub}) (xs:list int)
  : Lemma (of_int (I.calculate op xs) ==
    (match op with
     | A.Add -> E.numeric_sum (L.map of_int xs)
     | A.Mul -> E.numeric_product (L.map of_int xs)
     | A.Sub -> E.numeric_subtract (L.map of_int xs)
     | _ -> 0.0R)) =
  match op with
  | A.Add -> lemma_sum xs
  | A.Mul -> lemma_product xs
  | A.Sub ->
    (match xs with [] -> () | [_] -> () | _ :: rest -> lemma_sum rest)
  | _ -> ()

let rec lemma_linearize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (fuel:nat) (e:expr) (p:A.poly)
  : Lemma (requires D.scoped scope e /\ get_sort e == A.int_s /\ A.linearize fuel e == Some p)
          (ensures E.denotes p (of_int (integer s bc model other scope rho e))
                     (valuation s bc model other scope rho))
          (decreases %[fuel; 0]) =
  assert (fuel > 0);
  match A.numeral e with
  | Some (n, d) ->
    (match e with App f [] -> lemma_application s bc model other scope rho f [] | _ -> ())
  | None ->
    (match e with
     | App f args ->
       (match A.operation_of f args with
        | None -> ()
        | Some op ->
          I.lemma_calculate f args op;
          A.lemma_linearize_application fuel f args op;
          lemma_application s bc model other scope rho f args;
          lemma_linearize_arguments s bc model other scope rho (fuel - 1) args f.domain;
          let ps = Some?.v (A.linearize_args (fuel - 1) args) in
          let ns = I.numbers s model.integers f.domain
            (T.evaluate_arguments_at s bc model other scope rho args f.domain) in
          let xs = L.map of_int ns in
          let r = valuation s bc model other scope rho in
          lemma_calculation op ns;
          (match op with
           | A.Add -> E.lemma_sum ps xs r
           | A.Mul ->
             (match P.product ps with Some q -> E.lemma_product ps xs q r | None -> ())
           | A.Sub -> E.lemma_subtract ps xs p r
           | _ -> ()))
     | _ -> ())

and lemma_linearize_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (fuel:nat) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ I.integer_sorts ss /\
                    Some? (A.linearize_args fuel args))
          (ensures E.denotations (Some?.v (A.linearize_args fuel args))
            (L.map of_int (I.numbers s model.integers ss
              (T.evaluate_arguments_at s bc model other scope rho args ss)))
            (valuation s bc model other scope rho))
          (decreases %[fuel; L.length args + 1]) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    lemma_linearize s bc model other scope rho fuel a (Some?.v (A.linearize fuel a));
    lemma_linearize_arguments s bc model other scope rho fuel rest tail
  | _, _ -> ()

let lemma_integer_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.int_s /\ get_sort b == A.int_s)
          (ensures integer s bc model other scope rho a == integer s bc model other scope rho b <==>
                   T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b) =
  I.lemma_value s model.integers (T.evaluate_at s bc model other scope rho a);
  I.lemma_value s model.integers (T.evaluate_at s bc model other scope rho b)

let lemma_comparison (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (e a b:expr) (r:A.relation)
  : Lemma (requires D.scoped scope e /\ A.comparison e == Some (r, a, b) /\
                    get_sort a == A.int_s)
          (ensures T.truth_at s bc model other scope rho e <==>
            E.numeric_relation r (of_int (integer s bc model other scope rho a))
                                 (of_int (integer s bc model other scope rho b))) =
  match e with
  | App f [x; y] ->
    V.lemma_sort_eq (get_sort x) A.int_s;
    V.lemma_sort_eq (get_sort y) A.int_s;
    if r = A.Eq then (
      T.lemma_equality_at s bc model other scope rho a b;
      lemma_integer_equality s bc model other scope rho a b)
    else (
      assert (I.classify f == I.Compare r);
      lemma_application s bc model other scope rho f [x; y];
      match r with A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> ())
  | _ -> ()

(* `R.constraint_of` at a comparison, unfolded once: an equation has no
   constraint, and otherwise the polynomial is the oriented difference
   (`A.oriented`) of the two linearized sides. A separate lemma, so that the
   comparison case of `lemma_constraint` does not unfold `constraint_of` in
   its own larger context. *)
let lemma_constraint_of_comparison (fuel:nat) (positive:bool) (e a b:expr) (r:A.relation)
                                   (p:A.contribution)
  : Lemma (requires ~(e = Z3.Proof.Clause.true_expr || e = Z3.Proof.Clause.false_expr) /\
                    A.comparison e == Some (r, a, b) /\ R.constraint_of fuel positive e == Some p)
          (ensures r <> A.Eq /\ Some? (A.linearize 64 a) /\ Some? (A.linearize 64 b) /\
                   p.P.poly == fst (A.oriented positive r (Some?.v (A.linearize 64 a))
                                                         (Some?.v (A.linearize 64 b)))) =
  ()

(* The value of that polynomial, from `E.lemma_oriented`: the precondition of
   `R.lemma_scaled_relation`, proved apart from the larger context of
   `lemma_constraint`. *)
let lemma_oriented_constraint (positive:bool) (r:A.relation) (pa pb:A.poly) (p:A.contribution)
                              (x y:real) (v:expr -> real)
  : Lemma (requires p.P.poly == fst (A.oriented positive r pa pb) /\
                    E.denotes pa x v /\ E.denotes pb y v)
          (ensures P.value p.P.poly v == of_int p.P.poly.denom *. E.difference positive r x y) =
  E.lemma_oriented positive r pa pb x y v

let rec lemma_constraint (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (fuel:nat) (positive:bool) (e:expr) (p:A.contribution)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort /\
                    integer_formula fuel e /\ R.constraint_of fuel positive e == Some p)
          (ensures P.holds p (valuation s bc model other scope rho) <==>
            (if positive then T.truth_at s bc model other scope rho e
             else ~(T.truth_at s bc model other scope rho e)))
          (decreases fuel) =
  if e = Z3.Proof.Clause.true_expr || e = Z3.Proof.Clause.false_expr then
    (match e with App f [] -> T.lemma_evaluate_core_at s bc model other scope rho f [] | _ -> ())
  else match e with
  | App f [a] ->
    lemma_constraint s bc model other scope rho (fuel - 1) (not positive) a p;
    T.lemma_evaluate_core_at s bc model other scope rho f [a]
  | _ ->
    (match A.comparison e with
     | Some (r, a, b) ->
       lemma_constraint_of_comparison fuel positive e a b r p;
       let pa = Some?.v (A.linearize 64 a) in
       let pb = Some?.v (A.linearize 64 b) in
       lemma_linearize s bc model other scope rho 64 a pa;
       lemma_linearize s bc model other scope rho 64 b pb;
       let x = of_int (integer s bc model other scope rho a) in
       let y = of_int (integer s bc model other scope rho b) in
       let v = valuation s bc model other scope rho in
       lemma_oriented_constraint positive r pa pb p x y v;
       R.lemma_scaled_relation positive r p.poly.denom (P.value p.poly v) x y;
       lemma_comparison s bc model other scope rho e a b r
     | None -> ())

let lemma_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (e:expr) (p:A.poly)
  : Lemma (requires D.scoped scope e /\ integer_formula 16 e /\ R.equation_of e == Some p)
          (ensures T.truth_at s bc model other scope rho e <==>
                   P.value p (valuation s bc model other scope rho) == 0.0R) =
  match A.comparison e with
  | Some (A.Eq, a, b) ->
    let pa = Some?.v (A.linearize 64 a) in
    let pb = Some?.v (A.linearize 64 b) in
    let x = of_int (integer s bc model other scope rho a) in
    let y = of_int (integer s bc model other scope rho b) in
    let v = valuation s bc model other scope rho in
    lemma_linearize s bc model other scope rho 64 a pa;
    lemma_linearize s bc model other scope rho 64 b pb;
    E.lemma_denotes_negative pb y v;
    E.lemma_denotes_add pa (P.scale (-1) 1 pb) x (0.0R -. y) v;
    R.lemma_denotes_zero p (x +. (0.0R -. y)) v;
    lemma_comparison s bc model other scope rho e a b A.Eq
  | _ -> ()

let lemma_constant_equation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (scope:list sort) (rho:V.environment base (S.signature s) scope)
                            (e result:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope result /\
                    integer_formula 16 e /\ R.constant_equation e result)
          (ensures T.evaluate_at s bc model other scope rho e ==
                   T.evaluate_at s bc model other scope rho result) =
  let p = Some?.v (R.equation_of e) in
  let v = valuation s bc model other scope rho in
  lemma_equation s bc model other scope rho e p;
  P.lemma_collect p.mono [] v;
  P.lemma_all_zero (P.collect p.mono []) v;
  (match result with
   | App f [] -> T.lemma_evaluate_core_at s bc model other scope rho f []
   | _ -> ());
  T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho e);
  T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho result)

let lemma_arithmetic_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ arithmetic_equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b) =
  let v = valuation s bc model other scope rho in
  if get_sort a = A.int_s && get_sort b = A.int_s then (
    let p = Some?.v (A.linearize 64 a) in
    let q = Some?.v (A.linearize 64 b) in
    lemma_linearize s bc model other scope rho 64 a p;
    lemma_linearize s bc model other scope rho 64 b q;
    R.lemma_same_polynomial p q (v a) (v b) v;
    lemma_integer_equality s bc model other scope rho a b)
  else if R.constant_equation a b then
    lemma_constant_equation s bc model other scope rho a b
  else if R.constant_equation b a then
    lemma_constant_equation s bc model other scope rho b a
  else (
    if R.boolean_equivalent a b then (
      let p = Some?.v (R.constraint_of 16 true a) in
      let q = Some?.v (R.constraint_of 16 true b) in
      lemma_constraint s bc model other scope rho 16 true a p;
      lemma_constraint s bc model other scope rho 16 true b q;
      R.lemma_same_constraint p q v)
    else (
      let p = Some?.v (R.equation_of a) in
      let q = Some?.v (R.equation_of b) in
      lemma_equation s bc model other scope rho a p;
      lemma_equation s bc model other scope rho b q;
      R.lemma_equation_polynomials p q v);
    T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho a);
    T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho b))

let rec lemma_constant_boolean (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (fuel:nat) (e:expr) (v:bool)
  : Lemma (requires D.scoped scope e /\ constant_boolean fuel e == Some v)
          (ensures T.truth_at s bc model other scope rho e == v)
          (decreases %[fuel; 0]) =
  assert (fuel > 0 /\ get_sort e == bool_sort);
  if arithmetic_equivalent e Z3.Proof.Clause.true_expr then (
    lemma_arithmetic_equivalent s bc model other scope rho e Z3.Proof.Clause.true_expr;
    match Z3.Proof.Clause.true_expr with
    | App f [] -> T.lemma_evaluate_core_at s bc model other scope rho f [] | _ -> ())
  else if arithmetic_equivalent e Z3.Proof.Clause.false_expr then (
    lemma_arithmetic_equivalent s bc model other scope rho e Z3.Proof.Clause.false_expr;
    match Z3.Proof.Clause.false_expr with
    | App f [] -> T.lemma_evaluate_core_at s bc model other scope rho f [] | _ -> ())
  else match e with
  | App f args ->
    T.lemma_evaluate_core_at s bc model other scope rho f args;
    (match T.classify f, args with
     | T.Negation, [a] ->
       lemma_constant_boolean s bc model other scope rho (fuel - 1) a
         (Some?.v (constant_boolean (fuel - 1) a))
     | T.Implication, [a; b] | T.Equality _, [a; b] ->
       lemma_constant_boolean s bc model other scope rho (fuel - 1) a
         (Some?.v (constant_boolean (fuel - 1) a));
       lemma_constant_boolean s bc model other scope rho (fuel - 1) b
         (Some?.v (constant_boolean (fuel - 1) b));
       if T.classify f = T.Equality bool_sort then
         T.lemma_boolean_equality_at s bc model other scope rho a b
     | T.Choice _, [c; a; b] ->
       assert (T.classify f == T.Choice bool_sort);
       T.lemma_boolean_choice_at s bc model other scope rho f c a b;
       lemma_constant_boolean s bc model other scope rho (fuel - 1) c
         (Some?.v (constant_boolean (fuel - 1) c));
       lemma_constant_boolean s bc model other scope rho (fuel - 1) a
         (Some?.v (constant_boolean (fuel - 1) a));
       lemma_constant_boolean s bc model other scope rho (fuel - 1) b
         (Some?.v (constant_boolean (fuel - 1) b)); ()
     | T.Nary _, _ ->
       lemma_constant_boolean_args s bc model other scope rho (fuel - 1) args f.domain
         (Some?.v (constant_boolean_args (fuel - 1) args))
     | _, _ -> ())
  | _ -> ()

and lemma_constant_boolean_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (fuel:nat) (args:list expr) (ss:list sort) (vs:list bool)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ T.boolean_sorts ss /\
                    constant_boolean_args fuel args == Some vs)
          (ensures T.boolean_values s bc ss
            (T.evaluate_arguments_at s bc model other scope rho args ss) == vs)
          (decreases %[fuel; L.length args + 1]) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    lemma_constant_boolean s bc model other scope rho fuel a (L.hd vs);
    lemma_constant_boolean_args s bc model other scope rho fuel rest tail (L.tl vs)
  | _, _ -> ()

let lemma_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ equivalent a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b) =
  if arithmetic_equivalent a b then lemma_arithmetic_equivalent s bc model other scope rho a b
  else (
    lemma_constant_boolean s bc model other scope rho 64 a (Some?.v (constant_boolean 64 a));
    lemma_constant_boolean s bc model other scope rho 64 b (Some?.v (constant_boolean 64 b));
    T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho a);
    T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho b))

(* Typed-root G2: the Farkas replay's model side is a GHOST specification
   (T.truth is ghost). The executable certificate check below
   (certificate_inputs, check_contradiction) stays Tot. *)
let rec lemma_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
          (decreases fuel) =
  match e with
  | App f [q] ->
    T.lemma_evaluate_core s bc model other f [q];
    lemma_literal s bc model other (fuel - 1) (not positive) q p rel a b
  | _ -> lemma_comparison s bc model other [] (T.empty_environment (S.signature s)) e a b rel

let lemma_prepare_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (c:A.coefficient) (positive:bool) (e:expr) (out:A.contribution)
  : Lemma (requires D.scoped [] e /\ (fst c == 0 \/ integer_formula 16 e) /\
                    A.prepare_literal c positive e == Some out /\
                    satisfied s bc model other positive e)
          (ensures P.holds out (valuation s bc model other [] (T.empty_environment (S.signature s)))) =
  if fst c = 0 then ()
  else
    let p, rel, a, b = Some?.v (A.literal 16 positive e) in
    lemma_literal s bc model other 16 positive e p rel a b;
    let pa = Some?.v (A.linearize 256 a) in
    let pb = Some?.v (A.linearize 256 b) in
    let rho = T.empty_environment (S.signature s) in
    lemma_linearize s bc model other [] rho 256 a pa;
    lemma_linearize s bc model other [] rho 256 b pb;
    let nx = integer s bc model other [] rho a in
    let ny = integer s bc model other [] rho b in
    E.lemma_weighted c p rel true pa pb (of_int nx) (of_int ny) nx ny
      (valuation s bc model other [] rho)

let rec lemma_prepare (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (xs:list (bool & expr)) (cs:list A.coefficient) (ps:list A.contribution)
  : Lemma (requires certificate_inputs xs cs /\ A.prepare xs cs == Some ps /\
                    assumptions_hold s bc model other xs)
          (ensures P.all_hold ps (valuation s bc model other [] (T.empty_environment (S.signature s))))
          (decreases xs) =
  match xs, cs with
  | (positive, e) :: rest, c :: tail ->
    lemma_prepare_literal s bc model other c positive e (Some?.v (A.prepare_literal c positive e));
    lemma_prepare s bc model other rest tail (Some?.v (A.prepare rest tail))
  | _, _ -> ()

let lemma_check_contradiction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (xs:list (bool & expr)) (cs:list A.coefficient)
  : Lemma (requires check_contradiction xs cs /\ assumptions_hold s bc model other xs)
          (ensures False) =
  let ps = Some?.v (A.prepare xs cs) in
  lemma_prepare s bc model other xs cs ps;
  P.lemma_accepts_sound ps (valuation s bc model other [] (T.empty_environment (S.signature s)))

(* ---------------------------------------------------------------------- *)
(* Single canonical Int operations read back through the integer carrier,  *)
(* at any scope. Operands are never linearized: an Int operand (an opaque   *)
(* application, a nonlinear product, a sum) is only its scalar value.       *)
(* ---------------------------------------------------------------------- *)

(* The canonical Int numeral n: no arguments, op_num_rational [n; 1] at Int. *)
let lemma_int_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (n:int) (e:expr)
  : Lemma (requires D.scoped scope e /\ int_numeral n e)
          (ensures get_sort e == A.int_s /\ integer s bc model other scope rho e == n) =
  match e with
  | App k [] -> lemma_application s bc model other scope rho k []
  | _ -> ()

let lemma_int_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (f:func_decl) (a b:expr) (op:A.operation)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ I.classify f == I.Calculate op)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   (op == A.Add ==> integer s bc model other scope rho (App f [a; b]) ==
                                     integer s bc model other scope rho a + integer s bc model other scope rho b) /\
                   (op == A.Mul ==> integer s bc model other scope rho (App f [a; b]) ==
                                     integer s bc model other scope rho a * integer s bc model other scope rho b)) =
  match f.domain with
  | [ta; tb] ->
    V.lemma_sort_eq (get_sort a) ta;
    V.lemma_sort_eq (get_sort b) tb;
    lemma_application s bc model other scope rho f [a; b];
    let va = T.evaluate_at s bc model other scope rho a in
    let vb = T.evaluate_at s bc model other scope rho b in
    assert_norm (T.evaluate_arguments_at s bc model other scope rho [a; b] [A.int_s; A.int_s] == [va; vb]);
    assert_norm (I.numbers s model.T.integers [A.int_s; A.int_s] [va; vb] ==
                 [I.number s model.T.integers va; I.number s model.T.integers vb]);
    let na = I.number s model.T.integers va in
    let nb = I.number s model.T.integers vb in
    if op = A.Add then
      assert_norm (I.calculate A.Add [na; nb] == na + nb)
    else if op = A.Mul then
      assert_norm (I.calculate A.Mul [na; nb] == na * nb)
  | _ -> ()

(* The value of (-1) * y is the negated value of y. *)
let lemma_negated_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (e y:expr)
  : Lemma (requires D.scoped scope e /\ negated_operand e == Some y)
          (ensures D.scoped scope y /\ get_sort y == A.int_s /\ get_sort e == A.int_s /\
                   integer s bc model other scope rho e == - (integer s bc model other scope rho y)) =
  match e with
  | App g [k; _] ->
    lemma_int_binary s bc model other scope rho g k y A.Mul;
    lemma_int_numeral s bc model other scope rho (-1) k
  | _ -> ()

(* The value of the difference, in either operand order, is the difference
   of the values. *)
#push-options "--z3rlimit 40"
let lemma_difference (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (e x y:expr)
  : Lemma (requires D.scoped scope e /\ difference e == Some (x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\ get_sort x == A.int_s /\ get_sort y == A.int_s /\
                   get_sort e == A.int_s /\
                   integer s bc model other scope rho e ==
                   integer s bc model other scope rho x - integer s bc model other scope rho y) =
  match e with
  | App f [a; b] ->
    lemma_int_binary s bc model other scope rho f a b A.Add;
    (match negated_operand b with
     | Some z ->
       assert (x == a /\ y == z);
       lemma_negated_operand s bc model other scope rho b y
     | None ->
       assert (x == b);
       lemma_negated_operand s bc model other scope rho a y)
  | _ -> ()
#pop-options

(* A canonical Int comparison l REL r, read on the integer values. *)
let lemma_int_comparison (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (c:expr) (rel:A.relation) (l r:expr)
  : Lemma (requires D.scoped scope c /\ A.comparison c == Some (rel, l, r) /\ get_sort l == A.int_s)
          (ensures D.scoped scope l /\ D.scoped scope r /\ get_sort r == A.int_s /\
                   (T.truth_at s bc model other scope rho c <==>
                    I.compare rel (integer s bc model other scope rho l) (integer s bc model other scope rho r))) =
  match c with
  | App f [_; _] ->
    V.lemma_sort_eq (get_sort r) A.int_s;
    lemma_comparison s bc model other scope rho c l r rel
  | _ -> ()
