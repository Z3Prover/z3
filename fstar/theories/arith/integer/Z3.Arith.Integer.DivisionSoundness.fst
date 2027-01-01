module Z3.Arith.Integer.DivisionSoundness

(* Sorted Int division laws (run e78cd96c, the guarded Int div/mod axioms of
   the Pulse arithmetic lemmas).

   The canonical Int `div` and `mod` (SMT-LIB Euclidean division: for a
   nonzero divisor y, x = y * (x div y) + (x mod y) and 0 <= x mod y < |y|)
   are classified here and nowhere else of the Sorted layers: Z3.Arith.Integer.Semantics
   and Z3.Semantics.Core pass them to `other` untouched, exactly like the
   Real operators of Z3.Arith.Real.Semantics. The laws are a hypothesis about that
   `other` interpretation, stated over the SAME Sorted interpretation and the
   same Int carrier (`model.T.integers`) as every other Int law:

     division_model s bc model other
       = for every classified div/mod application with a nonzero divisor the
         value is the F* quotient (x / y) resp. remainder (x % y) of the
         arguments' Int values.

   At zero, x div 0 and x mod 0 stay free, argument-dependent choices of
   `other`, as at Real; x rem 0 shares x mod 0's choice. Nothing here proves an
   identity between a division and its `div0`/`mod0` alias, and a clause that
   is only valid by the guard (d = 0, d <= 0, d >= 0) is only provable under
   the corresponding nonzero divisor.

   Derivation: Z3.Arith.Integer.DivisionAgreement derives `division_model` from R2 of ANY
   model of the typed root contract (TR.root_model; the root classes IntDiv,
   IntMod and IntRem of Z3.Semantics.Model), with R7 supplying zero coherence.
   The standard root model satisfies these jointly with R1-R7 and the Real laws.
   The model-contract change (the root class now
   fixes div/mod at a nonzero divisor) is documented in Z3.Semantics.Model. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module IDV = Z3.Ast.Tags
module R = Z3.Proof.Clause
module L = FStar.List.Tot

(* The canonical Int division declarations: exact name, kind tag, domain,
   range and parameters (what Z3.Native.Proof.marshal_declaration builds for
   Z3's `div` and `mod`). Everything else (another name or tag, a div over
   Real, a sort merely named Int, a parameter) is `Other`. *)
let lemma_classify_canonical ()
  : Lemma (classify quotient_decl == Quotient /\ classify remainder_decl == Remainder /\
           classify signed_remainder_decl == SignedRemainder) =
  assert_norm (classify quotient_decl == Quotient);
  assert_norm (classify remainder_decl == Remainder);
  assert_norm (classify signed_remainder_decl == SignedRemainder)

(* The meaning of a nonzero divisor: F*'s own Euclidean / and % on int (the
   SMT-LIB div and mod), as total functions (the zero divisor is never
   consulted: it carries no law). *)
let lemma_euclid (x d:int)
  : Lemma (requires d <> 0)
          (ensures x == d * quotient_of x d + remainder_of x d /\
                   0 <= remainder_of x d /\
                   (d > 0 ==> remainder_of x d <= d - 1) /\
                   (d < 0 ==> remainder_of x d <= (-d) - 1)) = ()

(* ---------------------------------------------------------------------- *)
(* The laws, over the Sorted interpretation                                 *)
(* ---------------------------------------------------------------------- *)

let lemma_classified_tag (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures theory_tag f) = ()

let lemma_classified_not_registered (s:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures not (L.mem f (S.signature s))) =
  lemma_classified_tag f;
  if L.mem f (S.signature s) then T.lemma_registered_constructor s f

let lemma_classified_not_core (f:func_decl)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other) =
  lemma_classified_tag f

let rec lemma_no_recognizer (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_recognizer f cs)) (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_no_recognizer f rest

let rec lemma_no_accessor (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_accessor f cs)) (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_no_accessor f rest

(* The Sorted layers pass every classified division operator to `other`. *)
let lemma_division_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.application s bc model other f xs == other.V.application f xs) =
  lemma_classified_not_core f;
  lemma_classified_not_registered s f;
  lemma_no_recognizer f s.S.cases;
  lemma_no_accessor f s.S.cases

(* An interpretation that agrees with `other` on every classified division
   operator inherits the division laws (the model overrides of the epsilon and
   dependent-Skolem routes only change uninterpreted witness symbols). *)
let lemma_zero_law_transfer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other newer:V.interpretation base (S.signature s))
  : Lemma (requires signed_remainder_zero_law s bc model other /\ division_agreement s other newer)
          (ensures signed_remainder_zero_law s bc model newer) =
  lemma_classify_canonical ();
  let aux (x y:V.value base (S.signature s) A.int_s)
    : Lemma (signed_remainder_zero_case s bc model newer x y) =
    lemma_division_application s bc model other signed_remainder_decl [x; y];
    lemma_division_application s bc model newer signed_remainder_decl [x; y];
    lemma_division_application s bc model other remainder_decl [x; y];
    lemma_division_application s bc model newer remainder_decl [x; y];
    assert (signed_remainder_zero_case s bc model other x y) in
  FStar.Classical.forall_intro_2 aux

let lemma_division_laws_transfer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (model:T.scalar_model base)
                                 (other newer:V.interpretation base (S.signature s))
  : Lemma (requires division_laws s bc model other /\ division_agreement s other newer)
          (ensures division_laws s bc model newer) =
  lemma_zero_law_transfer s bc model other newer;
  introduce forall (f:func_decl) (xs:V.arguments base (S.signature s) f.domain).
    division_meaning s model.T.integers f xs (T.application s bc model newer f xs)
  with (
    if Other? (classify f) then ()
    else (
      lemma_division_application s bc model other f xs;
      lemma_division_application s bc model newer f xs;
      assert (division_meaning s model.T.integers f xs (T.application s bc model other f xs))))

(* ---------------------------------------------------------------------- *)
(* The canonical operators at every scope and environment                    *)
(* ---------------------------------------------------------------------- *)

let lemma_evaluate_division_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ ~(Other? (classify f)))
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
                   T.application s bc model other f
                     (T.evaluate_arguments_at s bc model other scope rho args f.domain)) =
  lemma_classified_not_registered s f

let lemma_binary_congruence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl)
    (a:expr{D.scoped [] a /\ get_sort a == A.int_s})
    (b:expr{D.scoped [] b /\ get_sort b == A.int_s})
    (c:expr{D.scoped [] c /\ get_sort c == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
  : Lemma (requires classify f <> Other /\
                    D.scoped [] (App f [a; b]) /\ D.scoped [] (App f [c; d]) /\
                    T.evaluate s bc model other a == T.evaluate s bc model other c /\
                    T.evaluate s bc model other b == T.evaluate s bc model other d)
          (ensures T.evaluate s bc model other (App f [a; b]) ==
                   T.evaluate s bc model other (App f [c; d])) =
  let rho = T.empty_environment (S.signature s) in
  lemma_evaluate_division_at s bc model other [] rho f [a; b];
  lemma_evaluate_division_at s bc model other [] rho f [c; d]

(* The division law of one application div a b at an arbitrary scope and
   environment: its operands are Int terms of the scope, and a nonzero value
   of b gives the quotient of the operands' values. *)
let lemma_quotient_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (f:func_decl) (a b:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope (App f [a; b]) /\
                    classify f == Quotient)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   (~(AR.integer s bc model other scope rho b == 0) ==>
                    AR.integer s bc model other scope rho (App f [a; b]) ==
                    quotient_of (AR.integer s bc model other scope rho a)
                                (AR.integer s bc model other scope rho b))) =
  V.lemma_sort_eq (get_sort a) A.int_s;
  V.lemma_sort_eq (get_sort b) A.int_s;
  lemma_evaluate_division_at s bc model other scope rho f [a; b];
  let va = T.evaluate_at s bc model other scope rho a in
  let vb = T.evaluate_at s bc model other scope rho b in
  let xs = T.evaluate_arguments_at s bc model other scope rho [a; b] f.domain in
  assert_norm (T.evaluate_arguments_at s bc model other scope rho [a; b] [A.int_s; A.int_s] == [va; vb]);
  assert (xs == [va; vb]);
  assert (division_meaning s model.T.integers f xs (T.application s bc model other f xs))

let lemma_remainder_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (f:func_decl) (a b:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope (App f [a; b]) /\
                    classify f == Remainder)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   (~(AR.integer s bc model other scope rho b == 0) ==>
                    AR.integer s bc model other scope rho (App f [a; b]) ==
                    remainder_of (AR.integer s bc model other scope rho a)
                                 (AR.integer s bc model other scope rho b))) =
  V.lemma_sort_eq (get_sort a) A.int_s;
  V.lemma_sort_eq (get_sort b) A.int_s;
  lemma_evaluate_division_at s bc model other scope rho f [a; b];
  let va = T.evaluate_at s bc model other scope rho a in
  let vb = T.evaluate_at s bc model other scope rho b in
  let xs = T.evaluate_arguments_at s bc model other scope rho [a; b] f.domain in
  assert_norm (T.evaluate_arguments_at s bc model other scope rho [a; b] [A.int_s; A.int_s] == [va; vb]);
  assert (xs == [va; vb]);
  assert (division_meaning s model.T.integers f xs (T.application s bc model other f xs))

let lemma_signed_remainder_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (f:func_decl) (a b:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope (App f [a; b]) /\
                    classify f == SignedRemainder)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   (~(AR.integer s bc model other scope rho b == 0) ==>
                    AR.integer s bc model other scope rho (App f [a; b]) ==
                    signed_remainder_of (AR.integer s bc model other scope rho a)
                                        (AR.integer s bc model other scope rho b))) =
  V.lemma_sort_eq (get_sort a) A.int_s;
  V.lemma_sort_eq (get_sort b) A.int_s;
  lemma_evaluate_division_at s bc model other scope rho f [a; b];
  let va = T.evaluate_at s bc model other scope rho a in
  let vb = T.evaluate_at s bc model other scope rho b in
  let xs = T.evaluate_arguments_at s bc model other scope rho [a; b] f.domain in
  assert_norm (T.evaluate_arguments_at s bc model other scope rho [a; b] [A.int_s; A.int_s] == [va; vb]);
  assert (xs == [va; vb]);
  assert (division_meaning s model.T.integers f xs (T.application s bc model other f xs))

let lemma_signed_remainder_zero_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (f:func_decl) (a b:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope (App f [a; b]) /\
                    classify f == SignedRemainder /\ AR.integer s bc model other scope rho b == 0)
          (ensures D.scoped scope (App remainder_decl [a; b]) /\
                   T.evaluate_at s bc model other scope rho (App f [a; b]) ==
                   T.evaluate_at s bc model other scope rho (App remainder_decl [a; b])) =
  lemma_signed_remainder_at s bc model other scope rho f a b;
  assert (f == signed_remainder_decl);
  lemma_classify_canonical ();
  lemma_evaluate_division_at s bc model other scope rho f [a; b];
  lemma_evaluate_division_at s bc model other scope rho remainder_decl [a; b];
  let va = T.evaluate_at s bc model other scope rho a in
  let vb = T.evaluate_at s bc model other scope rho b in
  assert_norm (T.evaluate_arguments_at s bc model other scope rho [a; b] [A.int_s; A.int_s] == [va; vb]);
  assert (I.number s model.T.integers vb == 0);
  assert (signed_remainder_zero_case s bc model other va vb);
  assert (T.application s bc model other signed_remainder_decl [va; vb] ==
          T.application s bc model other remainder_decl [va; vb])

(* ---------------------------------------------------------------------- *)
(* Atoms of the guarded clauses                                              *)
(* ---------------------------------------------------------------------- *)

(* x and d of a canonical div x d / mod x d (by declaration identity only). *)
(* A canonical numeral d is scoped everywhere, has its value, and the guard
   `false` is false. *)
let lemma_false_numeral_guard (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (d lit:expr)
  : Lemma (requires lit = R.false_expr /\ Some? (numeral_of d))
          (ensures D.scoped scope d /\ get_sort d == A.int_s /\
                   AR.integer s bc model other scope rho d == Some?.v (numeral_of d) /\
                   not (T.truth_at s bc model other scope rho lit)) =
  match d with
  | App k [] ->
    assert (D.scoped scope d);
    AR.lemma_int_numeral s bc model other scope rho (Some?.v (numeral_of d)) d;
    assert_norm (D.scoped scope R.false_expr);
    (match R.false_expr with
     | App f [] -> T.lemma_evaluate_core_at s bc model other scope rho f []
     | _ -> ())
  | _ -> ()

let lemma_zero_guard (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (d lit:expr)
  : Lemma (requires D.scoped scope lit /\ zero_guard d lit)
          (ensures D.scoped scope d /\ get_sort d == A.int_s /\
                   (T.truth_at s bc model other scope rho lit <==>
                    AR.integer s bc model other scope rho d == 0)) =
  if lit = R.false_expr && Some? (numeral_of d) && Some?.v (numeral_of d) <> 0 then
    lemma_false_numeral_guard s bc model other scope rho d lit
  else match lit with
  | App f [a; z] ->
    V.lemma_sort_eq (get_sort a) A.int_s;
    V.lemma_sort_eq (get_sort z) A.int_s;
    AR.lemma_int_numeral s bc model other scope rho 0 z;
    T.lemma_equality_at s bc model other scope rho a z;
    AR.lemma_integer_equality s bc model other scope rho a z
  | _ -> ()

let lemma_sign_guard (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (rel:A.relation) (d lit:expr)
  : Lemma (requires D.scoped scope lit /\ sign_guard rel d lit)
          (ensures D.scoped scope d /\ get_sort d == A.int_s /\
                   (T.truth_at s bc model other scope rho lit <==>
                    I.compare rel (AR.integer s bc model other scope rho d) 0)) =
  if lit = R.false_expr && Some? (numeral_of d) &&
     ((rel = A.Le && Some?.v (numeral_of d) > 0) || (rel = A.Ge && Some?.v (numeral_of d) < 0)) then
    lemma_false_numeral_guard s bc model other scope rho d lit
  else match A.comparison lit with
  | Some (r, a, z) ->
    AR.lemma_int_comparison s bc model other scope rho lit r a z;
    AR.lemma_int_numeral s bc model other scope rho 0 z
  | None -> ()

(* The values of div x d and mod x d under the laws, whatever the scope. *)
let lemma_quotient_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (e x d:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope e /\ quotient_arguments e == Some (x, d))
          (ensures D.scoped scope x /\ D.scoped scope d /\ get_sort x == A.int_s /\ get_sort d == A.int_s /\
                   get_sort e == A.int_s /\
                   (~(AR.integer s bc model other scope rho d == 0) ==>
                    AR.integer s bc model other scope rho e ==
                    quotient_of (AR.integer s bc model other scope rho x) (AR.integer s bc model other scope rho d))) =
  match e with
  | App f [a; b] -> lemma_quotient_at s bc model other scope rho f a b
  | _ -> ()

let lemma_remainder_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (e x d:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope e /\ remainder_arguments e == Some (x, d))
          (ensures D.scoped scope x /\ D.scoped scope d /\ get_sort x == A.int_s /\ get_sort d == A.int_s /\
                   get_sort e == A.int_s /\
                   (~(AR.integer s bc model other scope rho d == 0) ==>
                    AR.integer s bc model other scope rho e ==
                    remainder_of (AR.integer s bc model other scope rho x) (AR.integer s bc model other scope rho d))) =
  match e with
  | App f [a; b] -> lemma_remainder_at s bc model other scope rho f a b
  | _ -> ()
