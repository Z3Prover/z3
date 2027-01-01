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
type operation =
  | Quotient
  | Remainder
  | Other
  | SignedRemainder

let operation_typed (f:func_decl) (op:operation) : bool =
  match op with
  | Quotient | Remainder | SignedRemainder -> f.domain = [A.int_s; A.int_s] && f.range = A.int_s
  | Other -> true

let canonical (f:func_decl) (remainder:bool) : bool =
  f.decl_name = (if remainder then "mod" else "div") &&
  f.interp = Some (if remainder then IDV.op_mod else IDV.op_idiv) &&
  f.domain = [A.int_s; A.int_s] && f.range = A.int_s && f.int_params = []

let canonical_signed_remainder (f:func_decl) : bool =
  f.decl_name = "rem" && f.interp = Some IDV.op_rem &&
  f.domain = [A.int_s; A.int_s] && f.range = A.int_s && f.int_params = []

let classify (f:func_decl) : op:operation{operation_typed f op} =
  if canonical f false then Quotient
  else if canonical f true then Remainder
  else if canonical_signed_remainder f then SignedRemainder
  else Other

(* Canonical declarations, as the checkers write them. *)
let quotient_decl : func_decl = {
  decl_name = "div"; domain = [A.int_s; A.int_s]; range = A.int_s;
  interp = Some IDV.op_idiv; int_params = [];
}

let remainder_decl : func_decl = {
  decl_name = "mod"; domain = [A.int_s; A.int_s]; range = A.int_s;
  interp = Some IDV.op_mod; int_params = [];
}

let signed_remainder_decl : func_decl = {
  decl_name = "rem"; domain = [A.int_s; A.int_s]; range = A.int_s;
  interp = Some IDV.op_rem; int_params = [];
}

val lemma_classify_canonical ()
  : Lemma (classify quotient_decl == Quotient /\ classify remainder_decl == Remainder /\
           classify signed_remainder_decl == SignedRemainder)

let quotient_of (x y:int) : int = if y = 0 then 0 else x / y
let remainder_of (x y:int) : int = if y = 0 then 0 else x % y
let signed_remainder_of (x y:int) : int =
  if y < 0 then -remainder_of x y else remainder_of x y

(* The Euclidean facts the guarded clauses read. *)
val lemma_euclid (x d:int)
  : Lemma (requires d <> 0)
          (ensures x == d * quotient_of x d + remainder_of x d /\
                   0 <= remainder_of x d /\
                   (d > 0 ==> remainder_of x d <= d - 1) /\
                   (d < 0 ==> remainder_of x d <= (-d) - 1))

let division_meaning (#base:sort -> Type0) (s:S.checked_schema) (integers:I.carrier base)
                     (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
                     (v:V.value base (S.signature s) f.range) : prop =
  match classify f with
  | Quotient ->
    (match xs with
     | [x; y] -> ~(I.number s integers y == 0) ==>
                 I.number s integers v == quotient_of (I.number s integers x) (I.number s integers y)
     | _ -> True)
  | Remainder ->
    (match xs with
     | [x; y] -> ~(I.number s integers y == 0) ==>
                 I.number s integers v == remainder_of (I.number s integers x) (I.number s integers y)
     | _ -> True)
  | SignedRemainder ->
    (match xs with
     | [x; y] -> ~(I.number s integers y == 0) ==>
                 I.number s integers v == signed_remainder_of (I.number s integers x) (I.number s integers y)
     | _ -> True)
  | Other -> True

let signed_remainder_zero_case (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (x y:V.value base (S.signature s) A.int_s) : prop =
  I.number s model.T.integers y == 0 ==>
  T.application s bc model other signed_remainder_decl [x; y] ==
  T.application s bc model other remainder_decl [x; y]

let signed_remainder_zero_law (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) : prop =
  forall (x y:V.value base (S.signature s) A.int_s). signed_remainder_zero_case s bc model other x y

let division_laws (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) : prop =
  (forall (f:func_decl) (xs:V.arguments base (S.signature s) f.domain).
    division_meaning s model.T.integers f xs (T.application s bc model other f xs)) /\
  signed_remainder_zero_law s bc model other

(* ---------------------------------------------------------------------- *)
(* Classified division operators are theory operators                        *)
(* ---------------------------------------------------------------------- *)

let theory_tag (f:func_decl) : bool =
  f.interp = Some IDV.op_idiv || f.interp = Some IDV.op_mod || f.interp = Some IDV.op_rem

val lemma_classified_tag (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures theory_tag f)

val lemma_classified_not_registered (s:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures not (L.mem f (S.signature s)))

val lemma_classified_not_core (f:func_decl)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other)

val lemma_no_recognizer (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_recognizer f cs))

val lemma_no_accessor (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_accessor f cs))

val lemma_division_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.application s bc model other f xs == other.V.application f xs)

let division_agreement (#base:sort -> Type0) (s:S.checked_schema)
                       (other newer:V.interpretation base (S.signature s)) : prop =
  forall (f:func_decl) (xs:V.arguments base (S.signature s) f.domain).
    ~(Other? (classify f)) ==> newer.V.application f xs == other.V.application f xs

val lemma_division_laws_transfer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (model:T.scalar_model base)
                                 (other newer:V.interpretation base (S.signature s))
  : Lemma (requires division_laws s bc model other /\ division_agreement s other newer)
          (ensures division_laws s bc model newer)

val lemma_evaluate_division_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ ~(Other? (classify f)))
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
                   T.application s bc model other f
                     (T.evaluate_arguments_at s bc model other scope rho args f.domain))

val lemma_binary_congruence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
                   T.evaluate s bc model other (App f [c; d]))

val lemma_quotient_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
                                (AR.integer s bc model other scope rho b)))

val lemma_remainder_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
                                 (AR.integer s bc model other scope rho b)))

val lemma_signed_remainder_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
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
                                        (AR.integer s bc model other scope rho b)))

val lemma_signed_remainder_zero_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (f:func_decl) (a b:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope (App f [a; b]) /\
                    classify f == SignedRemainder /\ AR.integer s bc model other scope rho b == 0)
          (ensures D.scoped scope (App remainder_decl [a; b]) /\
                   T.evaluate_at s bc model other scope rho (App f [a; b]) ==
                   T.evaluate_at s bc model other scope rho (App remainder_decl [a; b]))

let quotient_arguments (e:expr) : option (expr & expr) =
  match e with
  | App f [x; d] -> if classify f = Quotient then Some (x, d) else None
  | _ -> None

let remainder_arguments (e:expr) : option (expr & expr) =
  match e with
  | App f [x; d] -> if classify f = Remainder then Some (x, d) else None
  | _ -> None

(* The value of a canonical Int numeral. *)
let numeral_of (e:expr) : option int =
  match e with
  | App k [] -> (match I.classify k with I.Numeral n -> Some n | _ -> None)
  | _ -> None

(* The guard literal d = 0: the canonical Int equality of d and the canonical
   Int numeral 0, in this orientation; or `false` when d is a nonzero numeral
   (z3 simplifies the guard of a constant divisor away). *)
let zero_guard (d lit:expr) : bool =
  (match lit with
   | App f [a; z] -> f = R.eq_decl A.int_s && a = d && AR.int_numeral 0 z
   | _ -> false) ||
  (lit = R.false_expr && (match numeral_of d with Some n -> n <> 0 | None -> false))

(* The guard literals d <= 0 (rel = Le) and d >= 0 (rel = Ge): a canonical
   Int comparison of d against the canonical Int numeral 0, or `false` when d
   is a numeral that falsifies it. *)
let sign_guard (rel:A.relation) (d lit:expr) : bool =
  (match A.comparison lit with
   | Some (r, a, z) ->
     (rel = A.Le || rel = A.Ge) && r = rel && get_sort a = A.int_s && a = d && AR.int_numeral 0 z
   | None -> false) ||
  (lit = R.false_expr &&
   (match numeral_of d with
    | Some n -> (rel = A.Le && n > 0) || (rel = A.Ge && n < 0)
    | None -> false))

val lemma_zero_guard (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (d lit:expr)
  : Lemma (requires D.scoped scope lit /\ zero_guard d lit)
          (ensures D.scoped scope d /\ get_sort d == A.int_s /\
                   (T.truth_at s bc model other scope rho lit <==>
                    AR.integer s bc model other scope rho d == 0))

val lemma_sign_guard (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (rel:A.relation) (d lit:expr)
  : Lemma (requires D.scoped scope lit /\ sign_guard rel d lit)
          (ensures D.scoped scope d /\ get_sort d == A.int_s /\
                   (T.truth_at s bc model other scope rho lit <==>
                    I.compare rel (AR.integer s bc model other scope rho d) 0))

val lemma_quotient_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (e x d:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope e /\ quotient_arguments e == Some (x, d))
          (ensures D.scoped scope x /\ D.scoped scope d /\ get_sort x == A.int_s /\ get_sort d == A.int_s /\
                   get_sort e == A.int_s /\
                   (~(AR.integer s bc model other scope rho d == 0) ==>
                    AR.integer s bc model other scope rho e ==
                    quotient_of (AR.integer s bc model other scope rho x) (AR.integer s bc model other scope rho d)))

val lemma_remainder_arguments (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (e x d:expr)
  : Lemma (requires division_laws s bc model other /\ D.scoped scope e /\ remainder_arguments e == Some (x, d))
          (ensures D.scoped scope x /\ D.scoped scope d /\ get_sort x == A.int_s /\ get_sort d == A.int_s /\
                   get_sort e == A.int_s /\
                   (~(AR.integer s bc model other scope rho d == 0) ==>
                    AR.integer s bc model other scope rho e ==
                    remainder_of (AR.integer s bc model other scope rho x) (AR.integer s bc model other scope rho d)))
