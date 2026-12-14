module Z3.Arith.Real.RewriteCast

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module AS = Z3.Arith.Linear.Semantics
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module F = Z3.Arith.Real.RewriteFloor
module IG = Z3.Arith.RewriteIntegral
module I = Z3.Arith.Integer.Semantics
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_scoped_to_real (scope:list sort) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == A.int_s)
          (ensures D.scoped scope (to_real e) /\ get_sort (to_real e) == A.real_s) =
  assert_norm (sort_eq A.int_s A.int_s);
  assert (sorts_match [e] RL.to_real_decl.domain);
  assert (D.scoped_args scope [e])

let lemma_scoped_to_int (scope:list sort) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == A.real_s)
          (ensures D.scoped scope (to_int e) /\ get_sort (to_int e) == A.int_s) =
  assert_norm (sort_eq A.real_s A.real_s);
  assert (sorts_match [e] RL.to_int_decl.domain);
  assert (D.scoped_args scope [e])

let lemma_scoped_difference (scope:list sort) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.real_s /\ get_sort b == A.real_s)
          (ensures D.scoped scope (difference a b) /\ get_sort (difference a b) == A.real_s) =
  assert_norm (sort_eq A.real_s A.real_s);
  assert (sorts_match [b] [A.real_s]);
  assert (sorts_match [a; b] RL.real_minus_decl.domain);
  assert (D.scoped_args scope [b]);
  assert (D.scoped_args scope [a; b])

let lemma_real_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (reals:RL.carrier base) (scope:list sort)
                     (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.real_s /\ get_sort b == A.real_s /\ LIN.real_equivalent a b)
          (ensures RL.real_at s bc model other reals scope rho a ==
                   RL.real_at s bc model other reals scope rho b) =
  LIN.lemma_real_equivalent s bc model other reals scope rho a b

let lemma_floor_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (reals:RL.carrier base) (scope:list sort)
                        (rho:V.environment base (S.signature s) scope) (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ D.scoped scope result /\
                    floor_numeral e result)
          (ensures F.floor_interval (RL.real_at s bc model other reals scope rho e)
                     (AR.integer s bc model other scope rho result)) =
  match e with
  | App f [] ->
    (match RL.classify f with
     | RL.Numeral n d ->
       RL.lemma_real_numeral_at s bc model other reals scope rho f n d;
       AR.lemma_int_numeral s bc model other scope rho (n / d) result;
       F.lemma_quotient n d
     | _ -> ())
  | _ -> ()

let lemma_floor_embedding (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ D.scoped scope result /\
                    get_sort e == A.real_s /\ floor_embedding e result)
          (ensures F.floor_interval (RL.real_at s bc model other reals scope rho e)
                     (AR.integer s bc model other scope rho result)) =
  RL.lemma_classify_canonical ();
  lemma_scoped_to_real scope result;
  lemma_real_value s bc model other reals scope rho e (to_real result);
  RL.lemma_to_real_at s bc model other reals scope rho RL.to_real_decl result;
  F.lemma_integer (AR.integer s bc model other scope rho result)

let lemma_floor_translation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (scope:list sort)
                            (rho:V.environment base (S.signature s) scope) (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ D.scoped scope result /\
                    get_sort e == A.real_s /\ get_sort result == A.int_s /\ floor_translation scope e result)
          (ensures F.floor_interval (RL.real_at s bc model other reals scope rho e)
                     (AR.integer s bc model other scope rho result)) =
  let r = Some?.v (first_floor 64 result) in
  lemma_scoped_to_int scope r;
  lemma_scoped_to_real scope (to_int r);
  lemma_scoped_to_real scope result;
  lemma_scoped_difference scope e (to_real result);
  lemma_scoped_difference scope r (to_real (to_int r));
  RL.lemma_classify_canonical ();
  assert_norm (RL.classify RL.to_int_decl == RL.ToInt);
  RL.lemma_to_int_at s bc model other reals scope rho RL.to_int_decl r;
  RL.lemma_to_real_at s bc model other reals scope rho RL.to_real_decl (to_int r);
  RL.lemma_to_real_at s bc model other reals scope rho RL.to_real_decl result;
  RL.lemma_real_binary_at s bc model other reals scope rho RL.real_minus_decl e (to_real result) A.Sub;
  RL.lemma_real_binary_at s bc model other reals scope rho RL.real_minus_decl r (to_real (to_int r)) A.Sub;
  lemma_real_value s bc model other reals scope rho
    (difference e (to_real result)) (difference r (to_real (to_int r)))

let lemma_integral_polynomial (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (reals:RL.carrier base) (scope:list sort)
                              (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    get_sort e == A.real_s /\ integral_polynomial e)
          (ensures exists (n:int). RL.real_at s bc model other reals scope rho e == of_int n) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let iv = AR.integer s bc model other scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  let agrees (term:expr)
    : Lemma (get_sort term == A.int_s ==> v term == of_int (iv term)) = () in
  FStar.Classical.forall_intro agrees;
  let p = Some?.v (PW.normalize 64 e) in
  PW.lemma_normalize scope v 64 e p;
  IG.lemma_integral_value p v iv;
  assert (RL.real_at s bc model other reals scope rho e == of_int (IG.integer_value p iv))

let lemma_floor_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (reals:RL.carrier base) (scope:list sort)
                       (rho:V.environment base (S.signature s) scope) (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ D.scoped scope result /\
                    floor_binary e result)
          (ensures F.floor_interval (RL.real_at s bc model other reals scope rho e)
                     (AR.integer s bc model other scope rho result)) =
  match e, result with
  | App f [x; y], App g [App fx [a]; App fy [b]] ->
    RL.lemma_to_int_at s bc model other reals scope rho fx x;
    RL.lemma_to_int_at s bc model other reals scope rho fy y;
    if integral_polynomial x then (
      lemma_integral_polynomial s bc model other reals scope rho x;
      F.lemma_integral_iff (RL.real_at s bc model other reals scope rho x)
        (AR.integer s bc model other scope rho (App fx [x])));
    if integral_polynomial y then (
      lemma_integral_polynomial s bc model other reals scope rho y;
      F.lemma_integral_iff (RL.real_at s bc model other reals scope rho y)
        (AR.integer s bc model other scope rho (App fy [y])));
    (match RL.classify f, I.classify g with
     | RL.Calculate A.Add, I.Calculate A.Add ->
       RL.lemma_real_binary_at s bc model other reals scope rho f x y A.Add;
       AR.lemma_int_binary s bc model other scope rho g (App fx [x]) (App fy [y]) A.Add;
       if integral_polynomial x then
         F.lemma_translation (RL.real_at s bc model other reals scope rho y)
           (AR.integer s bc model other scope rho (App fy [y]))
           (AR.integer s bc model other scope rho (App fx [x]))
       else
         F.lemma_translation (RL.real_at s bc model other reals scope rho x)
           (AR.integer s bc model other scope rho (App fx [x]))
           (AR.integer s bc model other scope rho (App fy [y]))
     | RL.Calculate A.Mul, I.Calculate A.Mul ->
       RL.lemma_real_binary_at s bc model other reals scope rho f x y A.Mul;
       AR.lemma_int_binary s bc model other scope rho g (App fx [x]) (App fy [y]) A.Mul;
       let ix = AR.integer s bc model other scope rho (App fx [x]) in
       let iy = AR.integer s bc model other scope rho (App fy [y]) in
       AS.lemma_of_int_product ix iy;
       F.lemma_integer (ix * iy)
     | _, _ -> ())
  | _, _ -> ()

let lemma_boolean_constant (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope) (b:bool)
  : Lemma (T.truth_at s bc model other scope rho (if b then R.true_expr else R.false_expr) == b) =
  match (if b then R.true_expr else R.false_expr) with
  | App f [] ->
    T.lemma_evaluate_core_at s bc model other scope rho f [];
    T.lemma_truth_boolean s bc b
  | _ -> ()

let lemma_integral_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:RL.carrier base) (scope:list sort)
                          (rho:V.environment base (S.signature s) scope) (e result:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ integral_numeral e result)
          (ensures ((exists (n:int). RL.real_at s bc model other reals scope rho e == of_int n) <==>
                    T.truth_at s bc model other scope rho result)) =
  match e with
  | App f [] ->
    (match RL.classify f with
     | RL.Numeral n d ->
       RL.lemma_real_numeral_at s bc model other reals scope rho f n d;
       F.lemma_rational_integral n d;
       lemma_boolean_constant s bc model other scope rho (n % d = 0)
     | _ -> ())
  | _ -> ()

let lemma_integral_definition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:RL.carrier base) (scope:list sort)
                             (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\ get_sort e == A.real_s)
          (ensures (T.truth_at s bc model other scope rho (integrality_definition e) <==>
                    (exists (n:int). RL.real_at s bc model other reals scope rho e == of_int n))) =
  RL.lemma_classify_canonical ();
  lemma_scoped_to_int scope e;
  lemma_scoped_to_real scope (to_int e);
  assert_norm (RL.classify RL.to_int_decl == RL.ToInt);
  RL.lemma_to_int_at s bc model other reals scope rho RL.to_int_decl e;
  RL.lemma_to_real_at s bc model other reals scope rho RL.to_real_decl (to_int e);
  F.lemma_integral_iff (RL.real_at s bc model other reals scope rho e)
    (AR.integer s bc model other scope rho (to_int e));
  RL.lemma_real_equality_at s bc model other reals scope rho (to_real (to_int e)) e

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  match a with
  | App f [e] ->
    (match RL.classify f with
     | RL.ToInt ->
       RL.lemma_to_int_at s bc model other reals scope rho f e;
       if floor_numeral e b then lemma_floor_numeral s bc model other reals scope rho e b
       else if floor_embedding e b then lemma_floor_embedding s bc model other reals scope rho e b
       else if floor_binary e b then lemma_floor_binary s bc model other reals scope rho e b
       else lemma_floor_translation s bc model other reals scope rho e b;
       F.lemma_unique (RL.real_at s bc model other reals scope rho e)
         (AR.integer s bc model other scope rho a) (AR.integer s bc model other scope rho b);
       AR.lemma_integer_equality s bc model other scope rho a b
     | RL.IsInt ->
       RL.lemma_is_int_at s bc model other reals scope rho f e;
       if b = R.true_expr && integral_polynomial e then (
         lemma_integral_polynomial s bc model other reals scope rho e;
         lemma_boolean_constant s bc model other scope rho true)
       else if integral_numeral e b then lemma_integral_numeral s bc model other reals scope rho e b
       else lemma_integral_definition s bc model other reals scope rho e;
       T.lemma_boolean_equality_at s bc model other scope rho a b;
       T.lemma_equality_at s bc model other scope rho a b
     | _ -> ())
  | _ -> ()
