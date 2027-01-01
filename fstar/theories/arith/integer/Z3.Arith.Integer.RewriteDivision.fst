module Z3.Arith.Integer.RewriteDivision

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module RM = Z3.Arith.Integer.RewriteModular
module RQ = Z3.Arith.Integer.RewriteQuotient
module PW = Z3.Arith.Integer.RewritePowerChoice
module RI = Z3.Arith.Integer.RewriteIndexed
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#push-options "--using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_unit_quotient (x k q:int)
  : Lemma (requires (k = 1 || k = -1) /\ q == x / k)
          (ensures q == (if k = 1 then x else -x)) = ()

let lemma_unit_remainder (x k r:int)
  : Lemma (requires (k = 1 || k = -1) /\ r == x % k)
          (ensures r == 0) = ()

let lemma_self_numeric (x:int)
  : Lemma (requires x <> 0) (ensures x / x == 1 /\ x % x == 0) = ()
#pop-options

let lemma_divisible_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (x:expr) (k:pos)
  : Lemma (requires D.scoped [] (App f [x]) /\ I.classify f == I.Divisible k)
          (ensures T.truth s bc model other (App f [x]) ==
                   (AR.integer s bc model other [] (T.empty_environment (S.signature s)) x % k = 0)) =
  let rho = T.empty_environment (S.signature s) in
  AR.lemma_application s bc model other [] rho f [x];
  let v : V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho x in
  assert_norm (T.evaluate_arguments_at s bc model other [] rho [x] [A.int_s] == [v]);
  T.lemma_truth_boolean s bc (I.number s model.T.integers v % k = 0)

let lemma_divisibility (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    divisibility a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a, b with
  | App f [x], App g [App h [y; d]; zero] ->
    (match I.classify f with
     | I.Divisible k ->
       lemma_divisible_at s bc model other f x k;
       AR.lemma_int_numeral s bc model other [] rho k d;
       AR.lemma_int_numeral s bc model other [] rho 0 zero;
       DV.lemma_remainder_at s bc model other [] rho h y d;
       AR.lemma_integer_equality s bc model other [] rho (App h [y; d]) zero;
       T.lemma_equality_at s bc model other [] rho (App h [y; d]) zero;
       T.lemma_boolean_equality_at s bc model other [] rho a b;
       T.lemma_equality_at s bc model other [] rho a b
     | _ -> ())
  | _ -> ()

let lemma_negative_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope) (e x:expr)
  : Lemma (requires D.scoped scope e /\ negative_operand e == Some x)
          (ensures D.scoped scope x /\ get_sort x == A.int_s /\ get_sort e == A.int_s /\
                   AR.integer s bc model other scope rho e == -AR.integer s bc model other scope rho x) =
  match e with
  | App f [y] ->
    (match f.domain with
     | [t] ->
       V.lemma_sort_eq (get_sort y) t;
       AR.lemma_application s bc model other scope rho f [y];
       let v = T.evaluate_at s bc model other scope rho y in
       assert_norm (T.evaluate_arguments_at s bc model other scope rho [y] [A.int_s] == [v]);
       assert_norm (I.numbers s model.T.integers [A.int_s] [v] ==
                    [I.number s model.T.integers v]);
       assert_norm (I.calculate A.Sub [I.number s model.T.integers v] ==
                    -(I.number s model.T.integers v))
     | _ -> ())
  | _ -> AR.lemma_negated_operand s bc model other scope rho e x

let lemma_signed_remainder (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    signed_remainder a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a with
  | App f [x; d] ->
    let k, _ = Some?.v (A.numeral d) in
    let nx = AR.integer s bc model other [] rho x in
    DV.lemma_signed_remainder_at s bc model other [] rho f x d;
    AR.lemma_int_numeral s bc model other [] rho k d;
    assert (AR.integer s bc model other [] rho a ==
            (if k < 0 then -(nx % k) else nx % k));
    if k = 1 || k = -1 then (
      AR.lemma_int_numeral s bc model other [] rho 0 b;
      lemma_unit_remainder nx k (nx % k))
    else (
      match A.numeral x with
      | Some (n, 1) ->
        AR.lemma_int_numeral s bc model other [] rho n x;
        AR.lemma_int_numeral s bc model other [] rho (DV.signed_remainder_of n k) b
      | _ ->
        let remainder = App DV.remainder_decl [x; d] in
        if k > 0 then ()
        else lemma_negative_operand s bc model other [] rho b remainder;
        DV.lemma_classify_canonical ();
        DV.lemma_remainder_at s bc model other [] rho DV.remainder_decl x d);
    AR.lemma_integer_equality s bc model other [] rho a b
  | _ -> ()

#push-options "--using_facts_from 'Prims FStar.Math.Lemmas' --fuel 0 --ifuel 0"
let lemma_modulo_idempotent (x k r:int)
  : Lemma (requires k <> 0 /\ r == x % k)
          (ensures r % k == r) =
  if k > 0 then M.lemma_mod_mod r x k
  else (
    assert (x % k == x % (-k));
    assert (r % k == r % (-k));
    M.lemma_mod_mod r x (-k))
#pop-options

let lemma_remainder_lowering (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    remainder_lowering a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a with
  | App f [x; d] ->
    DV.lemma_signed_remainder_at s bc model other [] rho f x d;
    let modulo = App DV.remainder_decl [x; d] in
    if AR.int_numeral 0 d && b = modulo then (
      AR.lemma_int_numeral s bc model other [] rho 0 d;
      DV.lemma_signed_remainder_zero_at s bc model other [] rho f x d)
    else (
      match b with
      | App g [guard; yes; no] ->
        assert (D.scoped_args [] [guard; yes; no]);
        assert (D.scoped_args [] [yes; no]);
        assert (D.scoped_args [] [no]);
        lemma_negative_operand s bc model other [] rho no modulo;
        DV.lemma_classify_canonical ();
        DV.lemma_remainder_at s bc model other [] rho DV.remainder_decl x d;
        DV.lemma_sign_guard s bc model other [] rho A.Ge d guard;
        assert_norm (T.classify (T.ite_decl A.int_s) == T.Choice A.int_s);
        T.lemma_choice_at s bc model other [] rho g guard yes no;
        let nd = AR.integer s bc model other [] rho d in
        if nd = 0 then DV.lemma_signed_remainder_zero_at s bc model other [] rho f x d
        else if nd < 0 then AR.lemma_integer_equality s bc model other [] rho a no
        else AR.lemma_integer_equality s bc model other [] rho a yes
      | _ -> ())
  | _ -> ()

let lemma_modulo_upper (x k limit:int)
  : Lemma (requires k <> 0 /\ (if k > 0 then k else -k) <= limit)
          (ensures x % k < limit) =
  DV.lemma_euclid x k

let lemma_upper_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    upper_bound a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison a with
  | Some (r, App f [x; d], bound) ->
    let k, _ = Some?.v (A.numeral d) in
    let limit, _ = Some?.v (A.numeral bound) in
    AR.lemma_comparison s bc model other [] rho a (App f [x; d]) bound r;
    DV.lemma_remainder_at s bc model other [] rho f x d;
    AR.lemma_int_numeral s bc model other [] rho k d;
    AR.lemma_int_numeral s bc model other [] rho limit bound;
    lemma_modulo_upper (AR.integer s bc model other [] rho x) k (if r = A.Lt then limit else limit + 1);
    (match b with
     | App g [] ->
       T.lemma_evaluate_core_at s bc model other [] rho g [];
       T.lemma_truth_boolean s bc true
     | _ -> ());
    T.lemma_boolean_equality_at s bc model other [] rho a b;
    T.lemma_equality_at s bc model other [] rho a b
  | _ -> ()

let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let na = AR.integer s bc model other [] rho a in
  let nb = AR.integer s bc model other [] rho b in
  let reflect ()
    : Lemma (requires na == nb)
            (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
    AR.lemma_integer_equality s bc model other [] rho a b in
  match a with
  | App f [x; d] ->
    let k, _ = Some?.v (A.numeral d) in
    let nx = AR.integer s bc model other [] rho x in
    assert (A.numeral d == Some (k, 1));
    assert (k <> 0);
    if DV.classify f = DV.Quotient then (
      DV.lemma_quotient_at s bc model other [] rho f x d;
      AR.lemma_int_numeral s bc model other [] rho k d;
      assert (na == nx / k);
      match A.numeral x with
      | Some (n, 1) ->
        AR.lemma_int_numeral s bc model other [] rho n x;
        AR.lemma_int_numeral s bc model other [] rho (n / k) b;
        reflect ()
      | _ ->
        assert (k = 1 || k = -1);
        lemma_unit_quotient nx k na;
        if k = 1 then (
          AR.lemma_equivalent s bc model other [] rho x b;
          AR.lemma_integer_equality s bc model other [] rho x b;
          assert (nx == nb);
          reflect ())
        else (
          AR.lemma_negated_operand s bc model other [] rho b x;
          reflect ()))
    else (
      DV.lemma_remainder_at s bc model other [] rho f x d;
      AR.lemma_int_numeral s bc model other [] rho k d;
      assert (na == nx % k);
      if k = 1 || k = -1 then (
        AR.lemma_int_numeral s bc model other [] rho 0 b;
        lemma_unit_remainder nx k na;
        reflect ())
      else match A.numeral x with
      | Some (n, 1) ->
        AR.lemma_int_numeral s bc model other [] rho n x;
        AR.lemma_int_numeral s bc model other [] rho (n % k) b;
        reflect ()
      | _ ->
        match x with
        | App g [y; inner] ->
          AR.lemma_int_numeral s bc model other [] rho k inner;
          DV.lemma_remainder_at s bc model other [] rho g y inner;
          lemma_modulo_idempotent (AR.integer s bc model other [] rho y) k nx;
          reflect ()
        | _ -> ())
  | _ -> ()

let lemma_guarded_self (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (x zero result:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    (DV.classify f == DV.Quotient \/ DV.classify f == DV.Remainder) /\
                    AR.int_numeral 0 zero /\
                    AR.int_numeral (if DV.classify f = DV.Quotient then 1 else 0) result /\
                    D.scoped [] (App f [x; x]) /\ D.scoped [] (self_endpoint f x zero result))
          (ensures T.evaluate s bc model other (App f [x; x]) ==
                   T.evaluate s bc model other (self_endpoint f x zero result)) =
  let rho = T.empty_environment (S.signature s) in
  T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s)
    (R.mk_eq_expr x zero) (App f [zero; zero]) result;
  T.lemma_equality_at s bc model other [] rho x zero;
  AR.lemma_int_numeral s bc model other [] rho 0 zero;
  AR.lemma_integer_equality s bc model other [] rho x zero;
  if T.truth s bc model other (R.mk_eq_expr x zero) then
    DV.lemma_binary_congruence s bc model other f x x zero zero
  else (
    let nx = AR.integer s bc model other [] rho x in
    assert (nx <> 0);
    lemma_self_numeric nx;
    if DV.classify f = DV.Quotient then
      DV.lemma_quotient_at s bc model other [] rho f x x
    else DV.lemma_remainder_at s bc model other [] rho f x x;
    AR.lemma_int_numeral s bc model other [] rho
      (if DV.classify f = DV.Quotient then 1 else 0) result;
    AR.lemma_integer_equality s bc model other [] rho (App f [x; x]) result)

let lemma_guarded_idempotent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (x d zero:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    AR.int_numeral 0 zero /\
                    D.scoped [] (App DV.remainder_decl [App DV.remainder_decl [x; d]; d]) /\
                    D.scoped [] (idempotent_endpoint x d zero))
          (ensures T.evaluate s bc model other
                     (App DV.remainder_decl [App DV.remainder_decl [x; d]; d]) ==
                   T.evaluate s bc model other (idempotent_endpoint x d zero)) =
  let rho = T.empty_environment (S.signature s) in
  let f = DV.remainder_decl in
  let inner = App f [x; d] in
  let zero_inner = App f [x; zero] in
  T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s)
    (R.mk_eq_expr d zero) (App f [zero_inner; zero]) inner;
  T.lemma_equality_at s bc model other [] rho d zero;
  AR.lemma_int_numeral s bc model other [] rho 0 zero;
  AR.lemma_integer_equality s bc model other [] rho d zero;
  if T.truth s bc model other (R.mk_eq_expr d zero) then (
    DV.lemma_binary_congruence s bc model other f x d x zero;
    DV.lemma_binary_congruence s bc model other f inner d zero_inner zero)
  else (
    let nx = AR.integer s bc model other [] rho x in
    let nd = AR.integer s bc model other [] rho d in
    let ni = AR.integer s bc model other [] rho inner in
    assert (nd <> 0);
    DV.lemma_remainder_at s bc model other [] rho f x d;
    DV.lemma_remainder_at s bc model other [] rho f inner d;
    lemma_modulo_idempotent nx nd ni;
    AR.lemma_integer_equality s bc model other [] rho (App f [inner; d]) inner)

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    (leaf a b || guarded_self a b || guarded_idempotent a b))
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if leaf a b then lemma_leaf s bc model other a b
  else if guarded_self a b then
    (match a, b with
     | App f [x; _], App _ [_; App _ [zero; _]; result] ->
       lemma_guarded_self s bc model other f x zero result
     | _ -> ())
  else
    (match a, b with
     | App _ [App _ [x; d]; _], App _ [_; App _ [App _ [_; zero]; _]; _] ->
       lemma_guarded_idempotent s bc model other x d zero
     | _ -> ())

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if divisibility a b then lemma_divisibility s bc model other a b
  else if divisibility b a then lemma_divisibility s bc model other b a
  else if signed_remainder a b then lemma_signed_remainder s bc model other a b
  else if signed_remainder b a then lemma_signed_remainder s bc model other b a
  else if remainder_lowering a b then lemma_remainder_lowering s bc model other a b
  else if remainder_lowering b a then lemma_remainder_lowering s bc model other b a
  else if upper_bound a b then lemma_upper_bound s bc model other a b
  else if upper_bound b a then lemma_upper_bound s bc model other b a
  else if PW.check a b then PW.lemma_check s bc model other a b
  else if RQ.check a b then RQ.lemma_check s bc model other a b
  else if RM.check a b then RM.lemma_check s bc model other a b
  else if RI.check a b then RI.lemma_check s bc model other a b
  else if leaf a b || guarded_self a b || guarded_idempotent a b
  then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
