module Z3.Arith.Integer.RewritePowerChoice

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module IP = Z3.Arith.Integer.Power
module I = Z3.Arith.Integer.Semantics
module T = Z3.Semantics.Core
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module D = Z3.Ast.Scope
module K = Z3.Arith.Swine.Power
module DV = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot

let lemma_equality_numeral (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (x:expr) (n:int) (guard:expr)
  : Lemma (requires D.scoped [] guard /\ get_sort x == A.int_s /\
                    equality_numeral x n guard)
          (ensures
            (let rho = T.empty_environment (S.signature s) in
             T.truth_at s bc model other [] rho guard <==>
               AR.integer s bc model other [] rho x == n)) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison guard with
  | Some (A.Eq, y, value) ->
    AR.lemma_int_comparison s bc model other [] rho guard A.Eq y value;
    AR.lemma_int_numeral s bc model other [] rho n value
  | _ -> ()

#push-options "--fuel 2"
let lemma_zero_base (n:int)
  : Lemma (IP.exp 0 n == (if n = 0 then 1 else 0)) =
  if n < 0 then () else K.rewrite_zero_base n
#pop-options

let lemma_zero_result (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (y result:expr)
  : Lemma (requires D.scoped [] result /\ get_sort y == A.int_s /\
                    zero_result y result)
          (ensures
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             IP.exp 0 (number y) == number result)) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match result with
  | App f [guard; yes; no] ->
    assert (D.scoped_args [] [guard; yes; no]);
    assert (D.scoped [] guard /\ D.scoped_args [] [yes; no]);
    assert (D.scoped [] yes /\ D.scoped_args [] [no]);
    assert (D.scoped [] no);
    lemma_equality_numeral s bc model other y 0 guard;
    AR.lemma_int_numeral s bc model other [] rho 1 yes;
    AR.lemma_int_numeral s bc model other [] rho 0 no;
    T.lemma_choice_at s bc model other [] rho f guard yes no;
    lemma_zero_base (number y);
    if T.truth_at s bc model other [] rho guard then () else ()
  | _ -> ()

let lemma_negative_result (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (x:expr) (n:int) (result:expr)
  : Lemma (requires D.scoped [] result /\ get_sort x == A.int_s /\
                    negative_result x n result)
          (ensures
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             IP.exp (number x) n == number result)) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match result with
  | App f [guard; yes; App g [unit_guard; unit_yes; zero]] ->
    assert (D.scoped_args [] [guard; yes; App g [unit_guard; unit_yes; zero]]);
    assert (D.scoped [] guard /\ D.scoped_args [] [yes; App g [unit_guard; unit_yes; zero]]);
    assert (D.scoped [] yes /\ D.scoped_args [] [App g [unit_guard; unit_yes; zero]]);
    assert (D.scoped [] (App g [unit_guard; unit_yes; zero]));
    assert (D.scoped_args [] [unit_guard; unit_yes; zero]);
    assert (D.scoped [] unit_guard /\ D.scoped_args [] [unit_yes; zero]);
    assert (D.scoped [] unit_yes /\ D.scoped_args [] [zero]);
    assert (D.scoped [] zero);
    lemma_equality_numeral s bc model other x 1 guard;
    lemma_equality_numeral s bc model other x (-1) unit_guard;
    AR.lemma_int_numeral s bc model other [] rho 1 yes;
    AR.lemma_int_numeral s bc model other [] rho (if n % 2 = 0 then 1 else -1) unit_yes;
    AR.lemma_int_numeral s bc model other [] rho 0 zero;
    T.lemma_choice_at s bc model other [] rho g unit_guard unit_yes zero;
    T.lemma_choice_at s bc model other [] rho f guard yes (App g [unit_guard; unit_yes; zero]);
    IP.negative (number x) n;
    if T.truth_at s bc model other [] rho guard then ()
    else if T.truth_at s bc model other [] rho unit_guard then () else ()
  | _ -> ()

let lemma_parity_guard (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (y guard:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] guard /\
                    get_sort y == A.int_s /\ parity_guard y guard)
          (ensures
            (let rho = T.empty_environment (S.signature s) in
             T.truth_at s bc model other [] rho guard <==>
               AR.integer s bc model other [] rho y % 2 == 0)) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison guard with
  | Some (A.Eq, App f [x; two], zero) ->
    AR.lemma_int_comparison s bc model other [] rho guard A.Eq (App f [x; two]) zero;
    DV.lemma_remainder_at s bc model other [] rho f x two;
    AR.lemma_int_numeral s bc model other [] rho 2 two;
    AR.lemma_int_numeral s bc model other [] rho 0 zero
  | _ -> ()

#push-options "--fuel 2"
let lemma_minus_one_base (n:int)
  : Lemma (IP.exp (-1) n == (if n % 2 = 0 then 1 else -1)) =
  K.rewrite_minus_one_base n
#pop-options

let lemma_minus_one_result (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (y result:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] result /\
                    get_sort y == A.int_s /\ minus_one_result y result)
          (ensures
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             IP.exp (-1) (number y) == number result)) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match result with
  | App f [guard; yes; no] ->
    assert (D.scoped_args [] [guard; yes; no]);
    assert (D.scoped [] guard /\ D.scoped_args [] [yes; no]);
    assert (D.scoped [] yes /\ D.scoped_args [] [no]);
    assert (D.scoped [] no);
    lemma_parity_guard s bc model other y guard;
    AR.lemma_int_numeral s bc model other [] rho 1 yes;
    AR.lemma_int_numeral s bc model other [] rho (-1) no;
    T.lemma_choice_at s bc model other [] rho f guard yes no;
    lemma_minus_one_base (number y);
    if T.truth_at s bc model other [] rho guard then () else ()
  | _ -> ()

let lemma_power_value (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ I.classify f == I.Power)
          (ensures D.scoped [] x /\ D.scoped [] y /\
                   get_sort x == A.int_s /\ get_sort y == A.int_s /\
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             number (App f [x; y]) == IP.exp (number x) (number y))) =
  let rho = T.empty_environment (S.signature s) in
  assert (f.domain == [A.int_s; A.int_s] /\ f.range == A.int_s);
  assert (D.scoped_args [] [x; y]);
  assert (D.scoped [] x /\ D.scoped_args [] [y]);
  assert (D.scoped [] y);
  I.lemma_argument_sorts [x; y] f.domain;
  assert (L.map get_sort [y] == [A.int_s]);
  assert (get_sort y == A.int_s);
  AR.lemma_application s bc model other [] rho f [x; y];
  let vx : V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho x in
  let vy : V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho y in
  assert_norm (T.evaluate_arguments_at s bc model other [] rho [x; y] [A.int_s; A.int_s] == [vx; vy]);
  assert (I.application s bc model.T.integers other f [vx; vy] ==
          I.value s model.T.integers
            (IP.exp (I.number s model.T.integers vx) (I.number s model.T.integers vy)));
  I.lemma_number s model.T.integers
    (IP.exp (I.number s model.T.integers vx) (I.number s model.T.integers vy))

let lemma_conditional_result (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (x y result:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] x /\
                    D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\
                    conditional_result x y result)
          (ensures
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             IP.exp (number x) (number y) == number result)) =
  reveal_opaque (`%conditional_result) (conditional_result x y result);
  let rho = T.empty_environment (S.signature s) in
  if negative_case x y result then (
    match A.numeral y with
    | Some (n, d) ->
      assert (d == 1 /\ AR.int_numeral n y);
      AR.lemma_int_numeral s bc model other [] rho n y;
      lemma_negative_result s bc model other x n result
    | _ -> ())
  else if AR.int_numeral 0 x && zero_result y result then (
    AR.lemma_int_numeral s bc model other [] rho 0 x;
    lemma_zero_result s bc model other y result)
  else (
    AR.lemma_int_numeral s bc model other [] rho (-1) x;
    lemma_minus_one_result s bc model other y result)

let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\
                    D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%leaf) (leaf a b);
  let rho = T.empty_environment (S.signature s) in
  match a with
  | App f [x; y] ->
    lemma_power_value s bc model other f x y;
    lemma_conditional_result s bc model other x y b;
    AR.lemma_integer_equality s bc model other [] rho a b
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\
                    D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if leaf a b then lemma_leaf s bc model other a b
  else lemma_leaf s bc model other b a
