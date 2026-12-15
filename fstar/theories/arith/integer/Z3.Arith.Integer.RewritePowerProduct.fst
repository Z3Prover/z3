module Z3.Arith.Integer.RewritePowerProduct

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module I = Z3.Arith.Integer.Semantics
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module T = Z3.Semantics.Core
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module L = FStar.List.Tot
module IP = Z3.Arith.Integer.Power
module K = Z3.Arith.Swine.Power

let rec lemma_arguments (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (x:expr)
    (xs:list expr) (ss:list sort)
  : Lemma (requires D.scoped [] x /\ get_sort x == A.int_s /\
                    D.scoped_args [] xs /\ sorts_match xs ss /\
                    I.integer_sorts ss /\ repeated x xs)
          (ensures
            I.product (I.numbers s model.integers ss
              (T.evaluate_arguments_at s bc model other []
                (T.empty_environment (S.signature s)) xs ss)) ==
            K.power (AR.integer s bc model other []
              (T.empty_environment (S.signature s)) x) (L.length xs))
          (decreases (L.length xs)) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match xs, ss with
  | [], [] -> K.power_zero (number x)
  | y :: rest, ty :: tail ->
    assert (y == x /\ ty == A.int_s);
    assert (D.scoped_args [] rest /\ sorts_match rest tail /\
            I.integer_sorts tail /\ repeated x rest);
    lemma_arguments s bc model other x rest tail;
    let vx = T.evaluate_at s bc model other [] rho x in
    let vs = T.evaluate_arguments_at s bc model other [] rho rest tail in
    assert_norm (T.evaluate_arguments_at s bc model other [] rho
      (x :: rest) (A.int_s :: tail) == vx :: vs);
    K.power_succ (number x) (L.length rest)
  | _, _ -> ()

let lemma_expanded (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (x b:expr) (n:nat)
  : Lemma (requires D.scoped [] x /\ get_sort x == A.int_s /\
                    D.scoped [] b /\ expanded x n b)
          (ensures
            (let number = AR.integer s bc model other []
              (T.empty_environment (S.signature s)) in
             number b == K.power (number x) n)) =
  let rho = T.empty_environment (S.signature s) in
  match b with
  | App f xs ->
    assert (f.range == A.int_s /\ I.integer_sorts f.domain);
    assert (D.scoped_args [] xs /\ sorts_match xs f.domain);
    AR.lemma_application s bc model other [] rho f xs;
    lemma_arguments s bc model other x xs f.domain;
    let vs = T.evaluate_arguments_at s bc model other [] rho xs f.domain in
    let value = I.product (I.numbers s model.integers f.domain vs) in
    assert (I.application s bc model.integers other f vs ==
            I.value s model.integers value);
    I.lemma_number s model.integers value
  | _ -> ()

let lemma_power (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (f:func_decl) (x y:expr)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ I.classify f == I.Power)
          (ensures
            (let number = AR.integer s bc model other []
              (T.empty_environment (S.signature s)) in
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
  assert_norm (T.evaluate_arguments_at s bc model other [] rho
    [x; y] [A.int_s; A.int_s] == [vx; vy]);
  assert (I.application s bc model.integers other f [vx; vy] ==
    I.value s model.integers (IP.exp
      (I.number s model.integers vx) (I.number s model.integers vy)));
  I.lemma_number s model.integers
    (IP.exp (I.number s model.integers vx) (I.number s model.integers vy))

let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%leaf) (leaf a b);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match a with
  | App f [x; y] ->
    lemma_power s bc model other f x y;
    assert (D.scoped_args [] [x; y]);
    assert (D.scoped [] x /\ D.scoped_args [] [y]);
    assert (D.scoped [] y);
    I.lemma_argument_sorts [x; y] f.domain;
    match exponent y with
    | Some n ->
      assert (AR.int_numeral n y);
      AR.lemma_int_numeral s bc model other [] rho n y;
      IP.nonnegative (number x) n;
      lemma_expanded s bc model other x b n;
      AR.lemma_integer_equality s bc model other [] rho a b
    | None -> ()
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if leaf a b then lemma_leaf s bc model other a b
  else lemma_leaf s bc model other b a
