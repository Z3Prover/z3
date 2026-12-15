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
          (ensures D.scoped [] x /\ D.scoped [] y /\
            get_sort (App f [x; y]) == A.int_s /\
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

let lemma_power_zero (x:int) (n:pos)
  : Lemma ((K.power x n == 0) <==> (x == 0)) =
  if x = 0 then K.power_zero_base n
  else K.power_nonzero x n

let lemma_zero_side (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (e x:expr)
  : Lemma (requires D.scoped [] e /\ zero_side e == Some x)
          (ensures D.scoped [] x /\ get_sort x == A.int_s /\
            get_sort e == bool_sort /\
            (T.truth s bc model other e <==>
              AR.integer s bc model other [] (T.empty_environment (S.signature s)) x == 0)) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison e with
  | Some (A.Eq, p, q) ->
    AR.lemma_int_comparison s bc model other [] rho e A.Eq p q;
    if AR.int_numeral 0 q then AR.lemma_int_numeral s bc model other [] rho 0 q
    else AR.lemma_int_numeral s bc model other [] rho 0 p
  | _ -> ()

let lemma_zero_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ zero_leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%zero_leaf) (zero_leaf a b);
  match zero_side a, zero_side b with
  | Some product, Some x ->
    lemma_zero_side s bc model other a product;
    lemma_zero_side s bc model other b x;
    (match product with
     | App _ xs ->
       lemma_expanded s bc model other x product (L.length xs);
       lemma_power_zero
         (AR.integer s bc model other [] (T.empty_environment (S.signature s)) x)
         (L.length xs);
       T.lemma_boolean s bc (T.evaluate s bc model other a);
       T.lemma_boolean s bc (T.evaluate s bc model other b)
     | _ -> ())
  | _ -> ()

let lemma_odd_nonnegative (x:int) (n:nat{n % 2 == 1})
  : Lemma ((K.power x n >= 0) <==> (x >= 0)) =
  if x >= 0 then K.power_nonnegative x n
  else (
    K.power_positive (-x) n;
    K.power_sign (-x) n)

let lemma_nonnegative_side (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (e x:expr)
  : Lemma (requires D.scoped [] e /\ nonnegative_side e == Some x)
          (ensures D.scoped [] x /\ get_sort x == A.int_s /\
            get_sort e == bool_sort /\
            (T.truth s bc model other e <==>
              AR.integer s bc model other [] (T.empty_environment (S.signature s)) x >= 0)) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison e with
  | Some (A.Ge, p, q) ->
    AR.lemma_int_comparison s bc model other [] rho e A.Ge p q;
    AR.lemma_int_numeral s bc model other [] rho 0 q
  | _ -> ()

let lemma_odd_sign_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ odd_sign_leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%odd_sign_leaf) (odd_sign_leaf a b);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match nonnegative_side a, nonnegative_side b with
  | Some (App f [x; y]), Some z ->
    lemma_nonnegative_side s bc model other a (App f [x; y]);
    lemma_nonnegative_side s bc model other b z;
    lemma_power s bc model other f x y;
    assert (D.scoped_args [] [x; y]);
    assert (D.scoped [] x /\ D.scoped_args [] [y]);
    assert (D.scoped [] y);
    match exponent y with
    | Some n ->
      assert (AR.int_numeral n y);
      AR.lemma_int_numeral s bc model other [] rho n y;
      IP.nonnegative (number x) n;
      lemma_odd_nonnegative (number x) n;
      T.lemma_boolean s bc (T.evaluate s bc model other a);
      T.lemma_boolean s bc (T.evaluate s bc model other b)
    | None -> ()
  | _ -> ()

let lemma_odd_power_sign (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (p:func_decl)
    (x y:expr) (n:pos)
  : Lemma (requires D.scoped [] (App p [x; y]) /\ I.classify p == I.Power /\
                    exponent y == Some n /\ n % 2 == 1)
          (ensures
            (let number = AR.integer s bc model other []
               (T.empty_environment (S.signature s)) in
             ((number (App p [x; y]) >= 0) <==> (number x >= 0)) /\
             ((number (App p [x; y]) == 0) <==> (number x == 0)))) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  lemma_power s bc model other p x y;
  assert (D.scoped_args [] [x; y]);
  assert (D.scoped [] x /\ D.scoped_args [] [y]);
  assert (D.scoped [] y);
  assert (AR.int_numeral n y);
  AR.lemma_int_numeral s bc model other [] rho n y;
  IP.nonnegative (number x) n;
  lemma_odd_nonnegative (number x) n;
  lemma_power_zero (number x) n

let lemma_scale_same_sign (k a b:int)
  : Lemma (requires ((a >= 0) <==> (b >= 0)) /\ ((a == 0) <==> (b == 0)))
          (ensures ((k * a >= 0) <==> (k * b >= 0))) =
  if k = 0 then ()
  else if k > 0 then (if a >= 0 then () else ())
  else if a = 0 then ()
  else if a > 0 then ()
  else ()

let lemma_odd_product_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ odd_product_leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%odd_product_leaf) (odd_product_leaf a b);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match nonnegative_side a, nonnegative_side b with
  | Some (App f [k; App p [x; y]]), Some (App g [l; z]) ->
    lemma_nonnegative_side s bc model other a (App f [k; App p [x; y]]);
    lemma_nonnegative_side s bc model other b (App g [l; z]);
    AR.lemma_int_binary s bc model other [] rho f k (App p [x; y]) A.Mul;
    AR.lemma_int_binary s bc model other [] rho g l z A.Mul;
    match exponent y with
    | Some n ->
      lemma_odd_power_sign s bc model other p x y n;
      lemma_scale_same_sign (number k) (number (App p [x; y])) (number x);
      assert (T.truth s bc model other a <==> T.truth s bc model other b);
      T.lemma_boolean s bc (T.evaluate s bc model other a);
      T.lemma_boolean s bc (T.evaluate s bc model other b)
    | None -> ()
  | _ -> ()

#push-options "--fuel 0 --ifuel 0"
let lemma_nonunit_product (x y:int)
  : Lemma (requires x <> 1 /\ x <> -1)
          (ensures x * y <> 1 /\ x * y <> -1) =
  if x = 0 then ()
  else if x >= 2 then
    (if y = 0 then () else if y >= 1 then () else ())
  else
    (assert (x <= -2);
     if y = 0 then () else if y >= 1 then () else ())

let lemma_negative_common_exponent (x y:int) (e:int{e < 0})
  : Lemma (IP.exp x e * IP.exp y e == IP.exp (x * y) e) =
  IP.negative x e;
  IP.negative y e;
  IP.negative (x * y) e;
  if x = 1 then ()
  else if x = -1 then
    (if y = 1 then ()
     else if y = -1 then (if e % 2 = 0 then () else ())
     else ())
  else lemma_nonunit_product x y

let lemma_common_exponent (x y e:int)
  : Lemma (IP.exp x e * IP.exp y e == IP.exp (x * y) e) =
  if e >= 0 then (
    IP.nonnegative x e;
    IP.nonnegative y e;
    IP.nonnegative (x * y) e;
    K.power_product x y e)
  else lemma_negative_common_exponent x y e
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_common_exponent_values (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ common_exponent_leaf a b)
          (ensures get_sort a == A.int_s /\ get_sort b == A.int_s /\
            (let number = AR.integer s bc model other []
               (T.empty_environment (S.signature s)) in number a == number b)) =
  reveal_opaque (`%common_exponent_leaf) (common_exponent_leaf a b);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match a, b with
  | App f [App p [x; e]; App q [y; d]], App r [App g [u; v]; w] ->
    AR.lemma_int_binary s bc model other [] rho f (App p [x; e]) (App q [y; d]) A.Mul;
    lemma_power s bc model other p x e;
    lemma_power s bc model other q y d;
    lemma_power s bc model other r (App g [u; v]) w;
    AR.lemma_int_binary s bc model other [] rho g u v A.Mul;
    lemma_common_exponent (number x) (number y) (number e)
  | _ -> ()

let lemma_common_exponent_leaf (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ common_exponent_leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  lemma_common_exponent_values s bc model other a b;
  AR.lemma_integer_equality s bc model other []
    (T.empty_environment (S.signature s)) a b
#pop-options

let lemma_check (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if leaf a b then lemma_leaf s bc model other a b
  else if leaf b a then lemma_leaf s bc model other b a
  else if zero_leaf a b then lemma_zero_leaf s bc model other a b
  else if zero_leaf b a then lemma_zero_leaf s bc model other b a
  else if odd_sign_leaf a b then lemma_odd_sign_leaf s bc model other a b
  else if odd_sign_leaf b a then lemma_odd_sign_leaf s bc model other b a
  else if odd_product_leaf a b then lemma_odd_product_leaf s bc model other a b
  else if odd_product_leaf b a then lemma_odd_product_leaf s bc model other b a
  else if common_exponent_leaf a b then lemma_common_exponent_leaf s bc model other a b
  else lemma_common_exponent_leaf s bc model other b a
