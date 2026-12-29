module Z3.Arith.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Linear.Semantics
module R = Z3.Arith.Syntax
module IR = Z3.Arith.Integer.Rewrite
module AR = Z3.Arith.Soundness
module I = Z3.Arith.Integer.Semantics
module IP = Z3.Arith.Integer.Power
module PP = Z3.Arith.Integer.RewritePowerProduct
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module D = Z3.Ast.Scope
module C = Z3.Proof.Clause
module L = FStar.List.Tot

let lemma_implication (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (a b:expr)
  : Lemma (requires implication a b /\ T.truth s bc model other a)
          (ensures T.truth s bc model other b) =
  if not (T.truth s bc model other b) then
    AR.lemma_check_contradiction s bc model other [(true, a); (false, b)]
      (Some?.v (IR.implication_coefficients a b))

let rec lemma_quotient (d:pos) (ms:list (int & expr)) (number:expr -> GTot int)
                       (valuation:expr -> real)
  : Lemma (requires IR.divisible_terms d ms /\
                    (forall (e:expr). valuation e == of_int (number e)))
          (ensures P.monomial_value ms valuation ==
                   of_int (d * quotient d ms number))
          (decreases ms) =
  match ms with
  | [] -> ()
  | (n, e) :: rest ->
    lemma_quotient d rest number valuation;
    FStar.Math.Lemmas.lemma_div_mod n d;
    P.lemma_of_int_product n (number e);
    P.lemma_of_int_sum (n * number e) (d * quotient d rest number);
    assert (n * number e + d * quotient d rest number ==
            d * ((n / d) * number e + quotient d rest number))

let lemma_indivisible (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (e:expr)
  : Lemma (requires D.scoped [] e /\ indivisible e)
          (ensures not (T.truth s bc model other e)) =
  let p = Some?.v (R.equation_of e) in
  let ms = P.collect p.mono [] in
  let d = IR.divisor ms in
  assert (d > 1 /\ p.cst % d <> 0 /\ IR.divisible_terms d ms);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  AR.lemma_equation s bc model other [] rho e p;
  P.lemma_collect p.mono [] (AR.valuation s bc model other [] rho);
  lemma_quotient d ms number (AR.valuation s bc model other [] rho);
  let q = quotient d ms number in
  P.lemma_of_int_sum p.cst (d * q);
  assert (P.value p (AR.valuation s bc model other [] rho) == of_int (p.cst + d * q));
  FStar.Math.Lemmas.lemma_mod_plus p.cst q d;
  assert (p.cst + d * q <> 0)

let lemma_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (f:func_decl) (x y:expr) (op:A.operation)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ f.range == A.int_s /\
                    A.operation_of f [x; y] == Some op /\ (op = A.Add \/ op = A.Mul))
          (ensures (let rho = T.empty_environment (S.signature s) in
                   let number = AR.integer s bc model other [] rho in
                   number (App f [x; y]) ==
                     (if op = A.Add then number x + number y else number x * number y))) =
  let rho = T.empty_environment (S.signature s) in
  I.lemma_calculate f [x; y] op;
  AR.lemma_application s bc model other [] rho f [x; y]

let lemma_distributed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (left:bool) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == A.int_s /\
                    R.distributed_product left a == Some b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match a with
  | App mul [x; y] ->
    let factor, sum = if left then y, x else x, y in
    (match sum with
     | App add [u; v] ->
       lemma_binary s bc model other add u v A.Add;
       assert (number sum == number u + number v) by (FStar.Tactics.V2.smt_sync' 0 0);
       lemma_binary s bc model other mul x y A.Mul;
       assert (number a == number x * number y) by (FStar.Tactics.V2.smt_sync' 0 0);
       (match b with
        | App plus [App first [p; q]; App second [r; t]] ->
          assert ((if left then p == u /\ q == factor /\ r == v /\ t == factor
                   else p == factor /\ q == u /\ r == factor /\ t == v));
          lemma_binary s bc model other first p q A.Mul;
          lemma_binary s bc model other second r t A.Mul;
          lemma_binary s bc model other plus (App first [p; q]) (App second [r; t]) A.Add;
          assert (number a ==
            (if left then (number u + number v) * number factor
             else number factor * (number u + number v))) by (FStar.Tactics.V2.smt_sync' 0 0);
          assert (number b ==
            (if left then number u * number factor + number v * number factor
             else number factor * number u + number factor * number v)) by (FStar.Tactics.V2.smt_sync' 0 0);
          assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0);
          AR.lemma_integer_equality s bc model other [] (T.empty_environment (S.signature s)) a b
        | _ -> ())
     | _ -> ())
  | _ -> ()

#push-options "--fuel 1 --ifuel 0 --z3rlimit 10"
let lemma_negative (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (x:expr)
  : Lemma (requires D.scoped [] x /\ get_sort x == A.int_s)
          (ensures D.scoped [] (negative x) /\
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) (negative x) ==
                   -AR.integer s bc model other [] (T.empty_environment (S.signature s)) x) =
  assert_norm (AR.negated_operand (negative x) == Some x);
  assert_norm (D.scoped [] (negative x) ==
    (sort_eq (get_sort x) A.int_s && D.scoped [] x));
  V.lemma_sort_eq (get_sort x) A.int_s;
  assert (D.scoped [] (negative x)) by (FStar.Tactics.V2.smt_sync' 0 0);
  AR.lemma_negated_operand s bc model other [] (T.empty_environment (S.signature s)) (negative x) x

let lemma_absolute_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (x result:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort result == A.int_s /\ absolute_numeral x result)
          (ensures abs (AR.integer s bc model other [] (T.empty_environment (S.signature s)) x) ==
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) result) =
  let rho = T.empty_environment (S.signature s) in
  match A.numeral result with
  | Some (n, 1) ->
    assert (AR.int_numeral n result);
    AR.lemma_int_numeral s bc model other [] rho n result;
    if AR.equivalent x result then AR.lemma_equivalent s bc model other [] rho x result
    else (
      lemma_negative s bc model other x;
      AR.lemma_equivalent s bc model other [] rho (negative x) result)
  | _ -> ()

let lemma_absolute_symbolic (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (x result:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ absolute_symbolic x result)
          (ensures abs (AR.integer s bc model other [] (T.empty_environment (S.signature s)) x) ==
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) result) =
  let rho = T.empty_environment (S.signature s) in
  match result with
  | App f [guard; yes; no] ->
    assert (D.scoped_args [] [guard; yes; no]);
    assert (D.scoped [] guard /\ D.scoped_args [] [yes; no]);
    assert (D.scoped [] yes /\ D.scoped_args [] [no]);
    assert (D.scoped [] no);
    (match A.comparison guard with
     | Some (A.Ge, y, zero) ->
       AR.lemma_int_comparison s bc model other [] rho guard A.Ge y zero;
       AR.lemma_int_numeral s bc model other [] rho 0 zero;
       lemma_negative s bc model other x;
       AR.lemma_equivalent s bc model other [] rho no (negative x);
       T.lemma_choice_at s bc model other [] rho f guard yes no;
       if T.truth_at s bc model other [] rho guard then () else ()
     | _ -> ())
  | _ -> ()

let lemma_absolute (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ absolute a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a with
  | App f [x] ->
    assert (I.classify f == I.Absolute);
    assert (f.domain == [A.int_s] /\ f.range == A.int_s);
    I.lemma_argument_sorts [x] f.domain;
    AR.lemma_application s bc model other [] rho f [x];
    let v : V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho x in
    assert_norm (T.evaluate_arguments_at s bc model other [] rho [x] [A.int_s] == [v]);
    assert (I.application s bc model.T.integers other f [v] ==
            I.value s model.T.integers (abs (I.number s model.T.integers v)));
    I.lemma_number s model.T.integers (abs (I.number s model.T.integers v));
    assert (AR.integer s bc model other [] rho a ==
            abs (AR.integer s bc model other [] rho x));
    if absolute_numeral x b then lemma_absolute_numeral s bc model other x b
    else lemma_absolute_symbolic s bc model other x b;
    AR.lemma_integer_equality s bc model other [] rho a b
  | _ -> ()
#pop-options

#push-options "--fuel 1 --ifuel 0 --z3rlimit 10"
let lemma_sequence_length (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (e:expr)
  : Lemma (requires D.scoped [] e /\ sequence_length e)
          (ensures AR.integer s bc model other [] (T.empty_environment (S.signature s)) e >= 0) =
  let rho = T.empty_environment (S.signature s) in
  match e with
  | App f [x] ->
    assert (I.classify f == I.SequenceLength);
    I.lemma_argument_sorts [x] f.domain;
    assert (f.domain == [get_sort x] /\ f.range == A.int_s);
    AR.lemma_application s bc model other [] rho f [x];
    let v = T.evaluate_at s bc model other [] rho x in
    assert_norm (T.evaluate_arguments_at s bc model other [] rho [x] [get_sort x] == [v]);
    I.lemma_number s model.integers (model.integers.I.sequence_length v)
  | _ -> ()

let lemma_nonnegative_bound (r:A.relation) (n x:int) (v:bool)
  : Lemma (requires x >= 0 /\ nonnegative_bound r n == Some v)
          (ensures I.compare r x n == v /\ I.compare (reverse_relation r) n x == v) =
  match r with A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> ()

let lemma_integer_order (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (e a b:expr) (r:A.relation)
  : Lemma (requires D.scoped [] e /\ A.comparison e == Some (r, a, b) /\
                    get_sort a == A.int_s /\ r <> A.Eq)
          (ensures T.truth s bc model other e ==
            I.compare r
              (AR.integer s bc model other [] (T.empty_environment (S.signature s)) a)
              (AR.integer s bc model other [] (T.empty_environment (S.signature s)) b)) =
  let rho = T.empty_environment (S.signature s) in
  AR.lemma_comparison s bc model other [] rho e a b r;
  match r with A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> ()

let lemma_length_result (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (e:expr) (v:bool)
  : Lemma (requires D.scoped [] e /\ length_result e == Some v)
          (ensures T.truth s bc model other e == v) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match e, A.comparison e with
  | App _ [x; y], Some (r, a, b) ->
    assert (D.scoped_args [] [x; y]);
    assert (D.scoped_args [] [y]);
    if sequence_length a then (
      lemma_sequence_length s bc model other a;
      match A.numeral b with
      | Some (n, 1) ->
        assert (AR.int_numeral n b);
        AR.lemma_int_numeral s bc model other [] rho n b;
        lemma_nonnegative_bound r n (number a) v;
        lemma_integer_order s bc model other e a b r
      | _ -> ())
    else (
      lemma_sequence_length s bc model other b;
      match A.numeral a with
      | Some (n, 1) ->
        assert (AR.int_numeral n a);
        AR.lemma_int_numeral s bc model other [] rho n a;
        lemma_nonnegative_bound (reverse_relation r) n (number b) v;
        assert (reverse_relation (reverse_relation r) == r);
        lemma_integer_order s bc model other e a b r
      | _ -> ())
  | _ -> ()

let lemma_length_bound (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ length_bound a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%length_bound) (length_bound a b);
  let v = Some?.v (length_result a) in
  lemma_length_result s bc model other a v;
  (match b with App f [] -> T.lemma_evaluate_core s bc model other f [] | _ -> ());
  T.lemma_boolean s bc (T.evaluate s bc model other a);
  T.lemma_boolean s bc (T.evaluate s bc model other b)
#pop-options

#push-options "--fuel 1 --ifuel 0 --z3rlimit 10"
let lemma_power_result (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (x y result:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\
                    get_sort result == A.int_s /\ power_result x y result)
          (ensures
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             IP.exp (number x) (number y) == number result)) =
  reveal_opaque (`%power_result) (power_result x y result);
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  if AR.int_numeral 1 x && AR.int_numeral 1 result then (
    AR.lemma_int_numeral s bc model other [] rho 1 x;
    AR.lemma_int_numeral s bc model other [] rho 1 result;
    IP.one_base (number y))
  else if AR.int_numeral 0 y && AR.int_numeral 1 result then (
    AR.lemma_int_numeral s bc model other [] rho 0 y;
    AR.lemma_int_numeral s bc model other [] rho 1 result;
    IP.zero_exponent (number x))
  else if AR.int_numeral 1 y && result = x then (
    AR.lemma_int_numeral s bc model other [] rho 1 y;
    IP.one_exponent (number x))
  else match A.numeral x, A.numeral y, A.numeral result with
  | Some (a, ad), Some (b, bd), Some (c, cd) ->
    assert (ad == 1 /\ bd == 1 /\ cd == 1);
    assert (AR.int_numeral a x /\ AR.int_numeral b y /\ AR.int_numeral c result);
    AR.lemma_int_numeral s bc model other [] rho a x;
    AR.lemma_int_numeral s bc model other [] rho b y;
    AR.lemma_int_numeral s bc model other [] rho c result;
    IP.numeral_sound a b c
  | _, _, _ -> ()

let lemma_power (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ power a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%power) (power a b);
  let rho = T.empty_environment (S.signature s) in
  match a with
  | App f [x; y] ->
    assert (I.classify f == I.Power);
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
      (IP.exp (I.number s model.T.integers vx) (I.number s model.T.integers vy));
    assert (AR.integer s bc model other [] rho a ==
            IP.exp (AR.integer s bc model other [] rho x) (AR.integer s bc model other [] rho y));
    lemma_power_result s bc model other x y b;
    AR.lemma_integer_equality s bc model other [] rho a b
  | _ -> ()
#pop-options

#push-options "--z3rlimit_factor 4"
let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  reveal_opaque (`%leaf) (leaf a b);
  let rho = T.empty_environment (S.signature s) in
  if AR.equivalent a b then AR.lemma_equivalent s bc model other [] rho a b
  else if distributed a b then
    lemma_distributed s bc model other (R.distributed_product false a <> Some b) a b
  else if distributed b a then
    lemma_distributed s bc model other (R.distributed_product false b <> Some a) b a
  else if absolute a b then lemma_absolute s bc model other a b
  else if absolute b a then lemma_absolute s bc model other b a
  else if length_bound a b then lemma_length_bound s bc model other a b
  else if length_bound b a then lemma_length_bound s bc model other b a
  else if power a b then lemma_power s bc model other a b
  else if power b a then lemma_power s bc model other b a
  else if PP.check a b then PP.lemma_check s bc model other a b
  else (
    if rounded a b then (
      if T.truth s bc model other a then lemma_implication s bc model other a b;
      if T.truth s bc model other b then lemma_implication s bc model other b a)
    else if b = C.false_expr then (
      lemma_indivisible s bc model other a;
      match C.false_expr with App f [] -> T.lemma_evaluate_core s bc model other f [] | _ -> ())
    else (
      assert (a = C.false_expr /\ indivisible b);
      lemma_indivisible s bc model other b;
      match C.false_expr with App f [] -> T.lemma_evaluate_core s bc model other f [] | _ -> ());
    assert (T.truth s bc model other a <==> T.truth s bc model other b);
    T.lemma_boolean_iff (T.truth s bc model other a) (T.truth s bc model other b);
    T.lemma_boolean s bc (T.evaluate s bc model other a);
    T.lemma_boolean s bc (T.evaluate s bc model other b))
#pop-options

let rec lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ check fuel a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
          (decreases %[fuel; 0]) =
  reveal_opaque (`%check) (check fuel a b);
  if fuel = 0 || a = b then ()
  else if leaf a b then lemma_leaf s bc model other a b
  else match a, b with
  | App f xs, App _ ys -> lemma_check_args s bc model other (fuel - 1) xs ys f.domain
  | _, _ -> ()

and lemma_check_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ check_args fuel xs ys)
          (ensures T.evaluate_arguments s bc model other xs ss ==
                   T.evaluate_arguments s bc model other ys ss)
          (decreases %[fuel; 1; xs]) =
  reveal_opaque (`%check_args) (check_args fuel xs ys);
  match xs, ys, ss with
  | x::xt, y::yt, t::tail ->
    V.lemma_sort_eq (get_sort x) t;
    V.lemma_sort_eq (get_sort y) t;
    lemma_check s bc model other fuel x y;
    lemma_check_args s bc model other fuel xt yt tail
  | _, _, _ -> ()
