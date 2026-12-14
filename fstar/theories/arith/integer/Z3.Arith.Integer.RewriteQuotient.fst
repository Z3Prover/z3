module Z3.Arith.Integer.RewriteQuotient

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module RM = Z3.Arith.Integer.RewriteModular
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#push-options "--using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_sign (x:int) (d:int{d <> 0})
  : Lemma (x / (-d) == -(x / d)) = ()

let lemma_shift_numeric (n r d q:int)
  : Lemma (requires d <> 0 /\ n == r + d * q)
          (ensures n / d == r / d + q) =
  if d > 0 then M.lemma_div_plus r q d
  else (
    M.lemma_div_plus r (-q) (-d);
    lemma_sign n d;
    lemma_sign r d)

let lemma_positive_scale (x:int) (c d:pos)
  : Lemma ((c * x) / (c * d) == x / d) =
  M.cancel_mul_div x c;
  M.division_multiplication_lemma (c * x) c d

let lemma_scale_numeric (x:int) (c:pos) (d:int{d <> 0})
  : Lemma ((c * x) / (c * d) == x / d) =
  if d > 0 then lemma_positive_scale x c d
  else (
    lemma_positive_scale x c (-d);
    M.lemma_mult_lt_left c d 0;
    lemma_sign (c * x) (c * d);
    lemma_sign x d)

let lemma_shift_values (first:bool) (n r d q product sum quotient a b:int)
  : Lemma (requires d <> 0 /\ n == sum /\ sum == r + product /\ product == d * q /\
                    quotient == r / d /\ a == n / d /\
                    b == (if first then quotient + q else q + quotient))
          (ensures a == b) =
  lemma_shift_numeric n r d q

let lemma_scale_values (cv dv ev factor source reduced factored d e a b:int)
  : Lemma (requires cv > 0 /\ ev <> 0 /\ dv == cv * ev /\
                    factor == cv /\ source == factored /\ factored == factor * reduced /\
                    d == dv /\ e == ev /\ a == source / d /\ b == reduced / e)
          (ensures a == b) =
  lemma_scale_numeric reduced cv ev

let lemma_scale_nonzero (c:pos) (e:int{e <> 0}) (d:int{d == c * e})
  : Lemma (d <> 0) =
  if e > 0 then M.lemma_mult_lt_left c 0 e
  else M.lemma_mult_lt_left c e 0

let lemma_cancel_values (n d q witness a:int)
  : Lemma (requires d <> 0 /\ n == witness /\ witness == d * q /\ a == n / d)
          (ensures a == q) =
  M.cancel_mul_div q d

let lemma_product_values (swapped:bool) (x y d q n witness:int)
  : Lemma (requires n == x * y /\ witness == d * q /\
                    (if swapped then y == d /\ x == q else x == d /\ y == q))
          (ensures n == witness) = ()

let lemma_unit_values (q one negative minus_one positive_value negative_value:int)
  : Lemma (requires one == 1 /\ negative == -q /\ minus_one == -1 /\
                    positive_value == q / one /\ negative_value == negative / minus_one)
          (ensures positive_value == q /\ negative_value == q) = ()

let lemma_negated_values (n witness minus q:int)
  : Lemma (requires minus == -1 /\ witness == minus * q /\ n == witness)
          (ensures n == -q) = ()
#pop-options

let lemma_parts (e n d:expr)
  : Lemma (requires D.scoped [] e /\ parts e == Some (n, d))
          (ensures e == App DV.quotient_decl [n; d] /\
                   D.scoped [] n /\ D.scoped [] d /\
                   get_sort n == A.int_s /\ get_sort d == A.int_s) =
  match e with
  | App _ [x; y] ->
    assert (D.scoped_args [] [x; y]);
    assert (D.scoped_args [] [y]);
    assert (D.scoped [] y)
  | _ -> ()

let lemma_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (f:func_decl) (a b:expr) (product:bool)
  : Lemma (requires D.scoped [] (App f [a; b]) /\
                    I.classify f == I.Calculate (if product then A.Mul else A.Add))
          (ensures D.scoped [] a /\ D.scoped [] b /\
                   get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   get_sort (App f [a; b]) == A.int_s /\
                   AR.integer s bc model other [] rho (App f [a; b]) ==
                     (if product
                      then AR.integer s bc model other [] rho a * AR.integer s bc model other [] rho b
                      else AR.integer s bc model other [] rho a + AR.integer s bc model other [] rho b)) =
  AR.lemma_int_binary s bc model other [] rho f a b (if product then A.Mul else A.Add)

let lemma_construct (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (product:bool)
    (a:expr{D.scoped [] a /\ get_sort a == A.int_s})
    (b:expr{D.scoped [] b /\ get_sort b == A.int_s})
  : Lemma (D.scoped [] (RM.binary product a b) /\ get_sort (RM.binary product a b) == A.int_s /\
           AR.integer s bc model other [] rho (RM.binary product a b) ==
             (if product
              then AR.integer s bc model other [] rho a * AR.integer s bc model other [] rho b
              else AR.integer s bc model other [] rho a + AR.integer s bc model other [] rho b)) =
  if product then assert_norm (I.classify (RM.binary_decl true) == I.Calculate A.Mul)
  else assert_norm (I.classify (RM.binary_decl false) == I.Calculate A.Add);
  assert_norm (D.scoped [] (RM.binary product a b));
  lemma_binary s bc model other rho (RM.binary_decl product) a b product

let lemma_closed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (e:expr{D.scoped [] e})
  : Lemma (T.evaluate s bc model other e ==
           T.evaluate_at s bc model other [] (T.empty_environment (S.signature s)) e) = ()

let lemma_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a:expr{D.scoped [] a /\ get_sort a == A.int_s})
    (b:expr{D.scoped [] b /\ get_sort b == A.int_s})
  : Lemma (requires AR.integer s bc model other [] (T.empty_environment (S.signature s)) a ==
                    AR.integer s bc model other [] (T.empty_environment (S.signature s)) b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  AR.lemma_integer_equality s bc model other [] (T.empty_environment (S.signature s)) a b;
  lemma_closed s bc model other a;
  lemma_closed s bc model other b

let lemma_quotient_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (n d:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] (App DV.quotient_decl [n; d]) /\
                    AR.integer s bc model other [] rho d <> 0)
          (ensures AR.integer s bc model other [] rho (App DV.quotient_decl [n; d]) ==
                   AR.integer s bc model other [] rho n / AR.integer s bc model other [] rho d) =
  DV.lemma_classify_canonical ();
  DV.lemma_quotient_at s bc model other [] rho DV.quotient_decl n d

let sum_target (f:func_decl) (first:bool) (q r d:expr) : expr =
  let tail = App DV.quotient_decl [r; d] in
  App f (if first then [tail; q] else [q; tail])

let lemma_shift (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (first:bool) (k:int{k <> 0})
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (r:expr{D.scoped [] r /\ get_sort r == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\ A.numeral d == Some (k, 1) /\
                    D.scoped [] (App DV.quotient_decl [n; d]) /\
                    D.scoped [] (App DV.quotient_decl [r; d]) /\
                    D.scoped [] (sum_target f first q r d) /\
                    I.classify f == I.Calculate A.Add /\
                    AR.arithmetic_equivalent n (RM.witness_rhs r d q))
          (ensures T.evaluate s bc model other (App DV.quotient_decl [n; d]) ==
                   T.evaluate s bc model other (sum_target f first q r d)) =
  let rho = T.empty_environment (S.signature s) in
  let product = RM.binary true d q in
  let sum = RM.witness_rhs r d q in
  let quotient = App DV.quotient_decl [r; d] in
  let source = App DV.quotient_decl [n; d] in
  let target = sum_target f first q r d in
  lemma_construct s bc model other rho true d q;
  assert (AR.integer s bc model other [] rho product ==
          AR.integer s bc model other [] rho d * AR.integer s bc model other [] rho q);
  lemma_construct s bc model other rho false r product;
  assert (AR.integer s bc model other [] rho sum ==
          AR.integer s bc model other [] rho r + AR.integer s bc model other [] rho product);
  AR.lemma_arithmetic_equivalent s bc model other [] rho n sum;
  AR.lemma_integer_equality s bc model other [] rho n sum;
  AR.lemma_int_numeral s bc model other [] rho k d;
  lemma_quotient_value s bc model other rho n d;
  lemma_quotient_value s bc model other rho r d;
  if first then lemma_binary s bc model other rho f quotient q false
  else lemma_binary s bc model other rho f q quotient false;
  lemma_shift_values first
    (AR.integer s bc model other [] rho n) (AR.integer s bc model other [] rho r)
    (AR.integer s bc model other [] rho d) (AR.integer s bc model other [] rho q)
    (AR.integer s bc model other [] rho product) (AR.integer s bc model other [] rho sum)
    (AR.integer s bc model other [] rho quotient)
    (AR.integer s bc model other [] rho source) (AR.integer s bc model other [] rho target);
  lemma_equal s bc model other source target

let lemma_shifted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ shifted a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d], App f [x; y] ->
    lemma_parts a n d;
    AR.lemma_int_binary s bc model other [] (T.empty_environment (S.signature s)) f x y A.Add;
    (match A.numeral d with
     | Some (k, _) ->
       if sum_case n d x y then (
         match y with
         | App _ [r; e] ->
           lemma_parts y r e;
           lemma_shift s bc model other f false k n r d x
         | _ -> ())
       else (
         match x with
         | App _ [r; e] ->
           lemma_parts x r e;
           lemma_shift s bc model other f true k n r d y
         | _ -> ())
     | _ -> ())
  | _, _ -> ()

let lemma_literal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (k:int)
  : Lemma (D.scoped [] (RM.literal k) /\ get_sort (RM.literal k) == A.int_s /\
           AR.integer s bc model other [] rho (RM.literal k) == k) =
  assert_norm (D.scoped [] (RM.literal k));
  AR.lemma_int_numeral s bc model other [] rho k (RM.literal k)

let lemma_factor (d e:expr) (c:pos) (dv ev:int)
  : Lemma (requires scale_factor d e == Some c /\
                    A.numeral d == Some (dv, 1) /\ A.numeral e == Some (ev, 1))
          (ensures ev <> 0 /\ dv == c * ev) = ()

let lemma_scaled_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (c:pos) (dv ev:int)
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (r:expr{D.scoped [] r /\ get_sort r == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (e:expr{D.scoped [] e /\ get_sort e == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\ ev <> 0 /\ dv == c * ev /\
                    A.numeral d == Some (dv, 1) /\ A.numeral e == Some (ev, 1) /\
                    D.scoped [] (App DV.quotient_decl [n; d]) /\
                    D.scoped [] (App DV.quotient_decl [r; e]) /\
                    AR.arithmetic_equivalent n (RM.binary true (RM.literal c) r))
          (ensures T.evaluate s bc model other (App DV.quotient_decl [n; d]) ==
                   T.evaluate s bc model other (App DV.quotient_decl [r; e])) =
  let rho = T.empty_environment (S.signature s) in
  let factor = RM.literal c in
  let factored = RM.binary true factor r in
  let source = App DV.quotient_decl [n; d] in
  let target = App DV.quotient_decl [r; e] in
  lemma_literal s bc model other rho c;
  lemma_construct s bc model other rho true factor r;
  AR.lemma_arithmetic_equivalent s bc model other [] rho n factored;
  AR.lemma_integer_equality s bc model other [] rho n factored;
  AR.lemma_int_numeral s bc model other [] rho dv d;
  AR.lemma_int_numeral s bc model other [] rho ev e;
  lemma_scale_nonzero c ev dv;
  lemma_quotient_value s bc model other rho n d;
  lemma_quotient_value s bc model other rho r e;
  lemma_scale_values c dv ev
    (AR.integer s bc model other [] rho factor) (AR.integer s bc model other [] rho n)
    (AR.integer s bc model other [] rho r) (AR.integer s bc model other [] rho factored)
    (AR.integer s bc model other [] rho d) (AR.integer s bc model other [] rho e)
    (AR.integer s bc model other [] rho source) (AR.integer s bc model other [] rho target);
  lemma_equal s bc model other source target

let lemma_scaled (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ scaled a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d], App _ [r; e] ->
    lemma_parts a n d;
    lemma_parts b r e;
    (match scale_factor d e, A.numeral d, A.numeral e with
     | Some c, Some (dv, _), Some (ev, _) ->
       lemma_factor d e c dv ev;
       lemma_scaled_pair s bc model other c dv ev n r d e
     | _, _, _ -> ())
  | _, _ -> ()

let lemma_factorization (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) [])
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
  : Lemma (requires factorization n d q)
          (ensures AR.integer s bc model other [] rho n ==
                   AR.integer s bc model other [] rho (RM.binary true d q)) =
  let witness = RM.binary true d q in
  lemma_construct s bc model other rho true d q;
  if AR.arithmetic_equivalent n witness then (
    AR.lemma_arithmetic_equivalent s bc model other [] rho n witness;
    AR.lemma_integer_equality s bc model other [] rho n witness)
  else (
    match n with
    | App f [x; y] ->
      lemma_binary s bc model other rho f x y true;
      let swapped = not (AR.arithmetic_equivalent x d && AR.arithmetic_equivalent y q) in
      if swapped then (
        AR.lemma_arithmetic_equivalent s bc model other [] rho y d;
        AR.lemma_integer_equality s bc model other [] rho y d;
        AR.lemma_arithmetic_equivalent s bc model other [] rho x q;
        AR.lemma_integer_equality s bc model other [] rho x q)
      else (
        AR.lemma_arithmetic_equivalent s bc model other [] rho x d;
        AR.lemma_integer_equality s bc model other [] rho x d;
        AR.lemma_arithmetic_equivalent s bc model other [] rho y q;
        AR.lemma_integer_equality s bc model other [] rho y q);
      lemma_product_values swapped
        (AR.integer s bc model other [] rho x) (AR.integer s bc model other [] rho y)
        (AR.integer s bc model other [] rho d) (AR.integer s bc model other [] rho q)
        (AR.integer s bc model other [] rho n) (AR.integer s bc model other [] rho witness)
    | _ -> ())

let lemma_guarded_test (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (reversed:bool)
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (zero:expr{D.scoped [] zero /\ get_sort zero == A.int_s})
  : Lemma (requires AR.int_numeral 0 zero)
          (ensures T.truth_at s bc model other [] rho (guarded_test reversed d zero) <==>
                   AR.integer s bc model other [] rho d == 0) =
  AR.lemma_int_numeral s bc model other [] rho 0 zero;
  if reversed then (
    T.lemma_equality_at s bc model other [] rho zero d;
    AR.lemma_integer_equality s bc model other [] rho zero d)
  else (
    T.lemma_equality_at s bc model other [] rho d zero;
    AR.lemma_integer_equality s bc model other [] rho d zero)

let lemma_guarded_construct (reversed:bool)
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
    (zero:expr{D.scoped [] zero /\ get_sort zero == A.int_s})
  : Lemma (D.scoped [] (guarded_endpoint reversed n d q zero)) =
  assert_norm (D.scoped [] (R.mk_eq_expr d zero));
  assert_norm (D.scoped [] (R.mk_eq_expr zero d));
  assert_norm (D.scoped [] (App DV.quotient_decl [n; zero]));
  assert_norm (D.scoped [] (guarded_endpoint reversed n d q zero))

let lemma_guarded_scope (reversed:bool) (n d q zero:expr)
  : Lemma (requires D.scoped [] (guarded_endpoint reversed n d q zero))
          (ensures D.scoped [] q /\ get_sort q == A.int_s /\
                   D.scoped [] (App DV.quotient_decl [n; zero]) /\
                   D.scoped [] zero /\ get_sort zero == A.int_s) =
  let guard = guarded_test reversed d zero in
  let yes = App DV.quotient_decl [n; zero] in
  assert (D.scoped_args [] [guard; yes; q]);
  assert (D.scoped_args [] [yes; q]);
  assert (D.scoped_args [] [q]);
  assert (sorts_match [guard; yes; q] [bool_sort; A.int_s; A.int_s]);
  assert (sorts_match [yes; q] [A.int_s; A.int_s]);
  assert (sorts_match [q] [A.int_s]);
  lemma_parts yes n zero

let lemma_guarded_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reversed:bool)
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
    (zero:expr{D.scoped [] zero /\ get_sort zero == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\ AR.int_numeral 0 zero /\
                    factorization n d q /\
                    D.scoped [] (App DV.quotient_decl [n; d]) /\
                    D.scoped [] (guarded_endpoint reversed n d q zero))
          (ensures T.evaluate s bc model other (App DV.quotient_decl [n; d]) ==
                   T.evaluate s bc model other (guarded_endpoint reversed n d q zero)) =
  let rho = T.empty_environment (S.signature s) in
  let source = App DV.quotient_decl [n; d] in
  let yes = App DV.quotient_decl [n; zero] in
  let target = guarded_endpoint reversed n d q zero in
  let guard = guarded_test reversed d zero in
  lemma_guarded_scope reversed n d q zero;
  assert_norm (T.classify (T.ite_decl A.int_s) == T.Choice A.int_s);
  DV.lemma_classify_canonical ();
  T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s) guard yes q;
  AR.lemma_int_numeral s bc model other [] rho 0 zero;
  lemma_guarded_test s bc model other rho reversed d zero;
  lemma_closed s bc model other source;
  lemma_closed s bc model other yes;
  lemma_closed s bc model other q;
  lemma_closed s bc model other target;
  if T.truth_at s bc model other [] rho guard then (
    lemma_equal s bc model other d zero;
    DV.lemma_binary_congruence s bc model other DV.quotient_decl n d n zero)
  else (
    let witness = RM.binary true d q in
    lemma_construct s bc model other rho true d q;
    lemma_factorization s bc model other rho n d q;
    lemma_quotient_value s bc model other rho n d;
    lemma_cancel_values
      (AR.integer s bc model other [] rho n) (AR.integer s bc model other [] rho d)
      (AR.integer s bc model other [] rho q) (AR.integer s bc model other [] rho witness)
      (AR.integer s bc model other [] rho source);
    lemma_equal s bc model other source q)

let lemma_guarded_case (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reversed:bool) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    guarded_case reversed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d], App _ [_; App _ [_; zero]; q] ->
    lemma_parts a n d;
    lemma_guarded_scope reversed n d q zero;
    lemma_guarded_pair s bc model other reversed n d q zero
  | _, _ -> ()

let lemma_guarded (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ guarded a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if guarded_case false a b then lemma_guarded_case s bc model other false a b
  else lemma_guarded_case s bc model other true a b

let lemma_choice_scope (c a b:expr)
  : Lemma (requires D.scoped [] (RM.choose c a b))
          (ensures D.scoped [] c /\ get_sort c == bool_sort /\
                   D.scoped [] a /\ get_sort a == A.int_s /\
                   D.scoped [] b /\ get_sort b == A.int_s) =
  assert (D.scoped_args [] [c; a; b]);
  assert (D.scoped_args [] [a; b]);
  assert (D.scoped_args [] [b]);
  assert (sorts_match [c; a; b] [bool_sort; A.int_s; A.int_s]);
  assert (sorts_match [a; b] [A.int_s; A.int_s]);
  assert (sorts_match [b] [A.int_s])

let lemma_literal_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) []) (k:int)
    (e:expr{D.scoped [] e /\ get_sort e == A.int_s})
  : Lemma (requires AR.arithmetic_equivalent e (RM.literal k))
          (ensures AR.integer s bc model other [] rho e == k) =
  lemma_literal s bc model other rho k;
  AR.lemma_arithmetic_equivalent s bc model other [] rho e (RM.literal k);
  AR.lemma_integer_equality s bc model other [] rho e (RM.literal k)

let lemma_negative_equivalent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (rho:V.environment base (S.signature s) [])
    (e:expr{D.scoped [] e /\ get_sort e == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
  : Lemma (requires AR.arithmetic_equivalent e (RM.binary true (RM.literal (-1)) q))
          (ensures AR.integer s bc model other [] rho e == -AR.integer s bc model other [] rho q) =
  let minus = RM.literal (-1) in
  let negated = RM.binary true minus q in
  lemma_literal s bc model other rho (-1);
  lemma_construct s bc model other rho true minus q;
  AR.lemma_arithmetic_equivalent s bc model other [] rho e negated;
  AR.lemma_integer_equality s bc model other [] rho e negated;
  lemma_negated_values
    (AR.integer s bc model other [] rho e) (AR.integer s bc model other [] rho negated)
    (AR.integer s bc model other [] rho minus) (AR.integer s bc model other [] rho q)

let lemma_unit_branches (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
    (one:expr{D.scoped [] one /\ get_sort one == A.int_s})
    (negative:expr{D.scoped [] negative /\ get_sort negative == A.int_s})
    (minus_one:expr{D.scoped [] minus_one /\ get_sort minus_one == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\ AR.int_numeral 1 one /\
                    AR.arithmetic_equivalent minus_one (RM.literal (-1)) /\
                    AR.arithmetic_equivalent negative (RM.binary true (RM.literal (-1)) q) /\
                    D.scoped [] (App DV.quotient_decl [q; one]) /\
                    D.scoped [] (App DV.quotient_decl [negative; minus_one]))
          (ensures T.evaluate s bc model other (App DV.quotient_decl [q; one]) ==
                     T.evaluate s bc model other q /\
                   T.evaluate s bc model other (App DV.quotient_decl [negative; minus_one]) ==
                     T.evaluate s bc model other q) =
  let rho = T.empty_environment (S.signature s) in
  let positive_quotient = App DV.quotient_decl [q; one] in
  let negative_quotient = App DV.quotient_decl [negative; minus_one] in
  AR.lemma_int_numeral s bc model other [] rho 1 one;
  lemma_literal_equivalent s bc model other rho (-1) minus_one;
  lemma_negative_equivalent s bc model other rho negative q;
  lemma_quotient_value s bc model other rho q one;
  lemma_quotient_value s bc model other rho negative minus_one;
  lemma_unit_values
    (AR.integer s bc model other [] rho q) (AR.integer s bc model other [] rho one)
    (AR.integer s bc model other [] rho negative) (AR.integer s bc model other [] rho minus_one)
    (AR.integer s bc model other [] rho positive_quotient)
    (AR.integer s bc model other [] rho negative_quotient);
  lemma_equal s bc model other positive_quotient q;
  lemma_equal s bc model other negative_quotient q

let lemma_expanded_case (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reversed:bool) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\
                    expanded_case reversed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d],
    App _ [_; App _ [_; zero]; App _ [_; _; App _ [sign; App _ [q; one]; App _ [negative; minus_one]]]] ->
    let rho = T.empty_environment (S.signature s) in
    let positive_quotient = App DV.quotient_decl [q; one] in
    let negative_quotient = App DV.quotient_decl [negative; minus_one] in
    let branch = RM.choose sign positive_quotient negative_quotient in
    let inner = guarded_endpoint reversed zero d branch zero in
    let guard = guarded_test reversed d zero in
    let yes = App DV.quotient_decl [n; zero] in
    let inner_yes = App DV.quotient_decl [zero; zero] in
    lemma_parts a n d;
    lemma_guarded_scope reversed n d inner zero;
    lemma_guarded_scope reversed zero d branch zero;
    lemma_choice_scope sign positive_quotient negative_quotient;
    lemma_parts positive_quotient q one;
    lemma_parts negative_quotient negative minus_one;
    lemma_unit_branches s bc model other q one negative minus_one;
    lemma_guarded_test s bc model other rho reversed d zero;
    assert_norm (T.classify (T.ite_decl A.int_s) == T.Choice A.int_s);
    T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s) sign positive_quotient negative_quotient;
    T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s) guard inner_yes branch;
    T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s) guard yes inner;
    lemma_closed s bc model other positive_quotient;
    lemma_closed s bc model other negative_quotient;
    lemma_closed s bc model other q;
    lemma_closed s bc model other branch;
    lemma_closed s bc model other inner;
    lemma_closed s bc model other yes;
    lemma_closed s bc model other b;
    let direct = guarded_endpoint reversed n d q zero in
    lemma_guarded_construct reversed n d q zero;
    T.lemma_choice_at s bc model other [] rho (T.ite_decl A.int_s) guard yes q;
    lemma_closed s bc model other direct;
    lemma_guarded_pair s bc model other reversed n d q zero
  | _, _ -> ()

let lemma_expanded (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ expanded a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if expanded_case false a b then lemma_expanded_case s bc model other false a b
  else lemma_expanded_case s bc model other true a b

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if guarded a b then lemma_guarded s bc model other a b
  else if expanded a b then lemma_expanded s bc model other a b
  else if shifted a b then lemma_shifted s bc model other a b
  else lemma_scaled s bc model other a b

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
