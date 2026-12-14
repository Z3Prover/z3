module Z3.Arith.Integer.RewriteQuotient

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module M = FStar.Math.Lemmas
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
  lemma_construct s bc model other rho false r product;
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

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if shifted a b then lemma_shifted s bc model other a b
  else lemma_scaled s bc model other a b

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
