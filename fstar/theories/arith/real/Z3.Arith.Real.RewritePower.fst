module Z3.Arith.Real.RewritePower

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = FStar.Classical
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module K = Z3.Arith.Swine.Power
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module N = Z3.Arith.Rewriter.Power
module P = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module RP = Z3.Arith.Real.Power.Model
module RI = Z3.Arith.Real.Power.Integer
module RM = Z3.Arith.Real.Power
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let lemma_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (e:expr) (n:int) (d:pos)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] e /\
                    get_sort e == A.real_s /\ A.numeral e == Some (n, d))
          (ensures RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) e ==
                   of_int n /. of_int d) =
  match e with
  | App f [] -> RL.lemma_real_numeral_at s bc model other reals [] (T.empty_environment (S.signature s)) f n d
  | _ -> ()

let lemma_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == A.real_s /\ get_sort b == A.real_s /\
                    RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) a ==
                    RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  RL.lemma_real_injective s reals
    (T.evaluate s bc model other a) (T.evaluate s bc model other b)

let lemma_power (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ power a == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y /\ get_sort x == A.real_s /\
                   get_sort y == A.real_s /\ get_sort a == A.real_s /\
                   (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v a == RP.value (v x) (v y))) =
  match a with
  | App f [_; _] ->
    assert (f == RP.declaration);
    assert_norm (RL.classify RP.declaration == RL.Power);
    RL.lemma_real_power_at s bc model other reals [] (T.empty_environment (S.signature s)) f x y
  | _ -> ()

let lemma_integral_value (x k:int)
  : Lemma (RP.value (of_int x) (of_int k) ==
      (let v = K.power x (if k < 0 then -k else k) in
       if k >= 0 then of_int v else RM.inverse (of_int v))) =
  reveal_opaque (`%RP.value) (RP.value (of_int x) (of_int k));
  if k >= 0 then (
    RM.natural_bridge (RP.classifier ()) (of_int x) k;
    RI.natural_cast x k)
  else RI.real_negative_integer (RP.classifier ()) x (-k)

#push-options "--fuel 0 --ifuel 0"
let lemma_fraction_integer (p v:int) (q:pos)
  : Lemma (requires p == v * q)
          (ensures of_int p /. of_int q == of_int v) =
  RM.integer_product_cast v q

let lemma_fraction_reciprocal (p v:int) (q:pos)
  : Lemma (requires v <> 0 /\ p * v == q)
          (ensures of_int p /. of_int q == one /. of_int v) =
  RM.integer_product_cast p v;
  RM.field_fraction_equivalent (of_int p) (of_int q) one (of_int v)
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_numeric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ get_sort b == A.real_s /\
                    numeric x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  match integral x, integral y, A.numeral b with
  | Some a, Some k, Some (p, q) ->
    lemma_numeral s bc model other reals x a 1;
    lemma_numeral s bc model other reals y k 1;
    lemma_numeral s bc model other reals b p q;
    lemma_integral_value a k;
    let v = K.power a (if k < 0 then -k else k) in
    if k >= 0 then lemma_fraction_integer p v q
    else if v = 0 then ()
    else lemma_fraction_reciprocal p v q
  | _, _, _ -> ()

let lemma_unit (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ get_sort b == A.real_s /\
                    unit x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  if numeral 1 x && numeral 1 b then (
    lemma_numeral s bc model other reals x 1 1;
    lemma_numeral s bc model other reals b 1 1;
    RP.one_base (v y))
  else if numeral 0 y && numeral 1 b then (
    lemma_numeral s bc model other reals y 0 1;
    lemma_numeral s bc model other reals b 1 1;
    RP.zero_exponent (v x))
  else (
    lemma_numeral s bc model other reals y 1 1;
    RP.one_exponent (v x))

let lemma_even_root_value (x:real{x <. zero}) (q:pos{q % 2 = 0})
  : Lemma (RP.value x (one /. of_int q) == zero) =
  reveal_opaque (`%RP.value) (RP.value x (one /. of_int q));
  let c = RP.classifier () in
  RM.unit_value q;
  RM.even_fraction_outside c (RM.unit_fraction q);
  RM.outside_domain_zero c x (one /. of_int q)

let lemma_even_root (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ even_root x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  match A.numeral x, A.numeral y with
  | Some (n, d), Some (1, q) ->
    lemma_numeral s bc model other reals x n d;
    lemma_numeral s bc model other reals y 1 q;
    lemma_numeral s bc model other reals b 0 1;
    lemma_even_root_value (of_int n /. of_int d) q
  | _, _ -> ()

#pop-options

let rec lemma_copies (x:expr) (n:nat)
  : Lemma (requires D.scoped [] x /\ get_sort x == A.real_s)
          (ensures D.scoped_args [] (copies n x) /\
                   sorts_match (copies n x) (L.map get_sort (copies n x)) /\
                   RL.real_sorts (L.map get_sort (copies n x)) /\
                   A.same_sort A.real_s (copies n x) /\
                   L.length (copies n x) == n) (decreases n) =
  if n > 0 then lemma_copies x (n - 1)

let rec lemma_copies_product (v:expr -> real) (x:expr) (n:nat)
  : Lemma (E.numeric_product (L.map v (copies n x)) == N.ipow (v x) n) (decreases n) =
  if n > 0 then lemma_copies_product v x (n - 1)

let lemma_expansion (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x:expr) (n:nat{n >= 2})
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] x /\ get_sort x == A.real_s)
          (ensures D.scoped [] (expansion x n) /\ get_sort (expansion x n) == A.real_s /\
                   (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v (expansion x n) == N.ipow (v x) n)) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.numeric_valuation s bc model other reals [] rho in
  lemma_copies x n;
  assert (D.scoped [] (expansion x n));
  LIN.lemma_polynomial_primitive s bc model other reals [] rho (expansion x n);
  lemma_copies_product v x n;
  assert (P.primitive (expansion x n) v);
  match expansion x n with
  | App f xs ->
    assert (A.operation_of f xs == Some A.Mul);
    assert (A.numeral (expansion x n) == None)
  | _ -> ()

let lemma_polynomial (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == A.real_s /\ get_sort b == A.real_s /\ P.check a b)
          (ensures RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) a ==
                   RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) b) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.numeric_valuation s bc model other reals [] rho in
  let primitive (term:expr)
    : Lemma (D.scoped [] term /\ A.numeric_sort (get_sort term) ==> P.primitive term v) =
    if D.scoped [] term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals [] rho term in
  C.forall_intro primitive;
  P.lemma_check [] v a b

#push-options "--fuel 0 --ifuel 0"
let lemma_expanded (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ get_sort b == A.real_s /\
                    expanded x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  match A.numeral y with
  | Some (n, 1) ->
    lemma_numeral s bc model other reals y n 1;
    RP.natural (v x) n;
    lemma_expansion s bc model other reals x n;
    lemma_polynomial s bc model other reals (expansion x n) b;
    assert (v y == of_int n);
    assert (v b == N.ipow (v x) n)
  | _ -> ()
#pop-options

let lemma_conditional_shape (f eq:func_decl) (arg zero yes no:expr)
  : Lemma (requires D.scoped [] (App f [App eq [arg; zero]; yes; no]))
          (ensures D.scoped [] (App eq [arg; zero]) /\
                   D.scoped [] zero /\ D.scoped [] yes /\ D.scoped [] no) =
  assert (D.scoped_args [] [App eq [arg; zero]; yes; no]);
  assert (D.scoped_args [] [yes; no]);
  assert (D.scoped_args [] [no]);
  assert (D.scoped_args [] [arg; zero]);
  assert (D.scoped_args [] [zero])

#push-options "--fuel 0 --ifuel 0"
let lemma_zero_base (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ zero_base x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.real_at s bc model other reals [] rho in
  lemma_numeral s bc model other reals x 0 1;
  RP.zero_base (v y);
  match b with
  | App f [App eq [arg; zero]; yes; no] ->
    lemma_conditional_shape f eq arg zero yes no;
    let guard = App eq [arg; zero] in
    lemma_numeral s bc model other reals zero 0 1;
    lemma_numeral s bc model other reals yes 1 1;
    lemma_numeral s bc model other reals no 0 1;
    RL.lemma_real_equality_at s bc model other reals [] rho y zero;
    T.lemma_choice_at s bc model other [] rho f guard yes no;
    assert (T.truth_at s bc model other [] rho guard <==> v y == FStar.Real.zero);
    assert (v b == (if T.truth_at s bc model other [] rho guard then v yes else v no));
    if T.truth_at s bc model other [] rho guard then () else ()
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_reciprocal_value (x:real)
  : Lemma (RP.value x (of_int (-1)) == RM.inverse x) =
  reveal_opaque (`%RP.value) (RP.value x (of_int (-1)));
  RM.negative_integer (RP.classifier ()) x 1;
  N.power_one x

let lemma_reciprocal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ reciprocal x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.real_at s bc model other reals [] rho in
  lemma_numeral s bc model other reals y (-1) 1;
  lemma_reciprocal_value (v x);
  match b with
  | App f [App eq [arg; zero]; yes; App div [one; denominator]] ->
    let guard = App eq [arg; zero] in
    let no = App div [one; denominator] in
    lemma_conditional_shape f eq arg zero yes no;
    assert_norm (RL.classify RL.real_divide_decl == RL.Divide);
    RL.lemma_real_divide_at s bc model other reals [] rho div one denominator;
    lemma_numeral s bc model other reals zero 0 1;
    lemma_numeral s bc model other reals yes 0 1;
    lemma_numeral s bc model other reals one 1 1;
    RL.lemma_real_equality_at s bc model other reals [] rho x zero;
    T.lemma_choice_at s bc model other [] rho f guard yes no;
    assert (T.truth_at s bc model other [] rho guard <==> v x == FStar.Real.zero);
    assert (v b == (if T.truth_at s bc model other [] rho guard then v yes else v no));
    if T.truth_at s bc model other [] rho guard
    then RM.inverse_zero ()
    else RM.field_fraction_equivalent (v no) FStar.Real.one FStar.Real.one (v x)
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_collected (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ collected a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.real_at s bc model other reals [] rho in
  match a, power b with
  | App f [p; q], Some (x, y) ->
    RL.lemma_real_binary_at s bc model other reals [] rho f p q A.Mul;
    lemma_power s bc model other reals b x y;
    (match power p, power q, integral y with
     | Some (u, e), Some (w, d), Some n ->
       lemma_power s bc model other reals p u e;
       lemma_power s bc model other reals q w d;
       (match integral e, integral d with
        | Some i, Some j ->
          lemma_numeral s bc model other reals e i 1;
          lemma_numeral s bc model other reals d j 1;
          lemma_numeral s bc model other reals y n 1;
          RP.natural (v x) i;
          RP.natural (v x) j;
          RP.natural (v x) n;
          N.power_add (v x) i j;
          lemma_equal s bc model other reals a b
        | _, _ -> ())
     | _, _, _ -> ())
  | _, _ -> ()

let lemma_true (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
  : Lemma (T.truth s bc model other R.true_expr == true) =
  assert_norm (D.scoped [] R.true_expr);
  match R.true_expr with
  | App f [] ->
    T.lemma_evaluate_core_at s bc model other [] (T.empty_environment (S.signature s)) f [];
    T.lemma_truth_boolean s bc true
  | _ -> ()

let lemma_positive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ positive a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.real_at s bc model other reals [] rho in
  match a with
  | App f [p; zero] ->
    RL.lemma_real_comparison_at s bc model other reals [] rho f p zero A.Ge;
    lemma_numeral s bc model other reals zero 0 1;
    (match power p with
     | Some (x, y) ->
       lemma_power s bc model other reals p x y;
       (match A.numeral x with
        | Some (n, d) ->
          lemma_numeral s bc model other reals x n d;
          RP.positive_base (v x) (v y);
          lemma_true s bc model other;
          T.lemma_boolean_equality_at s bc model other [] rho a b;
          T.lemma_equality_at s bc model other [] rho a b
        | None -> ())
     | None -> ())
  | _ -> ()

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match power a with
  | Some (x, y) ->
    lemma_power s bc model other reals a x y;
    if unit x y b then lemma_unit s bc model other reals x y b
    else if zero_base x y b then lemma_zero_base s bc model other reals x y b
    else if reciprocal x y b then lemma_reciprocal s bc model other reals x y b
    else if numeric x y b then lemma_numeric s bc model other reals x y b
    else if even_root x y b then lemma_even_root s bc model other reals x y b
    else lemma_expanded s bc model other reals x y b;
    lemma_equal s bc model other reals a b
  | None -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other reals a b
  else if forward b a then lemma_forward s bc model other reals b a
  else if collected a b then lemma_collected s bc model other reals a b
  else if collected b a then lemma_collected s bc model other reals b a
  else if positive a b then lemma_positive s bc model other reals a b
  else lemma_positive s bc model other reals b a
#pop-options
