module Z3.Arith.Real.RewritePower

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = FStar.Classical
module COMP = Z3.Arith.Real.Power.Composition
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

let lemma_negation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (p:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] (App negation_decl [p]))
          (ensures D.scoped [] p /\ get_sort p == A.real_s /\
                   (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v (App negation_decl [p]) == zero -. v p)) =
  let e = App negation_decl [p] in
  let rho = T.empty_environment (S.signature s) in
  let v = RL.numeric_valuation s bc model other reals [] rho in
  assert (D.scoped [] p /\ get_sort p == A.real_s);
  assert (A.numeral e == None /\ A.operation_of negation_decl [p] == Some A.Sub);
  LIN.lemma_polynomial_primitive s bc model other reals [] rho e;
  assert (P.primitive e v);
  assert (E.numeric_subtract [v p] == zero -. v p)

#push-options "--fuel 0 --ifuel 0"
let lemma_negative (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (e:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] e /\
                    get_sort e == A.real_s /\ negative e)
          (ensures RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) e <. zero) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  match A.numeral e with
  | Some (n, d) -> lemma_numeral s bc model other reals e n d
  | None ->
    (match e with
     | App _ [p] ->
       lemma_negation s bc model other reals p;
       (match power p with
        | Some (x, y) ->
          lemma_power s bc model other reals p x y;
          (match A.numeral x with
           | Some (n, d) ->
             lemma_numeral s bc model other reals x n d;
             RP.positive_base (v x) (v y)
           | None -> ())
        | None -> ())
     | _ -> ())
#pop-options

let lemma_integral_value (x k:int)
  : Lemma (RP.value (of_int x) (of_int k) ==
      (let v = K.power x (if k < 0 then -k else k) in
       if k >= 0 then of_int v else RM.inverse (of_int v))) =
  reveal_opaque (`%RP.value) (RP.value (of_int x) (of_int k));
  if k >= 0 then (
    RM.natural_bridge (RP.classifier ()) (of_int x) k;
    RI.natural_cast x k)
  else (
    assert (of_int k == zero -. of_int (-k));
    assert ((if k < 0 then -k else k) == -k);
    RI.real_negative_integer (RP.classifier ()) x (-k))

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
  lemma_negative s bc model other reals x;
  match A.numeral y with
  | Some (1, q) ->
    lemma_numeral s bc model other reals y 1 q;
    lemma_numeral s bc model other reals b 0 1;
    lemma_even_root_value (RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) x) q
  | _ -> ()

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
let lemma_reciprocal_value (x:real) (n:pos)
  : Lemma (RP.value x (of_int (-n)) == N.ipow (RM.inverse x) n) =
  reveal_opaque (`%RP.value) (RP.value x (of_int (-n)));
  RM.negative_integer (RP.classifier ()) x n;
  COMP.inverse_power x n

let lemma_inverse_term (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] x /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ inverse_term x b /\
                    RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) x =!= zero)
          (ensures RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) b ==
                   RM.inverse (RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) x)) =
  let rho = T.empty_environment (S.signature s) in
  let v = RL.real_at s bc model other reals [] rho in
  match b with
  | App div [one; denominator] ->
    assert_norm (RL.classify RL.real_divide_decl == RL.Divide);
    RL.lemma_real_divide_at s bc model other reals [] rho div one denominator;
    lemma_numeral s bc model other reals one 1 1;
    RM.inverse_nonzero (v x);
    RM.field_fraction_equivalent (v b) FStar.Real.one FStar.Real.one (v x)
  | _ -> ()

let lemma_inverse_power (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x:expr) (n:pos) (b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] x /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ inverse_power x n b /\
                    RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) x =!= zero)
          (ensures RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) b ==
                   N.ipow (RM.inverse (RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) x)) n) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  if n = 1 && inverse_term x b then (
    lemma_inverse_term s bc model other reals x b;
    N.power_one (RM.inverse (v x)))
  else match power b with
  | Some (inverse, exponent) ->
    lemma_power s bc model other reals b inverse exponent;
    lemma_inverse_term s bc model other reals x inverse;
    lemma_numeral s bc model other reals exponent n 1;
    RP.natural (v inverse) n
  | None -> ()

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
  match integral y, b with
  | Some k, App f [App eq [arg; zero]; yes; no] ->
    lemma_numeral s bc model other reals y k 1;
    lemma_reciprocal_value (v x) (-k);
    let guard = App eq [arg; zero] in
    lemma_conditional_shape f eq arg zero yes no;
    lemma_numeral s bc model other reals zero 0 1;
    lemma_numeral s bc model other reals yes 0 1;
    RL.lemma_real_equality_at s bc model other reals [] rho x zero;
    T.lemma_choice_at s bc model other [] rho f guard yes no;
    assert (T.truth_at s bc model other [] rho guard <==> v x == FStar.Real.zero);
    assert (v b == (if T.truth_at s bc model other [] rho guard then v yes else v no));
    if T.truth_at s bc model other [] rho guard
    then (
      RM.inverse_zero ();
      N.power_zero_base (-k))
    else lemma_inverse_power s bc model other reals x (-k) no
  | _, _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_nested_value (x:real) (m:pos) (n:int{n <> 0})
  : Lemma (RP.value (RP.value x (of_int m)) (of_int n) == RP.value x (of_int (m * n))) =
  reveal_opaque (`%RP.value) (RP.value (RP.value x (of_int m)) (of_int n));
  reveal_opaque (`%RP.value) (RP.value x (of_int m));
  reveal_opaque (`%RP.value) (RP.value x (of_int (m * n)));
  COMP.integral_composition (RP.classifier ()) x m n

let lemma_nested (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ nested a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  match power a, power b with
  | Some (p, outer), Some (x, combined) ->
    lemma_power s bc model other reals a p outer;
    lemma_power s bc model other reals b x combined;
    (match power p, integral outer, integral combined with
     | Some (base, inner), Some n, Some k ->
       lemma_power s bc model other reals p base inner;
       (match integral inner with
        | Some m ->
          lemma_numeral s bc model other reals inner m 1;
          lemma_numeral s bc model other reals outer n 1;
          lemma_numeral s bc model other reals combined k 1;
          lemma_nested_value (v x) m n;
          lemma_equal s bc model other reals a b
        | None -> ())
     | _, _, _ -> ())
  | _, _ -> ()

let lemma_fractional_value (x:real)
  : Lemma (RP.value x (3.0R /. 2.0R) == RP.value (RP.value x (one /. 2.0R)) 3.0R) =
  reveal_opaque (`%RP.value) (RP.value x (3.0R /. 2.0R));
  reveal_opaque (`%RP.value) (RP.value (RP.value x (one /. 2.0R)) 3.0R);
  reveal_opaque (`%RP.value) (RP.value x (one /. 2.0R));
  COMP.split_three_halves (RP.classifier ()) x

let lemma_fractional (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\ fractional x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
  lemma_numeral s bc model other reals y 3 2;
  match power b with
  | Some (root, outer) ->
    lemma_power s bc model other reals b root outer;
    lemma_numeral s bc model other reals outer 3 1;
    (match power root with
     | Some (base, unit) ->
       lemma_power s bc model other reals root base unit;
       lemma_numeral s bc model other reals unit 1 2;
       lemma_fractional_value (v x)
     | None -> ())
  | None -> ()

let lemma_exact_root_value (a k:nat) (q:pos)
  : Lemma (requires K.power k q == a)
          (ensures RP.value (of_int a) (one /. of_int q) == of_int k) =
  reveal_opaque (`%RP.value) (RP.value (of_int a) (one /. of_int q));
  COMP.exact_natural_root (RP.classifier ()) a k q

let lemma_exact_root (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (reals:RL.carrier base) (x y b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] b /\
                    get_sort x == A.real_s /\ get_sort y == A.real_s /\
                    get_sort b == A.real_s /\ exact_root x y b)
          (ensures (let v = RL.real_at s bc model other reals [] (T.empty_environment (S.signature s)) in
                    v b == RP.value (v x) (v y))) =
  match integral x, A.numeral y, integral b with
  | Some a, Some (1, q), Some k ->
    lemma_numeral s bc model other reals x a 1;
    lemma_numeral s bc model other reals y 1 q;
    lemma_numeral s bc model other reals b k 1;
    lemma_exact_root_value a k q
  | _, _, _ -> ()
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
    else if fractional x y b then lemma_fractional s bc model other reals x y b
    else if exact_root x y b then lemma_exact_root s bc model other reals x y b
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
  else if nested a b then lemma_nested s bc model other reals a b
  else if nested b a then lemma_nested s bc model other reals b a
  else if collected a b then lemma_collected s bc model other reals a b
  else if collected b a then lemma_collected s bc model other reals b a
  else if positive a b then lemma_positive s bc model other reals a b
  else lemma_positive s bc model other reals b a
#pop-options
