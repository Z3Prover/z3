module Z3.Arith.Integer.RewriteIndexed

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module IX = Z3.Arith.Integer.Indexed
module L = FStar.List.Tot
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_numeral (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (e:expr) (n:int)
  : Lemma (requires D.scoped [] e /\ get_sort e == A.int_s /\ numeral e == Some n)
          (ensures AR.integer s bc model other [] (T.empty_environment (S.signature s)) e == n) =
  assert (AR.int_numeral n e);
  AR.lemma_int_numeral s bc model other [] (T.empty_environment (S.signature s)) n e

let lemma_operator (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (x y:expr) (width:nat) (op:IX.operation)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ I.classify f == I.Indexed width op)
          (ensures D.scoped [] x /\ D.scoped [] y /\
            get_sort x == A.int_s /\ get_sort y == A.int_s /\ f.range == A.int_s /\
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             number (App f [x; y]) == IX.value width op (number x) (number y))) =
  let rho = T.empty_environment (S.signature s) in
  assert (f.domain == [A.int_s; A.int_s] /\ f.range == A.int_s);
  assert (D.scoped_args [] [x; y]);
  assert (D.scoped [] x /\ D.scoped_args [] [y] /\ D.scoped [] y);
  I.lemma_argument_sorts [x; y] f.domain;
  assert (L.map get_sort [y] == [A.int_s]);
  assert (get_sort y == A.int_s);
  AR.lemma_application s bc model other [] rho f [x; y];
  let vx:V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho x in
  let vy:V.value base (S.signature s) A.int_s = T.evaluate_at s bc model other [] rho y in
  assert_norm (T.evaluate_arguments_at s bc model other [] rho
    [x; y] [A.int_s; A.int_s] == [vx; vy]);
  assert (I.application s bc model.integers other f [vx; vy] ==
    I.value s model.integers (IX.value width op
      (I.number s model.integers vx) (I.number s model.integers vy)));
  I.lemma_number s model.integers (IX.value width op
    (I.number s model.integers vx) (I.number s model.integers vy))

let lemma_modulo (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (x:expr) (modulus:pos) (result:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] result /\
                    modulo x modulus result)
          (ensures D.scoped [] x /\ get_sort x == A.int_s /\ get_sort result == A.int_s /\
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             number result == number x % modulus)) =
  let rho = T.empty_environment (S.signature s) in
  match result with
  | App f [y; n] ->
    assert (f == DV.remainder_decl /\ y == x);
    DV.lemma_remainder_at s bc model other [] rho f x n;
    AR.lemma_int_numeral s bc model other [] rho modulus n
  | _ -> ()

let lemma_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (x:expr) (coefficient:int) (result:expr)
  : Lemma (requires D.scoped [] result /\ product x coefficient result)
          (ensures D.scoped [] x /\ get_sort x == A.int_s /\ get_sort result == A.int_s /\
            (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
             number result == number x * coefficient)) =
  let rho = T.empty_environment (S.signature s) in
  match result with
  | App f [a; b] ->
    AR.lemma_int_binary s bc model other [] rho f a b A.Mul;
    if a = x && AR.int_numeral coefficient b then AR.lemma_int_numeral s bc model other [] rho coefficient b
    else AR.lemma_int_numeral s bc model other [] rho coefficient a
  | _ -> ()

let lemma_numeric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (width:nat) (op:IX.operation) (x y result:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\ get_sort result == A.int_s /\
                    numeric width op x y result)
          (ensures (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
                    number result == IX.value width op (number x) (number y))) =
  match numeral x, numeral y, numeral result with
  | Some a, Some b, Some c ->
    lemma_numeral s bc model other x a;
    lemma_numeral s bc model other y b;
    lemma_numeral s bc model other result c
  | _, _, _ -> ()

let lemma_zero (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (width:nat) (op:IX.operation) (x y result:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\ zero width op x y result)
          (ensures (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
                    number result == IX.value width op (number x) (number y))) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  AR.lemma_int_numeral s bc model other [] rho 0 result;
  if width = 0 then IX.lemma_zero_width op (number x) (number y)
  else if op = IX.BitAnd then (
    if AR.int_numeral 0 x then (
      AR.lemma_int_numeral s bc model other [] rho 0 x;
      IX.lemma_band_zero_left width (number y))
    else (
      AR.lemma_int_numeral s bc model other [] rho 0 y;
      IX.lemma_band_zero width (number x)))
  else (
    AR.lemma_int_numeral s bc model other [] rho 0 x;
    IX.lemma_shl_zero_operand width (number y))

let lemma_shifted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (width:nat) (x y result:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\ shifted width x y result)
          (ensures (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
                    number result == IX.value width IX.ShiftLeft (number x) (number y))) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match numeral y, result with
  | Some amount, App f [p; n] ->
    let normalized = amount % pow2 width in
    lemma_numeral s bc model other y amount;
    DV.lemma_remainder_at s bc model other [] rho f p n;
    lemma_product s bc model other x (pow2 normalized) p;
    AR.lemma_int_numeral s bc model other [] rho (pow2 width) n;
    IX.lemma_shl_literal width (number x) amount normalized
  | _, _ -> ()

let lemma_masked (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (width:nat) (x y result:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] x /\ D.scoped [] y /\ D.scoped [] result /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s /\ masked width x y result)
          (ensures (let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
                    number result == IX.value width IX.BitAnd (number x) (number y))) =
  let number = AR.integer s bc model other [] (T.empty_environment (S.signature s)) in
  match numeral y with
  | Some mask ->
    (match find_mask 64 1 mask with
     | Some bits ->
       lemma_numeral s bc model other y mask;
       lemma_modulo s bc model other x (pow2 bits) result;
       IX.lemma_band_mask width bits (number x)
     | None -> ())
  | None -> ()

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let number = AR.integer s bc model other [] rho in
  match a with
  | App f [x; y] ->
    (match I.classify f with
     | I.Indexed width op ->
       lemma_operator s bc model other f x y width op;
       if numeric width op x y b then lemma_numeric s bc model other width op x y b
       else if zero width op x y b then lemma_zero s bc model other width op x y b
       else if op = IX.LogicalRight then (
         AR.lemma_int_numeral s bc model other [] rho 0 y;
         lemma_modulo s bc model other x (pow2 width) b;
         IX.lemma_lshr_zero width (number x))
       else if op = IX.ShiftLeft then lemma_shifted s bc model other width x y b
       else lemma_masked s bc model other width x y b;
       AR.lemma_integer_equality s bc model other [] rho a b
     | _ -> ())
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
