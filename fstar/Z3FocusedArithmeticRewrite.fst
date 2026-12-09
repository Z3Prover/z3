module Z3FocusedArithmeticRewrite

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100 --smtencoding.nl_arith_repr native"

open Z3AstTheory
open FStar.Real
module A = Z3LinearArithmeticAst
module P = Z3LinearArithmeticTheory
module R = Z3ArithmeticSyntax
module IR = Z3IntegerRewriteSyntax
module AR = Z3SortedArithmetic
module I = Z3SortedInteger
module T = Z3SortedSemantics
module V = Z3DatatypeValue
module S = Z3DatatypeSignature
module D = Z3ExprScope
module C = Z3ClauseSyntax
module L = FStar.List.Tot

let implication (a b:expr) : bool =
  match IR.implication_coefficients a b with
  | Some cs -> AR.check_contradiction [(true, a); (false, b)] cs
  | None -> false

let rounded (a b:expr) : bool =
  get_sort a = bool_sort && get_sort b = bool_sort && implication a b && implication b a

let indivisible (e:expr) : bool = AR.integer_formula 16 e && IR.indivisible_equation e

let distributed (a b:expr) : bool =
  get_sort a = A.int_s &&
  (R.distributed_product false a = Some b || R.distributed_product true a = Some b)

let leaf (a b:expr) : bool =
  AR.equivalent a b || rounded a b ||
  (b = C.false_expr && indivisible a) || (a = C.false_expr && indivisible b) ||
  distributed a b || distributed b a

[@@"opaque_to_smt"]
let rec check (fuel:nat) (a b:expr) : Tot bool (decreases %[fuel; 0]) =
  if fuel = 0 then false
  else if get_sort a <> get_sort b then false
  else if a = b || leaf a b then true
  else match a, b with
  | App f xs, App g ys -> f = g && check_args (fuel - 1) xs ys
  | _, _ -> false

and check_args (fuel:nat) (xs ys:list expr) : Tot bool (decreases %[fuel; 1; xs]) =
  match xs, ys with
  | [], [] -> true
  | x::xt, y::yt -> check fuel x y && check_args fuel xt yt
  | _, _ -> false

let lemma_implication (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (a b:expr)
  : Lemma (requires implication a b /\ T.truth s bc model other a)
          (ensures T.truth s bc model other b) =
  if not (T.truth s bc model other b) then
    AR.lemma_check_contradiction s bc model other [(true, a); (false, b)]
      (Some?.v (IR.implication_coefficients a b))

let rec quotient (d:pos) (ms:list (int & expr)) (number:expr -> GTot int)
  : GTot int (decreases ms) =
  match ms with
  | [] -> 0
  | (n, e) :: rest -> (n / d) * number e + quotient d rest number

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
  match a with
  | App mul [x; y] ->
    let factor, sum = if left then y, x else x, y in
    (match sum with
     | App add [u; v] ->
       lemma_binary s bc model other add u v A.Add;
       lemma_binary s bc model other mul x y A.Mul;
       (match b with
        | App plus [App first [p; q]; App second [r; t]] ->
          lemma_binary s bc model other first p q A.Mul;
          lemma_binary s bc model other second r t A.Mul;
          lemma_binary s bc model other plus (App first [p; q]) (App second [r; t]) A.Add;
          AR.lemma_integer_equality s bc model other [] (T.empty_environment (S.signature s)) a b
        | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  if AR.equivalent a b then AR.lemma_equivalent s bc model other [] rho a b
  else if distributed a b then
    lemma_distributed s bc model other (R.distributed_product false a <> Some b) a b
  else if distributed b a then
    lemma_distributed s bc model other (R.distributed_product false b <> Some a) b a
  else (
    if rounded a b then (
      if T.truth s bc model other a then lemma_implication s bc model other a b;
      if T.truth s bc model other b then lemma_implication s bc model other b a)
    else (
      let e = if b = C.false_expr then a else b in
      lemma_indivisible s bc model other e;
      match C.false_expr with App f [] -> T.lemma_evaluate_core s bc model other f [] | _ -> ());
    T.lemma_boolean s bc (T.evaluate s bc model other a);
    T.lemma_boolean s bc (T.evaluate s bc model other b))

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
