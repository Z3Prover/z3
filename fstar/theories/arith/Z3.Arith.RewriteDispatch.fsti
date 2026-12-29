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

let negative (x:expr) : expr =
  let minus_one = App {
    decl_name = "num"; domain = []; range = A.int_s;
    interp = Some Z3.Ast.Tags.op_num_rational; int_params = [-1; 1];
  } [] in
  App { decl_name = "*"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_mul; int_params = [] } [minus_one; x]

let absolute_numeral (x result:expr) : bool =
  match A.numeral result with
  | Some (n, 1) -> n >= 0 && (AR.equivalent x result || AR.equivalent (negative x) result)
  | _ -> false

let absolute_symbolic (x result:expr) : bool =
  match result with
  | App f [guard; yes; no] ->
    f = T.ite_decl A.int_s && yes = x && AR.equivalent no (negative x) &&
    (match A.comparison guard with
     | Some (A.Ge, y, zero) -> y = x && AR.int_numeral 0 zero
     | _ -> false)
  | _ -> false

let absolute (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match a with
   | App f [x] -> I.classify f = I.Absolute && (absolute_numeral x b || absolute_symbolic x b)
   | _ -> false)

let sequence_length (e:expr) : bool =
  match e with App f [_] -> Z3.Ast.Operators.canonical_length f | _ -> false

let reverse_relation (r:A.relation) : A.relation =
  match r with A.Le -> A.Ge | A.Lt -> A.Gt | A.Ge -> A.Le | A.Gt -> A.Lt | A.Eq -> A.Eq

let nonnegative_bound (r:A.relation) (n:int) : option bool =
  match r with
  | A.Le -> if n < 0 then Some false else None
  | A.Lt -> if n <= 0 then Some false else None
  | A.Ge -> if n <= 0 then Some true else None
  | A.Gt -> if n < 0 then Some true else None
  | A.Eq -> None

let length_result (e:expr) : option bool =
  match A.comparison e with
  | Some (r, a, b) ->
    if sequence_length a then
      (match A.numeral b with Some (n, 1) -> nonnegative_bound r n | _ -> None)
    else if sequence_length b then
      (match A.numeral a with Some (n, 1) -> nonnegative_bound (reverse_relation r) n | _ -> None)
    else None
  | _ -> None

[@@"opaque_to_smt"]
let length_bound (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match length_result a with
   | Some v -> b = (if v then C.true_expr else C.false_expr)
   | None -> false)

[@@"opaque_to_smt"]
let power_result (x y result:expr) : bool =
  (AR.int_numeral 1 x && AR.int_numeral 1 result) ||
  (AR.int_numeral 0 y && AR.int_numeral 1 result) ||
  (AR.int_numeral 1 y && result = x) ||
  (match A.numeral x, A.numeral y, A.numeral result with
   | Some (a, ad), Some (b, bd), Some (c, cd) ->
     ad = 1 && bd = 1 && cd = 1 && IP.numeral a b = Some c
   | _, _, _ -> false)

[@@"opaque_to_smt"]
let power (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match a with
   | App f [x; y] -> I.classify f = I.Power && power_result x y b
   | _ -> false)

[@@"opaque_to_smt"]
let leaf (a b:expr) : bool =
  AR.equivalent a b || rounded a b ||
  (b = C.false_expr && indivisible a) || (a = C.false_expr && indivisible b) ||
  distributed a b || distributed b a || absolute a b || absolute b a ||
  length_bound a b || length_bound b a || power a b || power b a || PP.check a b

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

val lemma_implication (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (a b:expr)
  : Lemma (requires implication a b /\ T.truth s bc model other a)
          (ensures T.truth s bc model other b)

let rec quotient (d:pos) (ms:list (int & expr)) (number:expr -> GTot int)
  : GTot int (decreases ms) =
  match ms with
  | [] -> 0
  | (n, e) :: rest -> (n / d) * number e + quotient d rest number

val lemma_quotient (d:pos) (ms:list (int & expr)) (number:expr -> GTot int)
                       (valuation:expr -> real)
  : Lemma (requires IR.divisible_terms d ms /\
                    (forall (e:expr). valuation e == of_int (number e)))
          (ensures P.monomial_value ms valuation ==
                   of_int (d * quotient d ms number))


val lemma_indivisible (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (e:expr)
  : Lemma (requires D.scoped [] e /\ indivisible e)
          (ensures not (T.truth s bc model other e))

val lemma_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (f:func_decl) (x y:expr) (op:A.operation)
  : Lemma (requires D.scoped [] (App f [x; y]) /\ f.range == A.int_s /\
                    A.operation_of f [x; y] == Some op /\ (op = A.Add \/ op = A.Mul))
          (ensures (let rho = T.empty_environment (S.signature s) in
                   let number = AR.integer s bc model other [] rho in
                   number (App f [x; y]) ==
                     (if op = A.Add then number x + number y else number x * number y)))

val lemma_distributed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (left:bool) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == A.int_s /\
                    R.distributed_product left a == Some b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)

val lemma_leaf (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ check fuel a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)


val lemma_check_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ check_args fuel xs ys)
          (ensures T.evaluate_arguments s bc model other xs ss ==
                   T.evaluate_arguments s bc model other ys ss)
