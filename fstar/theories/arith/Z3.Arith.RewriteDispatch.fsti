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
