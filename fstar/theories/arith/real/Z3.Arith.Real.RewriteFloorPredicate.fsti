module Z3.Arith.Real.RewriteFloorPredicate

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module F = Z3.Arith.Real.RewriteFloor
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let real_number (n:int) (e:expr) : bool =
  get_sort e = A.real_s && A.numeral e = Some (n, 1)

let lower (x:expr) (n:int) (e:expr) : bool =
  match A.comparison e with
  | Some (A.Ge, a, b) -> a = x && real_number n b
  | Some (A.Le, a, b) -> b = x && real_number n a
  | _ -> false

let upper (x:expr) (n:int) (e:expr) : bool =
  match A.comparison e with
  | Some (A.Lt, a, b) -> a = x && real_number n b
  | Some (A.Gt, a, b) -> b = x && real_number n a
  | _ -> false

let interval (x:expr) (n:int) (e:expr) : bool =
  match e with
  | App f [lo; hi] ->
    f = { decl_name = "and"; domain = [bool_sort; bool_sort]; range = bool_sort;
          interp = Some op_and; int_params = [] } &&
    lower x n lo && upper x (n + 1) hi
  | _ -> false

let target (r:A.relation) (x:expr) (n:int) (e:expr) : bool =
  match r with
  | A.Le -> upper x (n + 1) e
  | A.Lt -> upper x n e
  | A.Ge -> lower x n e
  | A.Gt -> lower x (n + 1) e
  | A.Eq -> interval x n e

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match A.comparison a with
   | Some (r, App f [x], c) ->
     RL.classify f = RL.ToInt &&
     (match A.numeral c with Some (n, 1) -> target r x n b | _ -> false)
   | _ -> false)

val lemma_bounds (x:real) (n k:int)
  : Lemma (requires F.floor_interval x n)
          (ensures (n <= k <==> x <. of_int (k + 1)) /\
                   (k <= n <==> of_int k <=. x) /\
                   (n == k <==> F.floor_interval x k))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
