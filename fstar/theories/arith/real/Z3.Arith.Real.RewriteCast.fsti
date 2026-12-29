module Z3.Arith.Real.RewriteCast

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module IG = Z3.Arith.RewriteIntegral
module I = Z3.Arith.Integer.Semantics
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let to_real (e:expr) : expr = App RL.to_real_decl [e]
let to_int (e:expr) : expr = App RL.to_int_decl [e]
let difference (a b:expr) : expr = App RL.real_minus_decl [a; b]
let integrality_definition (e:expr) : expr = R.mk_eq_expr (to_real (to_int e)) e

let rec first_floor (fuel:nat) (e:expr)
  : Tot (option expr) (decreases %[fuel; 0]) =
  if fuel = 0 then None
  else match e with
  | App f [r] ->
    if RL.classify f = RL.ToInt then Some r else first_floor (fuel - 1) r
  | App _ args -> first_floor_args (fuel - 1) args
  | _ -> None

and first_floor_args (fuel:nat) (args:list expr)
  : Tot (option expr) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> None
  | e :: rest ->
    (match first_floor fuel e with
     | Some r -> Some r
     | None -> first_floor_args fuel rest)

let floor_numeral (e result:expr) : bool =
  match e with
  | App f [] ->
    (match RL.classify f with
     | RL.Numeral n d -> AR.int_numeral (n / d) result
     | _ -> false)
  | _ -> false

let floor_embedding (e result:expr) : bool =
  get_sort result = A.int_s && LIN.real_equivalent e (to_real result)

let floor_translation (scope:list sort) (e result:expr) : bool =
  match first_floor 64 result with
  | Some r ->
    D.scoped scope r && get_sort r = A.real_s &&
    LIN.real_equivalent (difference e (to_real result))
      (difference r (to_real (to_int r)))
  | None -> false

let integral_polynomial (e:expr) : bool =
  match PW.normalize 64 e with Some p -> IG.integral p | None -> false

let floor_binary (e result:expr) : bool =
  match e, result with
  | App f [x; y], App g [App fx [a]; App fy [b]] ->
    x = a && y = b && RL.classify fx = RL.ToInt && RL.classify fy = RL.ToInt &&
    (match RL.classify f, I.classify g with
     | RL.Calculate A.Add, I.Calculate A.Add -> integral_polynomial x || integral_polynomial y
     | RL.Calculate A.Mul, I.Calculate A.Mul -> integral_polynomial x && integral_polynomial y
     | _, _ -> false)
  | _, _ -> false

let integral_numeral (e result:expr) : bool =
  match e with
  | App f [] ->
    (match RL.classify f with
     | RL.Numeral n d -> result = (if n % d = 0 then R.true_expr else R.false_expr)
     | _ -> false)
  | _ -> false

let check (scope:list sort) (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  get_sort a = get_sort b &&
  (match a with
   | App f [e] ->
     (match RL.classify f with
      | RL.ToInt ->
        floor_numeral e b || floor_embedding e b || floor_binary e b || floor_translation scope e b
      | RL.IsInt ->
        (b = R.true_expr && integral_polynomial e) ||
        integral_numeral e b || b = integrality_definition e
      | _ -> false)
   | _ -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
