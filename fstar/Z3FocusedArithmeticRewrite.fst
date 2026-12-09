module Z3FocusedArithmeticRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 100"

open Z3AstTheory
open Z3ValueTheory
open Z3ResolutionProofTheory
module A = Z3ArithmeticRewrite
module I = Z3IntegerRewrite
module E = Z3LinearArithmeticEmbed

let model (i:interpretation value) : prop =
  (exists (nu:value -> FStar.Real.real). E.numeric_model i nu) /\
  Z3BooleanRewrite.boolean_rewrite_model i

let leaf (a b:expr) : bool =
  A.equivalent a b || I.equivalent a b ||
  A.product_sign_rewrite a = Some b || A.product_sign_rewrite b = Some a

let lemma_leaf (i:interpretation value) (rho:env value) (a b:expr)
  : Lemma (requires model i /\ leaf a b)
          (ensures eval i a rho == eval i b rho) =
  if A.equivalent a b then A.lemma_equivalent_with_numeric_model a b i rho
  else if I.equivalent a b then I.lemma_equivalent_sound i rho a b
  else if A.product_sign_rewrite a = Some b then A.lemma_product_sign_with_numeric_model a b i rho
  else A.lemma_product_sign_with_numeric_model b a i rho

(* Compare bounded contexts, checking changed arithmetic leaves independently. *)
[@@"opaque_to_smt"]
let rec check (fuel:nat) (a b:expr) : Tot bool (decreases %[fuel; 0]) =
  if fuel = 0 then false
  else let next:nat = fuel - 1 in
  if a = b || leaf a b then true
  else match a, b with
  | App f xs, App g ys -> f = g && check_args next xs ys
  | _, _ -> false

and check_args (fuel:nat) (xs ys:list expr) : Tot bool (decreases %[fuel; 1; xs]) =
  match xs, ys with
  | [], [] -> true
  | x::xt, y::yt -> check fuel x y && check_args fuel xt yt
  | _, _ -> false

let rec lemma_check (fuel:nat) (i:interpretation value) (rho:env value) (a b:expr)
  : Lemma (requires model i /\ check fuel a b)
          (ensures eval i a rho == eval i b rho) (decreases %[fuel; 0]) =
  reveal_opaque (`%check) (check fuel a b);
  if fuel = 0 || a = b then ()
  else if leaf a b then lemma_leaf i rho a b
  else match a, b with
  | App _ xs, App _ ys -> lemma_check_args (fuel - 1) i rho xs ys
  | _, _ -> ()

and lemma_check_args (fuel:nat) (i:interpretation value) (rho:env value) (xs ys:list expr)
  : Lemma (requires model i /\ check_args fuel xs ys)
          (ensures eval_args i xs rho == eval_args i ys rho) (decreases %[fuel; 1; xs]) =
  reveal_opaque (`%check_args) (check_args fuel xs ys);
  match xs, ys with
  | x::xt, y::yt -> lemma_check fuel i rho x y; lemma_check_args fuel i rho xt yt
  | _, _ -> ()
