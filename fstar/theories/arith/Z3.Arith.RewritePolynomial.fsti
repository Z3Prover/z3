module Z3.Arith.RewritePolynomial

open Z3.Ast.Syntax
open FStar.Real
open FStar.List.Tot
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module L = FStar.List.Tot
module P = Z3.Arith.Linear.Semantics
module R = Z3.Arith.Syntax

type polynomial = list (int & list expr)

let monomial (xs:list expr) (rho:expr -> real) : real =
  E.numeric_product (L.map rho xs)

let monomial_weight (rho:expr -> real) (xs:list expr) : real = monomial xs rho

let value (p:polynomial) (rho:expr -> real) : real =
  P.monomial_value p (monomial_weight rho)

let negate (p:polynomial) : polynomial = L.map (fun (n, xs) -> (-n, xs)) p

let scale_row (n:int) (xs:list expr) (row:int & list expr) : int & list expr =
  let (m, ys) = row in (n * m, xs @ ys)

let rec times (p q:polynomial) : Tot polynomial (decreases p) =
  match p with
  | [] -> []
  | (n, xs) :: rest -> L.map (scale_row n xs) q @ times rest q

let rec insert (n:int) (xs:list expr) (p:polynomial)
  : Tot polynomial (decreases p) =
  match p with
  | [] -> [(n, xs)]
  | (m, ys) :: rest ->
    if R.factor_permutation xs ys then (n + m, ys) :: rest
    else (m, ys) :: insert n xs rest

let rec collect (p acc:polynomial) : Tot polynomial (decreases p) =
  match p with
  | [] -> acc
  | (n, xs) :: rest -> collect rest (insert n xs acc)

let rec sum (ps:list polynomial) : Tot polynomial (decreases ps) =
  match ps with [] -> [] | p :: rest -> p @ sum rest

let rec product (ps:list polynomial) : Tot (option polynomial) (decreases ps) =
  match ps with
  | [] -> Some [(1, [])]
  | p :: rest ->
    (match product rest with
     | Some q ->
       if L.length p * L.length q <= 256 then Some (times p q) else None
     | None -> None)

let combine (op:A.operation) (ps:list polynomial) : option polynomial =
  match op with
  | A.Add -> let p = sum ps in if L.length p <= 256 then Some p else None
  | A.Mul -> product ps
  | A.Sub ->
    let p = match ps with
      | [] -> []
      | [p] -> negate p
      | p :: rest -> p @ negate (sum rest) in
    if L.length p <= 256 then Some p else None
  | A.ToReal -> (match ps with [p] -> Some p | _ -> None)
  | _ -> None

let rec normalize (fuel:nat) (e:expr)
  : Tot (option polynomial) (decreases %[fuel; 0]) =
  if fuel = 0 || not (A.numeric_sort (get_sort e)) then None
  else match A.numeral e with
  | Some (n, 1) -> Some [(n, [])]
  | _ ->
    (match e with
     | App f args ->
       (match A.operation_of f args with
        | Some A.Add | Some A.Mul | Some A.Sub | Some A.ToReal ->
          (match normalize_args (fuel - 1) args with
           | Some ps -> combine (Some?.v (A.operation_of f args)) ps
           | None -> None)
        | _ -> Some [(1, [e])])
     | _ -> Some [(1, [e])])

and normalize_args (fuel:nat) (args:list expr)
  : Tot (option (list polynomial)) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> Some []
  | x :: rest ->
    (match normalize fuel x, normalize_args fuel rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

let calculate (op:A.operation) (xs:list real) : real =
  match op with
  | A.Add -> E.numeric_sum xs
  | A.Mul -> E.numeric_product xs
  | A.ToReal -> (match xs with [x] -> x | _ -> 0.0R)
  | _ -> E.numeric_subtract xs

let primitive (e:expr) (rho:expr -> real) : prop =
  match A.numeral e with
  | Some (n, 1) -> rho e == of_int n
  | _ ->
    (match e with
     | App f args ->
       (match A.operation_of f args with
        | Some A.Add | Some A.Mul | Some A.Sub | Some A.ToReal ->
          rho e == calculate (Some?.v (A.operation_of f args)) (L.map rho args)
        | _ -> True)
     | _ -> True)

let faithful (scope:list sort) (rho:expr -> real) : prop =
  forall (e:expr). D.scoped scope e /\ A.numeric_sort (get_sort e) ==> primitive e rho

let check (a b:expr) : bool =
  A.numeric_sort (get_sort a) && get_sort a = get_sort b &&
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match normalize 64 a, normalize 64 b with
   | Some p, Some q -> P.all_zero (collect (p @ negate q) [])
   | _, _ -> false)

val lemma_normalize (scope:list sort) (rho:expr -> real)
                    (fuel:nat) (e:expr) (p:polynomial)
  : Lemma (requires faithful scope rho /\ D.scoped scope e /\
                    A.numeric_sort (get_sort e) /\ normalize fuel e == Some p)
          (ensures value p rho == rho e)

val lemma_check (scope:list sort) (rho:expr -> real) (a b:expr)
  : Lemma (requires faithful scope rho /\ D.scoped scope a /\ D.scoped scope b /\ check a b)
          (ensures rho a == rho b)
