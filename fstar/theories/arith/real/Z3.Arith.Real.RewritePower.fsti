module Z3.Arith.Real.RewritePower

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module K = Z3.Arith.Swine.Power
module L = FStar.List.Tot
module P = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module RP = Z3.Arith.Real.Power.Model
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let numeral (n:int) (e:expr) : bool =
  get_sort e = A.real_s && A.numeral e = Some (n, 1)

let integral (e:expr) : option int =
  match A.numeral e with Some (n, 1) -> Some n | _ -> None

let power (e:expr) : option (expr & expr) =
  match e with App f [x; y] -> if f = RP.declaration then Some (x, y) else None | _ -> None

let rec copies (n:nat) (x:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else x :: copies (n - 1) x

let expansion (x:expr) (n:nat) : expr =
  let xs = copies n x in
  App { RL.real_times_decl with domain = L.map get_sort xs } xs

let expanded (x y b:expr) : bool =
  match A.numeral y with
  | Some (n, 1) -> 2 <= n && n <= 64 && P.check (expansion x n) b
  | _ -> false

let collected (a b:expr) : bool =
  match a, power b with
  | App f [p; q], Some (x, y) ->
    RL.classify f = RL.Calculate A.Mul &&
    (match power p, power q, integral y with
     | Some (u, e), Some (v, d), Some n ->
       u = x && v = x &&
       (match integral e, integral d with
        | Some i, Some j -> 0 <= i && 0 <= j && n = i + j && n <= 64
        | _, _ -> false)
     | _, _, _ -> false)
  | _, _ -> false

let numeric (x y b:expr) : bool =
  match integral x, integral y, A.numeral b with
  | Some a, Some k, Some (p, q) ->
    -18446744073709551616 <= a && a <= 18446744073709551616 && -64 <= k && k <= 64 &&
    (let v = K.power a (if k < 0 then -k else k) in
     if k >= 0 then p = v * q else if v = 0 then p = 0 else p * v = q)
  | _, _, _ -> false

let unit (x y b:expr) : bool =
  (numeral 1 x && numeral 1 b) ||
  (numeral 0 y && numeral 1 b) ||
  (numeral 1 y && b = x)

let zero_base (x y b:expr) : bool =
  numeral 0 x &&
  (match b with
   | App f [App eq [v; zero]; yes; no] ->
     f = T.ite_decl A.real_s && eq = R.eq_decl A.real_s && v = y &&
     numeral 0 zero && numeral 1 yes && numeral 0 no
   | _ -> false)

let negation_decl : func_decl = { RL.real_minus_decl with domain = [A.real_s] }

let negative (e:expr) : bool =
  match A.numeral e with
  | Some (n, _) -> n < 0
  | None ->
    (match e with
     | App f [p] ->
       f = negation_decl &&
       (match power p with
        | Some (x, _) -> (match A.numeral x with Some (n, _) -> n > 0 | None -> false)
        | None -> false)
     | _ -> false)

let even_root (x y b:expr) : bool =
  numeral 0 b &&
  negative x &&
  (match A.numeral y with Some (1, q) -> q % 2 = 0 | _ -> false)

let inverse_term (x b:expr) : bool =
  match b with
  | App div [one; denominator] ->
    div = RL.real_divide_decl && numeral 1 one && denominator = x
  | _ -> false

let inverse_power (x:expr) (n:pos) (b:expr) : bool =
  (n = 1 && inverse_term x b) ||
  (match power b with
   | Some (inverse, exponent) -> inverse_term x inverse && numeral n exponent
   | None -> false)

let reciprocal (x y b:expr) : bool =
  match integral y with
  | Some k -> -64 <= k && k < 0 &&
  (match b with
   | App f [App eq [v; zero]; yes; no] ->
     f = T.ite_decl A.real_s && eq = R.eq_decl A.real_s && v = x &&
     numeral 0 zero && numeral 0 yes && inverse_power x (-k) no
   | _ -> false)
  | None -> false

let nested (a b:expr) : bool =
  match power a, power b with
  | Some (p, outer), Some (x, combined) ->
    (match power p, integral outer, integral combined with
     | Some (base, inner), Some n, Some k ->
       base = x &&
       (match integral inner with
        | Some m -> 0 < m && m <= 64 && -64 <= n && n <= 64 && n <> 0 &&
                    k = m * n && -64 <= k && k <= 64
        | None -> false)
     | _, _, _ -> false)
  | _, _ -> false

let fractional (x y b:expr) : bool =
  A.numeral y = Some (3, 2) &&
  (match power b with
   | Some (root, outer) ->
     numeral 3 outer &&
     (match power root with
      | Some (base, unit) -> base = x && A.numeral unit = Some (1, 2)
      | None -> false)
   | None -> false)

let exact_root (x y b:expr) : bool =
  match integral x, A.numeral y, integral b with
  | Some a, Some (1, q), Some k ->
    0 <= a && a <= 18446744073709551616 &&
    0 <= k && k <= 18446744073709551616 && 2 <= q && q <= 16 && K.power k q = a
  | _, _, _ -> false

let positive (a b:expr) : bool =
  b = R.true_expr &&
  (match a with
   | App f [p; zero] ->
     RL.classify f = RL.Compare A.Ge && numeral 0 zero &&
     (match power p with
      | Some (x, _) -> (match A.numeral x with Some (n, _) -> n > 0 | _ -> false)
      | None -> false)
   | _ -> false)

let forward (a b:expr) : bool =
  get_sort a = A.real_s && get_sort b = A.real_s &&
  (match power a with
   | Some (x, y) ->
     unit x y b || zero_base x y b || reciprocal x y b ||
     numeric x y b || even_root x y b || fractional x y b || exact_root x y b || expanded x y b
   | None -> false)

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a || nested a b || nested b a ||
   collected a b || collected b a || positive a b || positive b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
