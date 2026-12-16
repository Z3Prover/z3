module Z3.Arith.Integer.RewriteIndexed

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module IX = Z3.Arith.Integer.Indexed
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let numeral (e:expr) : option int =
  match A.numeral e with Some (n, 1) -> Some n | _ -> None

let bounded (n:int) : bool = -18446744073709551616 <= n && n <= 18446744073709551616

let numeric (width:nat) (op:IX.operation) (x y result:expr) : bool =
  match numeral x, numeral y, numeral result with
  | Some a, Some b, Some c -> bounded a && bounded b && IX.value width op a b = c
  | _, _, _ -> false

let modulo (x:expr) (modulus:pos) (result:expr) : bool =
  match result with
  | App f [y; n] -> f = DV.remainder_decl && y = x && AR.int_numeral modulus n
  | _ -> false

let product (x:expr) (coefficient:int) (result:expr) : bool =
  match result with
  | App f [a; b] ->
    I.classify f = I.Calculate A.Mul &&
    ((a = x && AR.int_numeral coefficient b) || (b = x && AR.int_numeral coefficient a))
  | _ -> false

let shifted (width:nat) (x y result:expr) : bool =
  match numeral y, result with
  | Some amount, App f [p; n] ->
    let normalized = amount % pow2 width in
    width > 0 && normalized < width && f = DV.remainder_decl &&
    AR.int_numeral (pow2 width) n && product x (pow2 normalized) p
  | _, _ -> false

let rec find_mask (fuel:nat) (bits:pos) (mask:int) : Tot (option pos) (decreases fuel) =
  if fuel = 0 then None
  else if mask = pow2 bits - 1 then Some bits
  else find_mask (fuel - 1) (bits + 1) mask

let masked (width:nat) (x y result:expr) : bool =
  match numeral y with
  | Some mask ->
    (match find_mask 64 1 mask with
     | Some bits -> bits < width && mask = pow2 bits - 1 && modulo x (pow2 bits) result
     | None -> false)
  | None -> false

let zero (width:nat) (op:IX.operation) (x y result:expr) : bool =
  AR.int_numeral 0 result &&
  (width = 0 ||
   (op = IX.BitAnd && (AR.int_numeral 0 x || AR.int_numeral 0 y)) ||
   (op = IX.ShiftLeft && AR.int_numeral 0 x))

let forward (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; y] ->
     (match I.classify f with
      | I.Indexed width op ->
        width <= 64 &&
        (numeric width op x y b || zero width op x y b ||
         (op = IX.LogicalRight && AR.int_numeral 0 y && modulo x (pow2 width) b) ||
         (op = IX.ShiftLeft && shifted width x y b) ||
         (op = IX.BitAnd && masked width x y b))
      | _ -> false)
   | _ -> false)

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
