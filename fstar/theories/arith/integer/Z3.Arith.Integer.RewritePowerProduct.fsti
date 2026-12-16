module Z3.Arith.Integer.RewritePowerProduct

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module I = Z3.Arith.Integer.Semantics
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module T = Z3.Semantics.Core
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module L = FStar.List.Tot
module C = Z3.Proof.Clause

let rec repeated (x:expr) (xs:list expr) : Tot bool (decreases (L.length xs)) =
  match xs with [] -> true | y :: rest -> y = x && repeated x rest

let exponent (y:expr) : option nat =
  if get_sort y <> A.int_s then None
  else match A.numeral y with
  | Some (n, 1) -> if n >= 2 && n <= 64 then Some n else None
  | _ -> None

let expanded (x:expr) (n:nat) (b:expr) : bool =
  match b with
  | App f xs -> I.classify f = I.Calculate A.Mul &&
                sorts_match xs f.domain && L.length xs = n && repeated x xs
  | _ -> false

[@@"opaque_to_smt"]
let leaf (a b:expr) : bool =
  get_sort a = A.int_s && get_sort b = A.int_s &&
  (match a with
   | App f [x; y] ->
     I.classify f = I.Power && get_sort x = A.int_s &&
     (match exponent y with Some n -> expanded x n b | None -> false)
   | _ -> false)

let zero_side (e:expr) : option expr =
  match A.comparison e with
  | Some (A.Eq, x, y) ->
    if get_sort x <> A.int_s then None
    else if AR.int_numeral 0 y then Some x
    else if AR.int_numeral 0 x then Some y
    else None
  | _ -> None

[@@"opaque_to_smt"]
let zero_leaf (a b:expr) : bool =
  match zero_side a, zero_side b with
  | Some product, Some x ->
    (match product with
     | App _ xs ->
       let n = L.length xs in
       n >= 2 && n <= 64 && expanded x n product
     | _ -> false)
  | _ -> false

let nonnegative_side (e:expr) : option expr =
  match A.comparison e with
  | Some (A.Ge, x, zero) ->
    if get_sort x = A.int_s && AR.int_numeral 0 zero then Some x else None
  | _ -> None

[@@"opaque_to_smt"]
let odd_sign_leaf (a b:expr) : bool =
  match nonnegative_side a, nonnegative_side b with
  | Some (App f [x; y]), Some z ->
    I.classify f = I.Power && get_sort x = A.int_s && x = z &&
    (match exponent y with Some n -> n % 2 = 1 | None -> false)
  | _ -> false

[@@"opaque_to_smt"]
let odd_product_leaf (a b:expr) : bool =
  match nonnegative_side a, nonnegative_side b with
  | Some (App f [k; App p [x; y]]), Some (App g [l; z]) ->
    I.classify f = I.Calculate A.Mul &&
    I.classify g = I.Calculate A.Mul &&
    sorts_match [k; App p [x; y]] f.domain &&
    sorts_match [l; z] g.domain &&
    k = l && x = z && get_sort x = A.int_s &&
    I.classify p = I.Power &&
    (match exponent y with Some n -> n % 2 = 1 | None -> false)
  | _ -> false

[@@"opaque_to_smt"]
let common_exponent_leaf (a b:expr) : bool =
  match a, b with
  | App f [App p [x; e]; App q [y; d]], App r [App g [u; v]; w] ->
    I.classify f = I.Calculate A.Mul &&
    I.classify g = I.Calculate A.Mul &&
    I.classify p = I.Power && I.classify q = I.Power && I.classify r = I.Power &&
    sorts_match [App p [x; e]; App q [y; d]] f.domain &&
    sorts_match [u; v] g.domain &&
    get_sort x = A.int_s && get_sort y = A.int_s && get_sort e = A.int_s &&
    x = u && y = v && e = d && e = w
  | _ -> false

let comparison_numeral (rel:A.relation) (x:expr) (n:int) (e:expr) : bool =
  get_sort x = A.int_s &&
  (match A.comparison e with
   | Some (r, y, value) -> r = rel && x = y && AR.int_numeral n value
   | _ -> false)

let nonunit_guard (x c:expr) : bool =
  match c with
  | App n [App f [one; minus_one]] ->
    n = C.not_decl && f = C.or_decl [one; minus_one] &&
    comparison_numeral A.Eq x 1 one && comparison_numeral A.Eq x (-1) minus_one
  | _ -> false

let negative_guard (e d c:expr) : bool =
  match c with
  | App f [a; b] ->
    f = C.or_decl [a; b] &&
    comparison_numeral A.Lt e 0 a && comparison_numeral A.Lt d 0 b
  | _ -> false

let collection_guard (x e d c:expr) : bool =
  match c with
  | App f [unit; negative] ->
    f = C.and_decl [unit; negative] && nonunit_guard x unit && negative_guard e d negative
  | _ -> false

let common_base_result (x e d b:expr) : bool =
  match b with
  | App f [c; zero; App p [y; App g [u; v]]] ->
    f = T.ite_decl A.int_s && collection_guard x e d c && AR.int_numeral 0 zero &&
    I.classify p = I.Power && I.classify g = I.Calculate A.Add &&
    sorts_match [u; v] g.domain && y = x && u = e && v = d
  | _ -> false

[@@"opaque_to_smt"]
let common_base_leaf (a b:expr) : bool =
  match a with
  | App f [App p [x; e]; App q [y; d]] ->
    I.classify f = I.Calculate A.Mul &&
    sorts_match [App p [x; e]; App q [y; d]] f.domain &&
    I.classify p = I.Power && I.classify q = I.Power && x = y &&
    get_sort x = A.int_s && get_sort e = A.int_s && get_sort d = A.int_s &&
    common_base_result x e d b
  | _ -> false

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (leaf a b || leaf b a || zero_leaf a b || zero_leaf b a ||
   odd_sign_leaf a b || odd_sign_leaf b a ||
   odd_product_leaf a b || odd_product_leaf b a ||
   common_exponent_leaf a b || common_exponent_leaf b a ||
   common_base_leaf a b || common_base_leaf b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (model:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
