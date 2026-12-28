module Z3.Arith.Integer.RewriteModular

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module P = Z3.Arith.Linear.Semantics
module R = Z3.Arith.Syntax
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let literal (n:int) : expr =
  App { decl_name = "Int"; domain = []; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_num_rational; int_params = [n; 1] } []

let binary_decl (product:bool) : func_decl =
  { decl_name = (if product then "*" else "+"); domain = [A.int_s; A.int_s];
        range = A.int_s;
        interp = Some (if product then Z3.Ast.Tags.op_arith_mul else Z3.Ast.Tags.op_arith_add);
        int_params = [] }

let binary (product:bool) (a b:expr) : expr = App (binary_decl product) [a; b]

let difference (a b:expr) : expr =
  App { decl_name = "-"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_arith_sub; int_params = [] } [a; b]

let parts (e:expr) : option (expr & expr) =
  match e with
  | App f [n; d] -> if f = DV.remainder_decl then Some (n, d) else None
  | _ -> None

let rec quotient_terms (d:int{d <> 0}) (ms:list (int & expr))
  : Tot (list expr) (decreases ms) =
  match ms with
  | [] -> []
  | (n, e) :: rest ->
    let tail = quotient_terms d rest in
    let c = n / d in
    if c = 0 then tail
    else (if c = 1 then e else binary true (literal c) e) :: tail

let polynomial_quotient (p:A.poly) (d:int{d <> 0}) : expr =
  let terms = literal (p.P.cst / d) :: quotient_terms d (P.collect p.P.mono []) in
  App { decl_name = "+"; domain = L.map get_sort terms; range = A.int_s;
        interp = Some Z3.Ast.Tags.op_arith_add; int_params = [] } terms

let synthesize (n r d:expr) : expr =
  match A.linearize 64 (difference n r) with
  | Some p ->
    if p.P.denom <> 1 then literal 0
    else (match A.numeral d with
    | Some (k, 1) -> if k = 0 then literal 0 else polynomial_quotient p k
    | _ ->
      match A.linearize 64 d with
      | Some q ->
        if q.P.denom <> 1 then literal 0
        else if q.P.cst <> 0 then literal (p.P.cst / q.P.cst)
        else (match R.first_nonzero (P.collect q.P.mono []) with
         | Some (c, e) ->
           if c = 0 then literal 0
           else literal (R.coefficient e (P.collect p.P.mono []) / c)
         | None -> literal 0)
      | None -> literal 0)
  | None -> literal 0

let witness_rhs (r d q:expr) : expr = binary false r (binary true d q)

let multiple (n r d:expr) : bool =
  let q = synthesize n r d in
  get_sort q = A.int_s && D.scoped [] q &&
  AR.arithmetic_equivalent n (witness_rhs r d q)

let normalize (a b:expr) : bool =
  match parts a, parts b with
  | Some (n, d), Some (r, k) ->
    (n = r && AR.negated_operand d = Some k) ||
    (d = k && multiple n r d)
  | _, _ -> false

let unmod (k:int) (e out:expr) : bool =
  match e with
  | App f [x; d] -> f = DV.remainder_decl && x = out && A.numeral d = Some (k, 1)
  | _ -> false

let binary_strip (n r d:expr) : bool =
  match A.numeral d, n, r with
  | Some (k, denominator), App f [a; b], App g [c; e] ->
    denominator = 1 && k <> 0 &&
    (I.classify f = I.Calculate A.Add || I.classify f = I.Calculate A.Mul) &&
    I.classify g = I.classify f &&
    ((unmod k a c && b = e) || (unmod k b e && a = c))
  | _, _, _ -> false

let stripped (a b:expr) : bool =
  match parts a, parts b with
  | Some (n, d), Some (r, k) -> d = k && binary_strip n r d
  | _, _ -> false

let scaled (a b:expr) : bool =
  match a, b with
  | App f [App g [c; x]; d], App h [k; App i [y; e]] ->
    f = DV.remainder_decl && i = f &&
    I.classify g = I.Calculate A.Mul && I.classify h = I.Calculate A.Mul && x = y &&
    (match A.numeral c, A.numeral k, A.numeral d, A.numeral e with
     | Some (cv, cd), Some (kv, kd), Some (dv, dd), Some (ev, ed) ->
       cd = 1 && kd = 1 && dd = 1 && ed = 1 &&
       cv > 0 && kv = cv && ev <> 0 && dv = cv * ev
     | _, _, _, _ -> false)
  | _, _ -> false

let choose (c y z:expr) : expr = App (T.ite_decl A.int_s) [c; y; z]

let conditional_target (x c y z:expr) : expr =
  choose c (App DV.remainder_decl [x; y]) (App DV.remainder_decl [x; z])

let distributed (a b:expr) : bool =
  match a with
  | App f [x; App ite [c; y; z]] ->
    f = DV.remainder_decl && ite = T.ite_decl A.int_s && b = conditional_target x c y z
  | _ -> false

let magnitude (k:int) : nat = if k > 0 then k else -k

// Soundness uses checked identities, not the candidate-generation algorithm.
[@@"opaque_to_smt"]
let rec bezout (a:int) (b:nat) : Tot (int & int) (decreases b) =
  if b = 0 then (1, 0)
  else (
    M.lemma_mod_lt a b;
    let x, y = bezout b (a % b) in
    (y, x - (a / b) * y))

let predicate_parts (e:expr) : option (expr & expr & int & int) =
  match A.comparison e with
  | Some (A.Eq, modulo, target) ->
    (match parts modulo with
     | Some (n, d) ->
       (match A.numeral d, A.numeral target with
        | Some (k, kd), Some (value, vd) ->
          if kd = 1 && vd = 1 then Some (n, d, k, value) else None
        | _, _ -> None)
     | None -> None)
  | _ -> None

[@@"opaque_to_smt"]
let multiplier (n r:expr) : int =
  match A.linearize 64 n, A.linearize 64 r with
  | Some p, Some q ->
    (match R.first_nonzero (P.collect q.P.mono []) with
     | Some (c, e) ->
       if c = 0 then 0 else R.coefficient e (P.collect p.P.mono []) / c
     | None -> if q.P.cst = 0 then 0 else p.P.cst / q.P.cst)
  | _, _ -> 0

let inverted (a b:expr) : bool =
  match predicate_parts a, predicate_parts b with
  | Some (n, d, k, c), Some (r, e, j, t) ->
    if k = 0 || k <> j || d <> e then false
    else (
      let modulus = magnitude k in
      let u = multiplier n r in
      let v, _ = bezout u modulus in
      0 <= c && c < modulus && 0 <= t && t < modulus &&
      (u * v - 1) % modulus = 0 && (c - u * t) % k = 0 &&
      multiple n (binary true (literal u) r) d)
  | _, _ -> false

let forward (a b:expr) : bool =
  normalize a b || stripped a b || scaled a b || distributed a b || inverted a b

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
