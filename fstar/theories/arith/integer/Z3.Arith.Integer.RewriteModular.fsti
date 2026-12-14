module Z3.Arith.Integer.RewriteModular

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot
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

let forward (a b:expr) : bool =
  match parts a, parts b with
  | Some (n, d), Some (r, k) ->
    (n = r && AR.negated_operand d = Some k) ||
    (d = k && multiple n r d)
  | _, _ -> false

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
