module Z3.Proof.FiniteDomainRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core

let cardinality (s:sort) : option pos =
  match s with
  | SortApp (ExtensionSymbol 940 n) [BaseSort _] ->
    if n > 0 && n <= 18446744073709551615 then Some n else None
  | _ -> None

let numeral_decl (s:sort) (n:int) : func_decl = {
  decl_name = "fd.numeral"; domain = []; range = s; interp = Some 940; int_params = [n];
}

let lt_decl (s:sort) : func_decl = {
  decl_name = "fd.lt"; domain = [s; s]; range = bool_sort; interp = Some 941; int_params = [];
}

let numeral (e:expr) : option nat =
  match e with
  | App f [] ->
    (match cardinality f.range, f.int_params with
     | Some size, [n] ->
       if f = numeral_decl f.range n && n >= 0 && n < size then Some n else None
     | _ -> None)
  | _ -> None

let less (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if Some? (cardinality (get_sort a)) && get_sort a = get_sort b &&
       f = lt_decl (get_sort a) then Some (a, b) else None
  | _ -> None

let rewrite (e:expr) : option expr =
  match less e with
  | Some (a, b) ->
    if a = b then Some R.false_expr
    else
      (match numeral a, numeral b with
       | Some x, Some y -> Some (if x < y then R.true_expr else R.false_expr)
       | None, Some y -> if y = 0 then Some R.false_expr else None
       | Some x, None ->
         if x = 0 then Some (R.mk_not_expr (R.mk_eq_expr a b)) else None
       | _ -> None)
  | None ->
    (match e with
     | App f [a; b] ->
       if get_sort a = get_sort b && f = R.eq_decl (get_sort a) then
         (match numeral a, numeral b with
          | Some x, Some y -> Some (if x = y then R.true_expr else R.false_expr)
          | _ -> None)
       else None
     | _ -> None)

let check (a b:expr) : bool =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort &&
  (rewrite a = Some b || rewrite b = Some a)

(* A rank is an encoding of finite-domain values, not an encoding of syntax.
   The laws describe bounded values, native literals, equality and ordering;
   none assumes a rewrite conclusion. Uninterpreted carriers are unaffected. *)
let model (rank:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  (forall (e:expr) (size:pos).
    D.scoped [] e /\ cardinality (get_sort e) == Some size ==>
    0 <= rank e /\ rank e < size) /\
  (forall (e:expr) (n:nat). numeral e == Some n ==> rank e == n) /\
  (forall (a b:expr).
    D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
    Some? (cardinality (get_sort a)) ==>
    truth (R.mk_eq_expr a b) == (rank a = rank b)) /\
  (forall (e a b:expr). less e == Some (a, b) /\ D.scoped [] e ==>
    truth e == (rank a < rank b))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (rank:expr -> GTot int) (a b:expr)
  : Lemma (requires check a b /\ model rank (T.truth s bc core other))
          (ensures T.evaluate s bc core other a == T.evaluate s bc core other b)
