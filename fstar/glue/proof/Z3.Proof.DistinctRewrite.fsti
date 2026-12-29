module Z3.Proof.DistinctRewrite

open Z3.Ast.Syntax
module A = Z3.Proof.Distinct
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module L = FStar.List.Tot
module I = Z3.Arith.Integer.Semantics
module B = Z3.Bool.Semantics
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module K = Z3.Proof.DistinctSoundness

let integer (e:expr) : option int =
  match e with
  | App f [] -> (match I.classify f with I.Numeral n -> Some n | _ -> None)
  | _ -> None

let rec integers (args:list expr) : Tot (option (list int)) (decreases args) =
  match args with
  | [] -> Some []
  | e :: rest ->
    (match integer e, integers rest with
     | Some n, Some ns -> Some (n :: ns)
     | _ -> None)

let literal_rewrite (e:expr) : option expr =
  match A.distinct_parts e with
  | Some args ->
    (match integers args with
     | Some ns -> Some (if B.all_distinct ns then R.true_expr else R.false_expr)
     | None -> None)
  | None -> None

let at_sort (s:sort) (e:expr) : bool = get_sort e = s

let uniform (args:list expr) : bool =
  match args with
  | [] -> true
  | a :: rest -> L.for_all (at_sort (get_sort a)) rest

let forward (a b:expr) : bool =
  match A.distinct_parts a with
  | Some args ->
    L.length args <= 16 && uniform args &&
    (A.duplicate_rewrite a b || b = A.expanded args || literal_rewrite a = Some b)
  | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  get_sort a = bool_sort && get_sort b = bool_sort &&
  (forward a b || forward b a)

val lemma_integer (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (e:expr) (n:int)
  : Lemma (requires integer e == Some n)
    (ensures D.scoped [] e /\ get_sort e == SortApp IntSymbol [] /\
      T.evaluate s bc core other e == I.value s core.T.integers n)

val lemma_integer_equality (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (a b:expr) (n m:int)
  : Lemma (requires integer a == Some n /\ integer b == Some m)
    (ensures T.truth s bc core other (R.mk_eq_expr a b) == (n = m))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires check a b /\ K.model s bc core other)
          (ensures T.evaluate s bc core other a == T.evaluate s bc core other b)
