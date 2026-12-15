module Z3.Proof.ValueIte

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module C = Z3.Semantics.Core
module N = Z3.Proof.DistinctRewrite
module B = Z3.Bool.TruthTable
module L = FStar.List.Tot
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value

let choice (e:expr) : option (expr & expr & expr) =
  match e with
  | App f [c; a; b] ->
    if f = C.ite_decl (get_sort a) && get_sort c = bool_sort &&
       get_sort a = get_sort b then Some (c, a, b) else None
  | _ -> None

let rec equality (fuel:nat) (a b:expr) : Tot B.skeleton (decreases fuel) =
  if fuel = 0 then B.Atom (R.mk_eq_expr a b)
  else if a = b then B.Bool true
  else
    match N.integer a, N.integer b with
    | Some n, Some m -> B.Bool (n = m)
    | _ ->
      (match choice a with
       | Some (c, x, y) ->
         B.boolean_ite (C.cut 4 c) (equality (fuel - 1) x b) (equality (fuel - 1) y b)
       | None ->
         (match choice b with
          | Some (c, x, y) ->
            B.boolean_ite (C.cut 4 c) (equality (fuel - 1) a x) (equality (fuel - 1) a y)
          | None -> B.Atom (R.mk_eq_expr a b)))

let scalar_equality (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if get_sort a <> bool_sort && get_sort a = get_sort b && f = R.eq_decl (get_sort a)
    then Some (a, b) else None
  | _ -> None

let rec lower (tree:B.skeleton) : Tot B.skeleton (decreases tree) =
  match tree with
  | B.Atom e ->
    if D.scoped [] e then
      (match scalar_equality e with Some (a, b) -> equality 4 a b | None -> tree)
    else tree
  | B.Bool _ -> tree
  | B.Not x -> B.Not (lower x)
  | B.Implies x y -> B.Implies (lower x) (lower y)
  | B.Eq x y -> B.Eq (lower x) (lower y)
  | B.Nary op args -> B.Nary op (lower_args args)
and lower_args (args:list B.skeleton) : Tot (list B.skeleton) (decreases args) =
  match args with [] -> [] | a :: rest -> lower a :: lower_args rest

let normalize (e:expr) : B.skeleton = lower (C.cut 4 e)

let check (a b:expr) : bool =
  if not (Some? (arguments_budget 128 [a; b])) ||
     not (D.scoped [] a && D.scoped [] b) ||
     get_sort a <> bool_sort || get_sort b <> bool_sort then false
  else
    let x = normalize a in
    let y = normalize b in
    let atoms = B.unique (L.append (B.support x) (B.support y)) in
    L.length atoms <= 3 && B.check_rows atoms (fun _ -> false) x y

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:C.scalar_model base)
  (other:V.interpretation base (S.signature s)) (a b:expr)
  : Lemma (requires check a b)
          (ensures C.evaluate s bc core other a == C.evaluate s bc core other b)
