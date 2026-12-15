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

private let lemma_choice (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (e c a b:expr)
  : Lemma (requires D.scoped [] e /\ choice e == Some (c, a, b))
    (ensures D.scoped [] c /\ D.scoped [] a /\ D.scoped [] b /\
      get_sort c == bool_sort /\ get_sort a == get_sort e /\ get_sort b == get_sort e /\
      C.evaluate s bc core other e ==
        (if C.truth s bc core other c then C.evaluate s bc core other a
         else C.evaluate s bc core other b)) =
  match e with
  | App f [_; _; _] ->
    C.lemma_choice_at s bc core other [] (C.empty_environment (S.signature s)) f c a b
  | _ -> ()

private let rec lemma_equality (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (fuel:nat) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b)
    (ensures B.geval (C.truth s bc core other) (equality fuel a b) ==
      C.truth s bc core other (R.mk_eq_expr a b))
    (decreases fuel) =
  if fuel = 0 then ()
  else if a = b then C.lemma_equality s bc core other a b
  else
    match N.integer a, N.integer b with
    | Some n, Some m -> N.lemma_integer_equality s bc core other a b n m
    | _ ->
      (match choice a with
       | Some (c, x, y) ->
         lemma_choice s bc core other a c x y;
         lemma_equality s bc core other (fuel - 1) x b;
         lemma_equality s bc core other (fuel - 1) y b;
         C.lemma_equality s bc core other a b;
         C.lemma_equality s bc core other x b;
         C.lemma_equality s bc core other y b;
         C.lemma_cut s bc core other 4 c;
         B.lemma_boolean_ite_geval (C.truth s bc core other) (C.cut 4 c)
           (equality (fuel - 1) x b) (equality (fuel - 1) y b)
       | None ->
         (match choice b with
          | Some (c, x, y) ->
            lemma_choice s bc core other b c x y;
            lemma_equality s bc core other (fuel - 1) a x;
            lemma_equality s bc core other (fuel - 1) a y;
            C.lemma_equality s bc core other a b;
            C.lemma_equality s bc core other a x;
            C.lemma_equality s bc core other a y;
            C.lemma_cut s bc core other 4 c;
            B.lemma_boolean_ite_geval (C.truth s bc core other) (C.cut 4 c)
              (equality (fuel - 1) a x) (equality (fuel - 1) a y)
          | None -> ()))

private let lemma_scalar_shape (e a b:expr)
  : Lemma (requires D.scoped [] e /\ scalar_equality e == Some (a, b))
    (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
      e == R.mk_eq_expr a b) =
  match e with
  | App f [_; _] ->
    assert (e == App f [a; b]);
    assert (D.scoped_args [] [a; b]);
    assert (D.scoped_args [] [b]);
    assert (D.scoped [] b);
    assert (f == R.eq_decl (get_sort a))
  | _ -> ()

private let rec lemma_lower (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (tree:B.skeleton)
  : Lemma (B.geval (C.truth s bc core other) (lower tree) ==
           B.geval (C.truth s bc core other) tree)
    (decreases tree) =
  match tree with
  | B.Atom e ->
    if D.scoped [] e then
      (match scalar_equality e with
       | Some (a, b) ->
         lemma_scalar_shape e a b;
         lemma_equality s bc core other 4 a b
       | None -> ())
    else ()
  | B.Bool _ -> ()
  | B.Not x -> lemma_lower s bc core other x
  | B.Implies x y | B.Eq x y ->
    lemma_lower s bc core other x;
    lemma_lower s bc core other y
  | B.Nary op args -> lemma_lower_args s bc core other op args
and lemma_lower_args (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (op:B.nary_op) (args:list B.skeleton)
  : Lemma (B.geval_args (C.truth s bc core other) op (lower_args args) ==
           B.geval_args (C.truth s bc core other) op args)
    (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_lower s bc core other a;
    lemma_lower_args s bc core other op rest

private let lemma_normalize (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == bool_sort)
    (ensures B.geval (C.truth s bc core other) (normalize e) == C.truth s bc core other e) =
  C.lemma_cut s bc core other 4 e;
  lemma_lower s bc core other (C.cut 4 e)

let lemma_check #base s bc core other a b =
  let x = normalize a in
  let y = normalize b in
  let support = L.append (B.support x) (B.support y) in
  B.lemma_unique_mem support;
  B.lemma_mem_append (B.support x) (B.support y);
  B.lemma_check_rows_sound_ghost (B.unique support) (fun _ -> false)
    (C.truth s bc core other) x y;
  lemma_normalize s bc core other a;
  lemma_normalize s bc core other b;
  C.lemma_boolean s bc (C.evaluate s bc core other a);
  C.lemma_boolean s bc (C.evaluate s bc core other b)
