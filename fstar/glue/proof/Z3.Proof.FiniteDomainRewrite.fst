module Z3.Proof.FiniteDomainRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core

private let lemma_literal (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (v:bool)
  : Lemma (T.truth s bc core other (if v then R.true_expr else R.false_expr) == v) =
  let e = if v then R.true_expr else R.false_expr in
  match e with
  | App f args ->
    T.lemma_evaluate_core s bc core other f args;
    T.lemma_truth_boolean s bc v
  | _ -> ()

private let lemma_positive (n:int{n >= 0})
  : Lemma ((0 < n) == not (0 = n)) = ()

private let lemma_less_shape (e x y:expr)
  : Lemma (requires less e == Some (x, y) /\ D.scoped [] e)
    (ensures D.scoped [] x /\ D.scoped [] y /\
      get_sort x == get_sort y /\ Some? (cardinality (get_sort x))) =
  match e with
  | App _ [a; b] ->
    assert (D.scoped_args [] [a; b]);
    assert (D.scoped_args [] [b])
  | _ -> ()

private let lemma_rank_bounds (rank:expr -> GTot int) (truth:expr -> GTot bool)
    (e:expr) (size:pos)
  : Lemma (requires model rank truth /\ D.scoped [] e /\
      cardinality (get_sort e) == Some size)
    (ensures 0 <= rank e /\ rank e < size) = ()

private let lemma_forward (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (rank:expr -> GTot int) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
      rewrite a == Some b /\ model rank (T.truth s bc core other))
    (ensures T.truth s bc core other a == T.truth s bc core other b) =
  match less a with
  | Some (x, y) ->
    lemma_less_shape a x y;
    assert (T.truth s bc core other a == (rank x < rank y));
    if x = y then lemma_literal s bc core other false
    else
      (match numeral x, numeral y with
       | Some n, Some m ->
         assert (rank x == n /\ rank y == m);
         lemma_literal s bc core other (n < m)
       | None, Some n ->
         let size = Some?.v (cardinality (get_sort x)) in
         lemma_rank_bounds rank (T.truth s bc core other) x size;
         assert (n == 0);
         assert (0 <= rank x /\ rank x < size /\ rank y == 0);
         lemma_literal s bc core other false
       | Some n, None ->
         let size = Some?.v (cardinality (get_sort y)) in
         lemma_rank_bounds rank (T.truth s bc core other) y size;
         assert (n == 0);
         assert (rank x == 0 /\ 0 <= rank y /\ rank y < size);
         assert (b == R.mk_not_expr (R.mk_eq_expr x y));
         assert (T.truth s bc core other (R.mk_eq_expr x y) == (rank x = rank y));
         lemma_positive (rank y);
         T.lemma_negation s bc core other R.not_decl (R.mk_eq_expr x y);
         assert (T.truth s bc core other b == not (rank x = rank y));
         assert (T.truth s bc core other a == T.truth s bc core other b)
       | _ -> ())
  | None ->
    (match a with
     | App _ [x; y] ->
       (match numeral x, numeral y with
        | Some n, Some m ->
          assert (rank x == n /\ rank y == m);
          assert (T.truth s bc core other a == (rank x = rank y));
          lemma_literal s bc core other (n = m)
        | _ -> ())
     | _ -> ())

let lemma_check #base s bc core other rank a b =
  (if rewrite a = Some b then lemma_forward s bc core other rank a b
   else lemma_forward s bc core other rank b a);
  T.lemma_boolean s bc (T.evaluate s bc core other a);
  T.lemma_boolean s bc (T.evaluate s bc core other b)
