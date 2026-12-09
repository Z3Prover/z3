module Z3SortedBv

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3AstTheory
open FStar.List.Tot
module B = Z3BvSyntax
module D = Z3ExprScope
module V = Z3DatatypeValue
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module U = FStar.UInt
module R = Z3ClauseSyntax
module BS = Z3BooleanSyntax
module S = Z3DatatypeSignature
module T = Z3SortedSemantics
module BR = Z3SortedBooleanRewrite
module C = Z3CanonicalOps

include Z3BvSemantics

let typed_number (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                 (rho:V.environment base sigma [])
                 (project:(s:sort -> V.value base sigma s -> GTot int)) (e:expr)
  : GTot int =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else 0

let lemma_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                           (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                           (project:(s:sort -> V.value base sigma s -> GTot int))
                           (a b:expr)
  : Lemma (requires B.equivalent a b /\ add_model (typed_number sigma i rho project) /\
                    (forall (w:pos) (x y:expr).
                      D.scoped [] x /\ D.scoped [] y /\
                      get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w /\
                      project (get_sort x) (V.evaluate sigma i [] rho x) ==
                      project (get_sort y) (V.evaluate sigma i [] rho y) ==>
                      V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y))
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  let w = Some?.v (B.common_width a b) in
  let (n, xs) = Some?.v (B.summands w a) in
  let (m, ys) = Some?.v (B.summands w b) in
  lemma_summands (typed_number sigma i rho project) w a n xs;
  lemma_summands (typed_number sigma i rho project) w b m ys;
  lemma_equivalent (typed_number sigma i rho project) a b

let typed_truth (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot bool)) (e:expr)
  : GTot bool =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else false

let word_reflection (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int)) : prop =
  forall (w:pos) (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\
    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w /\
    project (get_sort x) (V.evaluate sigma i [] rho x) ==
    project (get_sort y) (V.evaluate sigma i [] rho y) ==>
    V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y

let boolean_reflection (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                       (rho:V.environment base sigma [])
                       (project:(s:sort -> V.value base sigma s -> GTot bool)) : prop =
  forall (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\ get_sort x == bool_sort /\ get_sort y == bool_sort /\
    project (get_sort x) (V.evaluate sigma i [] rho x) ==
    project (get_sort y) (V.evaluate sigma i [] rho y) ==>
    V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y

let lemma_literal_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.literal_equivalent a b /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  lemma_literal_equivalent (typed_number sigma i rho project) (typed_truth sigma i rho bproject) a b;
  let w, _ = Some?.v (B.word_parts a) in
  assert (get_sort a == B.bv_sort w)

let lemma_extract_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.extract_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_extract_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  let s = Some?.v (B.extract_parts e) in
  assert (get_sort e == B.bv_sort (s.high - s.low + 1))

let lemma_concat_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_concat_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  let c = Some?.v (B.concat_parts e) in
  assert (get_sort e == B.bv_sort (c.left_width + c.right_width))

let lemma_addition_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.addition_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_model (typed_truth sigma i rho bproject) /\ word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_addition_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  match e with
  | App f args ->
    let w, _ = Some?.v (B.operation f args) in
    assert (get_sort e == B.bv_sort w)
  | _ -> ()

let lemma_concat_association_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_association_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_concat_association_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  match B.concat3_parts e with
  | Some c -> assert (get_sort e == B.bv_sort (c.width1 + c.width2 + c.width3))
  | None ->
    let c = Some?.v (B.concat_parts e) in
    assert (get_sort e == B.bv_sort (c.left_width + c.right_width))

let lemma_order_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.order_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_order_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  let c = Some?.v (B.unsigned_parts e) in
  assert (get_sort e == bool_sort)

let lemma_equality_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.equality_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_equality_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result

let lemma_concat_equality_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_equality_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_concat_equality_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result

let lemma_order_rewrite_all_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.order_rewrite_all e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    choice_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_order_rewrite_all (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result

let lemma_not_concat_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.not_concat_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    complement_model (typed_number sigma i rho project) /\ word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  lemma_not_concat_rewrite (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e result;
  match e with
  | App _ [x] ->
    let c = Some?.v (B.concat_parts x) in
    assert (get_sort e == B.bv_sort (c.left_width + c.right_width))
  | _ -> ()

let lemma_word_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.word_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    complement_model (typed_number sigma i rho project) /\
                    word_reflection sigma i rho project /\ boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result) =
  if Some? (B.equality_rewrite e) then
    lemma_equality_rewrite_typed sigma i rho project bproject e result
  else if Some? (B.concat_equality_rewrite e) then
    lemma_concat_equality_rewrite_typed sigma i rho project bproject e result
  else if Some? (B.extract_rewrite e) then
    lemma_extract_rewrite_typed sigma i rho project bproject e result
  else if Some? (B.concat_rewrite e) then
    lemma_concat_rewrite_typed sigma i rho project bproject e result
  else if Some? (B.addition_rewrite e) then
    lemma_addition_rewrite_typed sigma i rho project bproject e result
  else if Some? (B.concat3_rewrite e) then (
    assert (B.concat_association_rewrite e == Some result);
    lemma_concat_association_rewrite_typed sigma i rho project bproject e result)
  else if Some? (B.concat_association_rewrite e) then
    lemma_concat_association_rewrite_typed sigma i rho project bproject e result
  else lemma_not_concat_rewrite_typed sigma i rho project bproject e result

let lemma_projection_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.projection_equivalent a b /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  lemma_projection_equivalent (typed_number sigma i rho project) (typed_truth sigma i rho bproject) a b;
  let width, _ = Some?.v (B.word_parts b) in
  assert (get_sort a == B.bv_sort width)

let rec lemma_bits_equivalent_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) []) (xs ys:list expr)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    B.bits_equivalent xs ys)
          (ensures bit_values (T.truth_at s bc model other [] rho) xs ==
                   bit_values (T.truth_at s bc model other [] rho) ys)
          (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    BR.lemma_equivalent s bc model other [] rho 64 8 x y;
    lemma_bits_equivalent_typed s bc model other rho rest tail
  | _, _ -> ()

let lemma_word_equivalent_sorted (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.word_equivalent a b /\
                    word_model (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                               (T.truth_at s bc model other [] rho) /\
                    word_reflection (S.signature s) (T.interpretation s bc model other) rho project)
          (ensures V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b) =
  let number = typed_number (S.signature s) (T.interpretation s bc model other) rho project in
  let truth = T.truth_at s bc model other [] rho in
  let width, xs = Some?.v (B.parts a) in
  let _, ys = Some?.v (B.parts b) in
  lemma_parts number truth a width xs;
  lemma_parts number truth b width ys;
  lemma_bits_equivalent_typed s bc model other rho xs ys

let lemma_word_equivalent_all_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires B.word_equivalent_all a b /\
                    order_model (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                                (T.truth_at s bc model other [] rho) /\
                    word_reflection (S.signature s) (T.interpretation s bc model other) rho project)
          (ensures V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b) =
  let number = typed_number (S.signature s) (T.interpretation s bc model other) rho project in
  let truth = T.truth_at s bc model other [] rho in
  if B.literal_equivalent a b then (
    lemma_literal_equivalent number truth a b;
    let w, _ = Some?.v (B.word_parts a) in
    assert (get_sort a == B.bv_sort w))
  else if B.literal_equivalent b a then (
    lemma_literal_equivalent number truth b a;
    let w, _ = Some?.v (B.word_parts b) in
    assert (get_sort b == B.bv_sort w))
  else if B.word_equivalent a b then
    lemma_word_equivalent_sorted s bc model other rho project a b
  else if B.projection_equivalent a b then (
    lemma_projection_equivalent number truth a b;
    let w, _ = Some?.v (B.word_parts b) in
    assert (get_sort a == B.bv_sort w))
  else (
    lemma_projection_equivalent number truth b a;
    let w, _ = Some?.v (B.word_parts a) in
    assert (get_sort b == B.bv_sort w))

let lemma_extract_check_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires B.extract_check a b /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    arith_model (typed_number sigma i rho project) /\
                    choice_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  let number = typed_number sigma i rho project in
  let truth = typed_truth sigma i rho bproject in
  if B.distribute a b then lemma_extract_distribute number truth a b
  else if B.conditional a b then lemma_extract_conditional number truth a b
  else lemma_extract_concatenated number truth a b;
  let s = Some?.v (B.extract_parts a) in
  assert (get_sort a == B.bv_sort (s.high - s.low + 1))

let lemma_exhaustive_valid_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e:expr)
  : Lemma (requires B.exhaustive_valid e /\
                    exhaustive_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject))
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\
                   bproject (get_sort e) (V.evaluate sigma i [] rho e)) =
  lemma_exhaustive_valid (typed_number sigma i rho project) (typed_truth sigma i rho bproject) e

let lemma_exhaustive_valid_sorted (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int)) (e:expr)
  : Lemma (requires B.exhaustive_valid e /\
                    exhaustive_model
                      (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                      (T.truth_at s bc model other [] rho))
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho e ==
                   T.boolean s bc true) =
  lemma_exhaustive_valid
    (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
    (T.truth_at s bc model other [] rho) e;
  T.lemma_boolean s bc (V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho e)

let lemma_exhaustive_equivalent_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires B.exhaustive_equivalent a b /\
                    exhaustive_model
                      (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                      (T.truth_at s bc model other [] rho))
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b) =
  lemma_exhaustive_valid
    (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
    (T.truth_at s bc model other [] rho) (R.mk_eq_expr a b);
  T.lemma_equality_at s bc model other [] rho a b
