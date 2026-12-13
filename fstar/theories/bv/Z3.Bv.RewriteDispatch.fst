module Z3.Bv.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module Linear = Z3.Bv.Linear
module Bitwise = Z3.Bv.Bitwise
module Slice = Z3.Bv.Slice
module Equality = Z3.Bv.Equality
module Signed = Z3.Bv.Signed
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let lemma_engine_width (a b:expr)
  : Lemma (requires Linear.check a b || Bitwise.check a b || Slice.check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False)) =
  if Linear.check a b then () else if Bitwise.check a b then () else ()

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int))
                (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires check a b /\
                    BV.order_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    BV.choice_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    BV.complement_model (BV.typed_number sigma i rho project) /\
                    BV.arith_model (BV.typed_number sigma i rho project) /\
                    BV.division_model (BV.typed_number sigma i rho project) /\
                    Signed.model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    Linear.model (BV.typed_number sigma i rho project) /\
                    Bitwise.model (BV.typed_number sigma i rho project) /\
                    Slice.model (BV.typed_number sigma i rho project) /\
                    Slice.guard_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  if B.definition_rewrite a = Some b then BV.lemma_definition_rewrite_typed sigma i rho project bproject a b
  else if B.definition_rewrite b = Some a then BV.lemma_definition_rewrite_typed sigma i rho project bproject b a
  else if B.word_rewrite a = Some b then BV.lemma_word_rewrite_typed sigma i rho project bproject a b
  else if B.word_rewrite b = Some a then BV.lemma_word_rewrite_typed sigma i rho project bproject b a
  else if B.equivalent a b then BV.lemma_equivalent_typed sigma i rho project a b
  else if B.division_rewrite a = Some b then
    BV.lemma_division_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if B.division_rewrite b = Some a then
    BV.lemma_division_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) b a
  else if B.ite_identity a = Some b then
    BV.lemma_ite_identity (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if B.ite_identity b = Some a then
    BV.lemma_ite_identity (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) b a
  else if B.value_rewrite a = Some b then
    BV.lemma_value_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if B.value_rewrite b = Some a then
    BV.lemma_value_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) b a
  else if B.prefix_rewrite a = Some b then
    BV.lemma_prefix_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if B.prefix_rewrite b = Some a then
    BV.lemma_prefix_rewrite (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) b a
  else if B.order_rewrite_all a = Some b then
    BV.lemma_order_rewrite_all_typed sigma i rho project bproject a b
  else if B.order_rewrite_all b = Some a then
    BV.lemma_order_rewrite_all_typed sigma i rho project bproject b a
  else if Equality.check a b then
    Equality.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Slice.check_boolean a b then
    Slice.lemma_check_boolean (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Linear.check_equality a b then
    Linear.lemma_check_equality (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Linear.check_choice a b then
    Linear.lemma_check_choice (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Signed.check a b then
    Signed.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else (
    lemma_engine_width a b;
    (if Linear.check a b then Linear.lemma_check (BV.typed_number sigma i rho project)
                               (BV.typed_truth sigma i rho bproject) a b
     else if Bitwise.check a b then Bitwise.lemma_check (BV.typed_number sigma i rho project) a b
     else Slice.lemma_check (BV.typed_number sigma i rho project)
                           (BV.typed_truth sigma i rho bproject) a b);
    match get_sort a with
    | SortApp (BvSymbol w) [] ->
      assert (w > 0 /\ get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
    | _ -> ())
