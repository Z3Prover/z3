module Z3FocusedBvRewrite

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100"

open Z3AstTheory
module B = Z3BvSyntax
module BV = Z3SortedBv
module Linear = Z3BvLinear
module Bitwise = Z3BvBitwise
module Slice = Z3BvSlice
module D = Z3ExprScope
module V = Z3DatatypeValue

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else B.word_rewrite a = Some b || B.word_rewrite b = Some a || B.equivalent a b ||
       Linear.check a b || Bitwise.check a b || Slice.check a b || Slice.check_boolean a b ||
       (get_sort a = bool_sort && get_sort b = bool_sort &&
        (B.order_rewrite_all a = Some b || B.order_rewrite_all b = Some a))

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
                    Linear.model (BV.typed_number sigma i rho project) /\
                    Bitwise.model (BV.typed_number sigma i rho project) /\
                    Slice.model (BV.typed_number sigma i rho project) /\
                    Slice.guard_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  if B.word_rewrite a = Some b then BV.lemma_word_rewrite_typed sigma i rho project bproject a b
  else if B.word_rewrite b = Some a then BV.lemma_word_rewrite_typed sigma i rho project bproject b a
  else if B.equivalent a b then BV.lemma_equivalent_typed sigma i rho project a b
  else if B.order_rewrite_all a = Some b then
    BV.lemma_order_rewrite_all_typed sigma i rho project bproject a b
  else if B.order_rewrite_all b = Some a then
    BV.lemma_order_rewrite_all_typed sigma i rho project bproject b a
  else if Slice.check_boolean a b then
    Slice.lemma_check_boolean (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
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
