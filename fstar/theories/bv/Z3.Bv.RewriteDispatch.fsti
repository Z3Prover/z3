module Z3.Bv.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module Linear = Z3.Bv.Linear
module Bitwise = Z3.Bv.Bitwise
module Slice = Z3.Bv.Slice
module Equality = Z3.Bv.Equality
module UnsignedSplit = Z3.Bv.UnsignedSplit
module Power = Z3.Bv.PowerOfTwo
module Blocks = Z3.Bv.BlockArithmetic
module SelfShift = Z3.Bv.SelfShift
module PowerContext = Z3.Bv.PowerContext
module ShiftProduct = Z3.Bv.ShiftProduct
module ShiftCompose = Z3.Bv.ShiftCompose
module OffsetOrder = Z3.Bv.OffsetOrder
module Conversion = Z3.Bv.Conversion
module Overflow = Z3.Bv.Overflow
module Division = Z3.Bv.Division
module Distribution = Z3.Bv.Distribution
module SymbolicRotate = Z3.Bv.SymbolicRotate
module RemainderBound = Z3.Bv.RemainderBound
module Signed = Z3.Bv.Signed
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else B.word_rewrite a = Some b || B.word_rewrite b = Some a || B.equivalent a b ||
       B.division_rewrite a = Some b || B.division_rewrite b = Some a ||
       B.ite_identity a = Some b || B.ite_identity b = Some a ||
       B.value_rewrite a = Some b || B.value_rewrite b = Some a ||
       B.prefix_rewrite a = Some b || B.prefix_rewrite b = Some a ||
       Signed.check a b ||
       (get_sort a = bool_sort && get_sort b = bool_sort &&
        (B.order_rewrite_all a = Some b || B.order_rewrite_all b = Some a)) ||
       B.definition_rewrite a = Some b || B.definition_rewrite b = Some a ||
       Linear.check a b || Linear.check_equality a b || Linear.check_choice a b ||
       Bitwise.check a b || Slice.check a b || Slice.check_boolean a b || Equality.check a b ||
       UnsignedSplit.check a b || Power.check a b || Blocks.check a b || SelfShift.check a b ||
       PowerContext.check a b || ShiftProduct.check a b || ShiftCompose.check a b || OffsetOrder.check a b ||
       Conversion.check a b || Overflow.check a b || Division.check a b || Distribution.check a b ||
       SymbolicRotate.check a b || RemainderBound.check a b

val lemma_engine_width (a b:expr)
  : Lemma (requires Linear.check a b || Bitwise.check a b || Slice.check a b ||
                    Power.check a b || Blocks.check a b || SelfShift.check a b ||
                    PowerContext.check a b || ShiftProduct.check a b || ShiftCompose.check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False))

val lemma_check (#base:sort -> Type0) (sigma:V.signature)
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
                    Conversion.model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    Overflow.model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    Division.model (BV.typed_number sigma i rho project) /\
                    SymbolicRotate.model (BV.typed_number sigma i rho project) /\
                    Conversion.integer_reflection sigma i rho project /\
                    BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)
