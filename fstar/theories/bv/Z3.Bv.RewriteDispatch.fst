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

let lemma_engine_width (a b:expr)
  : Lemma (requires Linear.check a b || Bitwise.check a b || Slice.check a b ||
                    Power.check a b || Blocks.check a b || SelfShift.check a b ||
                    PowerContext.check a b || ShiftProduct.check a b || ShiftCompose.check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False)) =
  if Linear.check a b then () else if Bitwise.check a b then ()
  else if Power.check a b then Power.lemma_width a b
  else if Blocks.check a b then Blocks.lemma_width a b
  else if SelfShift.check a b then SelfShift.lemma_width a b
  else if PowerContext.check a b then PowerContext.lemma_width a b
  else if ShiftProduct.check a b then ShiftProduct.lemma_width a b
  else if ShiftCompose.check a b then ShiftCompose.lemma_width a b else ()

#push-options "--z3rlimit 10"
private let lemma_check_cases (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\
            (B.word_rewrite a = Some b || B.word_rewrite b = Some a || B.equivalent a b ||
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
             SymbolicRotate.check a b || RemainderBound.check a b))
  = ()

private let lemma_reflect (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int)) (a b:expr)
  : Lemma (requires BV.word_reflection sigma i rho project /\ D.scoped [] a /\ D.scoped [] b /\
                    (match get_sort a with
                     | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                     | _ -> False) /\
                    BV.typed_number sigma i rho project a == BV.typed_number sigma i rho project b)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)
  = match get_sort a with SortApp (BvSymbol _) [] -> () | _ -> ()
#pop-options

#push-options "--z3rlimit 10 --using_facts_from '* -Z3.Bv.Division.model'"
private let lemma_division_typed (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int))
                (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires Division.check a b /\
            Division.context (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
            BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)
  =
  Division.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b;
  assert (get_sort a == get_sort b) by (FStar.Tactics.V2.smt_sync' 0 0);
  match get_sort a with
  | SortApp (BvSymbol _) [] -> lemma_reflect sigma i rho project a b
  | SortApp BoolSymbol [] -> ()
  | _ -> ()

private let lemma_distribution_typed (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int))
                (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires Distribution.check a b /\
            BV.word_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
            Linear.model (BV.typed_number sigma i rho project) /\ BV.word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)
  =
  Distribution.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b;
  assert (get_sort a == get_sort b) by (FStar.Tactics.V2.smt_sync' 0 0);
  lemma_reflect sigma i rho project a b

private let lemma_rotation_typed (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int)) (a b:expr)
  : Lemma (requires SymbolicRotate.check a b /\
            BV.range_model (BV.typed_number sigma i rho project) /\
            Linear.model (BV.typed_number sigma i rho project) /\
            SymbolicRotate.model (BV.typed_number sigma i rho project) /\
            BV.word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  SymbolicRotate.lemma_check (BV.typed_number sigma i rho project) a b;
  lemma_reflect sigma i rho project a b

private let lemma_remainder_typed (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int))
                (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires RemainderBound.check a b /\
            Division.context (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
            Linear.model (BV.typed_number sigma i rho project) /\
            BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  assert (D.scoped [] a /\ D.scoped [] b) by (FStar.Tactics.V2.smt_sync' 1 0);
  RemainderBound.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
#pop-options

(* Primitive division semantics and recognizer details stay inside their engines. *)
#push-options "--using_facts_from '* -Z3.Bv.Division.model -Z3.Bv.Division.check -Z3.Bv.Distribution.check -Z3.Bv.SymbolicRotate.model -Z3.Bv.SymbolicRotate.check -Z3.Bv.RemainderBound.check' --z3rlimit 10"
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
                    Conversion.model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    Overflow.model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    Division.model (BV.typed_number sigma i rho project) /\
                    SymbolicRotate.model (BV.typed_number sigma i rho project) /\
                    Conversion.integer_reflection sigma i rho project /\
                    BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  lemma_check_cases a b;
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
  else if UnsignedSplit.check a b then
    UnsignedSplit.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if OffsetOrder.check a b then
    OffsetOrder.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Overflow.check a b then
    Overflow.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b
  else if Division.check a b then lemma_division_typed sigma i rho project bproject a b
  else if Distribution.check a b then lemma_distribution_typed sigma i rho project bproject a b
  else if SymbolicRotate.check a b then lemma_rotation_typed sigma i rho project a b
  else if RemainderBound.check a b then lemma_remainder_typed sigma i rho project bproject a b
  else if Conversion.check a b then (
    Conversion.lemma_check (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) a b;
    match get_sort a with
    | SortApp (BvSymbol _) [] -> lemma_reflect sigma i rho project a b
    | SortApp IntSymbol [] -> ()
    | SortApp BoolSymbol [] -> ()
    | _ -> ())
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
    assert (Linear.check a b || Bitwise.check a b || Slice.check a b ||
            Power.check a b || Blocks.check a b || SelfShift.check a b ||
            PowerContext.check a b || ShiftProduct.check a b || ShiftCompose.check a b)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    lemma_engine_width a b;
    (if Linear.check a b then Linear.lemma_check (BV.typed_number sigma i rho project)
                               (BV.typed_truth sigma i rho bproject) a b
     else if Bitwise.check a b then Bitwise.lemma_check (BV.typed_number sigma i rho project) a b
     else if Power.check a b then Power.lemma_check (BV.typed_number sigma i rho project)
                                    (BV.typed_truth sigma i rho bproject) a b
     else if Blocks.check a b then Blocks.lemma_check (BV.typed_number sigma i rho project)
                                      (BV.typed_truth sigma i rho bproject) a b
     else if SelfShift.check a b then SelfShift.lemma_check (BV.typed_number sigma i rho project)
                                         (BV.typed_truth sigma i rho bproject) a b
     else if PowerContext.check a b then PowerContext.lemma_check (BV.typed_number sigma i rho project)
                                            (BV.typed_truth sigma i rho bproject) a b
     else if ShiftProduct.check a b then ShiftProduct.lemma_check (BV.typed_number sigma i rho project) a b
     else if ShiftCompose.check a b then ShiftCompose.lemma_check (BV.typed_number sigma i rho project)
                                            (BV.typed_truth sigma i rho bproject) a b
     else Slice.lemma_check (BV.typed_number sigma i rho project)
                           (BV.typed_truth sigma i rho bproject) a b);
    lemma_reflect sigma i rho project a b)
#pop-options
