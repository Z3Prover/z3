module Z3.Semantics.Agreement

(* Typed-root agreement for the production Boolean and integer layers.

   The first two Sorted layers, Z3.Arith.Integer.Semantics and Z3.Semantics.Core (now
   ghost specifications; their executable classifiers stay Tot), are
   instantiated over the ONE typed root carrier family
   `TR.carrier u` with the root Boolean carrier, the identity integer carrier
   and the GHOST scalar equality `TR.decide (x == y)`. For EVERY model `i` of
   the corrected root contract (TR.root_model, R1-R7) over EVERY checked
   schema, the Sorted application built on top of `i` is proved EQUAL to
   `i.application`, operator by operator, and hence the Sorted evaluation
   equals the root evaluation for every scoped expression.

   The proof only uses
   - classifier agreement, proved on the WHOLE classification domain:
     Z3.Semantics.Core.classify is TR.connective (`lemma_core_agreement`),
     and on its Other branch Z3.Arith.Integer.Semantics.classify is exactly the Int part
     of TR.classify (`lemma_integer_agreement`, both directions; this needs
     the nullary +/* policy of TR.numeric);
   - the NAMED root laws (law_constant ... law_int_nary, law_equality,
     law_ite), R4 (constructors), R5 (recognizers) and R6 (matched
     selectors); an unmatched selector is passed to `i` itself, so the
     selector freedom of the root class is kept, not dropped.
   Layer order: Sorted runs its classifiers first and the datatype layer
   (S.application) last; the root contract fixes datatypes through R4-R6.
   They agree because classified operators carry theory tags and datatype
   operations carry tags 200/201/202 (TR.lemma_classified_theory).

   Dependency DAG: Z3.Semantics.Agreement -> {Z3.Semantics.Model, Z3.Semantics.Core,
   Z3.Arith.Integer.Semantics}; Z3.Semantics.Model depends on no Sorted module. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module FE = FStar.FunctionalExtensionality
module TR = Z3.Semantics.Model
module I = Z3.Arith.Integer.Semantics
module T = Z3.Semantics.Core

(* ---------------------------------------------------------------------- *)
(* 1. Classifier agreement (executable classifiers, every declaration)     *)
(* ---------------------------------------------------------------------- *)

val lemma_boolean_sorts (ss:list sort)
  : Lemma (TR.boolean_sorts ss == T.boolean_sorts ss)

val lemma_integer_sorts (ss:list sort)
  : Lemma (TR.same_sorts TR.int_s ss == I.integer_sorts ss)

let core_op (op:T.operation) : TR.theory_op =
  match op with
  | T.Constant b -> TR.Constant b
  | T.Negation -> TR.Negation
  | T.Implication -> TR.Implication
  | T.Nary o -> TR.Nary o
  | T.Equality s -> TR.Equality s
  | T.Distinct s -> TR.Distinct s
  | T.Choice s -> TR.Choice s
  | T.Other -> TR.Other

(* The Sorted core classifier IS the root connective classifier. *)
val lemma_core_agreement (f:func_decl) : Lemma (TR.connective f == core_op (T.classify f))

val lemma_core_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(T.Other? (T.classify f)))
          (ensures TR.classify (S.signature sch) f == core_op (T.classify f))

let int_op (op:I.operation) : TR.theory_op =
  match op with
  | I.Numeral n -> TR.Numeral TR.int_s n 1
  | I.Calculate o -> TR.Arith TR.int_s o
  | I.Compare r -> TR.Compare TR.int_s r
  | I.Divisible k -> TR.IntDivisible k
  | I.Absolute -> TR.IntAbs
  | I.SequenceLength -> TR.SeqLength
  | I.Power -> TR.IntPower
  | I.Indexed w op -> TR.IntIndexed w op
  | I.Other -> TR.Other

(* The Int operations of the root classification. *)
let int_part (op:TR.theory_op) : TR.theory_op =
  match op with
  | TR.Numeral s _ _ | TR.Arith s _ | TR.Compare s _ -> if s = TR.int_s then op else TR.Other
  | TR.IntDivisible _ | TR.IntAbs | TR.SeqLength | TR.IntPower | TR.IntIndexed _ _ -> op
  | _ -> TR.Other

(* Int is never a datatype of a checked schema (S.valid). *)
val lemma_int_primitive (sch:S.checked_schema)
  : Lemma (not (V.datatype_sort (S.signature sch) TR.int_s))

val lemma_numeric_agreement (sch:S.checked_schema) (f:func_decl)
  : Lemma (int_op (I.classify f) == int_part (TR.numeric (S.signature sch) f))

val lemma_integer_agreement (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires T.Other? (T.classify f))
          (ensures int_op (I.classify f) == int_part (TR.classify (S.signature sch) f))

val lemma_integer_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires T.Other? (T.classify f) /\ ~(I.Other? (I.classify f)))
          (ensures TR.classify (S.signature sch) f == int_op (I.classify f))

let root_integers (u:TR.uninterpreted) : I.carrier (TR.carrier u) = {
  I.encode = (fun (n:int) -> (n <: TR.carrier u A.int_s));
  I.decode = (fun (v:TR.carrier u A.int_s) -> (v <: int));
  I.integer_isomorphism = ();
  I.sequence_length = TR.sequence_length u;
}

(* Ghost equality: no Tot decision of equality on reals, functions or
   uninterpreted carriers is assumed. *)
let root_equality (u:TR.uninterpreted) : T.scalar_equality (TR.carrier u) = {
  T.equal_scalar = (fun (s:sort) (x y:TR.carrier u s) -> TR.decide (x == y));
  T.scalar_equality_correct = ();
}

let root_scalars (u:TR.uninterpreted) : T.scalar_model (TR.carrier u) = {
  T.reflection = root_equality u;
  T.integers = root_integers u;
}

(* The Sorted interpretation on top of a root interpretation i. *)
let sorted (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) : TR.interp u sch =
  T.interpretation sch (TR.booleans u) (root_scalars u) i

(* ---------------------------------------------------------------------- *)
(* 3. Value-level bridges (pure, no model hypothesis)                      *)
(* ---------------------------------------------------------------------- *)

val lemma_truth_value (#u:TR.uninterpreted) (sch:S.checked_schema) (v:TR.tvalue u sch bool_sort)
  : Lemma (T.truth_value sch (TR.booleans u) v == TR.truth sch v)

val lemma_boolean (#u:TR.uninterpreted) (sch:S.checked_schema) (b:bool)
  : Lemma (T.boolean sch (TR.booleans u) b == TR.boolean #u sch b)

val lemma_bool_ext (#u:TR.uninterpreted) (sch:S.checked_schema) (v:TR.tvalue u sch bool_sort) (b:bool)
  : Lemma (requires TR.truth sch v == b) (ensures v == TR.boolean #u sch b)

val lemma_number (#u:TR.uninterpreted) (sch:S.checked_schema) (v:TR.tvalue u sch A.int_s)
  : Lemma (I.number sch (root_integers u) v == TR.int_of sch v)

val lemma_int_ext (#u:TR.uninterpreted) (sch:S.checked_schema) (v:TR.tvalue u sch A.int_s) (n:int)
  : Lemma (requires TR.int_of sch v == n) (ensures v == I.value sch (root_integers u) n)

val lemma_combine (op:B.nary_op) (bs:list bool)
  : Lemma (T.combine op bs == TR.combine op bs)

val lemma_boolean_values (#u:TR.uninterpreted) (sch:S.checked_schema)
                             (ss:list sort{T.boolean_sorts ss /\ TR.boolean_sorts ss})
                             (xs:TR.targuments u sch ss)
  : Lemma (ensures T.boolean_values sch (TR.booleans u) ss xs == TR.truths sch ss xs)

val lemma_numbers (#u:TR.uninterpreted) (sch:S.checked_schema)
                      (ss:list sort{I.integer_sorts ss /\ TR.same_sorts TR.int_s ss})
                      (xs:TR.targuments u sch ss)
  : Lemma (ensures I.numbers sch (root_integers u) ss xs == TR.ints sch ss xs)

val lemma_sum (xs:list int) : Lemma (I.sum xs == TR.isum xs)

val lemma_product (xs:list int) : Lemma (I.product xs == TR.iproduct xs)

val lemma_calculate (o:A.operation{o = A.Add || o = A.Mul || o = A.Sub}) (xs:list int)
  : Lemma (I.calculate o xs ==
           (match o with A.Add -> TR.isum xs | A.Mul -> TR.iproduct xs | _ -> TR.isubtract xs))

val lemma_datatype_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                         (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i)
          (ensures S.application sch (TR.booleans u) i f xs == i.V.application f xs)

let sapp (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
         (f:func_decl) (xs:TR.targuments u sch f.domain) : GTot (TR.tvalue u sch f.range) =
  I.application sch (TR.booleans u) (root_integers u) i f xs

val lemma_numeral_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (n:int)
                        (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.Other? (T.classify f) /\ I.classify f == I.Numeral n)
          (ensures sapp u sch i f xs == i.V.application f xs)

val lemma_calculate_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (o:A.operation)
                          (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.Other? (T.classify f) /\ I.classify f == I.Calculate o)
          (ensures sapp u sch i f xs == i.V.application f xs)

val lemma_compare_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (r:A.relation)
                        (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.Other? (T.classify f) /\ I.classify f == I.Compare r)
          (ensures sapp u sch i f xs == i.V.application f xs)

val lemma_integer_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.Other? (T.classify f))
          (ensures I.application sch (TR.booleans u) (root_integers u) i f xs == i.V.application f xs)

let tapp (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
         (f:func_decl) (xs:TR.targuments u sch f.domain) : GTot (TR.tvalue u sch f.range) =
  T.application sch (TR.booleans u) (root_scalars u) i f xs

val lemma_connective_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                           (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\
                    (T.Constant? (T.classify f) \/ T.Negation? (T.classify f) \/ T.Implication? (T.classify f)))
          (ensures tapp u sch i f xs == i.V.application f xs)

val lemma_nary_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (op:B.nary_op)
                     (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.classify f == T.Nary op)
          (ensures tapp u sch i f xs == i.V.application f xs)

val lemma_equality_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (s:sort)
                         (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.classify f == T.Equality s)
          (ensures tapp u sch i f xs == i.V.application f xs)

val lemma_distinct_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                         (s:sort) (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.classify f == T.Distinct s)
          (ensures tapp u sch i f xs == i.V.application f xs)

val lemma_choice_layer (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (s:sort)
                       (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ T.classify f == T.Choice s)
          (ensures tapp u sch i f xs == i.V.application f xs)

val lemma_application_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.application sch (TR.booleans u) (root_scalars u) i f xs == i.V.application f xs)

val lemma_evaluate_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                 (scope:list sort) (rho:V.environment (TR.carrier u) (S.signature sch) scope)
                                 (e:expr{D.scoped scope e})
  : Lemma (requires TR.root_model u sch i)
          (ensures V.evaluate (S.signature sch) (sorted u sch i) scope rho e ==
                   V.evaluate (S.signature sch) i scope rho e)


val lemma_evaluate_args_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                  (scope:list sort) (rho:V.environment (TR.carrier u) (S.signature sch) scope)
                                  (es:list expr{D.scoped_args scope es}) (ss:list sort{sorts_match es ss})
  : Lemma (requires TR.root_model u sch i)
          (ensures V.evaluate_args (S.signature sch) (sorted u sch i) scope rho es ss ==
                   V.evaluate_args (S.signature sch) i scope rho es ss)


val lemma_truth_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                          (scope:list sort) (rho:V.environment (TR.carrier u) (S.signature sch) scope)
                          (e:expr)
  : Lemma (requires TR.root_model u sch i /\ D.scoped scope e /\ get_sort e == bool_sort)
          (ensures T.truth_at sch (TR.booleans u) (root_scalars u) i scope rho e ==
                   TR.truth sch (V.evaluate (S.signature sch) i scope rho e))
