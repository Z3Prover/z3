module Z3.Arith.Integer.DivisionAgreement

(* Run e78cd96c. The Sorted Int division laws (Z3.Arith.Integer.DivisionSoundness) from R2
   of ONE root model, and the joint positive construction.

   Z3.Semantics.Model gives the canonical Int div and mod the classes IntDiv and
   IntMod: the Euclidean quotient x / y and remainder x % y of F* for a NONZERO
   divisor, free (uf.apply) at a zero divisor. For EVERY model i of the typed
   root contract (TR.root_model u sch i, R1-R7) over EVERY checked schema, the
   Sorted interpretation over the root scalars on top of i satisfies
   DV.division_laws; the Int carrier is the identity of the root, so no
   carrier is existentially assumed (the Real laws need one). The standard
   root model satisfies R1-R7, the Real laws (when the schema gate holds) and
   the division laws at once, for every choice of uninterpreted carriers and
   free symbols, so the class is inhabited.

   Model-contract change (documented in Z3.Semantics.Model): before this module the
   root class left div and mod free at EVERY divisor, so the guarded clause
   (or (= d 0) (>= (mod x d) 0)) was false in some root models (mod the
   constant -1, d = 1). `mod_minus_one` keeps that model: the standard root
   with mod answering -1. It agrees with the standard root on the
   quantification and on every application of a declaration other than the
   canonical mod (`lemma_mod_minus_one_agrees`), and the root laws R1 and
   R3-R6, and R2 at every other operator, read only those (so the previous
   class, which left mod free, contained it); it is NOT a root model of the
   corrected class (`lemma_mod_minus_one_not_root`: R2 at mod 0 1 demands 0). The change fixes nothing
   numerically at a zero divisor and nothing for a declaration that differs from
   canonical metadata. R7 additionally equates canonical rem and mod at zero;
   the standard model redirects rem to the same arbitrary mod free choice. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module DV = Z3.Arith.Integer.DivisionSoundness
module RL = Z3.Arith.Real.Semantics
module RR = Z3.Arith.Real.ModelAgreement

(* ---------------------------------------------------------------------- *)
(* Classifier agreement with the root classification                        *)
(* ---------------------------------------------------------------------- *)

(* A canonical declaration is THE canonical declaration: every field is fixed. *)
let lemma_canonical_quotient (f:func_decl)
  : Lemma (requires DV.canonical f false) (ensures f == DV.quotient_decl) = ()

let lemma_canonical_remainder (f:func_decl)
  : Lemma (requires DV.canonical f true) (ensures f == DV.remainder_decl) = ()

let lemma_canonical_signed_remainder (f:func_decl)
  : Lemma (requires DV.canonical_signed_remainder f) (ensures f == DV.signed_remainder_decl) = ()

let lemma_root_declarations ()
  : Lemma (TR.idiv_decl == DV.quotient_decl /\ TR.imod_decl == DV.remainder_decl /\
           TR.irem_decl == DV.signed_remainder_decl) =
  assert_norm (TR.idiv_decl == DV.quotient_decl);
  assert_norm (TR.imod_decl == DV.remainder_decl);
  assert_norm (TR.irem_decl == DV.signed_remainder_decl)

let lemma_quotient_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.Quotient)
          (ensures TR.classify (S.signature sch) f == TR.IntDiv) =
  lemma_canonical_quotient f;
  lemma_root_declarations ();
  TR.lemma_classify_idiv sch

let lemma_remainder_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.Remainder)
          (ensures TR.classify (S.signature sch) f == TR.IntMod) =
  lemma_canonical_remainder f;
  lemma_root_declarations ();
  TR.lemma_classify_imod sch

let lemma_signed_remainder_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.SignedRemainder)
          (ensures TR.classify (S.signature sch) f == TR.IntRem) =
  lemma_canonical_signed_remainder f;
  lemma_root_declarations ();
  TR.lemma_classify_irem sch

(* The two classifications cannot drift: the root class is IntDiv/IntMod
   exactly on the declarations the Sorted layer classifies (both directions
   are needed by the derivation only one way, but the other is pinned in the
   tests by the lookalike declarations). *)

(* ---------------------------------------------------------------------- *)
(* Derivation of the Sorted division laws from R2 of ONE root model         *)
(* ---------------------------------------------------------------------- *)

let lemma_root_meaning (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                       (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i)
          (ensures DV.division_meaning sch (SR.root_integers u) f xs
                     (T.application sch (TR.booleans u) (SR.root_scalars u) i f xs)) =
  SR.lemma_application_agreement u sch i f xs;
  match DV.classify f with
  | DV.Other -> ()
  | DV.Quotient ->
    lemma_quotient_classify sch f;
    (match xs with
     | [x; y] ->
       SR.lemma_number sch x;
       SR.lemma_number sch y;
       SR.lemma_number sch (i.V.application f [x; y]);
       if TR.int_of sch y = 0 then () else TR.law_int_div i f x y
     | _ -> ())
  | DV.Remainder ->
    lemma_remainder_classify sch f;
    (match xs with
     | [x; y] ->
       SR.lemma_number sch x;
       SR.lemma_number sch y;
       SR.lemma_number sch (i.V.application f [x; y]);
       if TR.int_of sch y = 0 then () else TR.law_int_mod i f x y
     | _ -> ())
  | DV.SignedRemainder ->
    lemma_signed_remainder_classify sch f;
    (match xs with
     | [x; y] ->
       SR.lemma_number sch x;
       SR.lemma_number sch y;
       SR.lemma_number sch (i.V.application f [x; y]);
       if TR.int_of sch y = 0 then () else TR.law_int_rem i f x y
     | _ -> ())

(* For EVERY root model i (R1-R7) over a checked schema, the Sorted
   interpretation over the root scalars on top of i satisfies the Sorted
   division laws (the Int carrier is the root's identity). *)
let lemma_root_division_laws (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures DV.division_laws sch (TR.booleans u) (SR.root_scalars u) i) =
  let zero_case (x y:TR.tvalue u sch A.int_s)
    : Lemma (DV.signed_remainder_zero_case sch (TR.booleans u) (SR.root_scalars u) i x y) =
    lemma_root_declarations ();
    TR.lemma_classify_irem sch;
    SR.lemma_number sch y;
    SR.lemma_application_agreement u sch i DV.signed_remainder_decl [x; y];
    SR.lemma_application_agreement u sch i DV.remainder_decl [x; y];
    assert_norm (TR.modulo_alias TR.irem_decl == TR.imod_decl);
    if TR.int_of sch y = 0 then TR.law_int_rem_zero i TR.irem_decl x y in
  FStar.Classical.forall_intro_2 zero_case;
  introduce forall (f:func_decl) (xs:TR.targuments u sch f.domain).
    DV.division_meaning sch (SR.root_integers u) f xs
      (T.application sch (TR.booleans u) (SR.root_scalars u) i f xs)
  with lemma_root_meaning u sch i f xs

(* Joint realizability: the standard root model, for EVERY u and uf,
   satisfies R1-R7 and the Sorted division laws at once. *)
let lemma_standard_division_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   DV.division_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf)) =
  TR.lemma_standard_root u sch uf;
  lemma_root_division_laws u sch (TR.standard u sch uf)

(* ... and the Real laws too when the Real gate holds: one model of the whole
   class used by the checker (R1-R7, Real laws, division laws). *)
let lemma_standard_joint_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (requires RL.real_primitive sch)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   RL.real_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) (RR.root_reals u) /\
                   DV.division_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf)) =
  RR.lemma_standard_real_root u sch uf;
  lemma_root_division_laws u sch (TR.standard u sch uf)

(* Non-vacuity: the class of root models with the division laws is inhabited
   for every checked schema and every choice of uninterpreted carriers. *)
let lemma_division_root_inhabited (u:TR.uninterpreted) (sch:S.checked_schema)
  : Lemma (exists (i:TR.interp u sch).
             TR.root_model u sch i /\ DV.division_laws sch (TR.booleans u) (SR.root_scalars u) i) =
  let uf : TR.symbols u sch = {
    TR.apply = (fun f _ -> S.value_inhabitant sch (TR.default_value u) f.range);
    TR.lambda = (fun bound t _ -> S.value_inhabitant sch (TR.default_value u) (ArraySort bound t));
  } in
  lemma_standard_division_root u sch uf

(* ---------------------------------------------------------------------- *)
(* A positive instance: x = 7 and d = -2 in the standard root                 *)
(* ---------------------------------------------------------------------- *)

let lemma_seven_laws (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (TR.root_model u RR.empty_schema (standard_seven u uf) /\
           DV.division_laws RR.empty_schema (TR.booleans u) (SR.root_scalars u) (standard_seven u uf)) =
  lemma_standard_division_root u RR.empty_schema uf

let lemma_seven_variables (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (seven_value u uf int_x == 7 /\ seven_value u uf int_d == (-2)) =
  assert_norm (D.scoped [A.int_s; A.int_s] int_x);
  assert_norm (D.scoped [A.int_s; A.int_s] int_d)

(* 7 div (-2) = -3 and 7 mod (-2) = 1 in the standard root (7 = (-2)(-3) + 1,
   0 <= 1 < 2): the law of a negative divisor. *)
let lemma_seven_division (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (seven_value u uf (quotient_app int_x int_d) == (-3) /\
           seven_value u uf (remainder_app int_x int_d) == 1) =
  lemma_seven_laws u uf;
  lemma_seven_variables u uf;
  DV.lemma_classify_canonical ();
  assert_norm (D.scoped [A.int_s; A.int_s] (quotient_app int_x int_d));
  assert_norm (D.scoped [A.int_s; A.int_s] (remainder_app int_x int_d));
  DV.lemma_quotient_at RR.empty_schema (TR.booleans u) (SR.root_scalars u) (standard_seven u uf)
    [A.int_s; A.int_s] (seven_environment u) DV.quotient_decl int_x int_d;
  DV.lemma_remainder_at RR.empty_schema (TR.booleans u) (SR.root_scalars u) (standard_seven u uf)
    [A.int_s; A.int_s] (seven_environment u) DV.remainder_decl int_x int_d;
  assert_norm (DV.quotient_of 7 (-2) == (-3));
  assert_norm (DV.remainder_of 7 (-2) == 1)

(* ---------------------------------------------------------------------- *)
(* The retained countermodel of the previous class                            *)
(* ---------------------------------------------------------------------- *)

(* The standard root with mod answering -1 at every argument list (and at every
   divisor, zero or not). *)
let lemma_mod_minus_one_agrees (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                               (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (((mod_minus_one u sch uf).V.quantification == (TR.standard u sch uf).V.quantification) /\
           (not (TR.IntMod? (TR.classify (S.signature sch) f)) ==>
            (mod_minus_one u sch uf).V.application f xs == (TR.standard u sch uf).V.application f xs)) = ()

(* It is no root model of the corrected class: R2 at mod 0 1 demands 0 % 1 = 0. *)
let lemma_mod_minus_one_not_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (~(TR.operator_law u sch (mod_minus_one u sch uf))) =
  lemma_root_declarations ();
  TR.lemma_classify_imod sch;
  let xs : TR.targuments u sch TR.imod_decl.domain =
    [V.Scalar A.int_s (0 <: TR.carrier u A.int_s); V.Scalar A.int_s (1 <: TR.carrier u A.int_s)] in
  assert (TR.interpreted u sch TR.imod_decl xs ==
          Some (TR.make #u #(S.signature sch) A.int_s (0 % 1)));
  assert (not (TR.datatype_kind TR.imod_decl));
  assert ((mod_minus_one u sch uf).V.application TR.imod_decl xs ==
          TR.make #u #(S.signature sch) A.int_s (-1));
  assert (~((mod_minus_one u sch uf).V.application TR.imod_decl xs ==
            TR.make #u #(S.signature sch) A.int_s 0))
