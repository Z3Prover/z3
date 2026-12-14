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
val lemma_canonical_quotient (f:func_decl)
  : Lemma (requires DV.canonical f false) (ensures f == DV.quotient_decl)

val lemma_canonical_remainder (f:func_decl)
  : Lemma (requires DV.canonical f true) (ensures f == DV.remainder_decl)

val lemma_canonical_signed_remainder (f:func_decl)
  : Lemma (requires DV.canonical_signed_remainder f) (ensures f == DV.signed_remainder_decl)

val lemma_root_declarations ()
  : Lemma (TR.idiv_decl == DV.quotient_decl /\ TR.imod_decl == DV.remainder_decl /\
           TR.irem_decl == DV.signed_remainder_decl)

val lemma_quotient_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.Quotient)
          (ensures TR.classify (S.signature sch) f == TR.IntDiv)

val lemma_remainder_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.Remainder)
          (ensures TR.classify (S.signature sch) f == TR.IntMod)

val lemma_signed_remainder_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires DV.classify f == DV.SignedRemainder)
          (ensures TR.classify (S.signature sch) f == TR.IntRem)

val lemma_root_meaning (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                       (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i)
          (ensures DV.division_meaning sch (SR.root_integers u) f xs
                     (T.application sch (TR.booleans u) (SR.root_scalars u) i f xs))

val lemma_root_division_laws (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures DV.division_laws sch (TR.booleans u) (SR.root_scalars u) i)

val lemma_standard_division_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   DV.division_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf))

val lemma_standard_joint_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (requires RL.real_primitive sch)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   RL.real_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) (RR.root_reals u) /\
                   DV.division_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf))

val lemma_division_root_inhabited (u:TR.uninterpreted) (sch:S.checked_schema)
  : Lemma (exists (i:TR.interp u sch).
             TR.root_model u sch i /\ DV.division_laws sch (TR.booleans u) (SR.root_scalars u) i)

let int_x : expr = Var 1 A.int_s
let int_d : expr = Var 0 A.int_s

let quotient_app (a b:expr) : expr = App DV.quotient_decl [a; b]
let remainder_app (a b:expr) : expr = App DV.remainder_decl [a; b]

(* The environment of the scope [d; x] (index 0 is d): x = 7, d = -2. *)
let seven_environment (u:TR.uninterpreted)
  : V.environment (TR.carrier u) (S.signature RR.empty_schema) [A.int_s; A.int_s] =
  fun (n:nat{n < 2}) -> if n = 1 then V.Scalar A.int_s (7 <: TR.carrier u A.int_s)
                        else V.Scalar A.int_s ((-2) <: TR.carrier u A.int_s)

let standard_seven (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema) : TR.interp u RR.empty_schema =
  TR.standard u RR.empty_schema uf

let seven_value (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema) (e:expr) : GTot int =
  Z3.Arith.Soundness.integer RR.empty_schema (TR.booleans u) (SR.root_scalars u) (standard_seven u uf)
    [A.int_s; A.int_s] (seven_environment u) e

val lemma_seven_laws (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (TR.root_model u RR.empty_schema (standard_seven u uf) /\
           DV.division_laws RR.empty_schema (TR.booleans u) (SR.root_scalars u) (standard_seven u uf))

val lemma_seven_variables (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (seven_value u uf int_x == 7 /\ seven_value u uf int_d == (-2))

val lemma_seven_division (u:TR.uninterpreted) (uf:TR.symbols u RR.empty_schema)
  : Lemma (seven_value u uf (quotient_app int_x int_d) == (-3) /\
           seven_value u uf (remainder_app int_x int_d) == 1)

let mod_minus_one (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : TR.interp u sch =
  let base = TR.standard u sch uf in
  { V.application = (fun (f:func_decl) (xs:TR.targuments u sch f.domain) ->
      match TR.classify (S.signature sch) f with
      | TR.IntMod -> (TR.make #u #(S.signature sch) A.int_s (-1) <: TR.tvalue u sch f.range)
      | _ -> base.V.application f xs);
    V.quantification = base.V.quantification }

(* It differs from the standard root exactly at the applications of the
   canonical mod (the quantification and every other declaration are the
   standard root's), so every root law that does not read the canonical mod
   holds in it as in the standard root. *)
val lemma_mod_minus_one_agrees (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                               (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (((mod_minus_one u sch uf).V.quantification == (TR.standard u sch uf).V.quantification) /\
           (not (TR.IntMod? (TR.classify (S.signature sch) f)) ==>
            (mod_minus_one u sch uf).V.application f xs == (TR.standard u sch uf).V.application f xs))

val lemma_mod_minus_one_not_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (~(TR.operator_law u sch (mod_minus_one u sch uf)))
