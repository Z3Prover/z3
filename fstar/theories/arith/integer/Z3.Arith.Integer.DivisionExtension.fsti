module Z3.Arith.Integer.DivisionExtension

(* The model overrides of the Hilbert-epsilon and dependent-Skolem routes only
   change uninterpreted witness symbols, so they keep the Sorted Int division
   laws of the interpretation they extend (the mirror of Z3.Arith.Real.ModelExtension). *)

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module SK = Z3.Quantifier.Skolem
module E = Z3.Quantifier.SkolemSoundness
module DS = Z3.Quantifier.DependentSkolem
module DV = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot

(* An uninterpreted declaration (every Skolem witness) is never a classified
   division operator: the canonical div/mod carry their kind tags. *)
val lemma_untagged (f:func_decl)
  : Lemma (requires f.interp == None) (ensures DV.Other? (DV.classify f))

val lemma_witness_safe (s:S.checked_schema) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires E.safe_witnesses s ws /\ Some? (SK.component f ws))
          (ensures E.constant_safe s f)


val lemma_override_agreement (#base:sort -> Type0) (s:S.checked_schema) (d:E.definition s)
                             (vs:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts))
                             (other:V.interpretation base (S.signature s))
  : Lemma (DV.division_agreement s other (E.override s d vs other))

val lemma_doverride_agreement (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                              (d:DS.definition s) (other:V.interpretation base (S.signature s))
  : Lemma (DV.division_agreement s other (DS.doverride s bc eq choice d other))

val lemma_build_division (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                             (ds:list (E.definition s)) (other:V.interpretation base (S.signature s))
  : Lemma (requires DV.division_laws s bc eq other)
          (ensures DV.division_laws s bc eq (E.build s bc eq choice ds other))


val lemma_dbuild_division (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                              (ds:list (DS.definition s)) (other:V.interpretation base (S.signature s))
  : Lemma (requires DV.division_laws s bc eq other)
          (ensures DV.division_laws s bc eq (DS.build s bc eq choice ds other))
