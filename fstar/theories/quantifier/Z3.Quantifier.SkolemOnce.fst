module Z3.Quantifier.SkolemOnce

open Z3.Ast.Syntax
open FStar.List.Tot
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module E = Z3.Quantifier.SkolemSoundness
module DS = Z3.Quantifier.DependentSkolem
module Q = Z3.Quantifier.Semantics
module RL = Z3.Arith.Real.Semantics
module RX = Z3.Arith.Real.ModelExtension
module RR = Z3.Arith.Real.ModelAgreement
module DV = Z3.Arith.Integer.DivisionSoundness
module DX = Z3.Arith.Integer.DivisionExtension
module DR = Z3.Arith.Integer.DivisionAgreement
module SR = Z3.Semantics.Agreement
module SP = Z3.Proof.Checker
module SK = Z3.Quantifier.Skolem
module Replay = Z3.Quantifier.SkolemReplay
module DReplay = Z3.Proof.DependentReplay
module Cached = Z3.Document.CachedReplay

noeq
type contexts (s:S.checked_schema) (doc:P.document) = {
  closed: ds:list (E.definition s){
    SK.ordered_context (E.erase s ds) /\ SK.fresh_inputs (E.erase s ds) doc.P.assertions};
  dependent: dds:list (DS.definition s){
    SK.ordered_context (DS.erase s dds @ E.erase s closed) /\
    SK.fresh_inputs (DS.erase s dds) doc.P.assertions};
}

let build (s:S.checked_schema) (doc:P.document) : contexts s doc =
  let ds = Replay.context s doc in
  { closed = ds; dependent = DReplay.context s doc ds }

let elaborate (#s:S.checked_schema) (#doc:P.document) (c:contexts s doc) : P.document =
  SP.elaborate_dependent s c.dependent (Replay.elaborate s c.closed doc)

let verdict (#schema:S.checked_schema) (#doc:P.document) (c:contexts schema doc)
  (checked:option nat) : Root.root_verdict =
  match checked with
  | None -> Root.RootRejected
  | Some n ->
    if n > 0 then Root.RootPending n
    else if Root.root_covered schema doc &&
            TR.supported_expressions (S.signature schema) (DS.closures schema c.dependent)
    then Root.RootCertified
    else Root.RootUncovered

let check (schema:S.schema) (doc:P.document) : Root.root_verdict =
  if not (S.valid schema) then Root.RootRejected
  else
    let c = build schema doc in
    verdict c (Cached.check_document schema (elaborate c))

let extension (#base:sort -> Type0) (#s:S.checked_schema) (#doc:P.document)
  (c:contexts s doc) (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (choice:E.hilbert_choice base s) (other:V.interpretation base (S.signature s))
  : GTot (V.interpretation base (S.signature s)) =
  DS.build s bc eq choice c.dependent (E.build s bc eq choice c.closed other)

let lemma_extension (#base:sort -> Type0) (#s:S.checked_schema) (#doc:P.document)
  (c:contexts s doc) (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (choice:E.hilbert_choice base s) (other:V.interpretation base (S.signature s))
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other)
          (ensures (let j = extension c bc eq choice other in
                    Q.forall_model s bc j /\ E.exists_model s bc j /\
                    T.truths s bc eq j (elaborate c).P.assertions ==
                      T.truths s bc eq other doc.P.assertions)) =
  let ds = c.closed in
  let dds = c.dependent in
  let e1 = E.build s bc eq choice ds other in
  let j = DS.build s bc eq choice dds e1 in
  E.lemma_build_context s bc eq choice ds other;
  E.lemma_build_inputs s bc eq choice ds other doc.P.assertions;
  E.lemma_build_quantification s bc eq choice ds other;
  E.lemma_quantification_models s bc other e1;
  DS.lemma_ordered_append (DS.erase s dds) (E.erase s ds);
  DS.lemma_build_context s bc eq choice dds e1;
  DS.lemma_build_inputs s bc eq choice dds e1 doc.P.assertions;
  DS.lemma_build_closed s bc eq choice dds e1 ds;
  DS.lemma_build_quantification s bc eq choice dds e1;
  E.lemma_quantification_models s bc e1 j;
  Replay.lemma_equations s bc eq j ds doc.P.entries;
  DS.lemma_context_truths s bc eq j dds;
  SP.lemma_truths_append s bc eq j doc.P.assertions (Replay.equations s ds doc.P.entries);
  SP.lemma_truths_append s bc eq j (Replay.elaborate s ds doc).P.assertions (DS.closures s dds)

let lemma_extension_real_model (#base:sort -> Type0) (#s:S.checked_schema) (#doc:P.document)
  (c:contexts s doc) (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (choice:E.hilbert_choice base s) (other:V.interpretation base (S.signature s))
  : Lemma (requires RL.real_model s bc eq other)
          (ensures RL.real_model s bc eq (extension c bc eq choice other)) =
  FStar.Classical.exists_elim (RL.real_model s bc eq (extension c bc eq choice other))
    #(RL.carrier base) #(fun reals -> RL.real_laws s bc eq other reals) ()
    (fun reals ->
      RX.lemma_build_real s bc eq choice c.closed other reals;
      RX.lemma_dbuild_real s bc eq choice c.dependent (E.build s bc eq choice c.closed other) reals)

let lemma_extension_division (#base:sort -> Type0) (#s:S.checked_schema) (#doc:P.document)
  (c:contexts s doc) (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (choice:E.hilbert_choice base s) (other:V.interpretation base (S.signature s))
  : Lemma (requires DV.division_laws s bc eq other)
          (ensures DV.division_laws s bc eq (extension c bc eq choice other)) =
  DX.lemma_build_division s bc eq choice c.closed other;
  DX.lemma_dbuild_division s bc eq choice c.dependent (E.build s bc eq choice c.closed other)

let lemma_elaborated (#base:sort -> Type0) (#s:S.checked_schema) (#doc:P.document)
  (c:contexts s doc) (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (choice:E.hilbert_choice base s) (other:V.interpretation base (S.signature s))
  : Lemma (requires SP.check_document s (elaborate c) == Some 0 /\
                    Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (RL.real_primitive s ==> RL.real_model s bc eq other) /\
                    DV.division_laws s bc eq other)
          (ensures not (T.truths s bc eq other doc.P.assertions)) =
  if T.truths s bc eq other doc.P.assertions then (
    let j = extension c bc eq choice other in
    lemma_extension c bc eq choice other;
    SP.lemma_full_forall_elimination s bc j;
    if RL.real_primitive s then lemma_extension_real_model c bc eq choice other;
    lemma_extension_division c bc eq choice other;
    if SP.needs_real_semantics s (elaborate c).P.entries then
      SP.lemma_needs_real_primitive s (elaborate c).P.entries;
    SP.lemma_check_document s bc eq j (elaborate c))

let lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (doc:P.document) (model:TR.interp u schema)
  : Lemma (requires check schema doc == Root.RootCertified /\ TR.root_model u schema model)
          (ensures not (Root.root_truths u schema model doc.P.assertions)) =
  let c = build schema doc in
  let checked = Cached.check_document schema (elaborate c) in
  assert (check schema doc == verdict c checked);
  assert (checked == Some 0);
  assert (SP.check_document schema (elaborate c) == Some 0);
  Root.lemma_forall_model u schema model;
  Root.lemma_exists_model u schema model;
  if RL.real_primitive schema then RR.lemma_root_real_model u schema model;
  DR.lemma_root_division_laws u schema model;
  lemma_elaborated c (TR.booleans u) (SR.root_scalars u) (Root.root_choice u schema) model;
  Root.lemma_truths_agreement u schema model doc.P.assertions
