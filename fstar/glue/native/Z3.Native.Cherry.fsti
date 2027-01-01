module Z3.Native.Cherry

open FStar.All
open Z3.Ast.Syntax
open Z3.Proof.Syntax
module P = Z3.Document.Syntax

let constructor_op = Z3.Datatype.Syntax.op_constructor
let recognizer_op = Z3.Datatype.Syntax.op_recognizer
let accessor_op = Z3.Datatype.Syntax.op_accessor
let rational_op = Z3.Ast.Tags.op_num_rational

type marshaled = {
  document: P.document;
  schema: Z3.Datatype.Signature.schema;
  (* `sk` steps that carry witness annotations (`nnf.sk_witnesses`). *)
  skolem_witnesses: nat;
}

let marshal ([@@@FStar.Attributes.cherry_borrowed] assertions:list Z3.Native.Api.ast)
            (proof:Z3.Native.Api.ast) : ML marshaled =
  let doc, schema, witnesses = Z3.Native.Proof.marshal_with_annotations assertions proof in
  { document = doc; schema = schema; skolem_witnesses = witnesses }

(* A pending sorted verdict is certified when finite-field replay
   (Z3.Checker.FieldFallback) root-certifies the document, when some pending
   obligation mentions arrays and array replay (Z3.Checker.ArrayFallback)
   selects an array route, or, when some
   pending obligation is an NNF/quantifier, Skolem or definition step,
   when the Skolem choice-context route (Z3.Checker.SkolemFirst, tried
   first and only for proofs whose `sk` steps carry witness annotations)
   or definition, NNF and Skolem replay (Z3.Checker.DefinitionFallback)
   does. The gate keeps the costly replay off proofs it cannot help. *)
let replayable (o:P.unmet_obligation) : bool =
  match o.P.obligation_rule with
  | Skolemization | QuantifierIntroduction _ | DefinitionIntroduction | ApplyDefinition -> true
  | _ -> false

let skolem_first (m:marshaled) : bool =
  m.skolem_witnesses > 0 && Z3.Checker.SkolemFirst.certified m.schema m.document

let array_pending (o:P.unmet_obligation) : bool =
  Z3.Checker.ArrayFallback.mentions_array o.P.obligation_source

let pending_certified (m:marshaled) (obligations:list P.unmet_obligation) : bool =
  Z3.Checker.FieldFallback.certified m.schema m.document ||
  (FStar.List.Tot.existsb array_pending obligations &&
   Z3.Checker.ArrayFallback.certified m.schema m.document) ||
  (FStar.List.Tot.existsb replayable obligations &&
   (skolem_first m || Z3.Checker.DefinitionFallback.certified m.schema m.document))

let diagnose (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : P.document_diagnostic =
  match Z3.Proof.Checker.diagnose_document_epsilon m.schema m.document with
  | P.DocumentChecked n obligations ->
    if n > 0 && pending_certified m obligations
    then P.DocumentChecked 0 []
    else P.DocumentChecked n obligations
  | diagnostic -> diagnostic

let check (force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : option nat =
  Z3.Proof.Checker.diagnostic_result (diagnose force_sorted m)

(* A diagnosed document needs no second check. *)
val lemma_diagnose_is_check (force_sorted:bool) (m:marshaled)
  : Lemma (Z3.Proof.Checker.diagnostic_result (diagnose force_sorted m) == check force_sorted m)
