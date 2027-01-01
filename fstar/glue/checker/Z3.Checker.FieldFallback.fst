module Z3.Checker.FieldFallback

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module R = Z3.Document.Soundness
module T = Z3.Semantics.Model
module V = Z3.Datatype.Value
module FF = Z3.FiniteField.Soundness
module Field = Z3.FiniteField.Document
module FR = Z3.FiniteField.Root

let certified (schema:S.schema) (doc:P.document) : bool =
  match Field.modulus doc with
  | Some p ->
    eligible schema p && Field.has_candidates p doc &&
    R.check_root_document_epsilon schema (Field.augment p doc) = R.RootCertified
  | None -> false

let fallback (schema:S.schema) (doc:P.document) (base:R.root_verdict) : R.root_verdict =
  match base with
  | R.RootPending _ -> if certified schema doc then R.RootCertified else base
  | _ -> base

let lemma_certified (u:T.uninterpreted) (schema:S.checked_schema) (doc:P.document)
  (p:int{p > 1 /\ not (V.datatype_sort (S.signature schema) (FF.ff_sort p))})
  (symbols:T.symbols u schema)
  : Lemma (requires certified schema doc /\ Field.modulus doc == Some p)
          (ensures not (R.root_truths u schema
            (T.standard u schema (FR.field_symbols u schema p symbols)) doc.P.assertions)) =
  Field.lemma_certified u schema p doc symbols
