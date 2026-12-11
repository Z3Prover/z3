module Z3.FiniteField.Document

module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module FF = Z3.FiniteField.Soundness
module FR = Z3.FiniteField.Root

val has_candidates (p:int) (doc:P.document) : bool
val modulus (doc:P.document) : option int
val augment (p:int) (doc:P.document) : P.document
val has_candidates_with_evidence (p:int) (doc:P.document)
  (evidence:option (int & list int)) : bool
val augment_with_evidence (p:int) (doc:P.document)
  (evidence:option (int & list int)) : P.document

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (p:int{p > 1 /\ not (V.datatype_sort (S.signature schema) (FF.ff_sort p))})
  (doc:P.document) (symbols:TR.symbols u schema)
  : Lemma (requires Root.check_root_document_epsilon schema (augment p doc) == Root.RootCertified)
          (ensures not (Root.root_truths u schema
            (TR.standard u schema (FR.field_symbols u schema p symbols)) doc.P.assertions))

val lemma_certified_with_evidence (u:TR.uninterpreted) (schema:S.checked_schema)
  (p:int{p > 1 /\ not (V.datatype_sort (S.signature schema) (FF.ff_sort p))})
  (doc:P.document) (symbols:TR.symbols u schema) (evidence:option (int & list int))
  : Lemma (requires Root.check_root_document_epsilon schema
                    (augment_with_evidence p doc evidence) == Root.RootCertified)
          (ensures not (Root.root_truths u schema
            (TR.standard u schema (FR.field_symbols u schema p symbols)) doc.P.assertions))
