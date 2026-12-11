module Z3.Proof.DistinctReplay

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module K = Z3.Proof.DistinctSoundness

val has_candidates (doc:P.document) : bool
val augment (doc:P.document) : P.document

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (doc:P.document) (model:TR.interp u schema)
  : Lemma (requires Root.check_root_document_epsilon schema (augment doc) == Root.RootCertified /\
                    TR.root_model u schema model /\
                    K.model schema (TR.booleans u) (SR.root_scalars u) model)
          (ensures not (Root.root_truths u schema model doc.P.assertions))
