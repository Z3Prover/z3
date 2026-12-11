module Z3.Definition.SkolemDocument

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module Binder = Z3.Proof.BinderElaboration

val eligible (s:S.checked_schema) (doc:P.document) : bool
val augment (s:S.checked_schema) (doc:P.document) : P.document

val lemma_certified (u:TR.uninterpreted) (s:S.checked_schema)
  (doc:P.document) (other:TR.interp u s)
  : Lemma (requires eligible s doc /\
      Root.check_root_document s (augment s doc) == Root.RootCertified /\
      TR.root_model u s other)
    (ensures not (Root.root_truths u s other doc.P.assertions))

val eligible_dependent (s:S.checked_schema) (doc:P.document) : bool
val augment_dependent (s:S.checked_schema) (doc:P.document) : P.document

val lemma_certified_dependent (u:TR.uninterpreted) (s:S.checked_schema)
  (doc:P.document) (other:TR.interp u s)
  : Lemma (requires eligible_dependent s doc /\
      Root.check_root_document s (augment_dependent s doc) == Root.RootCertified /\
      TR.root_model u s other)
    (ensures not (Root.root_truths u s other doc.P.assertions))

val augment_binder (s:S.checked_schema) (doc:P.document)
  : result:P.document{result == Binder.augment s (augment_dependent s doc)}

val lemma_certified_binder (u:TR.uninterpreted) (s:S.checked_schema)
  (doc:P.document) (other:TR.interp u s)
  : Lemma (requires eligible_dependent s doc /\
      Root.check_root_document s (augment_binder s doc) == Root.RootCertified /\
      TR.root_model u s other)
    (ensures not (Root.root_truths u s other doc.P.assertions))
