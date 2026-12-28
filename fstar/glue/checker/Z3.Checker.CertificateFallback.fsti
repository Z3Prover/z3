module Z3.Checker.CertificateFallback

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module R = Z3.Document.Soundness
module T = Z3.Semantics.Model

val has_candidates (entries:list P.entry) : Tot bool

val repair (doc:P.document)
  : result:P.document{result.P.assertions == doc.P.assertions}

val recover (schema:S.schema) (doc:P.document) (base:R.root_verdict)
  : result:R.root_verdict{
      (base <> R.RootUncovered ==> result == base) /\
      (base == R.RootUncovered ==> (result == base \/ result == R.RootCertified)) /\
      result == (if base = R.RootUncovered && has_candidates doc.P.entries &&
                    R.check_root_document_epsilon schema (repair doc) = R.RootCertified
                 then R.RootCertified else base)}

val lemma_certified (u:T.uninterpreted) (schema:S.checked_schema)
                    (doc:P.document) (base:R.root_verdict) (model:T.interp u schema)
  : Lemma (requires base == R.check_root_document_epsilon schema doc /\
                    recover schema doc base == R.RootCertified /\ T.root_model u schema model)
          (ensures not (R.root_truths u schema model doc.P.assertions))
