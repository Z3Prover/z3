module Z3.Quantifier.SkolemOnce

(* The argument-dependent Skolem route of Z3.Quantifier.SkolemRoot
   (`check_dependent`), with the closed and dependent choice contexts built
   once and shared by the elaborated document and its closure coverage
   gate. *)

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model

val check (schema:S.schema) (doc:P.document) : Root.root_verdict

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (doc:P.document) (model:TR.interp u schema)
  : Lemma (requires check schema doc == Root.RootCertified /\ TR.root_model u schema model)
          (ensures not (Root.root_truths u schema model doc.P.assertions))
