module Z3.Proof.DistinctReplayTests

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module DR = Z3.Proof.DistinctRoot
module Replay = Z3.Proof.DistinctReplay

let standard_model_refutation (u:TR.uninterpreted) (schema:S.checked_schema)
                              (symbols:TR.symbols u schema) (doc:P.document)
  : Lemma (requires Root.check_root_document_epsilon schema (Replay.augment doc) == Root.RootCertified)
          (ensures not (Root.root_truths u schema
            (TR.standard u schema (DR.standard_symbols u schema symbols)) doc.P.assertions)) =
  DR.lemma_root_inhabited u schema symbols;
  DR.lemma_distinct_model u schema symbols;
  Replay.lemma_certified u schema doc (TR.standard u schema (DR.standard_symbols u schema symbols))
