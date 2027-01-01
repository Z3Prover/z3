module Z3.Array.DefinitionDocument

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module TR = Z3.Semantics.Model
module Root = Z3.Document.Soundness
module Array = Z3.Array.Document
module AP = Z3.Array.Preservation
module Definition = Z3.Definition.Document
module ArrayGround = Z3.Array.GroundDocument

val selected (schema:S.schema) (doc:P.document)
  : result:option P.document{
      result == (if S.valid schema && Definition.has_definition doc.P.entries &&
                    Array.within_budget doc &&
                    AP.eligible (S.signature schema) Array.max_assertions doc.P.assertions &&
                    Array.has_candidates schema doc then
                   let array_doc = Array.augment schema doc in
                   if Definition.eligible schema array_doc &&
                      Root.check_root_document schema (Definition.augment schema array_doc) == Root.RootCertified
                   then Some (Definition.augment schema array_doc) else None
                 else None)}

val check (schema:S.schema) (doc:P.document)
  : result:Root.root_verdict{
      result == (match Array.check schema doc with
        | Root.RootPending _ ->
          if Some? (selected schema doc) ||
             (Definition.has_definition doc.P.entries && Some? (ArrayGround.selected schema doc))
          then Root.RootCertified else Array.check schema doc
        | verdict -> verdict)}

val lemma_selected_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (doc:P.document) (symbols:TR.symbols u schema)
  : Lemma (requires Some? (selected schema doc))
          (ensures not (Root.root_truths u schema (TR.standard u schema symbols) doc.P.assertions))

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
  (doc:P.document) (symbols:TR.symbols u schema)
  : Lemma (requires check schema doc == Root.RootCertified)
          (ensures not (Root.root_truths u schema (TR.standard u schema symbols) doc.P.assertions))
