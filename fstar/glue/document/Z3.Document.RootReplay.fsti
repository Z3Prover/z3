module Z3.Document.RootReplay

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module SP = Z3.Proof.Checker
module Fallback = Z3.Checker.CertificateFallback
module Cached = Z3.Document.CachedReplay

val check (schema:S.schema) (doc:P.document)
  : result:Root.root_verdict{result == Root.check_root_document_epsilon schema doc}

val check_diagnosed (schema:S.schema) (doc:P.document)
  : result:(Root.root_verdict & P.document_diagnostic){
      fst result == Root.check_root_document_epsilon schema doc /\
      snd result == snd (SP.check_document_epsilon_diagnosed schema doc)}

val check_with_cache (schema:S.checked_schema) (doc:P.document)
  (assertions:list Z3.Ast.Syntax.expr) (memo:Cached.cache schema assertions)
  : result:Root.root_verdict{result == Root.check_root_document_epsilon schema doc}

val check_diagnosed_cached (schema:S.checked_schema) (doc:P.document)
  : result:(Root.root_verdict &
            (P.document_diagnostic & Cached.cache schema (SP.elaborate_full schema doc).P.assertions)){
      fst result == Root.check_root_document_epsilon schema doc /\
      fst (snd result) == snd (SP.check_document_epsilon_diagnosed schema doc)}

val check_recovering (schema:S.schema) (doc:P.document)
  : result:Root.root_verdict{
      result == Fallback.recover schema doc (Root.check_root_document_epsilon schema doc)}

val check_recovering_diagnosed (schema:S.schema) (doc:P.document)
  : result:(Root.root_verdict & P.document_diagnostic){
      fst result == Fallback.recover schema doc (Root.check_root_document_epsilon schema doc) /\
      snd result == snd (SP.check_document_epsilon_diagnosed schema doc)}

val check_recovering_cached (schema:S.checked_schema) (doc:P.document)
  : result:(Root.root_verdict & Cached.cache schema (SP.elaborate_full schema doc).P.assertions){
      fst result == Fallback.recover schema doc (Root.check_root_document_epsilon schema doc)}

val check_recovering_diagnosed_cached (schema:S.checked_schema) (doc:P.document)
  : result:(Root.root_verdict &
            (P.document_diagnostic & Cached.cache schema (SP.elaborate_full schema doc).P.assertions)){
      fst result == Fallback.recover schema doc (Root.check_root_document_epsilon schema doc) /\
      fst (snd result) == snd (SP.check_document_epsilon_diagnosed schema doc)}
