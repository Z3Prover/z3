module Z3.Document.RootReplay

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module SP = Z3.Proof.Checker
module TR = Z3.Semantics.Model
module DS = Z3.Quantifier.DependentSkolem
module Fallback = Z3.Checker.CertificateFallback
module Cached = Z3.Document.CachedReplay
module U = Z3.Proof.Syntax

let prepare (schema:S.checked_schema) (doc:P.document)
  : result:(P.document & list (DS.definition schema)){
      fst result == SP.elaborate_full schema doc /\
      snd result == SP.dependent_context schema doc (SP.epsilon_context schema doc)} =
  let epsilon = SP.epsilon_context schema doc in
  let dependent = SP.dependent_context schema doc epsilon in
  SP.elaborate_dependent schema dependent (SP.elaborate_epsilon schema epsilon doc),
  dependent

let gate (schema:S.checked_schema) (doc:P.document)
         (dependent:list (DS.definition schema)) (checked:option nat) : Root.root_verdict =
  match checked with
  | None -> Root.RootRejected
  | Some n ->
    if n > 0 then Root.RootPending n
    else if Root.root_covered schema doc &&
            TR.supported_expressions (S.signature schema) (DS.closures schema dependent)
    then Root.RootCertified
    else Root.RootUncovered

let check (schema:S.schema) (doc:P.document) =
  if S.valid schema then
    let expanded, dependent = prepare schema doc in
    gate schema doc dependent (SP.check_document schema expanded)
  else Root.RootRejected

let check_diagnosed (schema:S.schema) (doc:P.document) =
  if S.valid schema then
    let expanded, dependent = prepare schema doc in
    let checked, diagnostic = SP.check_document_diagnosed schema expanded in
    gate schema doc dependent checked, diagnostic
  else Root.RootRejected, P.DocumentRejected P.LogicalDeclarations None None

let check_with_cache (schema:S.checked_schema) (doc:P.document)
                     (assertions:list Z3.Ast.Syntax.expr)
                     (memo:Cached.cache schema assertions) =
  let expanded, dependent = prepare schema doc in
  let diagnostic, _ =
    if expanded.P.assertions = assertions
    then Cached.diagnose_document schema expanded (Cached.seal schema assertions memo)
    else Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
  SP.lemma_diagnose_document schema expanded;
  gate schema doc dependent (SP.diagnostic_result diagnostic)

let check_diagnosed_cached (schema:S.checked_schema) (doc:P.document) =
  let expanded, dependent = prepare schema doc in
  let diagnostic, memo =
    Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
  SP.lemma_diagnose_document schema expanded;
  gate schema doc dependent (SP.diagnostic_result diagnostic), (diagnostic, memo)

let recover_cached (schema:S.checked_schema) (doc:P.document)
                   (assertions:list Z3.Ast.Syntax.expr) (memo:Cached.cache schema assertions)
                   (base:Root.root_verdict)
  : result:Root.root_verdict{result == Fallback.recover schema doc base} =
  if base = Root.RootUncovered && Fallback.has_candidates doc.P.entries then
    let repaired = Fallback.repair doc in
    let expanded, dependent = prepare schema repaired in
    let diagnostic, _ =
      if expanded.P.assertions = assertions
      then Cached.diagnose_document schema expanded (Cached.seal schema assertions memo)
      else Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
    SP.lemma_diagnose_document schema expanded;
    if gate schema repaired dependent (SP.diagnostic_result diagnostic) = Root.RootCertified
    then Root.RootCertified else base
  else base

let rec has_certificates (entries:list P.entry) : Tot bool (decreases entries) =
  match entries with
  | [] -> false
  | e :: rest ->
    match e.P.rule with
    | U.QuantifierIntroduction _ -> true
    | _ -> has_certificates rest

let check_recovering (schema:S.schema) (doc:P.document) =
  if not (has_certificates doc.P.entries)
  then Fallback.recover schema doc (check schema doc)
  else if S.valid schema then
    let expanded, dependent = prepare schema doc in
    let diagnostic, memo =
      Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
    SP.lemma_diagnose_document schema expanded;
    let base = gate schema doc dependent (SP.diagnostic_result diagnostic) in
    recover_cached schema doc expanded.P.assertions memo base
  else Root.RootRejected

let check_recovering_diagnosed (schema:S.schema) (doc:P.document) =
  if not (has_certificates doc.P.entries) then
    let base, diagnostic = check_diagnosed schema doc in
    Fallback.recover schema doc base, diagnostic
  else if S.valid schema then
    let expanded, dependent = prepare schema doc in
    let diagnostic, memo =
      Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
    SP.lemma_diagnose_document schema expanded;
    let base = gate schema doc dependent (SP.diagnostic_result diagnostic) in
    recover_cached schema doc expanded.P.assertions memo base, diagnostic
  else Root.RootRejected, P.DocumentRejected P.LogicalDeclarations None None

let check_recovering_cached (schema:S.checked_schema) (doc:P.document) =
  let expanded, dependent = prepare schema doc in
  let diagnostic, memo =
    Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
  SP.lemma_diagnose_document schema expanded;
  let base = gate schema doc dependent (SP.diagnostic_result diagnostic) in
  recover_cached schema doc expanded.P.assertions memo base, memo

let check_recovering_diagnosed_cached (schema:S.checked_schema) (doc:P.document) =
  let expanded, dependent = prepare schema doc in
  let diagnostic, memo =
    Cached.diagnose_document schema expanded (Cached.empty schema expanded.P.assertions) in
  SP.lemma_diagnose_document schema expanded;
  let base = gate schema doc dependent (SP.diagnostic_result diagnostic) in
  recover_cached schema doc expanded.P.assertions memo base, (diagnostic, memo)
