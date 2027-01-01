module Z3.Checker.ArrayFallback

(* Array replay for documents whose verdict is still pending: the routes of
   Z3.Checker.Main.check_array (array read-over-write and extensionality
   instances, optionally with definition replay or ground array reasoning)
   without re-running the base check. *)

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module Array = Z3.Array.Document
module ArrayDefinition = Z3.Array.DefinitionDocument
module ArrayGround = Z3.Array.GroundDocument
module Definition = Z3.Definition.Document

open Z3.Ast.Syntax

(* Whether an expression has an array-sorted subterm, within a node budget; an
   exhausted budget answers false. The native dispatch only tries array replay
   when a pending obligation mentions arrays. *)
let rec scan_array (fuel:nat) (e:expr) : Tot (bool & nat) (decreases e) =
  if fuel = 0 then (false, 0)
  else match e with
  | Var _ s -> (ArraySort? s, fuel - 1)
  | App f args -> if ArraySort? f.range then (true, fuel) else scan_array_args (fuel - 1) args
  | Quantifier _ ss _ body ->
    if FStar.List.Tot.existsb ArraySort? ss then (true, fuel) else scan_array (fuel - 1) body

and scan_array_args (fuel:nat) (args:list expr) : Tot (bool & nat) (decreases args) =
  match args with
  | [] -> (false, fuel)
  | a :: rest ->
    let found, remaining = scan_array fuel a in
    if found then (true, remaining) else scan_array_args remaining rest

let mentions_array (e:expr) : bool = fst (scan_array 100000 e)

(* A cheap syntactic gate: some proof entry is an array lemma or rewrite the
   replay can instantiate. It keeps the whole-document walks of the array routes
   off proofs without array reasoning. *)
let candidates (schema:S.schema) (doc:P.document) : bool =
  Array.has_candidates schema doc ||
  (S.valid schema && Array.has_core_candidates schema doc.P.entries)

val certified (schema:S.schema) (doc:P.document)
  : b:bool{b <==> (candidates schema doc &&
                   (Some? (Array.selected schema doc) ||
                   (Definition.has_definition doc.P.entries &&
                    (Some? (ArrayDefinition.selected schema doc) ||
                     Some? (ArrayGround.selected schema doc)))))}

(* The assertions are false in the standard interpretation of arrays. *)
val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
                    (doc:P.document) (symbols:TR.symbols u schema)
  : Lemma (requires certified schema doc)
          (ensures not (Root.root_truths u schema (TR.standard u schema symbols) doc.P.assertions))
