module Z3.Checker.DefinitionFallback

(* Cherry's pending verdicts are certified when the OCaml checker's
   definition replay (Z3.Checker.Main.check_definition: definition, NNF,
   Skolem, dependent-Skolem and binder elaboration) root-certifies the
   document. *)

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module Main = Z3.Checker.Main

val certified (schema:S.schema) (doc:P.document)
  : b:bool{b <==> Main.check_definition schema doc == Root.RootCertified}

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
                    (doc:P.document) (model:TR.interp u schema)
  : Lemma (requires certified schema doc /\ TR.root_model u schema model)
          (ensures not (Root.root_truths u schema model doc.P.assertions))
