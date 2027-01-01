module Z3.Checker.SkolemFirst

(* The choice-context Skolem route (closed and argument-dependent Skolem
   definitions, Z3.Quantifier.SkolemOnce: SkolemRoot.check_dependent with
   each context built once) run on its own.
   Pending proofs whose `sk` steps carry witness annotations are sent here
   before the definition replay cascade, which a certified one skips. *)

module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module Root = Z3.Document.Soundness
module TR = Z3.Semantics.Model
module Skolem = Z3.Quantifier.SkolemOnce

val certified (schema:S.schema) (doc:P.document)
  : b:bool{b <==> Skolem.check schema doc == Root.RootCertified}

val lemma_certified (u:TR.uninterpreted) (schema:S.checked_schema)
                    (doc:P.document) (model:TR.interp u schema)
  : Lemma (requires certified schema doc /\ TR.root_model u schema model)
          (ensures not (Root.root_truths u schema model doc.P.assertions))
