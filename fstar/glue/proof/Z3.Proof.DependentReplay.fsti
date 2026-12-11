module Z3.Proof.DependentReplay

open FStar.List.Tot
module S = Z3.Datatype.Signature
module P = Z3.Document.Syntax
module E = Z3.Quantifier.SkolemSoundness
module DS = Z3.Quantifier.DependentSkolem
module SK = Z3.Quantifier.Skolem
module SP = Z3.Proof.Checker

val context (s:S.checked_schema) (doc:P.document)
            (closed:list (E.definition s){SK.ordered_context (E.erase s closed)})
  : dds:list (DS.definition s){
      SK.ordered_context (DS.erase s dds @ E.erase s closed) /\
      SK.fresh_inputs (DS.erase s dds) doc.P.assertions}

val may_change (s:S.checked_schema) (doc:P.document) : bool

val lemma_unchanged (s:S.checked_schema) (doc:P.document)
  (closed:list (E.definition s){SK.ordered_context (E.erase s closed)})
  : Lemma (requires not (may_change s doc))
          (ensures context s doc closed == SP.dependent_context s doc closed)
