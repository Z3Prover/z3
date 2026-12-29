module Z3.Document.Preparation

open Z3.Ast.Syntax
open Z3.Proof.Clause
open Z3.Proof.Observation.Syntax
open Z3.Proof.Syntax
include Z3.Document.Syntax
open Z3.Proof.Index
module D = Z3.Definition.Recognition
module SK = Z3.Quantifier.Skolem
module BF = Z3.Bv.FreshSyntax
module S = Z3.Util.ProofSet
module IT = Z3.Util.IdTable
module L = FStar.List.Tot

let lemma_agrees_empty (#a:Type0) : Lemma (agrees (IT.empty #a) Empty) = ()

let lemma_agrees_put (#a:Type0) (tbl:IT.t a) (tree:index_tree a) (key:nat) (value:a)
  : Lemma (requires agrees tbl tree) (ensures agrees (IT.put tbl key value) (index_put tree key value)) =
  let at (query:int) : Lemma (IT.find (IT.put tbl key value) query == index_find (index_put tree key value) query) =
    if query >= 0 then lemma_index_put tree key value query in
  FStar.Classical.forall_intro at

let rec lemma_agrees_opt_map (#a:Type0) (tbl:IT.t a) (tree:index_tree a) (ids:list int)
  : Lemma (requires agrees tbl tree)
          (ensures opt_map (IT.find tbl) ids == opt_map (index_find tree) ids) (decreases ids) =
  match ids with [] -> () | _ :: rest -> lemma_agrees_opt_map tbl tree rest

let lemma_prepare_entry_using (transform:D.expander) (bound:bool) (defs:list D.definition)
                             (prev:IT.t checked_fact) (e:entry)
  : Lemma (prepare_entry_using transform bound defs prev e == prepare_entry_table bound defs prev e)
  = ()

let lemma_prepare_entry_table (bound:bool) (defs:list D.definition)
                              (prev:IT.t checked_fact) (tree:index_tree checked_fact) (e:entry)
  : Lemma (requires agrees prev tree)
          (ensures prepare_entry_table bound defs prev e == prepare_entry bound defs tree e)
  = lemma_agrees_opt_map prev tree e.premise_ids

let lemma_prepare_document_inputs_using (transform:D.expander) (doc:document)
  : Lemma (prepare_document_inputs_using transform doc == prepare_document_inputs doc)
  = ()

let lemma_prepare_document_using (transform:D.expander) (doc:document)
  : Lemma (prepare_document_using transform doc == prepare_document doc)
  = lemma_prepare_document_inputs_using transform doc;
    match prepare_document_inputs doc with
    | None -> ()
    | Some (_, defs, _, expanded) ->
      assert (prepare_skolem_context_using transform defs doc.assertions expanded doc.entries ==
              prepare_skolem_context_using D.linear_expander defs doc.assertions expanded doc.entries)
