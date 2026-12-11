module Z3.Definition.Scope

open Z3.Ast.Syntax
open FStar.List.Tot
module Def = Z3.Definition.Recognition
module P = Z3.Document.Preparation
module U = Z3.Proof.Syntax
module BF = Z3.Bv.FreshSyntax

include Z3.Bv.FreshScope

val lemma_collect_constructed (defs result:list Def.definition)
                                  (branches:list expr) (entries:list P.entry)
  : Lemma (requires constructed_definitions defs /\
                    P.collect_definitions defs branches entries == Some result)
          (ensures constructed_definitions result)


val lemma_add_definitions_constructed
    (defs more result:list Def.definition)
  : Lemma (requires constructed_definitions defs /\ constructed_definitions more /\
                    P.add_definitions defs more == Some result)
          (ensures constructed_definitions result)


val lemma_document_shape (doc:P.document) (collected:list Def.definition)
  : Lemma (requires P.collect_definitions [] (P.axiom_branches doc.P.entries) doc.P.entries == Some collected)
          (ensures P.document_definitions doc ==
            (let equations = P.reconstruction_equations doc.P.entries [] in
             let inputs = Z3.Util.List.append doc.P.assertions (Z3.Util.List.map (fun d -> d.Def.body) collected) in
             if equations == [] || not (Z3.Util.List.for_all (fun e -> Some? (expression_budget 65536 e)) inputs &&
                                       Z3.Util.List.for_all (fun e -> Some? (expression_budget 65536 e.P.formula)) doc.P.entries)
             then Some collected else
             match BF.check_context inputs equations with
             | None -> Some collected
             | Some rs ->
               match P.add_definitions collected (BF.projection_definitions rs) with
               | Some expanded -> Some expanded
               | None -> Some collected))

#push-options "--fuel 1 --ifuel 1 --z3rlimit 20"
val lemma_document_definitions (doc:P.document) (defs:list Def.definition)
  : Lemma (requires P.document_definitions doc == Some defs)
          (ensures constructed_definitions defs /\ definition_scopes defs)

#pop-options
