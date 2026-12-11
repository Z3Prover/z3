module Z3.Document.FactSemantics

open Z3.Ast.Syntax
module U = Z3.Proof.Syntax
module P = Z3.Document.Preparation
module I = Z3.Proof.Index
module IT = Z3.Util.IdTable
module D = Z3.Definition.Recognition

let table_holds (good:U.checked_fact -> prop) (table:IT.t U.checked_fact) : prop =
  forall (id:int) (fact:U.checked_fact). IT.find table id == Some fact ==> good fact

let rec facts_hold (good:U.checked_fact -> prop) (facts:list U.checked_fact)
  : Tot prop (decreases facts) =
  match facts with
  | [] -> True
  | fact :: rest -> good fact /\ facts_hold good rest

val lemma_empty (good:U.checked_fact -> prop)
  : Lemma (table_holds good IT.empty)

val lemma_put (good:U.checked_fact -> prop) (table:IT.t U.checked_fact)
              (id:nat) (fact:U.checked_fact)
  : Lemma (requires table_holds good table /\ good fact)
          (ensures table_holds good (IT.put table id fact))

val lemma_lookup (good:U.checked_fact -> prop) (table:IT.t U.checked_fact)
                     (ids:list int) (facts:list U.checked_fact)
  : Lemma (requires table_holds good table /\ I.opt_map (IT.find table) ids == Some facts)
          (ensures facts_hold good facts)


val lemma_prepared (good:U.checked_fact -> prop) (transform:D.expander) (bound:bool)
                   (defs:list D.definition) (table:IT.t U.checked_fact)
                   (entry:P.entry) (node:U.proof_node)
  : Lemma (requires table_holds good table /\
                    P.prepare_entry_using transform bound defs table entry == Some node)
          (ensures facts_hold good node.U.premises)
