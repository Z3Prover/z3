module Z3.Document.ReplaySemantics

open Z3.Ast.Syntax
module U = Z3.Proof.Syntax
module P = Z3.Document.Preparation
module Replay = Z3.Document.Replay
module F = Z3.Document.FactSemantics
module D = Z3.Definition.Recognition
module SK = Z3.Quantifier.Skolem
module IT = Z3.Util.IdTable
module L = FStar.List.Tot

let entry_sound (good:U.checked_fact -> prop) (check:Replay.entry_checker)
                (skolems:list SK.definition) (bound:bool) (defs:list D.definition)
                (inputs:list U.judgment) (contains:U.judgment -> bool)
                (entries:list P.entry) : prop =
  forall (table:IT.t U.checked_fact) (entry:P.entry) (fact:U.checked_fact).
    L.mem entry entries /\ F.table_holds good table /\
    check skolems true bound defs inputs contains table entry == Some (fact, 0) ==> good fact

val lemma_pending (check:Replay.entry_checker) (skolems:list SK.definition)
                      (bound:bool) (defs:list D.definition)
                      (inputs:list U.judgment) (contains:U.judgment -> bool)
                      (table:IT.t U.checked_fact) (next pending:nat)
                      (unmet:list P.unmet_obligation) (entries:list P.entry)
                      (final:IT.t U.checked_fact) (count:nat) (obligations:list P.unmet_obligation)
  : Lemma (requires Replay.diagnose_entries_using check skolems bound defs inputs contains table
                      next pending unmet entries == P.EntriesChecked final count obligations)
          (ensures pending <= count)


val lemma_checked (good:U.checked_fact -> prop) (check:Replay.entry_checker)
                      (skolems:list SK.definition) (bound:bool) (defs:list D.definition)
                      (inputs:list U.judgment) (contains:U.judgment -> bool)
                      (table:IT.t U.checked_fact) (next:nat)
                      (unmet:list P.unmet_obligation) (entries:list P.entry)
                      (final:IT.t U.checked_fact) (obligations:list P.unmet_obligation)
  : Lemma (requires F.table_holds good table /\
                    entry_sound good check skolems bound defs inputs contains entries /\
                    Replay.diagnose_entries_using check skolems bound defs inputs contains table
                      next 0 unmet entries == P.EntriesChecked final 0 obligations)
          (ensures F.table_holds good final)
