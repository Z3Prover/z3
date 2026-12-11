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

let rec lemma_pending (check:Replay.entry_checker) (skolems:list SK.definition)
                      (bound:bool) (defs:list D.definition)
                      (inputs:list U.judgment) (contains:U.judgment -> bool)
                      (table:IT.t U.checked_fact) (next pending:nat)
                      (unmet:list P.unmet_obligation) (entries:list P.entry)
                      (final:IT.t U.checked_fact) (count:nat) (obligations:list P.unmet_obligation)
  : Lemma (requires Replay.diagnose_entries_using check skolems bound defs inputs contains table
                      next pending unmet entries == P.EntriesChecked final count obligations)
          (ensures pending <= count)
          (decreases entries) =
  match entries with
  | [] -> ()
  | entry :: rest ->
    match check skolems true bound defs inputs contains table entry with
    | None -> ()
    | Some (fact, local) ->
      if local = 0 then
        lemma_pending check skolems bound defs inputs contains (IT.put table next fact)
          (next + 1) pending unmet rest final count obligations
      else
        match Z3.Proof.Index.opt_map_tail (IT.find table) entry.P.premise_ids with
        | None -> ()
        | Some premises ->
          let obligation = {
            P.obligation_index = next; obligation_rule = entry.P.rule;
            obligation_conclusion = fact.U.conclusion;
            obligation_premises = U.premise_judgments premises;
            obligation_source = entry.P.formula; obligation_count = local;
          } in
          lemma_pending check skolems bound defs inputs contains (IT.put table next fact)
            (next + 1) (pending + local) (obligation :: unmet) rest final count obligations

let rec lemma_checked (good:U.checked_fact -> prop) (check:Replay.entry_checker)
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
          (decreases entries) =
  match entries with
  | [] -> ()
  | entry :: rest ->
    match check skolems true bound defs inputs contains table entry with
    | None -> ()
    | Some (fact, local) ->
      if local = 0 then (
        F.lemma_put good table next fact;
        lemma_checked good check skolems bound defs inputs contains (IT.put table next fact)
          (next + 1) unmet rest final obligations)
      else
        match Z3.Proof.Index.opt_map_tail (IT.find table) entry.P.premise_ids with
        | None -> ()
        | Some premises ->
          let obligation = {
            P.obligation_index = next; obligation_rule = entry.P.rule;
            obligation_conclusion = fact.U.conclusion;
            obligation_premises = U.premise_judgments premises;
            obligation_source = entry.P.formula; obligation_count = local;
          } in
          lemma_pending check skolems bound defs inputs contains (IT.put table next fact)
            (next + 1) local (obligation :: unmet) rest final 0 obligations
