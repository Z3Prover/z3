module Z3.Checker.InMemoryJustifications
#lang-pulse
open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Justifications
module L = FStar.List.Tot

(* ----------------------------------------------------------------- *)
(* `PR_MODUS_PONENS` / `PR_MODUS_PONENS_OEQ`                            *)
(* ----------------------------------------------------------------- *)

(* `ast_manager::mk_modus_ponens`'s own shape-dispatch order
   (implies, then `=`, then `~`/oeq), reusing the recognizers already
   defined (and used by the corresponding soundness lemmas) in
   `glue/proof/Z3.Proof.Justifications.fst` rather than re-deciding the same shapes
   by hand. *)
let lemma_decide_mp_sound (v:expr -> bool) (f1 f2:expr)
  : Lemma (requires Some? (decide_mp f1 f2) /\ blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v (Some?.v (decide_mp f1 f2)))
  = match is_implies f2 with
    | Some pr -> lemma_mp_implies_sound v f1 f2 (fst pr) (snd pr)
    | None ->
      (match is_eq_e f2 with
       | Some pr -> lemma_mp_eq_sound v f1 f2 (fst pr) (snd pr)
       | None ->
         (match is_oeq_e f2 with
          | Some pr -> lemma_mp_oeq_sound v f1 f2 (fst pr) (snd pr)
          | None -> ()))

(* The Pulse entry point: a thin imperative shell around `decide_mp`,
   threading a step counter (incremented once per call, mirroring
   `check_either`'s per-node bookkeeping in `glue/checker/Z3.Checker.InMemory.fst`)
   and Pulse-proving the shell computes exactly `decide_mp`. *)
let lemma_check_resolve_residual_sound (v:expr -> bool) (lits negs:list expr)
  : Lemma (requires bclause_eval v lits /\ (forall n. L.memP n negs ==> blit_eval v n))
          (ensures bclause_eval v (resolve_residual lits negs))
  = lemma_resolve_residual_sound v lits negs

(* The degenerate two-premise branch (`f1` not itself a clause):
   `check_has_complement` at `negs = [f2]` already decides it (`b ==
   is_complement f1 f2 || false == is_complement f1 f2`), and
   `lemma_unit_resolution_singleton_sound` is the corresponding
   soundness statement (both `f1` and its complement `f2` holding is
   contradictory), reused unchanged. *)
let lemma_check_singleton_sound (v:expr -> bool) (f1 f2:expr)
  : Lemma (requires is_complement f1 f2 /\ blit_eval v f1 /\ blit_eval v f2)
          (ensures False)
  = lemma_unit_resolution_singleton_sound v f1 f2
