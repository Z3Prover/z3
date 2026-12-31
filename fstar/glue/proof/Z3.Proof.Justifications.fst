module Z3.Proof.Justifications

open Z3.Ast.Syntax
open Z3.Proof.Semantics
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* Structural recognizers, keyed by `decl_name` (same style as         *)
(* `glue/proof/Z3.Proof.Semantics.fst`'s `is_not`)                                     *)
(* ----------------------------------------------------------------- *)

let lemma_is_complement_core_sound (v:expr -> bool) (n1 n2:expr)
  : Lemma (requires is_complement_core n1 n2)
          (ensures blit_eval v n1 = (not (blit_eval v n2)))
  = ()

let lemma_is_complement_sound (v:expr -> bool) (n1 n2:expr)
  : Lemma (requires is_complement n1 n2)
          (ensures blit_eval v n1 = (not (blit_eval v n2)))
  = if is_complement_core n1 n2 then lemma_is_complement_core_sound v n1 n2
    else lemma_is_complement_core_sound v n2 n1

(* ----------------------------------------------------------------- *)
(* `PR_UNIT_RESOLUTION`                                                 *)
(* ----------------------------------------------------------------- *)

(* `ast_manager::mk_unit_resolution`'s main-branch inner loop
   (ast.cpp:3063-3090): keep a literal of the clause iff no supplied
   antecedent fact is its complement. The real code additionally
   deduplicates repeated clause literals via an `ast_mark`; that is a
   pure allocation/representation optimization with no semantic
   effect on `bclause_eval` (`l || l == l`), so it is not modeled
   here -- see PROOF_JUSTIFICATIONS_REPORT.md. *)
let rec lemma_has_complement_sound (v:expr -> bool) (l:expr) (negs:list expr)
  : Lemma (requires has_complement l negs /\ (forall n. List.Tot.memP n negs ==> blit_eval v n))
          (ensures ~(blit_eval v l))
          (decreases negs)
  = match negs with
    | [] -> ()
    | n :: negs' ->
      if is_complement l n then lemma_is_complement_sound v l n
      else lemma_has_complement_sound v l negs'

let rec lemma_resolve_residual_sound (v:expr -> bool) (lits negs:list expr)
  : Lemma (requires bclause_eval v lits /\ (forall n. List.Tot.memP n negs ==> blit_eval v n))
          (ensures bclause_eval v (resolve_residual lits negs))
          (decreases lits)
  = match lits with
    | [] -> ()
    | l :: lits' ->
      if has_complement l negs then begin
        (* `l` must be false: some `n` in `negs` is `l`'s complement
           and holds, so by `lemma_has_complement_sound`, `l` is
           false; since `bclause_eval v lits` and `l` is false, the
           tail `lits'` must hold, feeding the induction hypothesis. *)
        lemma_has_complement_sound v l negs;
        lemma_resolve_residual_sound v lits' negs
      end else begin
        (* `l` is kept in the residual: either `l` itself already
           holds (the residual clause holds via its first disjunct,
           no induction needed), or `l` is false, in which case
           `bclause_eval v lits` forces `lits'` to hold and the
           induction hypothesis applies. *)
        if blit_eval v l then ()
        else lemma_resolve_residual_sound v lits' negs
      end

(* The degenerate two-premise branch (ast.cpp:3049-3055,
   `!found_complement && !is_or(f1) && num_proofs == 2`): treating a
   non-clause fact `f1` as the singleton clause `[f1]` recovers this
   same lemma at `lits = [f1]`, `negs = [f2]`, with residual `[]`
   (i.e. `false`) exactly when `is_complement f1 f2` -- no separate
   proof is needed. *)
let lemma_unit_resolution_singleton_sound (v:expr -> bool) (f1 f2:expr)
  : Lemma (requires is_complement f1 f2 /\ blit_eval v f1 /\ blit_eval v f2)
          (ensures False)
  = lemma_is_complement_sound v f1 f2

(* ----------------------------------------------------------------- *)
(* `PR_MODUS_PONENS` / `PR_MODUS_PONENS_OEQ`                            *)
(* ----------------------------------------------------------------- *)

(* `ast_manager::mk_modus_ponens`'s three accepted shapes for `f2`
   (ast.cpp:2756-2768: `is_implies(f2) || is_eq(f2) || is_oeq(f2)`,
   with `get_arg(0) == f1`), matched one case per lemma for direct
   correspondence with `blit_eval`'s own three cases, and stated
   generically over any `f2` recognized by `is_implies`/`is_eq_e`/
   `is_oeq_e` -- the form actually usable at `mk_modus_ponens`'s call
   sites. Each is sound under any atom valuation -- modus ponens is
   valid for implication, and for `=`/`~` (treated identically, as
   iff) it is simply "if `a` and `a <=> b` hold, then `b` holds". *)
let lemma_mp_implies_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_implies f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)
  = ()

let lemma_mp_eq_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_eq_e f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)
  = ()

let lemma_mp_oeq_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_oeq_e f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)
  = ()

(* `mk_modus_ponens`'s reflexivity short-circuit (ast.cpp:2764-2765,
   `is_reflexivity(p2)`): when `f2` is literally `t1 = t1` (or
   `t1 ~ t1`), the real code returns `p1` unchanged instead of
   wrapping in `PR_MODUS_PONENS` -- sound because `t2 = t1 = f1`
   already, so "deriving `t2`" is a no-op, matching `blit_eval`'s own
   `f1 = t1`-implies-`t2 = f1`-implies-`blit_eval v t2`-already-holds
   reasoning (`lemma_mp_eq_sound` applied at `t1 = t2`). *)
let lemma_mp_reflexivity_shortcut (v:expr -> bool) (f1 t:expr)
  : Lemma (requires f1 = t /\ blit_eval v f1)
          (ensures blit_eval v t)
  = ()

(* ----------------------------------------------------------------- *)
(* `PR_AND_ELIM` / `PR_NOT_OR_ELIM`                                     *)
(* ----------------------------------------------------------------- *)

(* Unlike `PR_TH_LEMMA`/`PR_DEF_AXIOM`/`PR_QUANT_INST` (trusted leaves
   with no checked semantic content -- `check1_basic` accepts any
   well-typed fact), `PR_AND_ELIM` (proof_checker.cpp:386-396) and
   `PR_NOT_OR_ELIM` (proof_checker.cpp:397-412) have real, checked
   acceptance conditions: a structural membership test. Both are used
   by clausification/CNF-conversion code (`nnf.cpp`,
   `asserted_formulas.cpp`) and are genuine propositional inference
   rules, so -- like `PR_MODUS_PONENS`/`PR_UNIT_RESOLUTION` above --
   they are proved fully semantically sound here, reusing the same
   `blit_eval` two-valued model (now extended with `and`, via
   `band_eval`). *)

(* `check1_basic`'s `PR_AND_ELIM` case: `p1` proves `(and t1 .. tn)`;
   `p` may conclude any `fact` that is literally one of the `ti`
   (`for (expr* t : terms) if (t == fact) return true;`). Semantically:
   a conjunction holding means every conjunct holds. *)
let rec lemma_band_eval_mem_sound (v:expr -> bool) (lits:list expr) (fact:expr)
  : Lemma (requires band_eval v lits /\ List.Tot.memP fact lits)
          (ensures blit_eval v fact)
          (decreases lits)
  = match lits with
    | [] -> ()
    | l :: lits' -> if l = fact then () else lemma_band_eval_mem_sound v lits' fact

let lemma_and_elim_sound (v:expr -> bool) (terms:list expr) (fact:expr)
  : Lemma (requires band_eval v terms /\ List.Tot.memP fact terms)
          (ensures blit_eval v fact)
  = lemma_band_eval_mem_sound v terms fact

(* `check1_basic`'s `PR_NOT_OR_ELIM` case: `p1` proves
   `(not (or t1 .. tn))`; `p` may conclude any `fact` such that
   `match_negated(ti, fact)` holds for some `ti` -- exactly this
   file's `is_complement` (both check "one side is the structural
   negation of the other"). Semantically: `not (or t1 .. tn)` holding
   means every `ti` is false, so `ti`'s complement (`fact`) is true,
   by `lemma_is_complement_sound`. *)
let rec lemma_bclause_eval_false_mem_sound (v:expr -> bool) (lits:list expr) (t:expr)
  : Lemma (requires ~(bclause_eval v lits) /\ List.Tot.memP t lits)
          (ensures ~(blit_eval v t))
          (decreases lits)
  = match lits with
    | [] -> ()
    | l :: lits' -> if l = t then () else lemma_bclause_eval_false_mem_sound v lits' t

let lemma_not_or_elim_sound (v:expr -> bool) (terms:list expr) (fact:expr)
  : Lemma (requires ~(bclause_eval v terms) /\
                    (exists (t:expr). List.Tot.memP t terms /\ is_complement t fact))
          (ensures blit_eval v fact)
  = Classical.exists_elim (blit_eval v fact)
      #expr
      #(fun t -> List.Tot.memP t terms /\ is_complement t fact)
      ()
      (fun t ->
        lemma_bclause_eval_false_mem_sound v terms t;
        lemma_is_complement_sound v t fact)
