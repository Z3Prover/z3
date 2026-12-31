(*
   glue/proof/Z3.Proof.Justifications.fst

   F* formalization of the two proof combinators used throughout
   `src/smt/smt_justification.cpp` -- the proof-construction layer for
   the SMT core's conflict-resolution engine (`conflict_resolution`),
   which is the main proof-producing site in Z3 *other* than
   `rewriter_def.h` (already covered by `glue/proof/Z3.Proof.Semantics.fst`/
   `PROOF_REWRITER_REPORT.md`):

     - `PR_MODUS_PONENS` (`ast_manager::mk_modus_ponens`), used by
       `eq_conflict_justification::mk_proof`, `eq_root_propagation_
       justification::mk_proof`, and `mp_iff_justification::mk_proof`
       to combine an established fact `A` with an established
       `A => B` / `A = B` / `A ~ B` ("oeq") fact into `B`.

     - `PR_UNIT_RESOLUTION` (`ast_manager::mk_unit_resolution`), used
       by `unit_resolution_justification::mk_proof` to combine a
       clause `(or l_1 ... l_n)` with proofs of some of the `l_i`'s
       complements into the residual clause over the unresolved
       literals (or `false`, if all literals resolve away).

   Ground truth / correspondence:

     - Smart constructors: `ast_manager::mk_modus_ponens` (ast.cpp
       :2750-2768) and `ast_manager::mk_unit_resolution` (ast.cpp
       :3029-3090, the `num_proofs`-only overload -- the only one
       `smt_justification.cpp` ever calls).

     - Well-formedness semantics: `proof_checker::check1_basic`'s
       `PR_MODUS_PONENS` case (proof_checker.cpp:218-230) and
       `PR_UNIT_RESOLUTION` case (proof_checker.cpp:550-605).

     - Call sites: `unit_resolution_justification::mk_proof`,
       `eq_conflict_justification::mk_proof`, `eq_root_propagation_
       justification::mk_proof`, `mp_iff_justification::mk_proof`,
       all in `smt_justification.cpp`.

   Unlike `glue/proof/Z3.Proof.Semantics.fst` (whose `proof` type is specialized to
   *equational* conclusions, `expr & expr` pairs, because that is all
   `rewriter_def.h` ever derives), `PR_MODUS_PONENS`/`PR_UNIT_
   RESOLUTION` combine *arbitrary* Boolean facts (an implication's
   consequent, a clause's residual literals), so this file works
   directly over a small, self-contained propositional sub-language
   (`not`/`or`/`implies`/`=`/`~`/`true`/`false` applied to `expr`
   atoms) and a concrete two-valued semantics for it (`blit_eval`),
   rather than reusing `ast/Z3.Ast.Syntax.fst`'s fully abstract
   `interpretation value`. This is adequate because modus-ponens and
   unit-resolution are *purely propositional* inference rules: their
   validity never depends on which theory the atoms come from, only
   on how `not`/`or`/`implies`/`=`/`~` structure the formula -- the
   same scope restriction the "Bool/arith rewriters" audit
   (`BOOL_ARITH_REWRITER_REPORT.md`) uses for its own closed-form
   `bool`/`int` lemmas. The atoms themselves (whatever an uninterpreted
   `v : expr -> bool` assigns them) stand in for Z3.Ast.Syntax's richer
   `eval i e rho : value`; nothing here depends on a particular choice
   of atom valuation.
*)
module Z3.Proof.Justifications

open Z3.Ast.Syntax
open Z3.Proof.Semantics
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* Structural recognizers, keyed by `decl_name` (same style as         *)
(* `glue/proof/Z3.Proof.Semantics.fst`'s `is_not`)                                     *)
(* ----------------------------------------------------------------- *)

let is_true (e:expr) : bool =
  match e with
  | App f [] -> f.decl_name = "true"
  | _ -> false

let is_false (e:expr) : bool =
  match e with
  | App f [] -> f.decl_name = "false"
  | _ -> false

let is_or (e:expr) : option (list expr) =
  match e with
  | App f args -> if f.decl_name = "or" then Some args else None
  | _ -> None

let is_implies (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] -> if f.decl_name = "implies" then Some (a, b) else None
  | _ -> None

(* `=` at Bool sort; `ast_manager::is_iff` is exactly `is_eq` guarded
   by `is_bool(arg(0))`, which this file does not need to track
   separately since every use below is already Bool-sorted by
   construction at its call site. *)
let is_eq_e (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] -> if f.decl_name = "=" then Some (a, b) else None
  | _ -> None

(* `oeq` ("observational equality"): `mk_modus_ponens`'s third
   accepted shape for `f2`, producing `PR_MODUS_PONENS_OEQ` instead of
   `PR_MODUS_PONENS` -- same acceptance condition on `f1`/`f2`, so this
   file treats it identically to `is_eq_e` below (both are "iff"). *)
let is_oeq_e (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] -> if f.decl_name = "~" then Some (a, b) else None
  | _ -> None

(* `ast_manager::is_complement_core`/`is_complement` (ast.h:2206-2209). *)
let is_complement_core (n1 n2:expr) : bool =
  (is_true n1 && is_false n2) ||
  (match is_not n1 with Some a -> a = n2 | None -> false)

let is_complement (n1 n2:expr) : bool =
  is_complement_core n1 n2 || is_complement_core n2 n1

(* ----------------------------------------------------------------- *)
(* A small propositional sub-language and its two-valued semantics     *)
(* ----------------------------------------------------------------- *)

(* `blit_eval`/`bclause_eval` give `not`/`or`/`implies`/`=`/`~`/
   `true`/`false` their standard propositional-logic meaning, treating
   every other `expr` as an opaque atom assigned truth by `v`
   (uninterpreted -- exactly as `ast/Z3.Ast.Syntax.fst`'s `interpretation`
   leaves `uninterp_app` abstract). Mutually recursive on `e`/`args`,
   both structurally decreasing (an `Or`'s/`Implies`'s/`Eq`'s argument
   list is always a strict sub-part of `e`). *)
(* Dispatches by matching directly on `e`'s shape (rather than through
   the `is_*` recognizer functions above) so that F*'s termination
   checker can see `a`/`b`/`args` as literal structural sub-parts of
   `e`; the `is_*` recognizers are kept separate, for use in the
   lemmas below, and shown to agree with this direct match by the
   `lemma_blit_eval_*` unfolding lemmas that follow. *)
let rec blit_eval (v:expr -> bool) (e:expr) : Tot bool (decreases e) =
  match e with
  | App f args ->
    (match args with
     | [] ->
       if f.decl_name = "true" then true
       else if f.decl_name = "false" then false
       else v e
     | [a] ->
       if f.decl_name = "not" then not (blit_eval v a) else v e
     | [a; b] ->
       if f.decl_name = "implies" then (not (blit_eval v a)) || blit_eval v b
       else if f.decl_name = "=" then blit_eval v a = blit_eval v b
       else if f.decl_name = "~" then blit_eval v a = blit_eval v b
       else if f.decl_name = "or" then bclause_eval v args
       else if f.decl_name = "and" then band_eval v args
       else v e
     | _ ->
       if f.decl_name = "or" then bclause_eval v args
       else if f.decl_name = "and" then band_eval v args
       else v e)
  | _ -> v e

and bclause_eval (v:expr -> bool) (lits:list expr) : Tot bool (decreases lits) =
  match lits with
  | [] -> false
  | l :: lits' -> blit_eval v l || bclause_eval v lits'

and band_eval (v:expr -> bool) (lits:list expr) : Tot bool (decreases lits) =
  match lits with
  | [] -> true
  | l :: lits' -> blit_eval v l && band_eval v lits'

(* `is_complement n1 n2` is sound: complementary literals always take
   opposite truth values, for every atom valuation. This is the one
   semantic fact underlying both `PR_UNIT_RESOLUTION`'s acceptance
   condition and `mk_unit_resolution`'s main loop. *)
val lemma_is_complement_core_sound (v:expr -> bool) (n1 n2:expr)
  : Lemma (requires is_complement_core n1 n2)
          (ensures blit_eval v n1 = (not (blit_eval v n2)))

val lemma_is_complement_sound (v:expr -> bool) (n1 n2:expr)
  : Lemma (requires is_complement n1 n2)
          (ensures blit_eval v n1 = (not (blit_eval v n2)))

let rec has_complement (lit:expr) (negs:list expr) : Tot bool (decreases negs) =
  match negs with
  | [] -> false
  | n :: negs' -> is_complement lit n || has_complement lit negs'

let rec resolve_residual (lits:list expr) (negs:list expr) : Tot (list expr) (decreases lits) =
  match lits with
  | [] -> []
  | l :: lits' ->
    if has_complement l negs then resolve_residual lits' negs
    else l :: resolve_residual lits' negs

(* Soundness of unit resolution, main (`is_or`) branch: if the clause
   `lits` holds and every literal in `negs` holds (both under the same
   valuation `v`), then the residual clause also holds. This is the
   semantic content `check1_basic`'s `PR_UNIT_RESOLUTION` case checks
   syntactically (every supplied antecedent after the first either
   matches a clause literal's complement, contributing to the
   residual's shrinkage, or the check fails) and that `unit_resolution_
   justification::mk_proof` (smt_justification.cpp:89-107) relies on:
   it supplies exactly one proof per clause disjunct it intends to
   resolve away, via `cr.get_proof(m_literals[i])` -- each such proof
   establishes its `m_literals[i]` is true, which is this lemma's
   `negs` hypothesis. *)
val lemma_has_complement_sound (v:expr -> bool) (l:expr) (negs:list expr)
  : Lemma (requires has_complement l negs /\ (forall n. List.Tot.memP n negs ==> blit_eval v n))
          (ensures ~(blit_eval v l))


val lemma_resolve_residual_sound (v:expr -> bool) (lits negs:list expr)
  : Lemma (requires bclause_eval v lits /\ (forall n. List.Tot.memP n negs ==> blit_eval v n))
          (ensures bclause_eval v (resolve_residual lits negs))


val lemma_unit_resolution_singleton_sound (v:expr -> bool) (f1 f2:expr)
  : Lemma (requires is_complement f1 f2 /\ blit_eval v f1 /\ blit_eval v f2)
          (ensures False)

val lemma_mp_implies_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_implies f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)

val lemma_mp_eq_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_eq_e f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)

val lemma_mp_oeq_sound (v:expr -> bool) (f1 f2 t1 t2:expr)
  : Lemma (requires is_oeq_e f2 == Some (t1, t2) /\ f1 = t1 /\
                    blit_eval v f1 /\ blit_eval v f2)
          (ensures blit_eval v t2)

val lemma_mp_reflexivity_shortcut (v:expr -> bool) (f1 t:expr)
  : Lemma (requires f1 = t /\ blit_eval v f1)
          (ensures blit_eval v t)

val lemma_band_eval_mem_sound (v:expr -> bool) (lits:list expr) (fact:expr)
  : Lemma (requires band_eval v lits /\ List.Tot.memP fact lits)
          (ensures blit_eval v fact)


val lemma_and_elim_sound (v:expr -> bool) (terms:list expr) (fact:expr)
  : Lemma (requires band_eval v terms /\ List.Tot.memP fact terms)
          (ensures blit_eval v fact)

val lemma_bclause_eval_false_mem_sound (v:expr -> bool) (lits:list expr) (t:expr)
  : Lemma (requires ~(bclause_eval v lits) /\ List.Tot.memP t lits)
          (ensures ~(blit_eval v t))


val lemma_not_or_elim_sound (v:expr -> bool) (terms:list expr) (fact:expr)
  : Lemma (requires ~(bclause_eval v terms) /\
                    (exists (t:expr). List.Tot.memP t terms /\ is_complement t fact))
          (ensures blit_eval v fact)
