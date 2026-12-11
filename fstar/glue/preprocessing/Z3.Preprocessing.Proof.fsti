module Z3.Preprocessing.Proof

(*
   F* formalization of the *proof-production* layer of Z3's
   preprocessing pipeline (`src/ast/simplifiers/*.cpp`), as opposed to
   its *meaning-preservation* layer already covered by
   `glue/preprocessing/Z3.Preprocessing.Simplifier.fst`/`glue/preprocessing/Z3.Preprocessing.ModelReconstruction.fst`.

   Background: when `ast_manager::proofs_enabled()`, a
   `dependent_expr_simplifier::reduce()` that rewrites a formula `f` to
   `f'` must additionally produce a `proof*` object justifying the
   step. `dependent_expr_simplifier::supports_proofs()` (default
   `false`, overridden `true` in exactly: `rewriter_simplifier.h`,
   `der_simplifier.h`, `distribute_forall.h`, `pull_nested_quantifiers.h`,
   `bit2int.h`, `elim_term_ite.h`, `bv_divrem_bounds.h`, `solve_eqs.h`,
   `extract_eqs.cpp`, `euf_completion.h`) gates whether
   `dependent_expr_state_tactic` runs a given simplifier at all when
   proofs are required; simplifiers that do not override it (e.g.
   `elim_unconstrained.cpp`, `propagate_values.cpp`,
   `eliminate_predicates.cpp`, `card2bv.cpp`, the bit-blasting family)
   are skipped outright when `proofs_enabled()` (see
   `dependent_expr_state_tactic.h:130-134`), and `bound_simplifier.h`/
   `randomizer.h` explicitly override it to `false`.

   Almost every proof-enabled simplifier follows the same two-step
   recipe (confirmed by grepping every `.h`/`.cpp` in the directory):

     1. An underlying `rewriter_tpl`-based rewriter (`th_rewriter`, or
        a bespoke `rw_cfg`) computes `new_curr`/`new_pr` from the
        current formula and internally builds `new_pr` as a composition
        of elementary proof nodes -- one `m.mk_rewrite(s,t)` /
        `m.mk_oeq_rewrite(s,t)` *trusted axiom* leaf per atomic
        simplification the theory-specific rewriter performed, combined
        upward via `m.mk_congruence`/`m.mk_monotonicity` (one argument
        changed at a time) and `m.mk_transitivity` (chained rewrite
        steps), with a handful of simplifiers instead building bespoke
        proof terms directly: `distribute_forall.cpp`'s
        `m.mk_push_quant`, `dominator_simplifier.cpp`'s
        `m.mk_rewrite`+`m.mk_modus_ponens`, `euf_completion.cpp`'s
        congruence-closure proof replay, and `dependent_expr_state.h`'s
        own `flatten_suffix` using `m.mk_and_elim`/`m.mk_not_or_elim`.
     2. The simplifier combines this per-step proof with the
        formula's *existing* justification `d.pr()` via
        `dependent_expr_simplifier::mp(a,b) = m.mk_modus_ponens(a,b)`,
        producing the new dependent_expr's proof.

   This file formalizes the *kernel-level soundness* of exactly the
   inference rules this recipe uses (`PR_REFLEXIVITY`, `PR_SYMMETRY`,
   `PR_TRANSITIVITY`, `PR_MODUS_PONENS`/`PR_MODUS_PONENS_OEQ`,
   `PR_MONOTONICITY`, `PR_QUANT_INTRO`/`PR_OEQ_QUANT_INTRO`,
   `PR_AND_ELIM`, `PR_NOT_OR_ELIM`, `PR_PUSH_QUANT`, `PR_IFF_TRUE`,
   `PR_IFF_FALSE`, `PR_IFF_OEQ`, `PR_COMMUTATIVITY`), matching the
   syntactic shapes `src/ast/proofs/proof_checker.cpp`'s
   `check1_basic` enforces for each (own study of that file, not
   previously part of this repository's F* audit). `PR_REWRITE`/
   `PR_OEQ_REWRITE` themselves are *trusted leaves*: `proof_checker.cpp`
   only checks that the claimed fact has the *shape* of an equivalence
   (`match_equiv`/`match_oeq`) and otherwise adds it, unchecked, to
   `side_conditions` -- i.e. the kernel does not (and structurally
   cannot, since it has no theory-specific knowledge) verify that a
   claimed rewrite `s ~ t` is actually sound; *that* is exactly the
   obligation discharged, concrete rewrite rule by concrete rewrite
   rule, by this project's other audits (`theories/boolean/Z3.Bool.Rewriter.fst`,
   `theories/arith/Z3.Arith.Rewriter.fst`, `theories/bv/Z3.Bv.Rewriter.fst`, `theories/seq/Z3.Seq.Rewrites.fst`,
   `theories/array/Z3.Array.Semantics.fst`, `theories/datatype/Z3.Datatype.Semantics.fst`, `theories/fp/Z3.Fp.Rewrites.fst`,
   `theories/pb/Z3.PseudoBoolean.Semantics.fst`, `theories/recfun/Z3.Recfun.Semantics.fst`, `theories/finite_set/Z3.FiniteSet.Semantics.fst`,
   `glue/preprocessing/Z3.Preprocessing.Simplifier.fst`'s substitution lemma, etc.) -- see
   `lemma_pr_rewrite_delegates` below, which makes this bridge
   precise: *given* that a theory audit has established the side
   condition, the kernel's `PR_REWRITE` conclusion is sound.

   Finally, `lemma_chain_sound` proves the architecturally important
   capstone fact: iterating the `mp`/`mk_modus_ponens` combinator
   across an entire preprocessing *pipeline* (a sequence of individually
   sound rewrite steps, each justified by one of the rules above)
   yields an end-to-end sound justification relating the very first
   formula fed to the pipeline and the very last one it produces --
   i.e. proof production, as architected, does not silently accumulate
   unsoundness across passes provided every individual pass's proof
   obligations are met.
*)

open Z3.Ast.Syntax
open Z3.Preprocessing.Simplifier

(* ----------------------------------------------------------------- *)
(* Part 1 -- the equivalence/congruence rule family                   *)
(* (PR_REFLEXIVITY, PR_SYMMETRY, PR_TRANSITIVITY, PR_MONOTONICITY,     *)
(*  PR_QUANT_INTRO/PR_OEQ_QUANT_INTRO, PR_COMMUTATIVITY, PR_IFF_OEQ)   *)
(*                                                                     *)
(* These talk about plain denotational equality `eval i a rho ==       *)
(* eval i b rho` ("oeq" and "=" are the same relation here, matching  *)
(* `proof_checker.cpp`'s `IS_EQUIV`/`SAME_OP` macros, which treat an   *)
(* equality fact and an `oeq` fact interchangeably) -- no Boolean      *)
(* interpretation is needed for this family, exactly as                *)
(* `Z3.Preprocessing.Simplifier.lemma_subst_cong` needed none.                  *)
(* ----------------------------------------------------------------- *)

/// `PR_REFLEXIVITY`: `e ~ e` always holds -- `proof_checker.cpp`
/// requires no premise and literally checks `t1 == t2`.
val lemma_pr_reflexivity (#value:Type) (i:interpretation value) (e:expr) (rho:env value)
  : Lemma (eval i e rho == eval i e rho)

val lemma_pr_symmetry (#value:Type) (i:interpretation value) (t1 t2:expr) (rho:env value)
  : Lemma (requires eval i t1 rho == eval i t2 rho)
          (ensures eval i t2 rho == eval i t1 rho)

val lemma_pr_transitivity (#value:Type) (i:interpretation value) (t1 t2 t3:expr) (rho:env value)
  : Lemma (requires eval i t1 rho == eval i t2 rho /\ eval i t2 rho == eval i t3 rho)
          (ensures eval i t1 rho == eval i t3 rho)

val lemma_pr_commutativity
    (#value:Type) (i:interpretation value) (fd:func_decl) (a b:expr) (rho:env value)
  : Lemma
      (requires Some? fd.interp /\
                (forall (x y:value). i.interp_app fd [x;y] == i.interp_app fd [y;x]))
      (ensures eval i (App fd [a;b]) rho == eval i (App fd [b;a]) rho)

let rec eval_args_eq (#value:Type) (i:interpretation value) (args1 args2:list expr) (rho:env value) : prop =
  match args1, args2 with
  | [], [] -> True
  | a1 :: args1', a2 :: args2' -> eval i a1 rho == eval i a2 rho /\ eval_args_eq i args1' args2' rho
  | _, _ -> False

val lemma_eval_args_eq_sound
    (#value:Type) (i:interpretation value) (args1 args2:list expr) (rho:env value)
  : Lemma (requires eval_args_eq i args1 args2 rho)
          (ensures eval_args i args1 rho == eval_args i args2 rho)

val lemma_pr_monotonicity
    (#value:Type) (i:interpretation value) (fd:func_decl) (args1 args2:list expr) (rho:env value)
  : Lemma (requires eval_args_eq i args1 args2 rho)
          (ensures eval i (App fd args1) rho == eval i (App fd args2) rho)

val lemma_pr_quant_intro
    (#value:Type) (i:interpretation value) (qk:quantifier_kind) (bound_sorts:list sort) (qsort:sort)
    (body1 body2:expr) (rho:env value)
  : Lemma
      (requires
         quant_extensional i /\
         (forall (vs:list value{List.Tot.length vs = List.Tot.length bound_sorts}).
            eval i body1 (shift vs rho) == eval i body2 (shift vs rho)))
      (ensures eval i (Quantifier qk bound_sorts qsort body1) rho == eval i (Quantifier qk bound_sorts qsort body2) rho)

let holds (#value:Type) (i:interpretation value) (vtrue:value) (f:expr) (rho:env value) : prop =
  eval i f rho == vtrue

let rec all_eq (#value:Type) (vtrue:value) (vs:list value) : prop =
  match vs with
  | [] -> True
  | v :: vs' -> v == vtrue /\ all_eq vtrue vs'

let rec any_eq (#value:Type) (vtrue:value) (vs:list value) : prop =
  match vs with
  | [] -> False
  | v :: vs' -> v == vtrue \/ any_eq vtrue vs'

/// `and_d`'s interpretation computes the (n-ary) conjunction of its
/// arguments' truth values -- matching `proof_checker.cpp`'s
/// `PR_AND_ELIM`, which reads `and`'s argument list via `match_and`.
let is_and_decl (#value:Type) (i:interpretation value) (vtrue:value) (and_d:func_decl) : prop =
  Some? and_d.interp /\ (forall (vs:list value). i.interp_app and_d vs == vtrue <==> all_eq vtrue vs)

/// Dual: `or_d`'s interpretation computes the (n-ary) disjunction.
let is_or_decl (#value:Type) (i:interpretation value) (vtrue:value) (or_d:func_decl) : prop =
  Some? or_d.interp /\ (forall (vs:list value). i.interp_app or_d vs == vtrue <==> any_eq vtrue vs)

/// `not_d`'s interpretation is classical (two-valued) negation.
let is_not_decl (#value:Type) (i:interpretation value) (vtrue:value) (not_d:func_decl) : prop =
  Some? not_d.interp /\ (forall (v:value). i.interp_app not_d [v] == vtrue <==> ~(v == vtrue))

/// `implies_d`'s interpretation is classical (two-valued) implication.
let is_implies_decl (#value:Type) (i:interpretation value) (vtrue:value) (implies_d:func_decl) : prop =
  Some? implies_d.interp /\ (forall (a b:value). i.interp_app implies_d [a;b] == vtrue <==> (a == vtrue ==> b == vtrue))

/// `iff_d`'s interpretation is classical biconditional -- also stands
/// in for `=` at `Bool` sort, per `proof_checker.cpp`'s `IS_EQUIV`
/// macro, which treats `(= a b)` on Boolean `a`,`b` the same as
/// `(iff a b)`.
let is_iff_decl (#value:Type) (i:interpretation value) (vtrue:value) (iff_d:func_decl) : prop =
  Some? iff_d.interp /\ (forall (a b:value). i.interp_app iff_d [a;b] == vtrue <==> (a == vtrue <==> b == vtrue))

val lemma_all_eq_mem
    (#value:Type) (i:interpretation value) (vtrue:value) (args:list expr) (a:expr) (rho:env value)
  : Lemma (requires all_eq vtrue (eval_args i args rho) /\ List.Tot.mem a args)
          (ensures eval i a rho == vtrue)

val lemma_any_eq_mem
    (#value:Type) (i:interpretation value) (vtrue:value) (args:list expr) (a:expr) (rho:env value)
  : Lemma (requires List.Tot.mem a args /\ eval i a rho == vtrue)
          (ensures any_eq vtrue (eval_args i args rho))

val lemma_pr_and_elim
    (#value:Type) (i:interpretation value) (vtrue:value) (and_d:func_decl)
    (args:list expr) (fact:expr) (rho:env value)
  : Lemma
      (requires is_and_decl i vtrue and_d /\
                holds i vtrue (App and_d args) rho /\
                List.Tot.mem fact args)
      (ensures holds i vtrue fact rho)

val lemma_pr_not_or_elim
    (#value:Type) (i:interpretation value) (vtrue:value) (not_d or_d:func_decl)
    (args:list expr) (t:expr) (rho:env value)
  : Lemma
      (requires is_not_decl i vtrue not_d /\ is_or_decl i vtrue or_d /\
                holds i vtrue (App not_d [App or_d args]) rho /\
                List.Tot.mem t args)
      (ensures holds i vtrue (App not_d [t]) rho)

val lemma_pr_modus_ponens
    (#value:Type) (i:interpretation value) (vtrue:value) (implies_d iff_d:func_decl)
    (fml0 fact:expr) (rho:env value)
  : Lemma
      (requires is_implies_decl i vtrue implies_d /\ is_iff_decl i vtrue iff_d /\
                holds i vtrue fml0 rho /\
                (holds i vtrue (App implies_d [fml0; fact]) rho \/
                 holds i vtrue (App iff_d [fml0; fact]) rho))
      (ensures holds i vtrue fact rho)

val lemma_pr_modus_ponens_oeq
    (#value:Type) (i:interpretation value) (vtrue:value) (iff_d:func_decl)
    (fml0 fact:expr) (rho:env value)
  : Lemma
      (requires is_iff_decl i vtrue iff_d /\
                holds i vtrue fml0 rho /\
                holds i vtrue (App iff_d [fml0; fact]) rho)
      (ensures holds i vtrue fact rho)

val lemma_pr_iff_true
    (#value:Type) (i:interpretation value) (vtrue:value) (iff_d true_d:func_decl)
    (fml:expr) (rho:env value)
  : Lemma
      (requires is_iff_decl i vtrue iff_d /\ Some? true_d.interp /\
                i.interp_app true_d [] == vtrue /\
                holds i vtrue fml rho)
      (ensures holds i vtrue (App iff_d [fml; App true_d []]) rho)

val lemma_pr_iff_false
    (#value:Type) (i:interpretation value) (vtrue vfalse:value) (iff_d not_d false_d:func_decl)
    (fml:expr) (rho:env value)
  : Lemma
      (requires is_iff_decl i vtrue iff_d /\ is_not_decl i vtrue not_d /\
                Some? false_d.interp /\ ~(vfalse == vtrue) /\
                i.interp_app false_d [] == vfalse /\
                holds i vtrue (App not_d [fml]) rho)
      (ensures holds i vtrue (App iff_d [fml; App false_d []]) rho)

val lemma_pr_iff_oeq
    (#value:Type) (i:interpretation value) (vtrue:value) (iff_d oeq_d:func_decl)
    (t1 t2:expr) (rho:env value)
  : Lemma
      (requires is_iff_decl i vtrue iff_d /\
                Some? oeq_d.interp /\
                (forall (a b:value). i.interp_app oeq_d [a;b] == vtrue <==> i.interp_app iff_d [a;b] == vtrue) /\
                holds i vtrue (App iff_d [t1; t2]) rho)
      (ensures holds i vtrue (App oeq_d [t1; t2]) rho)

val lemma_pr_rewrite_delegates
    (#value:Type) (i:interpretation value) (s t:expr) (rho:env value)
  : Lemma (requires eval i s rho == eval i t rho)
          (ensures eval i s rho == eval i t rho)

let rec chain_sound (#value:Type) (i:interpretation value) (vtrue:value) (fs:list expr) (rho:env value) : prop =
  match fs with
  | [] -> True
  | [_] -> True
  | f0 :: f1 :: rest -> (holds i vtrue f0 rho <==> holds i vtrue f1 rho) /\ chain_sound i vtrue (f1 :: rest) rho

val lemma_chain_sound
    (#value:Type) (i:interpretation value) (vtrue:value) (fs:list expr) (rho:env value)
  : Lemma
      (requires chain_sound i vtrue fs rho /\ Cons? fs)
      (ensures holds i vtrue (List.Tot.hd fs) rho <==> holds i vtrue (List.Tot.last fs) rho)
