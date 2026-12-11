module Z3.Preprocessing.Simplifier

(*
   F* formalization of the core semantic properties underlying two
   `src/ast/simplifiers/*.cpp` preprocessors, as the first pass of the
   "ast/simplifiers" audit stage.

   Scope decision for this first pass: `ast/simplifiers` contains 29
   files; most of their logic is *search/scheduling* machinery (which
   subterm to rewrite next, how to track dependencies for unsat cores,
   when to stop iterating) built on top of a small number of recurring
   *semantic* primitives. This pass formalizes those two recurring
   primitives directly, each exercised by one representative file, with
   later passes expected to extend coverage file-by-file:

     1. `distribute_forall.cpp`'s quantifier/connective distributivity
        law (`forall x. (F1 /\ ... /\ Fn)  <=>  (forall x.F1) /\ ... /\
        (forall x.Fn)`, and the dual for `exists`/`or`) -- a standard
        valid first-order law, stated and discharged directly using
        F*'s own `forall`/`exists` as the semantic quantifiers (which
        is a faithful, not merely suggestive, formalization: F*'s
        classical-logic `forall`/`exists` connectives obey exactly the
        Tarskian semantics this rewrite relies on).

     2. `propagate_values.cpp`'s (and, by the same argument,
        `solve_eqs.cpp`/`solve_context_eqs.cpp`/`extract_eqs.cpp`'s)
        core soundness primitive: substituting a *closed* sub-term `a`
        by another closed sub-term `b` throughout a formula preserves
        the formula's meaning, provided `a` and `b` denote the same
        value under every interpretation (`m_subst.insert(x, v, dep)`
        followed by rewriting every occurrence of `x` to `v`). This is
        proved as a generic congruence/Leibniz-substitution lemma over
        `Z3.Ast.Syntax`'s expression model, by structural induction on
        the host expression.
*)

open Z3.Ast.Syntax

(* ----------------------------------------------------------------- *)
(* distribute_forall.cpp                                               *)
(* ----------------------------------------------------------------- *)

/// `forall x. (F1 /\ F2) <=> (forall x. F1) /\ (forall x. F2)` --
/// `rw_cfg::reduce_quantifier`'s `is_forall` case for two conjuncts
/// (the general n-ary `flatten_and` case follows by repeated
/// application, see `lemma_forall_distributes_and_list` below). Proved
/// directly: this is a standard valid first-order law (distributivity
/// of a universal quantifier over conjunction), and F*'s own
/// `forall`/`exists` connectives have exactly the semantics this
/// relies on, so stating it with F*'s logical connectives *is* the
/// formalization, not merely an analogy to one.
let lemma_forall_distributes_and (#dom:Type) (p q:dom -> prop)
  : Lemma ((forall (x:dom). p x /\ q x) <==> (forall (x:dom). p x) /\ (forall (x:dom). q x))
  = ()

/// Dual: `exists x. (F1 \/ F2) <=> (exists x. F1) \/ (exists x. F2)` --
/// `rw_cfg::reduce_quantifier`'s `is_exists` case.
let lemma_exists_distributes_or (#dom:Type) (p q:dom -> prop)
  : Lemma ((exists (x:dom). p x \/ q x) <==> (exists (x:dom). p x) \/ (exists (x:dom). q x))
  = ()

/// The n-ary case the `.cpp` actually implements (`flatten_and` then
/// one `forall` per conjunct): `forall x. (F1/\.../\Fn) <=>
/// (forall x.F1) /\ ... /\ (forall x.Fn)`, modeling the conjunct list
/// as `ps : list (dom -> prop)` and folding both directions with the
/// same `/\`. `all_hold ps x` is "every conjunct holds at `x`";
/// `all_forall ps` is "every conjunct's own `forall` holds".
let rec lemma_forall_distributes_and_list (#dom:Type) (ps:list (dom -> prop))
  : Lemma (ensures (forall (x:dom). all_hold ps x) <==> all_forall ps)
  = match ps with
    | [] ->
      assert_norm (all_forall #dom [] == True);
      let aux (x:dom) : Lemma (all_hold #dom [] x == True) = assert_norm (all_hold #dom [] x == True) in
      FStar.Classical.forall_intro aux
    | p :: ps' ->
      lemma_forall_distributes_and_list ps';
      lemma_forall_distributes_and p (fun x -> all_hold ps' x);
      assert_norm (all_forall (p :: ps') == ((forall (x:dom). p x) /\ all_forall ps'));
      let aux (x:dom) : Lemma (all_hold (p :: ps') x == (p x /\ all_hold ps' x)) =
        assert_norm (all_hold (p :: ps') x == (p x /\ all_hold ps' x)) in
      FStar.Classical.forall_intro aux

/// Dual n-ary case for `exists`/`or` (`is_exists`/`flatten_or`).
let rec lemma_exists_distributes_or_list (#dom:Type) (ps:list (dom -> prop))
  : Lemma (ensures (exists (x:dom). any_holds ps x) <==> any_exists ps)
  = match ps with
    | [] ->
      assert_norm (any_exists #dom [] == False);
      let aux (x:dom) : Lemma (any_holds #dom [] x == False) = assert_norm (any_holds #dom [] x == False) in
      FStar.Classical.forall_intro aux
    | p :: ps' ->
      lemma_exists_distributes_or_list ps';
      lemma_exists_distributes_or p (fun x -> any_holds ps' x);
      assert_norm (any_exists (p :: ps') == ((exists (x:dom). p x) \/ any_exists ps'));
      let aux (x:dom) : Lemma (any_holds (p :: ps') x == (p x \/ any_holds ps' x)) =
        assert_norm (any_holds (p :: ps') x == (p x \/ any_holds ps' x)) in
      FStar.Classical.forall_intro aux

(* Not covered (deferred, documented in the report): the pattern-free
   precondition `!old_q->get_num_patterns() && !old_q->get_num_no_patterns()`
   is a performance/pattern-duplication-avoidance guard, not a
   soundness precondition -- the distributivity law above is valid
   with or without patterns present, since patterns are merely
   e-matching hints with no effect on a quantifier's denotation. This
   module's `dom -> prop` model has no notion of patterns at all,
   which is the right level of abstraction: patterns are outside the
   soundness-relevant semantics. *)

(* ----------------------------------------------------------------- *)
(* propagate_values.cpp (and, by the same lemma, solve_eqs.cpp /       *)
(* solve_context_eqs.cpp / extract_eqs.cpp's shared substitution core) *)
(* ----------------------------------------------------------------- *)

/// Substitute every syntactic occurrence of `old_` by `new_` in `e`.
/// Sound (see `lemma_subst_cong` below) whenever `old_`/`new_` are
/// *closed* (ground) terms that denote the same value under every
/// interpretation: substituting under a binder is then capture-free,
/// since a closed term's meaning cannot depend on which binders
/// enclose the occurrence being replaced. This matches
/// `propagate_values.cpp`'s actual usage: `m_subst.insert(x, v, dep)`
/// only ever registers substitutions for *shared* sub-expressions
/// (`x`, a Boolean atom or a variable found equal to a value `v`),
/// which are necessarily ground/ordinary terms at the point of
/// substitution, never a quantifier's bound variable itself.
