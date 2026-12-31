module Z3.Array.GiveUp

(* The shapes the classifier distinguishes for a parent application
   `p` of a lambda-array enode `n`, exactly as tested by the five
   (pre-fix: five; post-fix: six) `is_*`/`ctx.is_*` predicates at
   theory_array_full.cpp:1039. `Other` stands for any parent shape
   recognized by none of them (the case the classifier is designed to
   catch). *)
let lemma_new_narrows_old (s:shape)
  : Lemma (requires new_unsupported s) (ensures old_unsupported s)
  = ()

(* ----------------------------------------------------------------- *)
(* Theorem 2 (the bug, precisely located): the classifiers disagree    *)
(* *exactly* at Uninterp -- old flags it (give-up), new does not --     *)
(* and agree on every other shape. This is the formal counterpart of    *)
(* the PR's one-line, single-condition diff. *)
(* ----------------------------------------------------------------- *)
let lemma_differ_only_at_uninterp ()
  : Lemma (old_unsupported Uninterp /\ not (new_unsupported Uninterp))
  = ()

let lemma_agree_off_uninterp (s:shape)
  : Lemma (requires s <> Uninterp)
          (ensures old_unsupported s == new_unsupported s)
  = ()

(* Theorem 3 (no regression on genuinely unsafe shapes): `Other` --
   the catch-all for parent shapes the theory truly does not
   recognize -- is still flagged as unsupported by both classifiers,
   i.e. the fix does not quietly suppress give-up for shapes the
   theory has no specific handling for; only the one, specifically
   justified, Uninterp case is exempted. *)
let lemma_other_still_unsupported ()
  : Lemma (old_unsupported Other /\ new_unsupported Other)
  = ()

(* -----------------------------------------------------------------
   Semantic justification (informal; not mechanically checked here,
   analogous in status to this series' other "Honest limitation"
   notes, e.g. theories/fp/Z3.Fp.RoundingAudit.fst's closing remark):

   Every one of the five originally-recognized shapes
   (Default/Select/ArrayExt/BetaRedex/SupportedEq) is precisely a
   construct whose *correct* handling requires inspecting `n`'s lambda
   body itself -- `select`/`default` need to beta-reduce it to extract
   a value, `array_ext`/`SupportedEq` need it to instantiate the
   extensionality axiom's witness, and `BetaRedex` is the already-
   reduced result of exactly that process. If `p` is none of these,
   the theory has no established axiom-instantiation pathway for it,
   and must conservatively give up -- *unless* `p`'s own theory
   (here, uninterpreted-function congruence) does not need to inspect
   `n`'s internal structure at all. Congruence closure's only
   obligation for `g(n)` is: whenever some other enode `n'` is proved
   array-theory-equal to `n` (via whatever axiom instantiation the
   array theory performs elsewhere, triggered independently of this
   particular parent `p`), propagate `g(n) = g(n')`. This holds
   regardless of whether `n`/`n'` happen to be lambda-represented,
   store chains, or anything else -- congruence is parametric in the
   argument's *identity* (its equivalence class), not its
   *representation*. Hence an Uninterp parent can never be the
   reason a lambda's denotation goes unaccounted-for: whatever
   accounting is needed for `n` is driven by *other* occurrences (a
   `select`/`store`/`=`) elsewhere in the problem, which remain
   separately (and unconditionally) subject to the still-active
   Default/Select/ArrayExt/BetaRedex/SupportedEq checks. This is
   exactly why issue #11154's regressed benchmark is safe to accept:
   its lambda array is read via `select` elsewhere (triggering normal
   array-axiom handling there) and *also* passed to an uninterpreted
   function (which needs nothing more than congruence).
*)
