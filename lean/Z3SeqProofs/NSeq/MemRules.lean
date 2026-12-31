import Z3SeqProofs.NSeq.Monadic
import Z3SeqProofs.NSeq.NielsenSplit

/-!
# The rules of `mem_propagation::propagate`

`mem_propagation::propagate` (`seq_mem_facet.cpp`) runs these steps in
order on the memberships of a node. A step adds facts, removes them, or
ends the node with a conflict.

1. Two disequation rules, which run only when the eq facet is satisfied
   and the mem facet is structurally satisfied: disjoint letters
   (`seq-mem-disjoint-letter-length`; `WalkInv.disjoint_letter`,
   `LengthRules.lean`) and the exclusion of a literal
   (`seq-mem-exclude-literal`; here).
2. The letter conflict (`mem_facet::check_letter_conflict`):
   `WalkInv.letter_conflict` (`LetterCount.lean`).
3. The length loop: `mem_min_length` and `mem_max_length`
   (`seq-mem-min-length`, `seq-mem-max-length`; `LengthAbs.lean`), and
   `mem_length_set` (`seq-mem-length-set`; `LengthSet.lean`). The conflict
   of the solver facet that follows (`solver_facet_i::has_conflict`) is
   arithmetic.
4. The precheck (`smt.seq.regex_precheck`): `view_witness::check` on the
   registered views (`WalkInv.vw_conflict`).
5. The scan of the plain memberships; reach views are skipped
   (`str_mem::is_view`). It tries ground acceptance
   (`seq-mem-ground-accept`), the derivatives by a prefix of units, the
   nullable test of a word of units (`seq-mem-nullable`), and the dead test
   (`live_states::reachable_live` and `seq::is_dead`;
   `WalkInv.dead_conflict` in `MemSplit.lean`).
6. Witnesses: the monadic endgame
   (`mem_propagation::solve_monadic_endgame`; `WalkInv.endgame_conflict`),
   or else `view_witness::check` with the lengths of the arithmetic model
   (`WalkInv.vw_conflict`).

`mem_witness_split::split` runs `propagate` and adds one edge without facts
(the `search_tree::edge` it returns in `out`): its child is the node
itself, the second child of `WalkInv.decline`.

## The rules proved here

* `seq-mem-exclude-literal` reads a disequation between a single string
  token `x` and a word of character literals `s`, in either order. It adds
  the membership `x ∈ ∁{s}` (`re.comp(str.to_re s)`) with the dependency of
  the disequation (the `str_mem` it builds, added by `mem_facet::add`), and
  removes the disequation (`deq_facet::remove_disequation_trailed`). The
  two are equivalent (`exclude_literal_iff`), so the removal loses no
  solution. `WalkInv.exclude_literal` is the rule (O1).
* Ground acceptance (`seq-mem-ground-accept`): `regex_witness::accepts`
  (`seq_regex_witness.cpp`) decides a ground word. A rejection is a
  conflict on the dependency of the membership (`WalkInv.ground_reject`,
  O3). An acceptance removes the membership, which then holds
  (`ground_accept_valid`). The checker is an assumption, `GroundAccSound`:
  it is right when it answers. `litAcc`, the verified `acceptsBy` on words
  of literals, meets it.
* The scan derives the regex of the view by the units of the word, from
  the left, up to the first token that is not a unit. An empty derivative
  is a conflict (`WalkInv.scan_empty_conflict`). When every token is a
  unit, `seq_rewriter::is_nullable` of the last derivative decides
  (`seq-mem-nullable`): `false` is a conflict (`WalkInv.nullable_conflict`);
  `true` removes a valid membership (`ScanOracle.Sound.nullable_valid`);
  otherwise the formula becomes a fact of the solver facet with the
  dependency of the membership (`solver_facet_i::add_constraint`,
  `WalkInv.nullable`), and the membership is removed (`mem_facet::remove`).
  The formula and the membership are equivalent
  (`ScanOracle.Sound.holds_nullable`), so the removal loses no solution.
  `ScanOracle.Sound` is the contract of the derivatives and of the nullable
  test, and `modelScan` meets it.
* `view_witness::check` (`seq_view_witness.cpp`), at the precheck and with
  the model lengths, refutes the views of a variable:
  `WalkInv.vw_conflict` (O3), from `WalkInv.product_conflict`
  (`ViewProduct.lean`).
* The monadic endgame refutes the plain memberships together with the model
  lengths: `WalkInv.endgame_conflict` (O3), from `WalkInv.leaf_conflict`
  (`Monadic.lean`).
* The model lengths. For a value `len(v) = k` of the arithmetic model, the
  engines get the membership `v ∈ Σ{k,k}` (`mk_loop_proper(re.allchar, k, k)`
  in the `mk_exact_len` of `mem_propagation::propagate`; `monadic::add_len`,
  `seq_monadic.cpp`), whose dependency is a leaf for the literal
  `len(v) = k`: `ambient_ref::add_conditional_dep` in `propagate`, and
  `assumption_facet::add_assumption` (`seq-mem-model-length`) in
  `mem_propagation::solve_monadic_endgame` and in `propagate`. Such a fact
  is entailed by its own dependency (`WalkInv.assume_lens`).

## Modelling choices

* The exclusion (`seq-mem-exclude-literal`) needs none of its
  preconditions: the swap of the two sides, a variable side of one non-unit
  string token with an active single-token membership, and a non-empty
  value of constant characters. The lemmas hold for any word, any literal,
  and either order. As in `LengthRules.lean`, the regex is read twice: as
  the engine's `q`, and as the Z3 regex `∁{s}`. The caller vouches that the
  two have the same language (`hq`).
* Ground acceptance builds the word only when it is not empty and has more
  than 256 tokens or a token that is not a unit, and then asks
  `seq_rewriter::get_ground_seq_length` whether it is ground. A long word
  is rewritten (`mem_propagation::m_th_rw`), which keeps its value. The
  lemmas hold for any checker that meets the contract.
* The derivative of the scan is the Brzozowski derivative for a value, and
  `seq_rewriter::mk_derivative` otherwise; both are `der`. The nullable test
  runs only when every token is a unit. The
  `assumption_facet::add_assumption` of the nullable test
  (`seq-mem-nullable`) discards its dependency: it only steers the search,
  and adds no fact.
* `view_witness` holds the views of single-token memberships. `add`
  (`mem_facet::add`) registers the memberships of
  `mem_facet::is_single_var_plain`, reach views included (`product_conflict`
  allows them), and `ambient_context_i::is_var` excludes units and powers,
  so their tokens are variables `x : S`. The model lengths also give a unit
  or a power token a group with the lone view `Σ{k,k}`, which has words, so
  a sound check never refutes it. A view stays registered after `remove`
  (`mem_facet::remove`), until the facet is cloned (`mem_facet::clone`).
  Such a stale view comes from a fact of an earlier node of the walk, which
  has the same valuation and dependencies, so it still holds
  (`WalkInv.append`). The length views that a successful witness search
  adds on the trail stay registered too; their dependencies are length
  literals (`seq-mem-model-length` in `mem_propagation::propagate`), so a
  later precheck takes them as model lengths (`lens`).
* The endgame (`mem_propagation::solve_monadic_endgame`) feeds each plain
  membership as a whole word (`Fed.refl`), and gives up (`l_undef`) on a
  membership that is not plain (`str_mem::is_plain`). Its variables are all
  the tokens that are not units, powers included, so the lemma takes the
  model lengths for any words.
* The other steps of the witness phase refute nothing and add no fact. The
  switch of phase (`mem_facet::prefer_short_witness`) only asks for short
  witnesses. On `l_true`, `monadic::materialize_all`,
  `witness_matches_model_length` and `mem_facet::set_witness` (in
  `mem_propagation::solve_monadic_endgame` and in the `view_witness`
  fallback of `mem_propagation::propagate`) record the witnesses of the
  model, and `mem_facet::set_witness_extracted` marks the facet satisfied.
  `drop_guesses`, an `on_scope_exit` of that fallback, removes the guessed
  length views on exit.
* Options only decide which steps run:
  `theory_seq_params::m_seq_regex_precheck` (`smt.seq.regex_precheck`) the
  precheck, `mem_propagation::m_extract_witness` the witness phase,
  `theory_seq_params::m_seq_mem_monadic_endgame` the endgame, and
  `theory_seq_params::m_seq_monadic_leaf` the switch of phase. The disabled
  (`#if 0`) block of the scan of `mem_propagation::propagate`, which would
  strip trailing units by the reversed regex, is not compiled.
* Not modelled: powers (`seq_rewriter::get_ground_seq_length` accepts
  numeral powers; here a ground word is a word of literal units, `litsOf`),
  and `word_template_propagation::propagate`, a separate propagation.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ R : Type}

/-! ## Joining facts -/

/-- Two lists of facts that keep the walk invariant keep it together. The
facts of an earlier node of the walk keep it at a later node, since the
walk keeps the valuation and the dependencies: such as a view that
`view_witness` keeps after `remove`. -/
theorem WalkInv.append [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs fs' : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (h' : WalkInv T V D fs') :
    WalkInv T V D (fs ++ fs') := by
  intro f hf hfD
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf hfD
  · exact h' f hf hfD

/-! ## Model lengths -/

/-- `Σ{k,k}` (`mk_loop_proper(re.allchar, k, k)`): the words of length `k`. -/
theorem L_exactLen [EBA α σ] (k : Nat) (u : List σ) :
    L (loopProper SeqRegular.allChar k k : RE α) u ↔ u.length = k := by
  rw [L_loopProper, loopL_allChar]
  exact ⟨fun ⟨h1, h2⟩ => Nat.le_antisymm (h2 k rfl) h1,
    fun h => ⟨Nat.le_of_eq h.symm, fun n hn => Nat.le_of_eq (h.trans (Option.some.inj hn))⟩⟩

/-- The membership `w ∈ Σ{k,k}` with dependency `d` that a model length
`len(w) = k` gives (`mk_exact_len` in `mem_propagation::propagate`;
`monadic::add_len`). -/
def lenFact [EBA α σ] (w : Word σ S C) (k : Nat) (d : List Λ) : DFact α σ S C I Λ :=
  ⟨.mem w (.memb (loopProper SeqRegular.allChar k k)), d⟩

/-- The length memberships of the model lengths `(w, k, d)`. -/
def lenFacts [EBA α σ] (lens : List (Word σ S C × Nat × List Λ)) :
    List (DFact α σ S C I Λ) :=
  lens.map fun e => lenFact e.1 e.2.1 e.2.2

/-- A length membership holds exactly when the word has the length. -/
theorem lenFact_holds [EBA α σ] (T : Transitions α) (V : Asg σ S C I) (w : Word σ S C)
    (k : Nat) (d : List Λ) :
    (lenFact (α := α) w k d : DFact α σ S C I Λ).cstr.Holds T V ↔ lenW V w = k := by
  show (View.memb (loopProper SeqRegular.allChar k k) : View α .brz).Holds T (evalW V w) ↔
    (evalW V w).length = k
  rw [View.holds_memb, L_exactLen]

/-- The model lengths are assumption literals:
`ambient_ref::add_conditional_dep` (in `mem_propagation::propagate`) and
`assumption_facet::add_assumption` (`seq-mem-model-length`, in
`mem_propagation::solve_monadic_endgame` and `mem_propagation::propagate`)
give each length `len(w) = k` a leaf for that literal as its dependency.
Under a valuation that satisfies it, the length membership holds, so the
length memberships join the walk invariant. -/
theorem WalkInv.assume_lens [EBA α σ] {sem : Λ → Asg σ S C I → Prop} {T : Transitions α}
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    (hD : SatDeps sem V D) {lens : List (Word σ S C × Nat × List Λ)}
    (hl : ∀ e ∈ lens, SatDeps sem V e.2.2 → lenW V e.1 = e.2.1) :
    WalkInv T V D (lenFacts lens ++ fs) := by
  refine WalkInv.append (walkInv_of_entailed (sem := sem) ?_ hD) h
  intro f hf hs
  unfold lenFacts at hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  exact (lenFact_holds T V e.1 e.2.1 e.2.2).mpr (hl e he hs)

/-! ## `seq-mem-exclude-literal` -/

/-- `∁{s}` (`re.comp(str.to_re s)`): the words other than `s`. -/
theorem L_compLit [EBA α σ] (s u : List σ) :
    (SeqRegular.ZRE.comp (.lit s) : SeqRegular.ZRE α σ).L u ↔ u ≠ s := Iff.rfl

/-- For a regex `q` with the language of `∁{s}`, the disequation `w ≠ s`
and the membership `w ∈ q` are equivalent. -/
theorem exclude_literal_iff [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {w : Word σ S C}
    {s : List σ} {q : RE α}
    (hq : ∀ u, L q u ↔ (SeqRegular.ZRE.comp (.lit s) : SeqRegular.ZRE α σ).L u) :
    (Cstr.neq w (ofLit s) : Cstr α σ S C I).Holds T V ↔
      (Cstr.mem w (.memb q) : Cstr α σ S C I).Holds T V := by
  show evalW V w ≠ evalW V (ofLit s) ↔ (View.memb q : View α .brz).Holds T (evalW V w)
  rw [evalW_ofLit, View.holds_memb, hq, L_compLit]

/-- `seq-mem-exclude-literal` (O1, in `mem_propagation::propagate`): the
disequation `w ≠ s` or `s ≠ w`, for a word of literals `s`, gives `w ∈ q`
with the dependency of the disequation, for a regex `q` with the language of
`∁{s}`. The disequation may then be dropped (`fs' ⊆ fs`). -/
theorem WalkInv.exclude_literal [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {s : List σ}
    {q : RE α} (hq : ∀ u, L q u ↔ (SeqRegular.ZRE.comp (.lit s) : SeqRegular.ZRE α σ).L u)
    {d : List Λ}
    (hd : (⟨.neq w (ofLit s), d⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.neq (ofLit s) w, d⟩ : DFact α σ S C I Λ) ∈ fs)
    {fs' : List (DFact α σ S C I Λ)} (hsub : fs' ⊆ fs) :
    WalkInv T V D (⟨.mem w (.memb q), d⟩ :: fs') := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · have hne : (Cstr.neq w (ofLit s) : Cstr α σ S C I).Holds T V := by
      rcases hd with hd | hd
      · exact h _ hd hfD
      · exact fun he => h _ hd hfD he.symm
    exact (exclude_literal_iff hq).mp hne
  · exact h f (hsub hf) hfD

/-! ## Ground acceptance -/

/-- The characters of a word of literal units, or `none` if it has another
token. -/
def litsOf : Word σ S C → Option (List σ)
  | [] => some []
  | .ch (.lit c) :: w => (litsOf w).map (c :: ·)
  | .ch (.cvar _) :: _ => none
  | .var _ :: _ => none

/-- A word of literal units has its characters as its value. -/
theorem evalW_of_litsOf (V : Asg σ S C I) {w : Word σ S C} {s : List σ}
    (h : litsOf w = some s) : evalW V w = s := by
  induction w generalizing s with
  | nil =>
    cases h
    rfl
  | cons t w ih =>
    rcases t with (c | x) | x
    · have h' : (litsOf w).map (c :: ·) = some s := h
      cases hw : litsOf w with
      | none =>
        rw [hw] at h'
        cases h'
      | some s' =>
        rw [hw] at h'
        cases h'
        exact congrArg (c :: ·) (ih hw)
    · cases h
    · cases h

/-- The contract of the ground checker `regex_witness::accepts`
(`seq_regex_witness.cpp`): it is right when it answers. -/
def GroundAccSound [EBA α σ] (V : Asg σ S C I) (acc : Word σ S C → RE α → Option Bool) :
    Prop :=
  ∀ w q b, acc w q = some b → (L q (evalW V w) ↔ b = true)

/-- A rejection of the ground checker is a conflict on the dependency of the
membership (O3, the `l_false` answer of `regex_witness::accepts` in
`mem_propagation::propagate`). -/
theorem WalkInv.ground_reject [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {acc : Word σ S C → RE α → Option Bool} (ha : GroundAccSound V acc) {w : Word σ S C}
    {q : RE α} {d : List Λ} (hf : (⟨.mem w (.memb q), d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (hr : acc w q = some false) : False := by
  have hm : (View.memb q : View α .brz).Holds T (evalW V w) := h _ hf hdD
  exact Bool.false_ne_true ((ha w q false hr).mp ((View.holds_memb (m := .brz) T q _).mp hm))

/-- An acceptance of the ground checker: the membership holds, so removing
it (`seq-mem-ground-accept`) loses no solution. -/
theorem ground_accept_valid [EBA α σ] {T : Transitions α} {V : Asg σ S C I}
    {acc : Word σ S C → RE α → Option Bool} (ha : GroundAccSound V acc) {w : Word σ S C}
    {q : RE α} (hr : acc w q = some true) :
    (Cstr.mem w (.memb q) : Cstr α σ S C I).Holds T V := by
  show (View.memb q : View α .brz).Holds T (evalW V w)
  rw [View.holds_memb]
  exact (ha w q true hr).mpr rfl

/-- A ground checker: the verified `acceptsBy` on the characters of a word
of literal units. -/
def litAcc [EBA α σ] (w : Word σ S C) (q : RE α) : Option Bool := (litsOf w).map (acceptsBy q)

theorem groundAccSound_litAcc [EBA α σ] (V : Asg σ S C I) :
    GroundAccSound V (litAcc (α := α) (S := S) (C := C)) := by
  intro w q b hb
  unfold litAcc at hb
  cases hw : litsOf w with
  | none =>
    rw [hw] at hb
    cases hb
  | some s =>
    rw [hw] at hb
    cases hb
    rw [evalW_of_litsOf V hw, acceptsBy_correct]

/-! ## The scan -/

/-- The steps of the scan of `mem_propagation::propagate`, over a type `R` of
regexes whose language may depend on the valuation (the derivative by a
character variable is symbolic):

* `emb q` is the regex of the view (`view::m_state`, where the derivatives
  start);
* `der r c` is the derivative by the unit `c`: the Brzozowski derivative
  for a value, and `seq_rewriter::mk_derivative` otherwise;
* `isEmpty r` is the syntactic test `re.is_empty`
  (`seq_util::rex::is_empty`);
* `nullF r` is the formula `is_nullable(r)` (`seq_rewriter::is_nullable`),
  as a predicate of the valuation;
* `nullT r` is its truth value when the rewriter decides it (the `false`
  and `true` cases of the nullable test), and `none` otherwise. -/
structure ScanOracle (R α σ S C I : Type) where
  emb : RE α → R
  der : R → CharTerm σ C → R
  isEmpty : R → Bool
  nullF : R → Asg σ S C I → Prop
  nullT : R → Option Bool

/-- The contract of the scan, where `den r V u` says that the valuation `V`
puts the word `u` in `r`: the regex of the view keeps its language, the
derivative removes its character, `re.is_empty` is right when it answers,
the nullable formula holds exactly when `ε` is in the regex, and its truth
value is right when the rewriter decides it. -/
structure ScanOracle.Sound [EBA α σ] (O : ScanOracle R α σ S C I)
    (den : R → Asg σ S C I → List σ → Prop) : Prop where
  emb : ∀ (q : RE α) (V : Asg σ S C I) (u : List σ), den (O.emb q) V u ↔ L q u
  der : ∀ (r : R) (c : CharTerm σ C) (V : Asg σ S C I) (u : List σ),
    den (O.der r c) V u ↔ den r V (c.eval V :: u)
  isEmpty : ∀ r : R, O.isEmpty r = true → ∀ (V : Asg σ S C I) (u : List σ), ¬ den r V u
  nullF : ∀ (r : R) (V : Asg σ S C I), O.nullF r V ↔ den r V []
  nullT : ∀ (r : R) (b : Bool), O.nullT r = some b →
    ∀ V : Asg σ S C I, (O.nullF r V ↔ b = true)

/-- The derivative by the units `cs`, from the left. -/
def ScanOracle.derAll (O : ScanOracle R α σ S C I) (r : R) (cs : List (CharTerm σ C)) : R :=
  cs.foldl O.der r

theorem ScanOracle.Sound.den_derAll [EBA α σ] {O : ScanOracle R α σ S C I}
    {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den) (V : Asg σ S C I) :
    ∀ (cs : List (CharTerm σ C)) (r : R) (u : List σ),
      den (O.derAll r cs) V u ↔ den r V (cs.map (CharTerm.eval V) ++ u) := by
  intro cs
  induction cs with
  | nil =>
    intro r u
    exact Iff.rfl
  | cons c cs ih =>
    intro r u
    show den (O.derAll (O.der r c) cs) V u ↔
      den r V (c.eval V :: (cs.map (CharTerm.eval V) ++ u))
    rw [ih, hO.der]

/-- A membership whose word starts with the units `cs` holds exactly when
the rest of the word is in the derivative by `cs`. -/
theorem ScanOracle.Sound.holds_scan [EBA α σ] {O : ScanOracle R α σ S C I}
    {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den) (T : Transitions α)
    (V : Asg σ S C I) (q : RE α) (cs : List (CharTerm σ C)) (rest : Word σ S C) :
    (Cstr.mem (cs.map Tok.ch ++ rest) (.memb q) : Cstr α σ S C I).Holds T V ↔
      den (O.derAll (O.emb q) cs) V (evalW V rest) := by
  show (View.memb q : View α .brz).Holds T (evalW V (cs.map Tok.ch ++ rest)) ↔ _
  rw [View.holds_memb, evalW_append, evalW_map_ch, hO.den_derAll, hO.emb]

/-- A membership of a word of units holds exactly when the nullable formula
of the derivative does. -/
theorem ScanOracle.Sound.holds_nullable [EBA α σ] {O : ScanOracle R α σ S C I}
    {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den) (T : Transitions α)
    (V : Asg σ S C I) (q : RE α) (cs : List (CharTerm σ C)) :
    (Cstr.mem (cs.map Tok.ch) (.memb q) : Cstr α σ S C I).Holds T V ↔
      O.nullF (O.derAll (O.emb q) cs) V := by
  show (View.memb q : View α .brz).Holds T (evalW V (cs.map Tok.ch)) ↔ _
  rw [View.holds_memb, evalW_map_ch, hO.nullF, hO.den_derAll, hO.emb, List.append_nil]

/-- An empty derivative by a prefix of units is a conflict on the dependency
of the membership (O3, the `re.is_empty` test of the scan in
`mem_propagation::propagate`). -/
theorem WalkInv.scan_empty_conflict [EBA α σ] {T : Transitions α} {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {O : ScanOracle R α σ S C I} {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den)
    {q : RE α} {cs : List (CharTerm σ C)} {rest : Word σ S C} {d : List Λ}
    (hf : (⟨.mem (cs.map Tok.ch ++ rest) (.memb q), d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (he : O.isEmpty (O.derAll (O.emb q) cs) = true) : False :=
  hO.isEmpty _ he V _ ((hO.holds_scan T V q cs rest).mp (h _ hf hdD))

/-- A word of units whose derivative is not nullable is a conflict on the
dependency of the membership (O3, the `false` case of the nullable test in
`mem_propagation::propagate`). -/
theorem WalkInv.nullable_conflict [EBA α σ] {T : Transitions α} {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {O : ScanOracle R α σ S C I} {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den)
    {q : RE α} {cs : List (CharTerm σ C)} {d : List Λ}
    (hf : (⟨.mem (cs.map Tok.ch) (.memb q), d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (hn : O.nullT (O.derAll (O.emb q) cs) = some false) : False :=
  Bool.false_ne_true ((hO.nullT _ false hn V).mp ((hO.holds_nullable T V q cs).mp (h _ hf hdD)))

/-- A word of units whose derivative is nullable: the membership holds, so
removing it (the `true` case of the nullable test, `seq-mem-nullable`)
loses no solution. -/
theorem ScanOracle.Sound.nullable_valid [EBA α σ] {O : ScanOracle R α σ S C I}
    {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den) {T : Transitions α}
    {V : Asg σ S C I} {q : RE α} {cs : List (CharTerm σ C)}
    (hn : O.nullT (O.derAll (O.emb q) cs) = some true) :
    (Cstr.mem (cs.map Tok.ch) (.memb q) : Cstr α σ S C I).Holds T V :=
  (hO.holds_nullable T V q cs).mpr ((hO.nullT _ true hn V).mpr rfl)

/-- `seq-mem-nullable` (O1, `solver_facet_i::add_constraint` in
`mem_propagation::propagate`): for a word of units, the nullable formula of
the derivative becomes a fact with the dependency of the membership. The
membership may then be dropped (`mem_facet::remove`, `fs' ⊆ fs`). -/
theorem WalkInv.nullable [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {O : ScanOracle R α σ S C I}
    {den : R → Asg σ S C I → List σ → Prop} (hO : O.Sound den) {q : RE α}
    {cs : List (CharTerm σ C)} {d : List Λ}
    (hf : (⟨.mem (cs.map Tok.ch) (.memb q), d⟩ : DFact α σ S C I Λ) ∈ fs)
    {fs' : List (DFact α σ S C I Λ)} (hsub : fs' ⊆ fs) :
    WalkInv T V D (⟨.ari (O.nullF (O.derAll (O.emb q) cs)), d⟩ :: fs') := by
  have h' : WalkInv T V D (⟨.ari (O.nullF (O.derAll (O.emb q) cs)), d⟩ :: fs) := by
    refine h.derive (ps := [⟨.mem (cs.map Tok.ch) (.memb q), d⟩]) ?_ ?_ fun hps => ?_
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact hf
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact List.Subset.refl _
    · exact (hO.holds_nullable T V q cs).mp (hps _ List.mem_cons_self)
  exact h'.mono (List.cons_subset_cons _ hsub)

/-- A scan over regexes that depend on the valuation: the derivative by a
unit is the derivative by its value. It meets the contract
(`modelScan_sound`), so the contract can be met. -/
def modelScan [EBA α σ] : ScanOracle (Asg σ S C I → RE α) α σ S C I where
  emb q := fun _ => q
  der r c := fun V => derivative (c.eval V) (r V)
  isEmpty _ := false
  nullF r V := null (r V) = true
  nullT _ := none

theorem modelScan_sound [EBA α σ] :
    (modelScan (α := α) (σ := σ) (S := S) (C := C) (I := I)).Sound
      (fun r V u => L (r V) u) where
  emb _ _ _ := Iff.rfl
  der r c V u := derivative_correct (r V) (c.eval V) u
  isEmpty _ h := (Bool.false_ne_true h).elim
  nullF r V := null_correct (r V)
  nullT _ _ h := by cases h

/-! ## Witnesses -/

/-- `view_witness::check` (O3; the precheck and the check with the model
lengths, both in `mem_propagation::propagate`): when the product of the
views of a variable `x` is empty, the dependencies of the core that
`view_witness::minimize_core` keeps are a conflict. The views are those of
the node, and the length memberships of the model lengths. -/
theorem WalkInv.vw_conflict [EBA α σ] {sem : Λ → Asg σ S C I → Prop} {T : Transitions α}
    (hT : T.Contract (σ := σ)) {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (hD : SatDeps sem V D)
    {lens : List (Word σ S C × Nat × List Λ)}
    (hl : ∀ e ∈ lens, SatDeps sem V e.2.2 → lenW V e.1 = e.2.1)
    {prod : List (View α .brz) → Option Bool} (hp : ProductSound (σ := σ) T .brz prod)
    (x : S) {ps : List (View α .brz × List Λ)}
    (hps : ∀ p ∈ ps, (⟨.mem [.var x] p.1, p.2⟩ : DFact α σ S C I Λ) ∈ lenFacts lens ++ fs)
    (ht : ∀ p ∈ ps, p.1.target ≠ some .bot) (hf : prod (ps.map Prod.fst) = some false)
    (hcD : ∀ p ∈ minimizeCore (fun s => decide (prod (s.map Prod.fst) = some false)) [] ps,
      p.2 ⊆ D) : False :=
  (h.assume_lens hD hl).product_conflict hT hp x hps ht hf hcD

/-- The monadic endgame (O3, `mem_propagation::solve_monadic_endgame`; the
conflict is its `l_false` answer in `mem_propagation::propagate`): when
`seq::monadic` refutes the plain memberships of the node (`monadic::add`)
and the length memberships of the model lengths (`monadic::add_len`,
`seq-mem-model-length`), the dependencies of the core are a conflict. -/
theorem WalkInv.endgame_conflict [EBA α σ] [DecidableEq α] [DecidableEq S]
    {sem : Λ → Asg σ S C I → Prop} {T : Transitions α} (hT : T.Contract (σ := σ))
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    (hD : SatDeps sem V D) {lens : List (Word σ S C × Nat × List Λ)}
    (hl : ∀ e ∈ lens, SatDeps sem V e.2.2 → lenW V e.1 = e.2.1)
    {fed core : List (Memb α σ S C × List Λ)}
    (hfed : ∀ p ∈ fed,
      (⟨.mem p.1.1 (.memb p.1.2), p.2⟩ : DFact α σ S C I Λ) ∈ lenFacts lens ++ fs)
    (hr : Refuted T (fed.map Prod.fst))
    (hcore : CoreRun (fun s => Refuted T (s.map Prod.fst)) [] fed core)
    (hcD : ∀ p ∈ core, p.2 ⊆ D) : False :=
  (h.assume_lens hD hl).leaf_conflict hT derExact_derivative (cache := fun _ => none)
    (by intro _ hk; cases hk) (fun p hp => ⟨p.1.1, p.1.2, hfed p hp, .refl _ _⟩)
    (Or.inl ⟨hr, hcore⟩) hcD

/-! ## Examples -/

/-- `Σ{0,0}` is `ε`, and `Σ{1,1}` is `re.allchar` (`mk_loop_proper`). -/
example [EBA α σ] (w : Word σ S C) (d : List Λ) :
    lenFact (α := α) (I := I) w 0 d = ⟨.mem w (.memb .eps), d⟩ := rfl

example [EBA α σ] (w : Word σ S C) (d : List Λ) :
    lenFact (α := α) (I := I) w 1 d = ⟨.mem w (.memb (SeqRegular.allChar (σ := σ))), d⟩ := rfl

/-- The scan of `a·x` derives by `a`, then by the value of `x`. -/
example [EBA α σ] (q : RE α) (a : σ) (x : C) (V : Asg σ S C I) :
    (modelScan (α := α) (σ := σ) (S := S) (C := C) (I := I)).derAll (fun _ => q)
      [.lit a, .cvar x] V = derivative (V.ch x) (derivative a q) := rfl

/-- The ground checker accepts `ε ∈ ε`. -/
example [EBA α σ] (T : Transitions α) (V : Asg σ S C I) :
    (Cstr.mem [] (.memb .eps) : Cstr α σ S C I).Holds T V :=
  ground_accept_valid (groundAccSound_litAcc V) rfl

/-- A word with a variable is not ground: the checker does not answer. -/
example [EBA α σ] (x : S) (q : RE α) : litAcc (σ := σ) (C := C) [.var x] q = none := rfl

/-- `litsOf` reads a string literal back. -/
example (a b : σ) : litsOf (ofLit (S := S) (C := C) [a, b]) = some [a, b] := rfl

/-- `ba` is not `ab`, so `ba ∈ ∁{ab}`. -/
example [EBA α σ] (a b : σ) (hab : a ≠ b) :
    (SeqRegular.ZRE.comp (.lit [a, b]) : SeqRegular.ZRE α σ).L [b, a] :=
  (L_compLit _ _).mpr fun h => hab (List.cons.inj h).1.symm

end Z3SeqProofs.NSeq
