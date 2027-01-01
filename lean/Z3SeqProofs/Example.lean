import Z3SeqProofs.RangePredicate
import Z3SeqProofs.Derivatives
import Z3SeqProofs.View
import Z3SeqProofs.SymbolicAutomaton
import Z3SeqProofs.SmartConcat
import Z3SeqProofs.BisimUF
import Z3SeqProofs.SmartDerivative

/-
A concrete, end-to-end worked example over a toy 4-symbol alphabet
`[0,3]`, mirroring what a c3mv proof-certificate step needs to discharge
for `seq_mem_facet.cpp`'s ground-witness derivative loop. The last
section does the same for `regex_bisim::are_equivalent_core`.

Regex: `(0|1)*2` — "zero or more symbols from {0,1}, then a literal 2".
-/
namespace Z3SeqProofs

abbrev Pred3 := RangePred 3

def predZeroOne : Pred3 := RangePred.range 3 0 1                -- matches symbols 0 and 1
def predTwo     : Pred3 := RangePred.singleton 3 2 (by decide)  -- matches symbol 2 only

-- A single range need not be a singleton. Clipping at the alphabet
-- boundary can turn a wider range into one.
example : predTwo.singleton? = some 2 := by decide
example : predZeroOne.singleton? = none := by decide
example : (RangePred.botV 3).singleton? = none := by decide
example : (RangePred.range 3 3 5).singleton? = some 3 := by decide
example : (RangePred.topV 0).singleton? = some 0 := by decide
example : ((RangePred.range 3 0 0).supV predTwo).singleton? = none := by decide +kernel

def exampleRE : RE Pred3 :=
  .concat (.star (.pred predZeroOne)) (.pred predTwo)

-- word [0,1,0,2] should be accepted: (0|1)* consumes 0,1,0 and 2 matches the tail.
def exampleWord : List (Alphabet 3) := [0, 1, 0, 2]

#eval acceptsBy exampleRE exampleWord   -- expect true

-- The "self-contained checker" style: one theorem application, no manual
-- per-character chaining (compare with the hand-chained version below,
-- kept only as a cross-check that both styles agree).
theorem exampleRE_accepts : L exampleRE exampleWord :=
  (acceptsBy_correct exampleRE exampleWord).mp (by decide)

-- The original "embed lemmas + per-instance proof" style, kept to confirm
-- both approaches certify the same fact (a decision-procedure soundness
-- theorem is only as trustworthy as `decide`/`native_decide`'s evaluation,
-- so cross-checking against the hand-built chain once is worthwhile
-- evidence).
theorem exampleRE_accepts_by_hand : L exampleRE exampleWord := by
  have step1 : L (derivative (0 : Alphabet 3) exampleRE) [1, 0, 2] ↔ L exampleRE [0, 1, 0, 2] :=
    derivative_correct exampleRE 0 [1, 0, 2]
  have step2 : L (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE)) [0, 2]
             ↔ L (derivative (0 : Alphabet 3) exampleRE) [1, 0, 2] :=
    derivative_correct (derivative 0 exampleRE) 1 [0, 2]
  have step3 : L (derivative (0 : Alphabet 3) (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE))) [2]
             ↔ L (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE)) [0, 2] :=
    derivative_correct (derivative 1 (derivative 0 exampleRE)) 0 [2]
  have step4 : L (derivative (2 : Alphabet 3) (derivative (0 : Alphabet 3) (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE)))) []
             ↔ L (derivative (0 : Alphabet 3) (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE))) [2] :=
    derivative_correct (derivative 0 (derivative 1 (derivative 0 exampleRE))) 2 []
  have final : null (derivative (2 : Alphabet 3) (derivative (0 : Alphabet 3) (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE)))) = true := by
    decide
  have accL : L (derivative (2 : Alphabet 3) (derivative (0 : Alphabet 3) (derivative (1 : Alphabet 3) (derivative (0 : Alphabet 3) exampleRE)))) [] :=
    (null_correct _).mp final
  exact step1.mp (step2.mp (step3.mp (step4.mp accL)))

/-
The sections below exercise the machinery added after this file was
first written (smart constructors, the symbolic-derivative/linear-form
layer, the symbolic automaton, and views) concretely on `exampleRE`,
confirming it all actually computes and type-checks on a non-toy
instance, not just abstractly.
-/

-- ===== Smart constructors, concretely =====

-- `(0|1)*·(0|1)* = (0|1)*`: `smartConcat`'s star-star idempotence law,
-- demonstrated on the concrete `(0|1)*` factor of `exampleRE` — it
-- collapses to a single `star`, not a raw (unsimplified) `concat`.
example :
    smartConcat (RE.star (.pred predZeroOne) : RE Pred3) (RE.star (.pred predZeroOne)) =
      (RE.star (.pred predZeroOne) : RE Pred3) := by
  decide

-- Correctness carries over regardless of whether the smart constructor
-- fired: both sides denote the same language as the raw concat, by
-- `smartConcat_correct`.
example (w : List (Alphabet 3)) :
    L (smartConcat (RE.star (.pred predZeroOne) : RE Pred3) (RE.star (.pred predZeroOne))) w ↔
      L (.concat (.star (.pred predZeroOne)) (.star (.pred predZeroOne)) : RE Pred3) w :=
  smartConcat_correct _ _ w

-- ===== Symbolic derivative / linear form, concretely =====

-- `LF (sder exampleRE)` is a concrete, computable list of
-- `(predicate, leaf)` branches.
#eval (LF (sder (σ := Alphabet 3) exampleRE)).length

-- The end-to-end `derivative_cofactors_correct` pipeline, instantiated on
-- `exampleRE`: the cofactors of its symbolic derivative decide
-- membership of `exampleWord` directly, agreeing with the
-- already-established `exampleRE_accepts`.
example :
    ∃ p ∈ LF (sder (σ := Alphabet 3) exampleRE), EBA.models p.1 (0 : Alphabet 3) = true ∧
      L p.2 [1, 0, 2] :=
  (derivative_cofactors_correct exampleRE 0 [1, 0, 2]).mpr exampleRE_accepts

-- ===== Symbolic automaton, concretely =====

-- `AutAccepts` (driven by `sder`/`LF`) and `acceptsBy` (driven by the raw
-- derivative) are two independently-verified routes that agree on this
-- concrete instance.
theorem exampleRE_AutAccepts : AutAccepts exampleRE exampleWord := by
  rw [AutAccepts_eq_acceptsBy]
  decide

-- ===== Views, concretely =====

-- The state reached after reading just the first character `0` is a
-- genuine (non-empty) view: `exampleRE`'s loop hasn't gone dead.
example : ViewPred exampleRE (iterDerivative ([0] : List (Alphabet 3)) exampleRE)
    ([0] : List (Alphabet 3)) :=
  ⟨rfl, by decide⟩

-- Theorem [View] splits `exampleWord = [0]·[1,0,2]` into "`[0]` drives
-- `exampleRE` to some reachable state `s`" plus "`[1,0,2]` matches from
-- `s` onward" — concretely confirming the split c3mv's
-- `seq_view_witness.cpp`/`mem_monadic_split` performs is sound here.
example :
    L exampleRE exampleWord ↔
      ∃ s, ViewPred exampleRE s ([0] : List (Alphabet 3)) ∧ L s [1, 0, 2] :=
  view_theorem exampleRE [0] [1, 0, 2]

-- That same view is also, equivalently, a reachable state of the
-- symbolic automaton `M_exampleRE`: the automaton-level `AutReaches` and
-- the derivative-level `ViewPred` agree on this concrete instance, via
-- `AutReaches_iff_ViewPred`.
example :
    AutReaches exampleRE [0] (iterDerivative ([0] : List (Alphabet 3)) exampleRE) ∧
      iterDerivative ([0] : List (Alphabet 3)) exampleRE ≠ RE.bot :=
  (AutReaches_iff_ViewPred exampleRE _ [0]).mpr ⟨rfl, by decide⟩

-- ===== Bisimulation at `RangePred`, concretely =====

-- `are_equivalent_core` (`BisimUF.lean`) over Z3's character predicates,
-- with `evOfWit RangePred.wit` as the guard evaluation
-- (`predicate_algebra::eval` on translated guards, which decides every
-- guard): an `l_true` verdict certifies equivalence, and an `l_false`
-- verdict (with a sound `classical_distinguishing`) non-equivalence, for
-- every `max_char`.
theorem rangePred_equiv_of_core {maxChar : Nat} {cd : RE (RangePred maxChar) → Bool}
    (fuel : Nat) (p q : RE (RangePred maxChar))
    (h : areEquivalentCore (z3Cofs (σ := Alphabet maxChar)) (evOfWit RangePred.wit) cd fuel
      p q = some true) :
    ∀ w : List (Alphabet maxChar), L p w ↔ L q w :=
  areEquivalentCore_z3_true (evOfWit_unsat RangePred.wit RangePred.wit_complete) fuel p q h

theorem rangePred_not_equiv_of_core {maxChar : Nat} {cd : RE (RangePred maxChar) → Bool}
    (hcd : CdSound (σ := Alphabet maxChar) cd) (fuel : Nat) (p q : RE (RangePred maxChar))
    (h : areEquivalentCore (z3Cofs (σ := Alphabet maxChar)) (evOfWit RangePred.wit) cd fuel
      p q = some false) :
    ∃ w : List (Alphabet maxChar), ¬ (L p w ↔ L q w) :=
  areEquivalentCore_z3_false (evOfWit_sat RangePred.wit RangePred.wit_sound) hcd fuel p q h

def predZero : Pred3 := RangePred.singleton 3 0 (by decide)
def predOne  : Pred3 := RangePred.singleton 3 1 (by decide)

-- Certificate style: the kernel runs the model of `are_equivalent_core`
-- (`decide +kernel`, not `native_decide`, so no axiom beyond the standard
-- ones), and the soundness theorem turns its verdict into a fact about
-- the languages.

-- `[0-1] ≡ 0|1`
example : ∀ w : List (Alphabet 3),
    L (.pred predZeroOne : RE Pred3) w ↔ L (.union (.pred predZero) (.pred predOne) : RE Pred3) w :=
  rangePred_equiv_of_core (cd := fun _ => false) 5 _ _ (by decide +kernel)

-- `Σ* ≡ ~∅`
example : ∀ w : List (Alphabet 3),
    L (.star (.pred (RangePred.topV 3)) : RE Pred3) w ↔ L (.compl .bot : RE Pred3) w :=
  rangePred_equiv_of_core (cd := fun _ => false) 5 _ _ (by decide +kernel)

-- `0* ≢ (00)*`
example : ∃ w : List (Alphabet 3),
    ¬ (L (.star (.pred predZero) : RE Pred3) w ↔
      L (.star (.concat (.pred predZero) (.pred predZero)) : RE Pred3) w) :=
  rangePred_not_equiv_of_core cdSound_never 5 _ _ (by decide +kernel)

-- `sder` builds its leaves with the raw constructors, not with Z3's
-- simplifying `mk_union`, `mk_re_append`, ... (see `z3Cofs`). On
-- `0*0 ≡ 00*` the raw leaves never repeat, so the run exhausts its fuel
-- (`l_undef`).
example : areEquivalentCore (z3Cofs (σ := Alphabet 3)) (evOfWit RangePred.wit)
    (fun _ => false) 3
    (.concat (.star (.pred predZero)) (.pred predZero) : RE Pred3)
    (.concat (.pred predZero) (.star (.pred predZero))) = none := by
  decide +kernel

-- `z3CofsS` (`SmartDerivative.lean`) models Z3's derivative engine, which
-- builds its leaves with the simplifying constructors, here with exact
-- path evaluation (`witCfg`). Since `mk_re_append` turns `0*·0` into
-- `0·0*`, the only cofactor of `0*0 ⊕ 00*` is `(0, (ε|00*) ⊕ 0*)`, whose
-- derivative is `∅`, and the run decides `l_true`.
def witCfg3 : DeriveCfg Pred3 := witCfg RangePred.wit (fun _ _ => false)

theorem witCfg3_sound : witCfg3.Sound (σ := Alphabet 3) :=
  witCfg_sound RangePred.wit_complete _

example : z3CofsS (σ := Alphabet 3) witCfg3
    (.xor (.concat (.star (.pred predZero)) (.pred predZero))
      (.concat (.pred predZero) (.star (.pred predZero)))) =
    [(predZero, .xor (.union .eps (.concat (.pred predZero) (.star (.pred predZero))))
      (.star (.pred predZero)))] := by
  decide +kernel

theorem zeroStarZero_equiv : ∀ w : List (Alphabet 3),
    L (.concat (.star (.pred predZero)) (.pred predZero) : RE Pred3) w ↔
      L (.concat (.pred predZero) (.star (.pred predZero))) w :=
  areEquivalentCore_z3S_true witCfg3_sound (evOfWit_unsat RangePred.wit RangePred.wit_complete)
    (cd := fun _ => false) 5 _ _ (by decide +kernel)

-- Completeness (`areEquivalentCore_z3S_complete`) is not vacuous: the two
-- states `0*0 ⊕ 00*` and `(ε|00*) ⊕ 0*` form a cofactor-closed list, which
-- the kernel checks, so every run with fuel at least `4` decides `l_true`.
def zeroStarZeroClosure : List (RE Pred3) :=
  [.xor (.concat (.star (.pred predZero)) (.pred predZero))
      (.concat (.pred predZero) (.star (.pred predZero))),
    .xor (.union .eps (.concat (.pred predZero) (.star (.pred predZero))))
      (.star (.pred predZero))]

theorem zeroStarZeroClosure_closed :
    CofsClosed (z3CofsS (σ := Alphabet 3) witCfg3) zeroStarZeroClosure := by
  decide +kernel

example {fuel : Nat} (hfuel : 4 ≤ fuel) :
    areEquivalentCore (z3CofsS (σ := Alphabet 3) witCfg3) (evOfWit RangePred.wit)
      (fun _ => false) fuel
      (.concat (.star (.pred predZero)) (.pred predZero) : RE Pred3)
      (.concat (.pred predZero) (.star (.pred predZero))) = some true :=
  (areEquivalentCore_z3S_complete witCfg3_sound (evOfWit_sat RangePred.wit RangePred.wit_sound)
    (evOfWit_unsat RangePred.wit RangePred.wit_complete) cdSound_never
    zeroStarZeroClosure_closed (evOfWit_decides _ _ _) (by decide +kernel)
    (Nat.le_trans (by decide) hfuel)).1.mpr zeroStarZero_equiv

-- Certainty tracking (#11907). A guard evaluation that decides nothing,
-- like `eval` on guards built from `select` on an uninterpreted array,
-- satisfies `EvSat` and `EvUnsat` vacuously. On `[0-1] ≡ 0|1` the first
-- step then keeps phantom leaves such as `ε ⊕ (∅ ∪ ∅)`, of the
-- unsatisfiable path `[0-1] ∧ ¬0 ∧ ¬1`. They are nullable but uncertain,
-- so they only rule out `l_true`; the states pushed in that step are
-- uncertain too, so the run gives up (`l_undef`) where an untracked run
-- would answer a wrong `l_false`. `evOfWit RangePred.wit` refutes the
-- phantom paths and decides `l_true` (first example above).
example : areEquivalentCore (z3Cofs (σ := Alphabet 3)) (fun _ => none) (fun _ => false) 5
    (.pred predZeroOne : RE Pred3) (.union (.pred predZero) (.pred predOne)) = none := by
  decide +kernel

-- `l_true` needs no certain path. An evaluation that decides only the
-- guards `⊤` and `⊥` leaves every state of `[0-1] ≡ 0|1` past the first
-- uncertain, but refutes the phantom paths (their guards are `⊥`), and
-- `EvUnsat` alone certifies the verdict.
def topBotEv {maxChar : Nat} (g : RangePred maxChar) : Option Bool :=
  if g = RangePred.topV maxChar then some true
  else if g = RangePred.botV maxChar then some false
  else none

theorem topBotEv_unsat {maxChar : Nat} :
    EvUnsat (σ := Alphabet maxChar) (topBotEv (maxChar := maxChar)) := by
  intro g hg
  unfold topBotEv at hg
  by_cases ht : g = RangePred.topV maxChar
  · rw [ite_eq_left ht] at hg
    simp at hg
  · rw [ite_eq_right ht] at hg
    by_cases hb : g = RangePred.botV maxChar
    · exact (RangePred.eq_botV_iff g).mp hb
    · rw [ite_eq_right hb] at hg
      simp at hg

example : ∀ w : List (Alphabet 3),
    L (.pred predZeroOne : RE Pred3) w ↔ L (.union (.pred predZero) (.pred predOne) : RE Pred3) w :=
  areEquivalentCore_z3_true topBotEv_unsat (cd := fun _ => false) 5 _ _ (by decide +kernel)

-- `l_false` does: on `0* ≢ (00)*` the only live nullable leaf has the
-- guard `0`, which `topBotEv` leaves undecided, so the run gives up.
example : areEquivalentCore (z3Cofs (σ := Alphabet 3)) topBotEv (fun _ => false) 5
    (.star (.pred predZero) : RE Pred3) (.star (.concat (.pred predZero) (.pred predZero))) =
      none := by
  decide +kernel

end Z3SeqProofs
