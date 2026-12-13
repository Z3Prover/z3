import Z3SeqProofs.Resplit.Decide
import Z3SeqProofs.LinearForm
import Z3SeqProofs.Reverse
import Z3SeqProofs.SeqRegular.Basic

/-!
# The split algebra

The algebraic split `σ(r)`, the algebra of split-sets that it is built
from, and the instance of `Decide.lean` with it.

* A split-set `S` is a list of splits `⟨Δ, ∇⟩` (`SplitSet`), and
  `⟨u, v⟩ ⊨ S` (`LS`) when some split of `S` has `u ∈ L(Δ)` and
  `v ∈ L(∇)`. The operations are the union `S₁ ∪ S₂` (`++`), the
  intersection `S₁ ⊓ S₂` (`interS`), the complement `~S` (`complS`, by de
  Morgan from `~⟨Δ, ∇⟩ = {⟨~Δ, .*⟩, ⟨.*, ~∇⟩}`), and the concatenations
  `r·S` and `S·r` (`lcat`, `rcat`).
* `S` factors `r` (`Factors r S`) when `uv ∈ L(r) ⟺ ⟨u, v⟩ ⊨ S` for all
  words `u` and `v`. Each rule of `σ` is a lemma about `Factors`
  (`factors_eps`, …, `factors_loop`), so the rules compose in any order,
  and any rewrite that preserves `⊨` may follow (`Factors.equiv`). Any two
  split-sets of `r` are equivalent (`Factors.unique`).
* `splitA` is `σ`, by structural recursion, and Theorem [Factorization] is
  `splitA_correct`.
* The derivative rule (`derivSplit`, `factors_deriv`) splits `r` as the
  regex `E(r) ⊔ ⨆ {β·ℓ | (β, ℓ) ∈ LF(δ(r))}`, which has the language of
  `r` (`L_iff_cofactors`). Here `E(r)` is `ε` if `r` is nullable and `⊥`
  otherwise, and the targets `ℓ` are split by any function that factors
  them. `splitD pol n` applies the rule at the regexes that the policy
  `pol` selects, nested up to `n` deep, and the structural rules
  elsewhere; it factors for every policy and depth (`splitD_factors`). The
  delayed complement `r^c` of lazy splitting is the case
  `derivSplit (.compl r)`: `E(~r)` is `ε` iff `r` is not nullable.
* Dropping the splits with a side `⊥`, merging, and subsumption preserve
  `⊨` (`LS_dropBot`, `LS_merge_left`, `LS_merge_right`, `LS_subsume`).
* A membership `h·c·t ∈ r`, for a word `c`, holds iff `h ∈ Δ` and
  `t ∈ δ_c(∇)` for some split `⟨Δ, ∇⟩` of `r` (`factor_membership`).
* `splitOps τ` instantiates `Decide` with a split function `τ` that returns
  split-sets. Theorem [Decision procedure] holds for every `τ` that
  factors, in particular for `splitA` and `splitD pol n` (`splitA_decide`,
  `splitD_decide`).

| Definition or result | Lean |
| --- | --- |
| split-sets and `⟨u, v⟩ ⊨ S` | `SplitSet`, `LS` |
| `S₁ ⊓ S₂`, `~S`, `r·S`, `S·r` | `interS`, `complS`, `lcat`, `rcat` |
| Lemma [Split algebra] | `split_algebra` |
| the lemma `w ⊭ S ⟺ w ⊨ ~S` | `not_LS_iff` |
| `~` folded over part `S'` of `S` is no partial answer: `L(~S') ⊇ L(~S)` | `LS_complS_antitone` |
| Lemma [Kleene factorization] | `kleene_factorization`; with the factors as words, `starL_factor` |
| the rules of `σ` | `factors_eps`, `factors_pred`, `factors_union`, `factors_inter`, `factors_compl`, `factors_concat`, `factors_star` |
| `σ` | `splitA` |
| Theorem [Factorization] | `splitA_correct` |
| its key application: `x·u ∈ r` splits into `x ∈ Δ` and `u ∈ ∇`, and `u = a·v` gives `v ∈ δ_a(∇)` | `factor_membership` |
| Lemma [Finiteness] | by construction: a split-set is a list |
| the theorem `LF(δ(r)) ≡ σ(r) ⊓ ⟨., .*⟩` | `LF_split` |
| `r^c ≡ ~r`, so `σ(r^c) ≡ σ(~r)` | `L_iff_cofactors` and `factors_deriv` at `.compl r`, with `Factors.unique` |
| merge and subsumption | `LS_merge_left`, `LS_merge_right`, `LS_subsume`, `LS_subsume_isSubset` |
| Theorem [Decision procedure] with `σ` | `splitA_decide`; `splitOps_decideB` for Boolean combinations |
| the examples `σ(ab)`, `σ(a*) ≡ ⟨a*, a*⟩`, `σ(~a*)`, `σ((~a*)·b)` and `σ(a*b*)` | `factors_ab`, `splitA_star_pred`, `splitA_compl_star_length`, `splitA_compl_star_pred`, `factors_compl_star_concat`, `factors_star_star` |

Lemma [Lazy splitting], Lemma [Split-set size] and Theorem [Upper bound]
are not formalized.

## The split engine of the z3-tacas branch

nseq on master splits memberships with views (`ViewSplit.lean`). The
algebraic split is implemented only on the z3-tacas branch, by its
seq_split engine, which serves the regex factorization rule of nseq there.
Its parts map to this module as follows.

* expand_fromre: the rules of `σ`, as in `splitA`, with `loopSplit` for a
  bounded loop. It also has the rules `σ(.*) = ⟨.*, .*⟩`
  (`factors_fullSeq`) and `σ(r⁺) = r*·σ(r)·r*` (`factors_plus`). It splits
  `r?` as `{⟨ε, ε⟩} ∪ σ(r)` and `r ∖ s` as `σ(r) ⊓ ~σ(s)`, the structural
  splits of `ε ⊔ r` and `r ⊓ ~s`, and it splits a string literal at every
  position, which is `σ` of the concatenation of its letters up to `⊨`.
  Its unions, intersections and concatenations are n-ary and those of
  `RE` binary; the splits agree up to `⊨`.
* try_derivative_split: the derivative rule, `derivSplit`, up to the order
  and association of the unions. The engine applies it at `⊓`, and at `~`
  unless the complemented regex starts with a star or a plus
  (complement_body_diverges): there the star regenerates the body, so the
  derivatives do not get smaller and the unfolding need not terminate. For
  `r = (abc)*`, the derivatives of `~r` by `a`, `ab` and `abc` are
  `~(bc(abc)*)`, `~(c(abc)*)` and `~r` again. The engine uses the
  structural rule instead when the nullability of the regex is undecided,
  or when the rule has already been applied to the regex in the same
  enumeration (the memo deriv_memo). These
  choices depend on the history, but each one is a choice between lemmas,
  and the lemmas compose; `splitD` bounds the nesting by a depth instead
  of a memo.
* simplify: dropping the splits with a side `⊥`, merging on equal sides,
  and subsumption by `seq_subset::is_subset` (`LS_dropBot`,
  `LS_merge_left`, `LS_merge_right`, `LS_subsume_isSubset`).
* The regex factorization rule of nseq: for a membership `h·c·t ∈ r`,
  where `c` is the longest constant run of the subject, it opens one
  branch with `h ∈ Δ` and `t ∈ δ_c(∇)` for each split `⟨Δ, ∇⟩` of `r`
  (`factor_membership`). It skips the splits with `δ_c(∇) = ⊥` and those
  that an emptiness check refutes, and a branch that has run out of
  splits is a conflict. The splits are generated one per branch, and a
  lookahead oracle on `c` prunes them while they are generated. When the
  engine gives up, the rule leaves the membership to the other rules of
  nseq, so a give-up costs only completeness. The oracle, the emptiness
  check and the lazy generation are not modelled.

## Modelling choices

* Besides `ε`, the predicates, `⊔`, `⊓`, `·`, `*` and `~`, `RE` has `⊥`,
  `⊕` and loops, and `σ` extends to them: `σ(⊥) = {}`,
  `σ(r ⊕ s) = σ(r) ⊕ σ(s)` (`xorS`), and `σ(r{lo,hi})` by `loopSplit`,
  also for the unbounded loops `r{lo,}`.
* Split-sets are lists, built eagerly. The engine builds split terms and
  expands them lazily, one split at a time.
* The engine gives up on an unbounded loop, on a loop whose bound exceeds
  its threshold, on other shapes such as a non-constant literal or an
  if-then-else, in its weak mode on a `⊓` or `~` that needs the
  structural rule (the derivative rule is tried first in either mode),
  and when a split-set exceeds its threshold. A complement that exceeds it
  is abandoned as a whole, as a fold over part of the split-set would be
  wrong (`LS_complS_antitone`). `splitA` and `splitD` never give up, and
  `null` is total.
* `lcat` and `rcat` keep the factors `ε`, so `splitA r` can contain a
  split twice in different forms: `splitA (ab)` has four splits, with
  `⟨a, b⟩` as both `⟨a, ε·b⟩` and `⟨a·ε, b⟩`, and is equivalent to
  `{⟨ε, ab⟩, ⟨a, b⟩, ⟨ab, ε⟩}` (`factors_ab`). The theorems hold up to `⊨`.
* The simplifications are lemmas. The engine's algorithm (the order of its
  merges, its cap on subsumption) is not modelled.
-/
namespace Z3SeqProofs.Resplit

open Z3SeqProofs.SeqRegular (allChar L_allChar)

variable {α σ : Type} [EBA α σ]

/-! ## Split-sets -/

/-- A split-set: a finite union of splits `⟨Δ, ∇⟩`. -/
abbrev SplitSet (α : Type) := List (RE α × RE α)

/-- `⟨u, v⟩ ⊨ S`: some split `⟨Δ, ∇⟩` of `S` has `u ∈ L(Δ)` and
`v ∈ L(∇)`. -/
def LS (S : SplitSet α) (u v : List σ) : Prop := ∃ s ∈ S, L s.1 u ∧ L s.2 v

theorem LS_nil (u v : List σ) : ¬ LS ([] : SplitSet α) u v := by
  rintro ⟨_, h, _⟩
  cases h

theorem LS_cons (s : RE α × RE α) (S : SplitSet α) (u v : List σ) :
    LS (s :: S) u v ↔ (L s.1 u ∧ L s.2 v) ∨ LS S u v := by
  constructor
  · rintro ⟨t, ht, h⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (h | ⟨t, ht, h⟩)
    · exact ⟨s, List.mem_cons.mpr (Or.inl rfl), h⟩
    · exact ⟨t, List.mem_cons.mpr (Or.inr ht), h⟩

theorem LS_singleton (d n : RE α) (u v : List σ) : LS [(d, n)] u v ↔ L d u ∧ L n v := by
  rw [LS_cons]
  exact ⟨fun h => h.resolve_right (LS_nil u v), Or.inl⟩

theorem LS_append (S T : SplitSet α) (u v : List σ) :
    LS (S ++ T) u v ↔ LS S u v ∨ LS T u v :=
  exists_mem_append

theorem LS_flatMap {β : Type} (l : List β) (f : β → SplitSet α) (u v : List σ) :
    LS (l.flatMap f) u v ↔ ∃ b ∈ l, LS (f b) u v := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hs
    exact ⟨b, hb, s, hs, h⟩
  · rintro ⟨b, hb, s, hs, h⟩
    exact ⟨s, List.mem_flatMap.mpr ⟨b, hb, hs⟩, h⟩

/-! ## Intersection and complement -/

/-- `⟨Δ₁, ∇₁⟩ ⊓ ⟨Δ₂, ∇₂⟩ = ⟨Δ₁ ⊓ Δ₂, ∇₁ ⊓ ∇₂⟩`. -/
def interOne (s t : RE α × RE α) : RE α × RE α := (.inter s.1 t.1, .inter s.2 t.2)

/-- `S₁ ⊓ S₂ = {s₁ ⊓ s₂ | s₁ ∈ S₁, s₂ ∈ S₂}`. -/
def interS (S₁ S₂ : SplitSet α) : SplitSet α := S₁.flatMap fun s => S₂.map (interOne s)

theorem LS_interS (S₁ S₂ : SplitSet α) (u v : List σ) :
    LS (interS S₁ S₂) u v ↔ LS S₁ u v ∧ LS S₂ u v := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact ⟨⟨s, hs, h1.1, h2.1⟩, ⟨t, ht, h1.2, h2.2⟩⟩
  · rintro ⟨⟨s, hs, hs1, hs2⟩, ⟨t, ht, ht1, ht2⟩⟩
    exact ⟨interOne s t, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩,
      ⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩

/-- `~⟨Δ, ∇⟩ = {⟨~Δ, .*⟩, ⟨.*, ~∇⟩}`. -/
def complOne (s : RE α × RE α) : SplitSet α :=
  [(.compl s.1, RE.fullSeq), (RE.fullSeq, .compl s.2)]

theorem LS_complOne (s : RE α × RE α) (u v : List σ) :
    LS (complOne s) u v ↔ ¬ (L s.1 u ∧ L s.2 v) := by
  rw [Classical.not_and_iff_not_or_not]
  simp only [complOne, LS_cons, LS_nil, or_false]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, L_fullSeq v⟩
    · exact Or.inr ⟨L_fullSeq u, h⟩

/-- `⊓ [S₁, …, Sₙ]`, with unit `⊓ [] = ⟨.*, .*⟩`. -/
def bigInter : List (SplitSet α) → SplitSet α
  | [] => [(RE.fullSeq, RE.fullSeq)]
  | [S] => S
  | S :: T :: Ts => interS S (bigInter (T :: Ts))

theorem LS_bigInter : ∀ (Ss : List (SplitSet α)) (u v : List σ),
    LS (bigInter Ss) u v ↔ ∀ S ∈ Ss, LS S u v
  | [], u, v => by
      rw [bigInter, LS_singleton]
      exact ⟨fun _ _ h => (nomatch h), fun _ => ⟨L_fullSeq u, L_fullSeq v⟩⟩
  | [S], u, v => by
      rw [bigInter]
      exact ⟨fun h _ hT => (List.mem_singleton.mp hT) ▸ h, fun h => h S (List.mem_singleton_self S)⟩
  | S :: T :: Ts, u, v => by
      rw [bigInter, LS_interS, LS_bigInter (T :: Ts) u v]
      simp only [List.forall_mem_cons]

/-- `~S = ⊓_{s ∈ S} ~s`, by de Morgan. -/
def complS (S : SplitSet α) : SplitSet α := bigInter (S.map complOne)

theorem complS_nil : complS ([] : SplitSet α) = [(RE.fullSeq, RE.fullSeq)] := rfl

theorem complS_singleton (s : RE α × RE α) : complS [s] = complOne s := rfl

theorem LS_complS (S : SplitSet α) (u v : List σ) :
    LS (complS S) u v ↔ ¬ LS S u v := by
  rw [complS, LS_bigInter, List.forall_mem_map]
  simp only [LS_complOne]
  constructor
  · rintro h ⟨s, hs, h1, h2⟩
    exact h s hs ⟨h1, h2⟩
  · intro h s hs hs'
    exact h ⟨s, hs, hs'⟩

/-- Lemma [Split algebra]: `L(~S)` is the complement of `L(S)`, and
`L(S₁ ⊓ S₂) = L(S₁) ∩ L(S₂)`. -/
theorem split_algebra (S S₁ S₂ : SplitSet α) (u v : List σ) :
    (LS (complS S) u v ↔ ¬ LS S u v) ∧ (LS (interS S₁ S₂) u v ↔ LS S₁ u v ∧ LS S₂ u v) :=
  ⟨LS_complS S u v, LS_interS S₁ S₂ u v⟩

/-- The complement lemma: `w ⊭ S ⟺ w ⊨ ~S`. -/
theorem not_LS_iff (S : SplitSet α) (u v : List σ) : ¬ LS S u v ↔ LS (complS S) u v :=
  (LS_complS S u v).symm

/-- `~~S ≡ S`. -/
theorem LS_complS_complS (S : SplitSet α) (u v : List σ) :
    LS (complS (complS S)) u v ↔ LS S u v := by
  rw [LS_complS, LS_complS, Classical.not_not]

/-- The complement folded over part `S'` of `S` contains `~S`, and is
larger in general: a split-set of `~r` cannot be built from part of one of
`r`. -/
theorem LS_complS_antitone {S S' : SplitSet α} (h : ∀ s ∈ S', s ∈ S) {u v : List σ}
    (hc : LS (complS S) u v) : LS (complS S') u v := by
  rw [LS_complS] at hc ⊢
  exact fun ⟨s, hs, h'⟩ => hc ⟨s, h s hs, h'⟩

/-! ## Left and right concatenation -/

/-- `r·S`, where `r·⟨Δ, ∇⟩ = ⟨r·Δ, ∇⟩`. -/
def lcat (r : RE α) (S : SplitSet α) : SplitSet α := S.map fun s => (.concat r s.1, s.2)

/-- `S·r`, where `⟨Δ, ∇⟩·r = ⟨Δ, ∇·r⟩`. -/
def rcat (S : SplitSet α) (r : RE α) : SplitSet α := S.map fun s => (s.1, .concat s.2 r)

/-- `(r₁·S)·r₂ = r₁·(S·r₂)`. -/
theorem rcat_lcat (r₁ r₂ : RE α) (S : SplitSet α) :
    rcat (lcat r₁ S) r₂ = lcat r₁ (rcat S r₂) := by
  simp only [lcat, rcat, List.map_map]
  rfl

theorem LS_lcat (r : RE α) (S : SplitSet α) (u v : List σ) :
    LS (lcat r S) u v ↔ ∃ u₁ x, u = u₁ ++ x ∧ L r u₁ ∧ LS S x v := by
  constructor
  · rintro ⟨p, hp, hu, hv⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u₁, x, rfl, h₁, h₂⟩ := hu
    exact ⟨u₁, x, rfl, h₁, s, hs, h₂, hv⟩
  · rintro ⟨u₁, x, rfl, h₁, s, hs, h₂, hv⟩
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, ⟨u₁, x, rfl, h₁, h₂⟩, hv⟩

theorem LS_rcat (S : SplitSet α) (r : RE α) (u v : List σ) :
    LS (rcat S r) u v ↔ ∃ y v₂, v = y ++ v₂ ∧ LS S u y ∧ L r v₂ := by
  constructor
  · rintro ⟨p, hp, hu, hv⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, v₂, rfl, h₁, h₂⟩ := hv
    exact ⟨y, v₂, rfl, ⟨s, hs, hu, h₁⟩, h₂⟩
  · rintro ⟨y, v₂, rfl, ⟨s, hs, hu, h₁⟩, h₂⟩
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, hu, ⟨y, v₂, rfl, h₁, h₂⟩⟩

theorem LS_lcat_rcat (r₁ r₂ : RE α) (S : SplitSet α) (u v : List σ) :
    LS (lcat r₁ (rcat S r₂)) u v ↔
      ∃ u₁ x y v₂, u = u₁ ++ x ∧ v = y ++ v₂ ∧ L r₁ u₁ ∧ LS S x y ∧ L r₂ v₂ := by
  rw [LS_lcat]
  constructor
  · rintro ⟨u₁, x, hu, h₁, hS⟩
    obtain ⟨y, v₂, hv, hxy, h₂⟩ := (LS_rcat S r₂ x v).mp hS
    exact ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩
  · rintro ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩
    exact ⟨u₁, x, hu, h₁, (LS_rcat S r₂ x v).mpr ⟨y, v₂, hv, hxy, h₂⟩⟩

/-! ## Kleene factorization -/

theorem starL_factor_mp {P : List σ → Prop} {w : List σ} (h : starL P w) :
    ∀ {u v : List σ}, w = u ++ v → (u = [] ∧ v = []) ∨
      ∃ u₁ x y v₂, u = u₁ ++ x ∧ v = y ++ v₂ ∧ starL P u₁ ∧ P (x ++ y) ∧ starL P v₂ := by
  induction h with
  | nil =>
      intro u v huv
      exact Or.inl (List.append_eq_nil_iff.mp huv.symm)
  | @step w1 w2 hne hp hs ih =>
      intro u v huv
      rcases List.append_eq_append_iff.mp huv with ⟨as, hu, h2⟩ | ⟨bs, h1, hv⟩
      · rcases ih h2 with ⟨rfl, rfl⟩ | ⟨u₁, x, y, v₂, has, hv, h₁, hxy, h₂⟩
        · refine Or.inr ⟨[], w1, [], [], ?_, rfl, starL.nil, ?_, starL.nil⟩
          · simpa using hu
          · simpa using hp
        · refine Or.inr ⟨w1 ++ u₁, x, y, v₂, ?_, hv, starL.step hne hp h₁, hxy, h₂⟩
          rw [hu, has, List.append_assoc]
      · refine Or.inr ⟨[], u, bs, w2, rfl, hv, starL.nil, ?_, hs⟩
        rw [← h1]
        exact hp

/-- The boundary argument of Lemma [Kleene factorization], with the
factors as words: a nonempty `uv ∈ L(P)*` has a factor in `P` that covers
the boundary between `u` and `v`. -/
theorem starL_factor (P : List σ → Prop) (u v : List σ) :
    starL P (u ++ v) ↔ (u = [] ∧ v = []) ∨
      ∃ u₁ x y v₂, u = u₁ ++ x ∧ v = y ++ v₂ ∧ starL P u₁ ∧ P (x ++ y) ∧ starL P v₂ := by
  constructor
  · intro h
    exact starL_factor_mp h rfl
  · rintro (⟨rfl, rfl⟩ | ⟨u₁, x, y, v₂, rfl, rfl, h₁, hp, h₂⟩)
    · exact starL.nil
    · have h := starL_append h₁ (starL_append (starL_single hp) h₂)
      simpa only [List.append_assoc] using h

/-- Lemma [Kleene factorization], stated with prefixes `u[..i]`
(`u.take i`) and suffixes `u[i..]` (`u.drop i`). -/
theorem kleene_factorization (r : RE α) (u v : List σ) :
    L (.star r) (u ++ v) ↔ u ++ v = [] ∨
      ∃ i j, i ≤ u.length ∧ j ≤ v.length ∧ L (.star r) (u.take i) ∧
        L r (u.drop i ++ v.take j) ∧ L (.star r) (v.drop j) := by
  show starL (L r) (u ++ v) ↔ _
  rw [starL_factor]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨u₁, x, y, v₂, rfl, rfl, h₁, hp, h₂⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨u₁.length, y.length, by simp, by simp, ?_, ?_, ?_⟩
      · rw [List.take_left]
        exact h₁
      · rw [List.drop_left, List.take_left]
        exact hp
      · rw [List.drop_left]
        exact h₂
  · rintro (h | ⟨i, j, -, -, h₁, hp, h₂⟩)
    · exact Or.inl (List.append_eq_nil_iff.mp h)
    · exact Or.inr ⟨u.take i, u.drop i, v.take j, v.drop j, (List.take_append_drop i u).symm,
        (List.take_append_drop j v).symm, h₁, hp, h₂⟩

/-! ## Powers and loops -/

/-- The boundary argument for powers: `uv ∈ Pᵏ` iff `k = 0` and
`u = v = ε`, or `k = i + 1 + j` and the boundary falls into the factor
after the first `i`. -/
theorem powL_factor (P : List σ → Prop) : ∀ (k : Nat) (u v : List σ),
    powL P k (u ++ v) ↔ (k = 0 ∧ u = [] ∧ v = []) ∨
      ∃ i j, k = i + 1 + j ∧ ∃ u₁ x y v₂, u = u₁ ++ x ∧ v = y ++ v₂ ∧
        powL P i u₁ ∧ P (x ++ y) ∧ powL P j v₂
  | 0, u, v => by
      show u ++ v = [] ↔ _
      rw [List.append_eq_nil_iff]
      constructor
      · intro h
        exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨i, j, h, -⟩)
        · exact h
        · omega
  | k + 1, u, v => by
      constructor
      · rintro ⟨w1, w2, huv, hp, hk⟩
        rcases List.append_eq_append_iff.mp huv with ⟨as, hw1, hv⟩ | ⟨bs, hu, hw2⟩
        · refine Or.inr ⟨0, k, by omega, [], u, as, w2, rfl, hv, rfl, ?_, hk⟩
          rw [← hw1]
          exact hp
        · subst hw2
          rcases (powL_factor P k bs v).mp hk with
            ⟨rfl, rfl, rfl⟩ | ⟨i, j, rfl, u₁, x, y, v₂, rfl, hv, h₁, hxy, h₂⟩
          · refine Or.inr ⟨0, 0, rfl, [], w1, [], [], ?_, rfl, rfl, ?_, rfl⟩
            · simpa using hu
            · simpa using hp
          · refine Or.inr ⟨i + 1, j, by omega, w1 ++ u₁, x, y, v₂, ?_, hv,
              ⟨w1, u₁, rfl, hp, h₁⟩, hxy, h₂⟩
            rw [hu, List.append_assoc]
      · rintro (⟨h, -⟩ | ⟨i, j, hk, u₁, x, y, v₂, rfl, rfl, h₁, hxy, h₂⟩)
        · exact absurd h (Nat.succ_ne_zero k)
        · rw [show k + 1 = i + (j + 1) by omega, powL_add]
          exact ⟨u₁, x ++ y ++ v₂, by simp only [List.append_assoc], h₁, x ++ y, v₂,
            by simp only [List.append_assoc], hxy, h₂⟩

/-- `⟨ε, ε⟩` when `lo = 0`, else `{}`. -/
def epsIf (lo : Nat) : SplitSet α := if lo = 0 then [(.eps, .eps)] else []

theorem LS_epsIf (lo : Nat) (u v : List σ) :
    LS (epsIf (α := α) lo) u v ↔ lo = 0 ∧ u = [] ∧ v = [] := by
  unfold epsIf
  split
  · rename_i h
    rw [LS_singleton]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h
    exact ⟨fun h' => absurd h' (LS_nil u v), fun h' => absurd h'.1 h⟩

/-- The split of `r{lo,hi}`, from a split-set `S` of `r`. A word of
`r{lo,hi}` is a product of `k` factors in `r`, `lo ≤ k ≤ hi`. The boundary
falls into the factor after the first `i`, and `k - i - 1` factors follow
it. For a bounded loop this is the loop rule of z3-tacas:
`⟨ε, ε⟩` when `lo = 0`, and `r{i,i}·S·r{lo-i-1, hi-i-1}` for each `i < hi`
(with truncated subtraction). It is right also when `hi < lo`: then every
split has an empty `∇`. An unbounded loop takes the `i < lo` splits with
`r{lo-i-1,}` on the right, and one split `r{lo,}·S·r*` for every `i ≥ lo`. -/
def loopSplit (r : RE α) (S : SplitSet α) (lo : Nat) : Option Nat → SplitSet α
  | some hi => epsIf lo ++ (List.range hi).flatMap fun i =>
      lcat (.loop r i (some i)) (rcat S (.loop r (lo - (i + 1)) (some (hi - (i + 1)))))
  | none => epsIf lo ++ (List.range lo).flatMap (fun i =>
      lcat (.loop r i (some i)) (rcat S (.loop r (lo - (i + 1)) none))) ++
      lcat (.loop r lo none) (rcat S (.star r))

/-! ## Theorem [Factorization] -/

/-- `S` factors `r`: `uv ∈ L(r) ⟺ ⟨u, v⟩ ⊨ S`. -/
def Factors (r : RE α) (S : SplitSet α) : Prop := ∀ u v : List σ, L r (u ++ v) ↔ LS S u v

/-- `σ(ε) = ⟨ε, ε⟩`. -/
theorem factors_eps : Factors (.eps : RE α) [(.eps, .eps)] := by
  intro u v
  rw [LS_singleton]
  exact List.append_eq_nil_iff

/-- `σ(⊥) = {}`. -/
theorem factors_bot : Factors (.bot : RE α) [] :=
  fun u v => ⟨fun h => False.elim h, fun h => absurd h (LS_nil u v)⟩

/-- `σ(α) = {⟨ε, α⟩, ⟨α, ε⟩}`. -/
theorem factors_pred (p : α) : Factors (.pred p) [(.eps, .pred p), (.pred p, .eps)] := by
  intro u v
  simp only [LS_cons, LS_nil, or_false]
  constructor
  · rintro ⟨c, huv, hc⟩
    rcases List.append_eq_singleton_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, c, rfl, hc⟩
    · exact Or.inr ⟨⟨c, rfl, hc⟩, rfl⟩
  · rintro (⟨rfl, c, rfl, hc⟩ | ⟨⟨c, rfl, hc⟩, rfl⟩)
    · exact ⟨c, rfl, hc⟩
    · exact ⟨c, rfl, hc⟩

section Rules

variable {r r₁ r₂ : RE α} {S S₁ S₂ : SplitSet α}

/-- `σ(r₁ ⊔ r₂) = σ(r₁) ∪ σ(r₂)`. -/
theorem factors_union (h₁ : Factors r₁ S₁) (h₂ : Factors r₂ S₂) :
    Factors (.union r₁ r₂) (S₁ ++ S₂) :=
  fun u v => (or_congr (h₁ u v) (h₂ u v)).trans (LS_append S₁ S₂ u v).symm

/-- `σ(r₁ ⊓ r₂) = σ(r₁) ⊓ σ(r₂)`. -/
theorem factors_inter (h₁ : Factors r₁ S₁) (h₂ : Factors r₂ S₂) :
    Factors (.inter r₁ r₂) (interS S₁ S₂) :=
  fun u v => (and_congr (h₁ u v) (h₂ u v)).trans (LS_interS S₁ S₂ u v).symm

/-- `σ(~r) = ~σ(r)`, by the complement lemma `not_LS_iff`. -/
theorem factors_compl (h : Factors r S) : Factors (.compl r) (complS S) :=
  fun u v => (not_congr (h u v)).trans (not_LS_iff S u v)

/-- `S₁ ⊕ S₂ = (S₁ ⊓ ~S₂) ∪ (~S₁ ⊓ S₂)`. -/
def xorS (S₁ S₂ : SplitSet α) : SplitSet α := interS S₁ (complS S₂) ++ interS (complS S₁) S₂

theorem LS_xorS (S₁ S₂ : SplitSet α) (u v : List σ) :
    LS (xorS S₁ S₂) u v ↔ (LS S₁ u v ↔ ¬ LS S₂ u v) := by
  rw [xorS, LS_append, LS_interS, LS_interS, LS_complS, LS_complS]
  by_cases h₁ : LS S₁ u v <;> by_cases h₂ : LS S₂ u v <;> simp [h₁, h₂]

/-- `σ(r₁ ⊕ r₂) = σ(r₁) ⊕ σ(r₂)`. -/
theorem factors_xor (h₁ : Factors r₁ S₁) (h₂ : Factors r₂ S₂) :
    Factors (.xor r₁ r₂) (xorS S₁ S₂) :=
  fun u v => (iff_congr (h₁ u v) (not_congr (h₂ u v))).trans (LS_xorS S₁ S₂ u v).symm

/-- `σ(r₁·r₂) = σ(r₁)·r₂ ∪ r₁·σ(r₂)`. -/
theorem factors_concat (h₁ : Factors r₁ S₁) (h₂ : Factors r₂ S₂) :
    Factors (.concat r₁ r₂) (rcat S₁ r₂ ++ lcat r₁ S₂) := by
  intro u v
  rw [LS_append, LS_rcat, LS_lcat]
  constructor
  · rintro ⟨w1, w2, huv, hw1, hw2⟩
    rcases List.append_eq_append_iff.mp huv with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, rfl⟩
    · exact Or.inl ⟨as, w2, rfl, (h₁ u as).mp hw1, hw2⟩
    · exact Or.inr ⟨w1, bs, rfl, hw1, (h₂ bs v).mp hw2⟩
  · rintro (⟨y, v₂, rfl, hS, hv₂⟩ | ⟨u₁, x, rfl, hu₁, hS⟩)
    · exact ⟨u ++ y, v₂, (List.append_assoc u y v₂).symm, (h₁ u y).mpr hS, hv₂⟩
    · exact ⟨u₁, x ++ v, List.append_assoc u₁ x v, hu₁, (h₂ x v).mpr hS⟩

/-- `σ(r*) = {⟨ε, ε⟩} ∪ r*·σ(r)·r*`, by Lemma [Kleene factorization]. -/
theorem factors_star (h : Factors r S) :
    Factors (.star r) ((.eps, .eps) :: lcat (.star r) (rcat S (.star r))) := by
  intro u v
  rw [LS_cons, LS_lcat_rcat]
  show starL (L r) (u ++ v) ↔ _
  rw [starL_factor]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨u₁, x, y, v₂, hu, hv, h₁, (h x y).mp hxy, h₂⟩
  · rintro (⟨hu, hv⟩ | ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨u₁, x, y, v₂, hu, hv, h₁, (h x y).mpr hxy, h₂⟩

/-- `σ(r{lo,hi}) = loopSplit r σ(r) lo hi`. -/
theorem factors_loop (h : Factors r S) (lo : Nat) (hi : Option Nat) :
    Factors (.loop r lo hi) (loopSplit r S lo hi) := by
  intro u v
  show (∃ k, lo ≤ k ∧ (∀ n, hi = some n → k ≤ n) ∧ powL (L r) k (u ++ v)) ↔ _
  cases hi with
  | some hi =>
      rw [loopSplit, LS_append, LS_epsIf, LS_flatMap]
      constructor
      · rintro ⟨k, hlo, hhi, hk⟩
        have hhi := hhi hi rfl
        rcases (powL_factor _ k u v).mp hk with
          ⟨rfl, hu, hv⟩ | ⟨i, j, rfl, u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩
        · exact Or.inl ⟨by omega, hu, hv⟩
        · refine Or.inr ⟨i, List.mem_range.mpr (by omega), (LS_lcat_rcat _ _ _ u v).mpr
            ⟨u₁, x, y, v₂, hu, hv, loopL_exact.mpr h₁, (h x y).mp hxy,
              ⟨j, by omega, fun n hn => by cases hn; omega, h₂⟩⟩⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨i, hi', hS⟩)
        · exact ⟨0, Nat.le_refl 0, fun _ _ => Nat.zero_le _, rfl⟩
        · obtain ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, ⟨j, hj1, hj2, h₂⟩⟩ :=
            (LS_lcat_rcat _ _ _ u v).mp hS
          have hj2 := hj2 _ rfl
          have hi' := List.mem_range.mp hi'
          exact ⟨i + 1 + j, by omega, fun n hn => by cases hn; omega,
            (powL_factor _ _ _ _).mpr (Or.inr ⟨i, j, rfl, u₁, x, y, v₂, hu, hv,
              loopL_exact.mp h₁, (h x y).mpr hxy, h₂⟩)⟩
  | none =>
      rw [loopSplit, LS_append, LS_append, LS_epsIf, LS_flatMap, LS_lcat_rcat]
      constructor
      · rintro ⟨k, hlo, -, hk⟩
        rcases (powL_factor _ k u v).mp hk with
          ⟨rfl, hu, hv⟩ | ⟨i, j, rfl, u₁, x, y, v₂, hu, hv, h₁, hxy, h₂⟩
        · exact Or.inl (Or.inl ⟨by omega, hu, hv⟩)
        · by_cases hil : i < lo
          · exact Or.inl (Or.inr ⟨i, List.mem_range.mpr hil, (LS_lcat_rcat _ _ _ u v).mpr
              ⟨u₁, x, y, v₂, hu, hv, loopL_exact.mpr h₁, (h x y).mp hxy,
                ⟨j, by omega, (fun _ hn => nomatch hn), h₂⟩⟩⟩)
          · exact Or.inr ⟨u₁, x, y, v₂, hu, hv, ⟨i, by omega, (fun _ hn => nomatch hn), h₁⟩,
              (h x y).mp hxy, starL_iff_powL.mpr ⟨j, h₂⟩⟩
      · rintro ((⟨rfl, rfl, rfl⟩ | ⟨i, hi', hS⟩) |
          ⟨u₁, x, y, v₂, hu, hv, ⟨i, hi, -, h₁⟩, hxy, h₂⟩)
        · exact ⟨0, Nat.le_refl 0, (fun _ hn => nomatch hn), rfl⟩
        · obtain ⟨u₁, x, y, v₂, hu, hv, h₁, hxy, ⟨j, hj1, -, h₂⟩⟩ :=
            (LS_lcat_rcat _ _ _ u v).mp hS
          have hi' := List.mem_range.mp hi'
          exact ⟨i + 1 + j, by omega, (fun _ hn => nomatch hn),
            (powL_factor _ _ _ _).mpr (Or.inr ⟨i, j, rfl, u₁, x, y, v₂, hu, hv,
              loopL_exact.mp h₁, (h x y).mpr hxy, h₂⟩)⟩
        · obtain ⟨j, h₂⟩ := starL_iff_powL.mp h₂
          exact ⟨i + 1 + j, by omega, (fun _ hn => nomatch hn),
            (powL_factor _ _ _ _).mpr (Or.inr ⟨i, j, rfl, u₁, x, y, v₂, hu, hv, h₁,
              (h x y).mpr hxy, h₂⟩)⟩

/-- A split-set of `r` is one of every regex with the language of `r`. -/
theorem Factors.congr {r' : RE α} (hr : ∀ w : List σ, L r w ↔ L r' w) (h : Factors r S) :
    Factors r' S :=
  fun u v => (hr (u ++ v)).symm.trans (h u v)

/-- A split-set equivalent to one of `r` is one of `r`. -/
theorem Factors.equiv {S' : SplitSet α} (hS : ∀ u v : List σ, LS S u v ↔ LS S' u v)
    (h : Factors r S) : Factors r S' :=
  fun u v => (h u v).trans (hS u v)

/-- The rule `σ(.*) = ⟨.*, .*⟩` of z3-tacas. -/
theorem factors_fullSeq : Factors (RE.fullSeq : RE α) [(RE.fullSeq, RE.fullSeq)] := by
  intro u v
  rw [LS_singleton]
  exact ⟨fun _ => ⟨L_fullSeq u, L_fullSeq v⟩, fun _ => L_fullSeq _⟩

/-- The rule `σ(r⁺) = r*·σ(r)·r*` of z3-tacas, with `r⁺ = r·r*`. -/
theorem factors_plus (h : Factors r S) :
    Factors (.concat r (.star r)) (lcat (.star r) (rcat S (.star r))) := by
  intro u v
  rw [LS_lcat_rcat]
  constructor
  · rintro ⟨w1, w2, huv, hw1, hw2⟩
    rcases List.append_eq_append_iff.mp huv with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, rfl⟩
    · exact ⟨[], u, as, w2, rfl, rfl, starL.nil, (h u as).mp hw1, hw2⟩
    · rcases (starL_factor _ bs v).mp hw2 with
        ⟨rfl, rfl⟩ | ⟨u₁, x, y, v₂, rfl, rfl, h₁, hxy, h₂⟩
      · exact ⟨[], w1, [], [], by simp, rfl, starL.nil, (h w1 []).mp (by simpa using hw1), starL.nil⟩
      · exact ⟨w1 ++ u₁, x, y, v₂, by simp only [List.append_assoc], rfl,
          starL_append (starL_single hw1) h₁, (h x y).mp hxy, h₂⟩
  · rintro ⟨u₁, x, y, v₂, rfl, rfl, h₁, hxy, h₂⟩
    have hxy := (h x y).mpr hxy
    cases h₁ with
    | nil => exact ⟨x ++ y, v₂, by simp only [List.nil_append, List.append_assoc], hxy, h₂⟩
    | @step w1 w2 _ hp hs =>
        exact ⟨w1, w2 ++ (x ++ y) ++ v₂, by simp only [List.append_assoc], hp,
          starL_append (starL_append hs (starL_single hxy)) h₂⟩

end Rules

/-- The algebraic split `σ(r)`, by its structural rules, extended to
`⊥`, `⊕` and loops. -/
def splitA : RE α → SplitSet α
  | .eps => [(.eps, .eps)]
  | .bot => []
  | .pred p => [(.eps, .pred p), (.pred p, .eps)]
  | .union r s => splitA r ++ splitA s
  | .inter r s => interS (splitA r) (splitA s)
  | .concat r s => rcat (splitA r) s ++ lcat r (splitA s)
  | .star r => (.eps, .eps) :: lcat (.star r) (rcat (splitA r) (.star r))
  | .compl r => complS (splitA r)
  | .xor r s => xorS (splitA r) (splitA s)
  | .loop r lo hi => loopSplit r (splitA r) lo hi

theorem splitA_factors : ∀ r : RE α, Factors (σ := σ) r (splitA r)
  | .eps => factors_eps
  | .bot => factors_bot
  | .pred p => factors_pred p
  | .union r s => factors_union (splitA_factors r) (splitA_factors s)
  | .inter r s => factors_inter (splitA_factors r) (splitA_factors s)
  | .concat r s => factors_concat (splitA_factors r) (splitA_factors s)
  | .star r => factors_star (splitA_factors r)
  | .compl r => factors_compl (splitA_factors r)
  | .xor r s => factors_xor (splitA_factors r) (splitA_factors s)
  | .loop r lo hi => factors_loop (splitA_factors r) lo hi

/-- Theorem [Factorization]: `uv ∈ L(r) ⟺ ⟨u, v⟩ ⊨ σ(r)`. -/
theorem splitA_correct (r : RE α) (u v : List σ) : L r (u ++ v) ↔ LS (splitA r) u v :=
  splitA_factors r u v

/-! ## Linear forms and the derivative rule -/

/-- A linear form as a split-set: the branch `(β, ℓ)` is the split
`⟨β, ℓ⟩`, with the guard `β` read as a one-letter regex. -/
def lfSplit (l : List (α × RE α)) : SplitSet α := l.map fun p => (.pred p.1, p.2)

theorem LS_lfSplit (l : List (α × RE α)) (u v : List σ) :
    LS (lfSplit l) u v ↔ ∃ c, u = [c] ∧ ∃ p ∈ l, EBA.models p.1 c = true ∧ L p.2 v := by
  constructor
  · rintro ⟨s, hs, hu, hv⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, rfl, hc⟩ := hu
    exact ⟨c, rfl, p, hp, hc, hv⟩
  · rintro ⟨c, rfl, p, hp, hc, hv⟩
    exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ⟨c, rfl, hc⟩, hv⟩

/-- `LF(δ(r)) ≡ σ(r) ⊓ ⟨., .*⟩`: the linear form of the symbolic
derivative of `r` is a split-set of `r` for the splits whose left side is
one letter. -/
theorem LF_split (r : RE α) (u v : List σ) :
    LS (lfSplit (LF (sder (σ := σ) r))) u v ↔
      LS (interS (splitA r) [(allChar, RE.fullSeq)]) u v := by
  rw [LS_lfSplit, LS_interS, LS_singleton, ← splitA_correct, L_allChar]
  constructor
  · rintro ⟨c, rfl, h⟩
    exact ⟨(derivative_cofactors_correct r c v).mp h, rfl, L_fullSeq v⟩
  · rintro ⟨h, hu, -⟩
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hu
    exact ⟨c, rfl, (derivative_cofactors_correct r c v).mpr h⟩

/-- `w ∈ L(β·ℓ)` iff `w = c·w'` with `c ∈ β` and `w' ∈ L(ℓ)`. -/
theorem L_concat_pred (a : α) (ℓ : RE α) (w : List σ) :
    L (.concat (.pred a) ℓ) w ↔ ∃ c w', w = c :: w' ∧ EBA.models a c = true ∧ L ℓ w' := by
  constructor
  · rintro ⟨w1, w2, rfl, ⟨c, rfl, hc⟩, h⟩
    exact ⟨c, w2, rfl, hc, h⟩
  · rintro ⟨c, w', rfl, hc, h⟩
    exact ⟨[c], w', rfl, ⟨c, rfl, hc⟩, h⟩

/-- The unfolding of `r` by its derivative: `w ∈ L(r)` iff `w = ε` and `r`
is nullable, or `w = c·w'` with `c ∈ β` and `w' ∈ L(ℓ)` for a branch
`(β, ℓ)` of `LF(δ(r))`. -/
theorem L_iff_cofactors (r : RE α) (w : List σ) :
    L r w ↔ (w = [] ∧ null r = true) ∨
      ∃ c w', w = c :: w' ∧ ∃ p ∈ LF (sder (σ := σ) r), EBA.models p.1 c = true ∧ L p.2 w' := by
  cases w with
  | nil =>
      rw [null_correct (σ := σ)]
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨c, w', h, -⟩)
        · exact h
        · cases h
  | cons c w =>
      rw [← derivative_cofactors_correct r c w]
      constructor
      · exact fun h => Or.inr ⟨c, w, rfl, h⟩
      · rintro (⟨h, -⟩ | ⟨c', w', h, hp⟩)
        · cases h
        · cases h
          exact hp

/-- `E(r)`: `⟨ε, ε⟩` when `r` is nullable, else `{}`. -/
def nullSplit (r : RE α) : SplitSet α := if null r then [(.eps, .eps)] else []

theorem LS_nullSplit (r : RE α) (u v : List σ) :
    LS (nullSplit r) u v ↔ u ++ v = [] ∧ null r = true := by
  unfold nullSplit
  split
  · rename_i h
    exact (factors_eps u v).symm.trans ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · rename_i h
    exact ⟨fun h' => absurd h' (LS_nil u v), fun h' => absurd h'.2 h⟩

/-- The derivative rule. `r` has the language of
`E(r) ⊔ ⨆ {β·ℓ | (β, ℓ) ∈ LF(δ(r))}` (`L_iff_cofactors`), whose structural
split is `E(r) ∪ ⋃ {σ(β)·ℓ ∪ β·σ(ℓ) | (β, ℓ) ∈ LF(δ(r))}`, with
`σ(β) = {⟨ε, β⟩, ⟨β, ε⟩}`. The targets `ℓ` are split by `T`. -/
def derivSplit (r : RE α) (T : RE α → SplitSet α) : SplitSet α :=
  nullSplit r ++ (LF (sder (σ := σ) r)).flatMap fun p =>
    rcat [(.eps, .pred p.1), (.pred p.1, .eps)] p.2 ++ lcat (.pred p.1) (T p.2)

/-- The derivative rule is sound when `T` splits the targets. -/
theorem factors_deriv {r : RE α} {T : RE α → SplitSet α}
    (hT : ∀ p ∈ LF (sder (σ := σ) r), Factors (σ := σ) p.2 (T p.2)) :
    Factors (σ := σ) r (derivSplit (σ := σ) r T) := by
  intro u v
  rw [L_iff_cofactors r (u ++ v), derivSplit, LS_append, LS_nullSplit, LS_flatMap]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, w', h, p, hp, hc, hw'⟩
    refine ⟨p, hp, (factors_concat (factors_pred p.1) (hT p hp) u v).mp ?_⟩
    rw [h, L_concat_pred]
    exact ⟨c, w', rfl, hc, hw'⟩
  · rintro ⟨p, hp, hS⟩
    obtain ⟨c, w', h, hc, hw'⟩ := (L_concat_pred p.1 p.2 (u ++ v)).mp
      ((factors_concat (factors_pred p.1) (hT p hp) u v).mpr hS)
    exact ⟨c, w', h, p, hp, hc, hw'⟩

/-- One round of the split with the derivative rule: the derivative rule,
with the targets split by `T`, at the regexes that `pol` selects, and the
structural rules of `splitA` elsewhere. -/
def splitStep (pol : RE α → Bool) (T : RE α → SplitSet α) (r : RE α) : SplitSet α :=
  if pol r then derivSplit (σ := σ) r T else
    match r with
    | .eps => [(.eps, .eps)]
    | .bot => []
    | .pred p => [(.eps, .pred p), (.pred p, .eps)]
    | .union r s => splitStep pol T r ++ splitStep pol T s
    | .inter r s => interS (splitStep pol T r) (splitStep pol T s)
    | .concat r s => rcat (splitStep pol T r) s ++ lcat r (splitStep pol T s)
    | .star r => (.eps, .eps) :: lcat (.star r) (rcat (splitStep pol T r) (.star r))
    | .compl r => complS (splitStep pol T r)
    | .xor r s => xorS (splitStep pol T r) (splitStep pol T s)
    | .loop r lo hi => loopSplit r (splitStep pol T r) lo hi

theorem factors_ite {r : RE α} {c : Prop} [Decidable c] {S₁ S₂ : SplitSet α}
    (h₁ : Factors (σ := σ) r S₁) (h₂ : Factors (σ := σ) r S₂) :
    Factors (σ := σ) r (if c then S₁ else S₂) := by
  split
  · exact h₁
  · exact h₂

theorem splitStep_factors (pol : RE α → Bool) {T : RE α → SplitSet α}
    (hT : ∀ s, Factors (σ := σ) s (T s)) (r : RE α) :
    Factors (σ := σ) r (splitStep (σ := σ) pol T r) := by
  have hD : ∀ r : RE α, Factors (σ := σ) r (derivSplit (σ := σ) r T) :=
    fun _ => factors_deriv fun p _ => hT p.2
  induction r with
  | eps => rw [splitStep]; exact factors_ite (hD _) factors_eps
  | bot => rw [splitStep]; exact factors_ite (hD _) factors_bot
  | pred p => rw [splitStep]; exact factors_ite (hD _) (factors_pred p)
  | union r s ihr ihs => rw [splitStep]; exact factors_ite (hD _) (factors_union ihr ihs)
  | inter r s ihr ihs => rw [splitStep]; exact factors_ite (hD _) (factors_inter ihr ihs)
  | concat r s ihr ihs => rw [splitStep]; exact factors_ite (hD _) (factors_concat ihr ihs)
  | star r ih => rw [splitStep]; exact factors_ite (hD _) (factors_star ih)
  | compl r ih => rw [splitStep]; exact factors_ite (hD _) (factors_compl ih)
  | xor r s ihr ihs => rw [splitStep]; exact factors_ite (hD _) (factors_xor ihr ihs)
  | loop r lo hi ih => rw [splitStep]; exact factors_ite (hD _) (factors_loop ih lo hi)

/-- The split with the derivative rule nested up to `n` deep, at the
regexes that `pol` selects; below that the targets are split by `splitA`. -/
def splitD (pol : RE α → Bool) : Nat → RE α → SplitSet α
  | 0 => splitA
  | n + 1 => splitStep (σ := σ) pol (splitD pol n)

/-- Theorem [Factorization] for the split with the derivative rule, for
every policy and depth. -/
theorem splitD_factors (pol : RE α → Bool) :
    ∀ (n : Nat) (r : RE α), Factors (σ := σ) r (splitD (σ := σ) pol n r)
  | 0, r => splitA_factors r
  | n + 1, r => splitStep_factors pol (splitD_factors pol n) r

/-! ## Simplification

The rewrites that keep a split-set small, as lemmas: each one preserves
`⟨u, v⟩ ⊨ S` for all `u` and `v`, so by `Factors.equiv` it may be applied
to any split-set of `r`, in any order. -/

/-- Any two split-sets of `r` are equivalent. -/
theorem Factors.unique {r : RE α} {S S' : SplitSet α} (h : Factors (σ := σ) r S)
    (h' : Factors (σ := σ) r S') (u v : List σ) : LS S u v ↔ LS S' u v :=
  (h u v).symm.trans (h' u v)

/-- `⊨` depends only on the members of a split-set. -/
theorem LS_mono {S S' : SplitSet α} (h : ∀ s ∈ S, s ∈ S') {u v : List σ} :
    LS S u v → LS S' u v :=
  fun ⟨s, hs, h'⟩ => ⟨s, h s hs, h'⟩

theorem LS_perm {S S' : SplitSet α} (h : S.Perm S') (u v : List σ) :
    LS S u v ↔ LS S' u v :=
  ⟨LS_mono fun _ => h.mem_iff.mp, LS_mono fun _ => h.mem_iff.mpr⟩

/-- Drop the splits with a side `⊥`. -/
def dropBot (S : SplitSet α) : SplitSet α := S.filter fun s => !(s.1.isEmpty || s.2.isEmpty)

theorem LS_dropBot (S : SplitSet α) (u v : List σ) : LS (dropBot S) u v ↔ LS S u v := by
  constructor
  · exact LS_mono fun s hs => (List.mem_filter.mp hs).1
  · rintro ⟨s, hs, h₁, h₂⟩
    have e₁ : s.1.isEmpty = false := by
      cases h : s.1.isEmpty
      · rfl
      · rw [RE.isEmpty_true_iff.mp h] at h₁
        exact (h₁ : False).elim
    have e₂ : s.2.isEmpty = false := by
      cases h : s.2.isEmpty
      · rfl
      · rw [RE.isEmpty_true_iff.mp h] at h₂
        exact (h₂ : False).elim
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, h₁, h₂⟩
    rw [e₁, e₂]
    rfl

/-- Merge on equal left sides: `{⟨Δ, ∇₁⟩, ⟨Δ, ∇₂⟩} ≡ ⟨Δ, ∇₁ ⊔ ∇₂⟩`. -/
theorem LS_merge_left (d n₁ n₂ : RE α) (S : SplitSet α) (u v : List σ) :
    LS ((d, n₁) :: (d, n₂) :: S) u v ↔ LS ((d, .union n₁ n₂) :: S) u v := by
  simp only [LS_cons]
  constructor
  · rintro (⟨hd, hn⟩ | ⟨hd, hn⟩ | h)
    · exact Or.inl ⟨hd, Or.inl hn⟩
    · exact Or.inl ⟨hd, Or.inr hn⟩
    · exact Or.inr h
  · rintro (⟨hd, hn | hn⟩ | h)
    · exact Or.inl ⟨hd, hn⟩
    · exact Or.inr (Or.inl ⟨hd, hn⟩)
    · exact Or.inr (Or.inr h)

/-- Merge on equal right sides: `{⟨Δ₁, ∇⟩, ⟨Δ₂, ∇⟩} ≡ ⟨Δ₁ ⊔ Δ₂, ∇⟩`. -/
theorem LS_merge_right (d₁ d₂ n : RE α) (S : SplitSet α) (u v : List σ) :
    LS ((d₁, n) :: (d₂, n) :: S) u v ↔ LS ((.union d₁ d₂, n) :: S) u v := by
  simp only [LS_cons]
  constructor
  · rintro (⟨hd, hn⟩ | ⟨hd, hn⟩ | h)
    · exact Or.inl ⟨Or.inl hd, hn⟩
    · exact Or.inl ⟨Or.inr hd, hn⟩
    · exact Or.inr h
  · rintro (⟨hd | hd, hn⟩ | h)
    · exact Or.inl ⟨hd, hn⟩
    · exact Or.inr (Or.inl ⟨hd, hn⟩)
    · exact Or.inr (Or.inr h)

/-- Subsumption: a split `s` whose sides are contained in those of
another split `t` of the split-set may be dropped. -/
theorem LS_subsume {s t : RE α × RE α} {S₁ S₂ : SplitSet α}
    (h₁ : ∀ w : List σ, L s.1 w → L t.1 w) (h₂ : ∀ w : List σ, L s.2 w → L t.2 w)
    (ht : t ∈ S₁ ++ S₂) (u v : List σ) : LS (S₁ ++ s :: S₂) u v ↔ LS (S₁ ++ S₂) u v := by
  rw [LS_append, LS_cons, LS_append]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact (LS_append S₁ S₂ u v).mp ⟨t, ht, h₁ u h.1, h₂ v h.2⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Subsumption by the syntactic inclusion test `isSubset`
(`seq_subset::is_subset`). -/
theorem LS_subsume_isSubset [DecidableEq α] {s t : RE α × RE α} {S₁ S₂ : SplitSet α}
    (h₁ : isSubset s.1 t.1 = true) (h₂ : isSubset s.2 t.2 = true) (ht : t ∈ S₁ ++ S₂)
    (u v : List σ) : LS (S₁ ++ s :: S₂) u v ↔ LS (S₁ ++ S₂) u v :=
  LS_subsume (isSubset_sound h₁) (isSubset_sound h₂) ht u v

/-! ## Splitting a membership

The key application of Theorem [Factorization]: `x·u ∈ r` splits into
`x ∈ Δ` and `u ∈ ∇` over the splits `⟨Δ, ∇⟩` of `r`, and a word `c` at the
start of `u` moves into `∇` as the derivative `δ_c(∇)`. -/

/-- The derivative by the word `c` of the right sides: `⟨Δ, δ_c(∇)⟩` for
each split `⟨Δ, ∇⟩` of `S`. -/
def derivR (c : List σ) (S : SplitSet α) : SplitSet α :=
  S.map fun s => (s.1, derivWord c s.2)

theorem LS_derivR (c : List σ) (S : SplitSet α) (u v : List σ) :
    LS (derivR c S) u v ↔ LS S u (c ++ v) := by
  constructor
  · rintro ⟨s', hs', h₁, h₂⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    exact ⟨s, hs, h₁, (derivWord_correct c s.2 v).mp h₂⟩
  · rintro ⟨s, hs, h₁, h₂⟩
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, h₁, (derivWord_correct c s.2 v).mpr h₂⟩

/-- `h·c·t ∈ L(r)` iff some split `⟨Δ, ∇⟩` of a split-set of `r` has
`h ∈ L(Δ)` and `t ∈ L(δ_c(∇))`; the splits with a side `⊥` may be
dropped. This is the regex factorization rule of nseq on z3-tacas, for
the values `h`, `c` and `t` of the subject's head, constant run and
tail. -/
theorem factor_membership {r : RE α} {S : SplitSet α} (hS : Factors (σ := σ) r S)
    (h c t : List σ) : L r (h ++ c ++ t) ↔ LS (dropBot (derivR c S)) h t := by
  rw [LS_dropBot, LS_derivR, List.append_assoc]
  exact hS h (c ++ t)

/-! ## The decision procedure with the algebraic split -/

/-- The operations of `Decide` with a split function `τ` that returns
split-sets: the right sides of primitive constraints are regexes. -/
def splitOps (τ : RE α → SplitSet α) (wit : List (RE α) → Option (List σ)) :
    Ops σ (RE α) (RE α) where
  Lr := L
  Ld := L
  der a r := derivative a r
  null := null
  compl := RE.compl
  split := τ
  ofR := id
  witness := wit

theorem splitOps_correct {τ : RE α → SplitSet α} {wit : List (RE α) → Option (List σ)}
    (hs : ∀ r, Factors (σ := σ) r (τ r)) (hw : WitnessExact L wit) :
    (splitOps τ wit).Correct :=
  ⟨fun a r v => derivative_correct r a v, fun r => null_correct r, fun r u v => hs r u v,
    fun _ _ => Iff.rfl, hw⟩

theorem splitOps_complCorrect (τ : RE α → SplitSet α) (wit : List (RE α) → Option (List σ)) :
    (splitOps τ wit).ComplCorrect :=
  fun _ _ => Iff.rfl

/-- Theorem [Decision procedure] with a split that factors. -/
theorem splitOps_decide {X : Type} [DecidableEq X] {τ : RE α → SplitSet α}
    {wit : List (RE α) → Option (List σ)} (hs : ∀ r, Factors (σ := σ) r (τ r))
    (hw : WitnessExact L wit) {Φ : List (Term σ X × RE α)} :
    (splitOps τ wit).decide Φ = true ↔ ∃ θ : X → List σ, ∀ p ∈ Φ, L p.2 (Term.eval θ p.1) :=
  Ops.decide_correct (splitOps_correct hs hw)

/-- Theorem [Decision procedure] with a split that factors, for Boolean
combinations. -/
theorem splitOps_decideB {X : Type} [DecidableEq X] {τ : RE α → SplitSet α}
    {wit : List (RE α) → Option (List σ)} (hs : ∀ r, Factors (σ := σ) r (τ r))
    (hw : WitnessExact L wit) {f : MForm σ X (RE α)} :
    (splitOps τ wit).decideB f = true ↔ ∃ θ : X → List σ, f.Holds L θ :=
  Ops.decideB_correct (splitOps_correct hs hw) (splitOps_complCorrect τ wit)

/-- Theorem [Decision procedure] with the algebraic split `σ`. -/
theorem splitA_decide {X : Type} [DecidableEq X] {wit : List (RE α) → Option (List σ)}
    (hw : WitnessExact L wit) {Φ : List (Term σ X × RE α)} :
    (splitOps splitA wit).decide Φ = true ↔ ∃ θ : X → List σ, ∀ p ∈ Φ, L p.2 (Term.eval θ p.1) :=
  splitOps_decide splitA_factors hw

/-- Theorem [Decision procedure] with the derivative rule, for every policy
and depth. -/
theorem splitD_decide {X : Type} [DecidableEq X] (pol : RE α → Bool) (n : Nat)
    {wit : List (RE α) → Option (List σ)} (hw : WitnessExact L wit)
    {Φ : List (Term σ X × RE α)} :
    (splitOps (splitD (σ := σ) pol n) wit).decide Φ = true ↔
      ∃ θ : X → List σ, ∀ p ∈ Φ, L p.2 (Term.eval θ p.1) :=
  splitOps_decide (splitD_factors pol n) hw

/-! ## Examples

For predicates `a` and `b`. -/

section Examples

variable (a b : α)

/-- `σ(ab) ≡ {⟨ε, ab⟩, ⟨a, b⟩, ⟨ab, ε⟩}`. `splitA` gives four splits:
`⟨a, ε·b⟩` and `⟨a·ε, b⟩` both stand for `⟨a, b⟩`. -/
theorem factors_ab : Factors (σ := σ) (.concat (.pred a) (.pred b))
    [(.eps, .concat (.pred a) (.pred b)), (.pred a, .pred b),
      (.concat (.pred a) (.pred b), .eps)] := by
  refine Factors.equiv ?_ (splitA_factors _)
  intro u v
  simp only [splitA, rcat, lcat, List.map, List.cons_append, List.nil_append, LS_cons, LS_nil,
    or_false, L_concat_eps_left, L_concat_eps_right]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- `σ(a*) ≡ ⟨a*, a*⟩`: the three splits `⟨ε, ε⟩`, `⟨a*, a⁺⟩` and
`⟨a⁺, a*⟩` merge. -/
theorem factors_star_pred :
    Factors (σ := σ) (.star (.pred a)) [(.star (.pred a), .star (.pred a))] := by
  intro u v
  rw [LS_singleton, SeqRegular.L_star_pred, SeqRegular.L_star_pred, SeqRegular.L_star_pred,
    List.forall_mem_append]

/-- The merge for the splits that `splitA` gives,
`{⟨ε, ε⟩, ⟨a*·ε, a·a*⟩, ⟨a*·a, ε·a*⟩}`. -/
theorem splitA_star_pred (u v : List σ) :
    LS (splitA (.star (.pred a))) u v ↔ LS [(.star (.pred a), .star (.pred a))] u v :=
  Factors.unique (splitA_factors _) (factors_star_pred a) u v

/-- Naively, `σ(~a*)` has `2³ = 8` splits: the complement of the three
splits of `σ(a*)`. -/
theorem splitA_compl_star_length : (splitA (.compl (.star (.pred a)))).length = 8 := rfl

/-- `σ(~a*) ≡ {⟨~a*, .*⟩, ⟨.*, ~a*⟩}`: `uv ∉ L(a*)` iff `u` or `v` has a
letter that is not an `a`. -/
theorem factors_compl_star_pred : Factors (σ := σ) (.compl (.star (.pred a)))
    [(.compl (.star (.pred a)), RE.fullSeq), (RE.fullSeq, .compl (.star (.pred a)))] :=
  factors_compl (factors_star_pred a)

/-- The eight splits of `σ(~a*)` are equivalent to two. -/
theorem splitA_compl_star_pred (u v : List σ) :
    LS (splitA (.compl (.star (.pred a)))) u v ↔
      LS [(.compl (.star (.pred a)), RE.fullSeq), (RE.fullSeq, .compl (.star (.pred a)))] u v :=
  Factors.unique (splitA_factors _) (factors_compl_star_pred a) u v

/-- The subsumption example: of the four splits
`σ(~a*)·b ∪ (~a*)·σ(b)`, the split `⟨~a*, b⟩` is subsumed by
`⟨~a*, .*b⟩`. -/
theorem factors_compl_star_concat :
    Factors (σ := σ) (.concat (.compl (.star (.pred a))) (.pred b))
      [(.compl (.star (.pred a)), .concat RE.fullSeq (.pred b)),
        (RE.fullSeq, .concat (.compl (.star (.pred a))) (.pred b)),
        (.concat (.compl (.star (.pred a))) (.pred b), .eps)] := by
  refine Factors.equiv ?_ (factors_concat (factors_compl_star_pred a) (factors_pred b))
  intro u v
  refine LS_subsume (S₁ := [_, _]) (t := (.compl (.star (.pred a)), .concat RE.fullSeq (.pred b)))
    (fun w h => (L_concat_eps_right _ w).mp h) (fun w h => ⟨[], w, rfl, L_fullSeq [], h⟩)
    (List.mem_cons_self ..) u v

/-- `σ(a*b*) ≡ {⟨a*, a*b*⟩, ⟨a*b*, b*⟩}`, the example of the
implementation section. -/
theorem factors_star_star : Factors (σ := σ) (.concat (.star (.pred a)) (.star (.pred b)))
    [(.star (.pred a), .concat (.star (.pred a)) (.star (.pred b))),
      (.concat (.star (.pred a)) (.star (.pred b)), .star (.pred b))] :=
  factors_concat (factors_star_pred a) (factors_star_pred b)

end Examples

end Z3SeqProofs.Resplit
