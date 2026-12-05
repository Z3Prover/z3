import Z3SeqProofs.LinearForm
import Z3SeqProofs.SmartXor

/-
Antimirov-mode symbolic derivatives: an alternate construction of `sder`
matching `derive_core`'s `derivative_kind::antimirov_t` behavior
(src/ast/rewriter/seq_derive.cpp's `mk_deriv_concat_core`/`mk_inter_core`),
as opposed to the (default) Brzozowski-mode `sder` already in
`LinearForm.lean`.

Antimirov mode is a specific normal-form choice that exposes
nondeterminism rather than eagerly merging it, which is typically more
efficient for symbolic search and can avoid the state-space explosion a
powerset-style (Brzozowski/DFA) construction otherwise hits for some
regex classes. Concretely, wherever Brzozowski mode would combine two
derivative states into one (deterministic) combined state via a Boolean
operator — e.g. intersecting or concatenating with a state that is
itself a union of alternatives — Antimirov mode instead *distributes*
that operator over the union first, keeping each alternative as its own
leaf. This needs two "distribute over union" laws:

  (p|s)·tail ≡ p·tail | s·tail      (`mk_deriv_concat_core`, one-sided:
                                      only the head of a concat is ever a
                                      derivative state in this position)
  (p|s)∩b ≡ (p∩b)|(s∩b),  a∩(p|s) ≡ (a∩p)|(a∩s)   (`mk_inter_core`,
                                                     two-sided)

Combined with the leaf-splitting already proved sound in
`LinearForm.lean` (`LF_split_sound`/`LF_split_concat_sound`, which turn
an exposed union leaf into separate `(guard, state)` branches), this is
what gives Antimirov mode its characteristic shape: a symbolic *NFA* of
partial derivatives, incrementally unfolded one derivative step at a
time, each state a single alternative rather than a Brzozowski-style
combined state — trading determinism for a representation that can stay
asymptotically smaller on regex classes where the Brzozowski/DFA-style
construction blows up.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

-- Intersection distributes over union on the left: `(p|s)∩b ≡ (p∩b)|(s∩b)`.
theorem L_inter_union_distrib_left (p s b : RE α) (v : List σ) :
    L (.inter (.union p s) b : RE α) v ↔
    L (.union (.inter p b) (.inter s b) : RE α) v := by
  simp only [L]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr h1, h2⟩

-- Intersection distributes over union on the right: `a∩(p|s) ≡ (a∩p)|(a∩s)`.
theorem L_inter_union_distrib_right (a p s : RE α) (v : List σ) :
    L (.inter a (.union p s) : RE α) v ↔
    L (.union (.inter a p) (.inter a s) : RE α) v := by
  simp only [L]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2⟩

/-- One-sided "distribute concat over union", matching
`mk_deriv_concat_core`'s antimirov-only rewrite: only the head of the
concat is ever checked (a derivative-engine tail is never itself
rewritten this way). -/
def distribConcat : RE α → RE α → RE α
  | .union p s, b => .union (distribConcat p b) (distribConcat s b)
  | a, b => .concat a b

theorem distribConcat_correct (a b : RE α) (v : List σ) :
    L (distribConcat a b) v ↔ L (.concat a b : RE α) v := by
  induction a generalizing b with
  | union p s ihp ihs =>
      show L (.union (distribConcat p b) (distribConcat s b)) v ↔
        L (.concat (.union p s) b) v
      rw [L_concat_union_distrib]
      simp only [L, ihp, ihs]
  | _ => rfl

theorem RE.size_asUnion_some_left {r p s : RE α} (h : r.asUnion = some (p, s)) :
    p.size < r.size := by
  rw [RE.asUnion_eq_some_iff] at h; subst h; simp only [RE.size]; have := RE.size_pos s; omega

theorem RE.size_asUnion_some_right {r p s : RE α} (h : r.asUnion = some (p, s)) :
    s.size < r.size := by
  rw [RE.asUnion_eq_some_iff] at h; subst h; simp only [RE.size]; have := RE.size_pos p; omega

/-- Two-sided "distribute intersection over union", matching
`mk_inter_core`'s antimirov-only rewrite: either operand may be a union.
Matches on `a.asUnion`/`b.asUnion` (`SmartUnion.lean`) rather than on
`a`/`b` directly, for the same reason `smartXor` matches on `asCompl`
(`SmartXor.lean`): so hypotheses from destructuring
`a.asUnion`/`b.asUnion` can drive the same reduction `simp` needs in the
correctness proof below, without eliminating `a`/`b` from context. -/
def distribInter : RE α → RE α → RE α
  | a, b =>
      match _h1 : a.asUnion with
      | some (p, s) => .union (distribInter p b) (distribInter s b)
      | none =>
          match _h2 : b.asUnion with
          | some (p, s) => .union (distribInter a p) (distribInter a s)
          | none => .inter a b
termination_by a b => a.size + b.size
decreasing_by
  all_goals first
    | (have := RE.size_asUnion_some_left _h1; omega)
    | (have := RE.size_asUnion_some_right _h1; omega)
    | (have := RE.size_asUnion_some_left _h2; omega)
    | (have := RE.size_asUnion_some_right _h2; omega)

set_option linter.unusedSimpArgs false in
theorem distribInter_correct_aux : ∀ (n : Nat) (a b : RE α), a.size + b.size ≤ n →
    ∀ (v : List σ), L (distribInter a b) v ↔ L (.inter a b : RE α) v := by
  intro n
  induction n with
  | zero =>
      intro a b hn v
      exfalso
      have := RE.size_pos a
      have := RE.size_pos b
      omega
  | succ n ih =>
      intro a b hn v
      unfold distribInter
      rcases ha : a.asUnion with _ | ⟨p, s⟩
      · rcases hb : b.asUnion with _ | ⟨p, s⟩
        · simp only [ha, hb]
        · have hsize1 := RE.size_asUnion_some_left hb
          have hsize2 := RE.size_asUnion_some_right hb
          have hb' := RE.asUnion_eq_some_iff.mp hb
          subst hb'
          simp only [ha, hb]
          rw [L_inter_union_distrib_right]
          simp only [L, ih a p (by omega) v, ih a s (by omega) v]
      · have hsize1 := RE.size_asUnion_some_left ha
        have hsize2 := RE.size_asUnion_some_right ha
        have ha' := RE.asUnion_eq_some_iff.mp ha
        subst ha'
        simp only [ha]
        rw [L_inter_union_distrib_left]
        simp only [L, ih p b (by omega) v, ih s b (by omega) v]

theorem distribInter_correct (a b : RE α) (v : List σ) :
    L (distribInter a b) v ↔ L (.inter a b : RE α) v :=
  distribInter_correct_aux (a.size + b.size) a b (by omega) v

/-- Antimirov-mode symbolic derivative: identical to `sder` except that
its `.inter` case combines leaves via `distribInter`, and every case that
`derive_rec` routes through `mk_deriv_concat` (`.concat`, `.star`,
`.loop`) combines via `distribConcat` instead of plain `RE.concat`,
exposing any union already present in the head derivative instead of
merging it away. -/
def sderA : RE α → TTerm α σ
  | .eps        => .leaf .bot
  | .bot        => .leaf .bot
  | .pred p     => .ite p (.leaf .eps) (.leaf .bot)
  | .union r s  => (sderA r).liftB RE.union (sderA s)
  | .inter r s  => (sderA r).liftB distribInter (sderA s)
  | .concat r s =>
      let t' := (sderA r).liftU (fun dr => distribConcat dr s)
      if null r then t'.liftB RE.union (sderA s) else t'
  | .star r     => (sderA r).liftU (fun dr => distribConcat dr (.star r))
  | .compl r    => (sderA r).liftU RE.compl
  | .xor r s    => (sderA r).liftB RE.xor (sderA s)
  | .loop r lo none => (sderA r).liftU (fun dr => distribConcat dr (.loop r (lo - 1) none))
  | .loop r lo (some n) =>
      if n = 0 ∨ n < lo then .leaf .bot
      else (sderA r).liftU (fun dr => distribConcat dr (.loop r (lo - 1) (some (n - 1))))

theorem sderA_correct (r : RE α) (a : σ) (v : List σ) :
    L ((sderA (σ := σ) r).eval a) v ↔ L (derivative a r) v := by
  induction r generalizing v with
  | eps => rfl
  | bot => rfl
  | pred p => rfl
  | union r s ihr ihs =>
      show L (((sderA r).liftB RE.union (sderA s)).eval a) v ↔
        L (derivative a (.union r s)) v
      rw [liftB_correct, derivative]
      simp only [L, ihr, ihs]
  | inter r s ihr ihs =>
      show L (((sderA r).liftB distribInter (sderA s)).eval a) v ↔
        L (derivative a (.inter r s)) v
      rw [liftB_correct, derivative, distribInter_correct]
      simp only [L, ihr, ihs]
  | concat r s ihr ihs =>
      show L ((let t' := (sderA r).liftU (fun dr => distribConcat dr s)
            if null r then t'.liftB RE.union (sderA s) else t').eval a) v ↔
        L (derivative a (.concat r s)) v
      rw [derivative]
      by_cases hr : null r = true
      · simp only [hr, ite_true]
        rw [liftB_correct, liftU_correct]
        simp only [L, distribConcat_correct, ihr, ihs]
      · simp only [hr, ite_false, Bool.false_eq_true]
        rw [liftU_correct]
        simp only [L, distribConcat_correct, ihr]
  | star r ih =>
      show L (((sderA r).liftU (fun dr => distribConcat dr (.star r))).eval a) v ↔
        L (derivative a (.star r)) v
      rw [liftU_correct, distribConcat_correct, derivative]
      simp only [L]
      constructor
      · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mp h1, h2⟩
      · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mpr h1, h2⟩
  | compl r ih =>
      show L (((sderA r).liftU RE.compl).eval a) v ↔ L (derivative a (.compl r)) v
      rw [liftU_correct, derivative]
      simp only [L, ih]
  | xor r s ihr ihs =>
      show L (((sderA r).liftB RE.xor (sderA s)).eval a) v ↔
        L (derivative a (.xor r s)) v
      rw [liftB_correct, derivative]
      simp only [L, ihr, ihs]
  | loop r lo hi ih =>
      cases hi with
      | none =>
          show L (((sderA r).liftU
              (fun dr => distribConcat dr (.loop r (lo - 1) none))).eval a) v ↔
            L (derivative a (.loop r lo none)) v
          rw [liftU_correct, distribConcat_correct, derivative]
          simp only [L]
          constructor
          · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mp h1, h2⟩
          · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mpr h1, h2⟩
      | some n =>
          rw [sderA, derivative]
          by_cases hn : n = 0 ∨ n < lo
          · rw [ite_eq_left hn, ite_eq_left hn]; rfl
          · rw [ite_eq_right hn, ite_eq_right hn, liftU_correct, distribConcat_correct]
            simp only [L]
            constructor
            · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mp h1, h2⟩
            · rintro ⟨w1, w2, heq, h1, h2⟩; exact ⟨w1, w2, heq, (ih w1).mpr h1, h2⟩

end Z3SeqProofs
