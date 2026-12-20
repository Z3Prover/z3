import Z3SeqProofs.NSeq.ProfileAbs
import Z3SeqProofs.NSeq.Constraint

/-!
# The letter-count refutation

`mem_facet::check_letter_conflict` (`seq_mem_facet.cpp`) refutes a node of
the nseq search by counting a letter `σ` modulo `m`. The mem facet runs it
when it propagates (`mem_propagation::propagate`), and `theory_nseq` runs it
at the root when proofs are off (`theory_nseq::final_check_eh`).

A membership `w ∈ R` confines `#σ(w) mod m` to the residues of `R`
(`ProfileAbs.residuesIn`), and an equation `u = w` gives
`#σ(u) - #σ(w) ≡ 0 (mod m)`. Counted in a token word, `#σ` is a linear form
over the counts of the tokens: a literal character adds a constant, and
any other token `t` adds its unknown count `n(t)`. If no assignment of
residues to the unknowns meets every row, the node has no solution, and the
dependencies of the rows justify the conflict.

* A `Row` is a linear form `const + Σ c · n(t)` together with the mask of
  the residues that it allows. `scanSide` builds it token by token
  (`scan_side`); `val_scanSide`: its value is the sign times the count of
  `σ` in the side's value.
* `dense_val`: at the assignment `n(v) mod m`, the dense rows of the C++
  compute the value of the row modulo `m`. Their coefficients are reduced
  into `[0, m)` for the variables `vs`. These must have no duplicates and
  must contain every token whose coefficient does not vanish modulo `m`.
* The odometer (`incr`, `search`) enumerates `[0, m)ⁿ` in the order of
  `rank`. `search_complete`: if it answers "infeasible", no assignment
  passes. `search_iff`: with the fuel that a pass gives it, its answer is
  exact.
* `memRows`, `eqRow`, `collectVars`, `solve`, `pass` and `check` are the
  steps of the C++. Each has its soundness lemma: `memRows_sound`,
  `eqRow_sound`, `solve_sound`, `pass_sound`, `check_sound`.
* `WalkInv.letter_conflict` is the conflict (O3). Under the walk
  invariant, the check cannot refute facts whose dependencies lie in `D`.

Modelling choices:

* The C++ reads only some of the facts. It takes the active plain
  memberships of string tokens in regexes of depth at most 256, and the
  active equations of string tokens, in order. These are `mems` and `eqs`,
  and each must be a fact of the node. Leaving facts out is sound, so the
  model takes the lists as given.
* The letters are a parameter: the C++ uses the six most frequent
  characters of the facts (`tally_chars`), and any list will do. The class
  information `ci` (`is_range`, `ProfileAbs.rangeInfo`) is a parameter
  too.
* A membership is read twice. As a fact, it is `w` in the view `memb q`.
  `profile_abs` reads the Z3 regex `z` of the view
  (`sm.m_view.m_state`). The engine's `RE` and Z3's `ZRE` are different
  types, so the caller vouches that `L(q) ⊆ L(z)`.
* The C++ keys tokens by AST id; hash-consing makes this the same as
  structural equality. A string literal is a word of units (`ofLit`), and
  so has the same count of `σ`.
* The C++ orders the variables as `u_map` iterates, which is unspecified.
  `solve_sound` holds for any list of variables without duplicates that
  contains every token whose coefficient does not vanish modulo `m`. So the
  order does not matter, and `collectVars` prepends.
* Coefficients and constants are `int64_t`, and `%` truncates. A test
  `c % m == 0` agrees with `Int.emod`, and so does `c % m`, plus `m` if
  negative. The coefficients are bounded by the number of tokens, so they
  do not overflow. `m ^ |vs| ≤ 10⁶` with `2 ≤ m ≤ 5` gives `|vs| ≤ 19`.
  So in the search, `t ≤ (m - 1) + |vs| (m - 1)² ≤ 308`, and the `unsigned`
  sum does not wrap.
* The C++ computes the search space with an early exit. This gives the
  same answer to `space > 10⁶` as `m ^ |vs|`.
* The C++ builds the dense rows once per pass; `feasibleAt` recomputes
  them for each assignment, and they are the same.
* `begin_pass` resets the budget and empties the memo tables of
  `profile_abs` for each pass (`St.init`).
* A pass without membership rows is skipped (the `rows.empty()` test after
  the membership rows), so without memberships the check finds no conflict;
  the test `mems.empty()` only shortcuts this. Equation-only systems are
  left to the abelian rule.
* The check stops at the first infeasible pass. `List.findSome?` does the
  same, in the same order: by modulus, then by letter.
* A resource limit (`m.limit().inc()`) can only stop the check, and a
  stopped check is not a refutation.
-/
namespace Z3SeqProofs.NSeq

namespace LetterCount

open Z3SeqProofs.SeqRegular

variable {α σ S C I Λ : Type}

/-! ## Rows -/

/-- A row of the system (`pk_row`, local to `seq_mem_facet.cpp`): the
coefficients of the tokens, a constant, the mask of the residues that the
row allows, and the dependency of its fact. -/
structure Row (σ S C Λ : Type) where
  coeff : List (Tok σ S C × Int)
  const : Int
  mask : Nat
  dep : List Λ

/-- The tokens that have a coefficient. -/
def keys (l : List (Tok σ S C × Int)) : List (Tok σ S C) := l.map Prod.fst

/-- `Σ c · n(t)` over the coefficients `(t, c)`. -/
def sumC (n : Tok σ S C → Nat) : List (Tok σ S C × Int) → Int
  | [] => 0
  | (t, c) :: l => c * (n t : Int) + sumC n l

/-- The value of a row's linear form, `const + Σ c · n(t)`, when each token
`t` has `n t` occurrences of the letter. -/
def Row.val (n : Tok σ S C → Nat) (row : Row σ S C Λ) : Int := row.const + sumC n row.coeff

/-- The number of occurrences of the letter `sig` in the value of a token. -/
def cnt (V : Asg σ S C I) [BEq σ] (sig : σ) (t : Tok σ S C) : Nat := (t.eval V).count sig

section Scan

variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `m_coeff.insert_if_not_there(t, 0); m_coeff[t] += s`: add `s` to the
coefficient of `t`, which starts at `0`. -/
def bump (t : Tok σ S C) (s : Int) : List (Tok σ S C × Int) → List (Tok σ S C × Int)
  | [] => [(t, s)]
  | (k, c) :: l => if k = t then (k, c + s) :: l else (k, c) :: bump t s l

/-- `scan_side` on one token, with the sign `s`, for the letter `sig` (a
round of the loop of `scan_side`, local to `seq_mem_facet.cpp`): a unit of a
literal character adds `s` to the constant if it is `sig`; any other token
adds `s` to its coefficient. A string literal is a word of units (`ofLit`),
so the C++ case of a string literal, which adds `s` for each `sig` in it, is
the case of its units. -/
def scanTok (sig : σ) (s : Int) (row : Row σ S C Λ) : Tok σ S C → Row σ S C Λ
  | .ch (.lit c) => if c = sig then { row with const := row.const + s } else row
  | .ch (.cvar x) => { row with coeff := bump (.ch (.cvar x)) s row.coeff }
  | .var x => { row with coeff := bump (.var x) s row.coeff }

/-- `scan_side`: scan a word token by token. -/
def scanSide (sig : σ) (s : Int) : Row σ S C Λ → Word σ S C → Row σ S C Λ
  | row, [] => row
  | row, t :: w => scanSide sig s (scanTok sig s row t) w

theorem sumC_bump (n : Tok σ S C → Nat) (t : Tok σ S C) (s : Int) :
    ∀ l, sumC n (bump t s l) = sumC n l + s * (n t : Int)
  | [] => by
    simp only [bump, sumC]
    omega
  | (k, c) :: l => by
    by_cases hk : k = t
    · subst hk
      simp only [bump, ↓reduceIte, sumC]
      rw [Int.add_mul]
      omega
    · simp only [bump, hk, ↓reduceIte, sumC]
      rw [sumC_bump n t s l]
      omega

theorem mem_keys_bump (t : Tok σ S C) (s : Int) (k : Tok σ S C) :
    ∀ l, k ∈ keys (bump t s l) ↔ k = t ∨ k ∈ keys l
  | [] => by simp [bump, keys]
  | (k', c) :: l => by
    by_cases hk : k' = t
    · subst hk
      simp only [bump, ↓reduceIte, keys, List.map_cons, List.mem_cons]
      constructor
      · intro h
        exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact h
    · simp only [bump, hk, ↓reduceIte, keys, List.map_cons, List.mem_cons]
      have ih := mem_keys_bump t s k l
      simp only [keys] at ih
      rw [ih]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem nodup_keys_bump (t : Tok σ S C) (s : Int) :
    ∀ l, (keys l).Nodup → (keys (bump t s l)).Nodup
  | [] => fun _ => by
    simp only [bump, keys, List.map_cons, List.map_nil]
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | (k, c) :: l => fun h => by
    simp only [keys, List.map_cons] at h
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
    by_cases hkt : k = t
    · subst hkt
      simp only [bump, ↓reduceIte, keys, List.map_cons]
      exact List.nodup_cons.mpr ⟨hk, hl⟩
    · simp only [bump, hkt, ↓reduceIte, keys, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_keys_bump t s l hl⟩
      rcases (mem_keys_bump t s k l).mp hm with h' | h'
      · exact hkt h'
      · exact hk h'

theorem scanTok_mask (sig : σ) (s : Int) (row : Row σ S C Λ) (t : Tok σ S C) :
    (scanTok sig s row t).mask = row.mask := by
  cases t with
  | ch c =>
    cases c with
    | lit c =>
      simp only [scanTok]
      split <;> rfl
    | cvar x => rfl
  | var x => rfl

theorem scanTok_dep (sig : σ) (s : Int) (row : Row σ S C Λ) (t : Tok σ S C) :
    (scanTok sig s row t).dep = row.dep := by
  cases t with
  | ch c =>
    cases c with
    | lit c =>
      simp only [scanTok]
      split <;> rfl
    | cvar x => rfl
  | var x => rfl

theorem nodup_scanTok (sig : σ) (s : Int) (row : Row σ S C Λ) (t : Tok σ S C)
    (h : (keys row.coeff).Nodup) : (keys (scanTok sig s row t).coeff).Nodup := by
  cases t with
  | ch c =>
    cases c with
    | lit c =>
      simp only [scanTok]
      split
      · exact h
      · exact h
    | cvar x => exact nodup_keys_bump _ s _ h
  | var x => exact nodup_keys_bump _ s _ h

theorem scanSide_mask (sig : σ) (s : Int) :
    ∀ (row : Row σ S C Λ) (w : Word σ S C), (scanSide sig s row w).mask = row.mask
  | _, [] => rfl
  | row, t :: w => by rw [scanSide, scanSide_mask sig s _ w, scanTok_mask]

theorem scanSide_dep (sig : σ) (s : Int) :
    ∀ (row : Row σ S C Λ) (w : Word σ S C), (scanSide sig s row w).dep = row.dep
  | _, [] => rfl
  | row, t :: w => by rw [scanSide, scanSide_dep sig s _ w, scanTok_dep]

theorem nodup_scanSide (sig : σ) (s : Int) :
    ∀ (row : Row σ S C Λ) (w : Word σ S C), (keys row.coeff).Nodup →
      (keys (scanSide sig s row w).coeff).Nodup
  | _, [], h => h
  | row, t :: w, h => nodup_scanSide sig s _ w (nodup_scanTok sig s row t h)

omit [DecidableEq S] [DecidableEq C] in
theorem cnt_lit (V : Asg σ S C I) (sig c : σ) :
    cnt V sig (.ch (.lit c)) = if c = sig then 1 else 0 := by
  simp only [cnt, Tok.eval, CharTerm.eval, List.count_singleton, beq_iff_eq]

/-- Scanning a token adds `s` times its count to the row's value. -/
theorem val_scanTok (V : Asg σ S C I) (sig : σ) (s : Int) (row : Row σ S C Λ)
    (t : Tok σ S C) :
    (scanTok sig s row t).val (cnt V sig) = row.val (cnt V sig) + s * (cnt V sig t : Int) := by
  cases t with
  | ch c =>
    cases c with
    | lit c =>
      rw [cnt_lit]
      by_cases hc : c = sig
      · simp only [scanTok, hc, ↓reduceIte, Row.val]
        omega
      · simp only [scanTok, hc, ↓reduceIte, Row.val]
        omega
    | cvar x =>
      simp only [scanTok, Row.val]
      rw [sumC_bump]
      omega
  | var x =>
    simp only [scanTok, Row.val]
    rw [sumC_bump]
    omega

/-- Scanning a word with the sign `s` adds `s` times the number of
occurrences of the letter in its value to the row's value. -/
theorem val_scanSide (V : Asg σ S C I) (sig : σ) (s : Int) :
    ∀ (row : Row σ S C Λ) (w : Word σ S C),
      (scanSide sig s row w).val (cnt V sig) =
        row.val (cnt V sig) + s * ((evalW V w).count sig : Int)
  | row, [] => by
    simp only [scanSide, evalW, List.count_nil]
    omega
  | row, t :: w => by
    rw [scanSide, val_scanSide V sig s _ w, val_scanTok, evalW_cons, List.count_append,
      Int.natCast_add, Int.mul_add]
    simp only [cnt]
    omega

end Scan

/-! ## Reduction modulo `m` -/

/-- `Σ_{v ∈ vs} f v`. -/
def sumL (f : Tok σ S C → Int) : List (Tok σ S C) → Int
  | [] => 0
  | v :: vs => f v + sumL f vs

theorem sumL_add (f g : Tok σ S C → Int) :
    ∀ vs, sumL (fun v => f v + g v) vs = sumL f vs + sumL g vs
  | [] => rfl
  | v :: vs => by
    simp only [sumL]
    rw [sumL_add f g vs]
    omega

theorem sumL_congr {f g : Tok σ S C → Int} :
    ∀ {vs : List (Tok σ S C)}, (∀ v ∈ vs, f v = g v) → sumL f vs = sumL g vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [sumL]
    rw [h v List.mem_cons_self, sumL_congr fun u hu => h u (List.mem_cons_of_mem _ hu)]

theorem sumL_zero : ∀ vs : List (Tok σ S C), sumL (fun _ => 0) vs = 0
  | [] => rfl
  | _ :: vs => by simp only [sumL, sumL_zero vs, Int.add_zero]

theorem add_emod_congr {a a' : Int} (b : Int) {m : Int} (h : a % m = a' % m) :
    (b + a) % m = (b + a') % m := by
  rw [Int.add_emod, h, ← Int.add_emod]

theorem sumL_emod_congr {f g : Tok σ S C → Int} {m : Int} :
    ∀ {vs : List (Tok σ S C)}, (∀ v ∈ vs, f v % m = g v % m) → sumL f vs % m = sumL g vs % m
  | [], _ => rfl
  | v :: vs, h => by
    simp only [sumL]
    rw [Int.add_emod, h v List.mem_cons_self,
      sumL_emod_congr fun u hu => h u (List.mem_cons_of_mem _ hu), ← Int.add_emod]

/-- `Σ_j a_j · b_j`. -/
def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

theorem dot_map (f g : Tok σ S C → Nat) :
    ∀ vs : List (Tok σ S C),
      (dot (vs.map f) (vs.map g) : Int) = sumL (fun v => (f v : Int) * (g v : Int)) vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, dot, sumL]
    rw [Int.natCast_add, Int.natCast_mul, dot_map f g vs]

section Dense

variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- The coefficient of a token, `0` if it has none. -/
def lookup (v : Tok σ S C) : List (Tok σ S C × Int) → Int
  | [] => 0
  | (k, c) :: l => if k = v then c else lookup v l

theorem lookup_of_not_mem (v : Tok σ S C) :
    ∀ {l : List (Tok σ S C × Int)}, v ∉ keys l → lookup v l = 0
  | [], _ => rfl
  | (k, c) :: l, h => by
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    simp only [lookup]
    rw [ite_eq_right fun hk => h.1 hk.symm]
    exact lookup_of_not_mem v h.2

theorem sumL_ite (k : Tok σ S C) (f : Tok σ S C → Int) :
    ∀ {vs : List (Tok σ S C)}, vs.Nodup →
      sumL (fun v => if k = v then f v else 0) vs = if k ∈ vs then f k else 0
  | [], _ => by simp [sumL]
  | v :: vs, h => by
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp h
    simp only [sumL]
    rw [sumL_ite k f hvs]
    by_cases hkv : k = v
    · subst hkv
      simp [hv]
    · simp [hkv]

/-- The congruence behind the dense rows: modulo `m`, `Σ c · n(t)` over the
coefficients equals the same sum over the variables `vs`, provided `vs`
has no duplicates and contains every token whose coefficient does not
vanish modulo `m`. -/
theorem sumC_emod (n : Tok σ S C → Nat) (m : Int) {vs : List (Tok σ S C)} (hvs : vs.Nodup) :
    ∀ (l : List (Tok σ S C × Int)), (keys l).Nodup → (∀ e ∈ l, e.2 % m ≠ 0 → e.1 ∈ vs) →
      sumC n l % m = sumL (fun v => lookup v l * (n v : Int)) vs % m
  | [], _, _ => by
    simp only [sumC, lookup, Int.zero_mul]
    rw [sumL_zero]
  | (k, c) :: l, hk, hcov => by
    simp only [keys, List.map_cons] at hk
    obtain ⟨hkl, hl⟩ := List.nodup_cons.mp hk
    have hlk : lookup k l = 0 := lookup_of_not_mem k hkl
    have hsplit : sumL (fun v => lookup v ((k, c) :: l) * (n v : Int)) vs =
        sumL (fun v => lookup v l * (n v : Int)) vs +
          sumL (fun v => if k = v then c * (n v : Int) else 0) vs := by
      rw [← sumL_add]
      apply sumL_congr
      intro v _
      simp only [lookup]
      by_cases hkv : k = v
      · subst hkv
        simp only [↓reduceIte, hlk, Int.zero_mul, Int.zero_add]
      · simp only [hkv, ↓reduceIte, Int.add_zero]
    have ih := sumC_emod n m hvs l hl fun e he => hcov e (List.mem_cons_of_mem _ he)
    rw [hsplit, sumL_ite k _ hvs]
    simp only [sumC]
    by_cases hkv : k ∈ vs
    · simp only [hkv, ↓reduceIte]
      rw [add_emod_congr _ ih]
      exact congrArg (· % m) (Int.add_comm _ _)
    · simp only [hkv, ↓reduceIte]
      have hc0 : c % m = 0 :=
        Decidable.byContradiction fun hc => hkv (hcov _ List.mem_cons_self hc)
      have hck : c * (n k : Int) % m = 0 := by
        rw [Int.mul_emod, hc0, Int.zero_mul, Int.zero_emod]
      rw [Int.add_emod, hck, Int.zero_add, Int.emod_emod, ih, Int.add_zero]

/-- `dense[i]`: the coefficients of the variables `vs`, reduced into `[0, m)`
(the loop that fills `dense` in `mem_facet::check_letter_conflict`); `0` for
a variable without one. -/
def denseRow (m : Nat) (vs : List (Tok σ S C)) (l : List (Tok σ S C × Int)) : List Nat :=
  vs.map fun v => (lookup v l % (m : Int)).toNat

/-- At the assignment `n(v) mod m` of the variables, the dense row computes
the row's value modulo `m`: `consts[i] + Σ_j dense[i][j] · asg[j]` is
`const + Σ c · n(t)` modulo `m`. -/
theorem dense_val {m : Nat} (hm : 0 < m) (n : Tok σ S C → Nat) {vs : List (Tok σ S C)}
    (hvs : vs.Nodup) (row : Row σ S C Λ) (hkeys : (keys row.coeff).Nodup)
    (hcov : ∀ e ∈ row.coeff, e.2 % (m : Int) ≠ 0 → e.1 ∈ vs) :
    ((row.const % (m : Int)).toNat + dot (denseRow m vs row.coeff) (vs.map fun v => n v % m)) %
        m = (row.val n % (m : Int)).toNat := by
  have hm' : (m : Int) ≠ 0 := by omega
  have hF : ∀ v ∈ vs, ((lookup v row.coeff % (m : Int)).toNat : Int) * ((n v % m : Nat) : Int) %
      (m : Int) = lookup v row.coeff * (n v : Int) % (m : Int) := by
    intro v _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'), Int.natCast_emod, ← Int.mul_emod]
  have hsum := (sumL_emod_congr hF).trans (sumC_emod n (m : Int) hvs row.coeff hkeys hcov).symm
  have key : ((((row.const % (m : Int)).toNat +
      dot (denseRow m vs row.coeff) (vs.map fun v => n v % m)) % m : Nat) : Int) =
        row.val n % (m : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ hm'), denseRow,
      dot_map, Row.val, Int.add_emod, Int.emod_emod, hsum, ← Int.add_emod]
  rw [← key, Int.toNat_natCast]

end Dense

/-! ## The odometer -/

/-- A step of the odometer (the increment of `asg` that ends a round of the
search loop of `mem_facet::check_letter_conflict`): increment the first
digit; a digit that reaches `m` becomes `0` and carries into the next;
`none` when the carry runs off the end. -/
def incr (m : Nat) : List Nat → Option (List Nat)
  | [] => none
  | a :: as => if a + 1 < m then some ((a + 1) :: as) else (incr m as).map (0 :: ·)

/-- The search (the loop over the assignments `asg` in
`mem_facet::check_letter_conflict`): test the assignment, and step to the
next until one passes or the odometer runs out. The pass gives it fuel
`m ^ n`, the number of assignments, so the fuel does not run out first; if
it did, the search would answer "feasible", which is safe. -/
def search (m : Nat) (ok : List Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | fuel + 1, asg =>
    ok asg ||
      match incr m asg with
      | none => false
      | some asg' => search m ok fuel asg'

/-- An assignment read as a number in base `m`, least significant digit
first. The odometer counts it up by one. -/
def rank (m : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + m * rank m as

/-- Every digit is below `m`. -/
def Bounded (m : Nat) (asg : List Nat) : Prop := ∀ a ∈ asg, a < m

theorem Bounded.tail {m a : Nat} {as : List Nat} (h : Bounded m (a :: as)) : Bounded m as :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem rank_lt {m : Nat} : ∀ {asg : List Nat}, Bounded m asg → rank m asg < m ^ asg.length
  | [], _ => by simp [rank]
  | a :: as, h => by
    have ha : a < m := h a List.mem_cons_self
    have ih := rank_lt h.tail
    have h1 : m * (rank m as + 1) ≤ m * m ^ as.length := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    simp only [rank, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (m ^ as.length) m]
    omega

theorem incr_some {m : Nat} : ∀ {asg asg' : List Nat}, Bounded m asg → incr m asg = some asg' →
    Bounded m asg' ∧ asg'.length = asg.length ∧ rank m asg' = rank m asg + 1
  | [], _, _, h => by simp [incr] at h
  | a :: as, asg', hb, h => by
    have ha : a < m := hb a List.mem_cons_self
    simp only [incr] at h
    by_cases hlt : a + 1 < m
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨fun b hb' => ?_, rfl, ?_⟩
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hlt
        · exact hb.tail b hb'
      · simp only [rank]
        omega
    · simp only [hlt, ↓reduceIte] at h
      cases hi : incr m as with
      | none =>
        rw [hi] at h
        exact absurd h (by simp)
      | some as' =>
        rw [hi] at h
        have h2 : 0 :: as' = asg' := Option.some.inj h
        subst h2
        obtain ⟨hb', hl', hr'⟩ := incr_some hb.tail hi
        refine ⟨fun b hb'' => ?_, by simp [hl'], ?_⟩
        · rcases List.mem_cons.mp hb'' with rfl | hb''
          · omega
          · exact hb' b hb''
        · simp only [rank]
          rw [hr', Nat.mul_add, Nat.mul_one]
          omega

theorem incr_none {m : Nat} : ∀ {asg : List Nat}, Bounded m asg → incr m asg = none →
    rank m asg + 1 = m ^ asg.length
  | [], _, _ => by simp [rank]
  | a :: as, hb, h => by
    have ha : a < m := hb a List.mem_cons_self
    simp only [incr] at h
    by_cases hlt : a + 1 < m
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hi : incr m as with
      | none =>
        have ih := incr_none hb.tail hi
        simp only [rank, List.length_cons, Nat.pow_succ]
        rw [Nat.mul_comm (m ^ as.length) m, ← ih, Nat.mul_add, Nat.mul_one]
        omega
      | some as' =>
        rw [hi] at h
        exact absurd h (by simp)

theorem rank_inj {m : Nat} (hm : 0 < m) : ∀ {a b : List Nat}, Bounded m a → Bounded m b →
    a.length = b.length → rank m a = rank m b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: xs, y :: ys, ha, hb, hl, hr => by
    have hx : x < m := ha x List.mem_cons_self
    have hy : y < m := hb y List.mem_cons_self
    simp only [rank] at hr
    have hxy : x = y := by
      have h1 := congrArg (· % m) hr
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
      exact h1
    subst hxy
    have hr' : rank m xs = rank m ys := Nat.eq_of_mul_eq_mul_left hm (by omega)
    rw [rank_inj hm ha.tail hb.tail (by simpa using hl) hr']

/-- If the search from `asg` answers "infeasible", then no assignment of
the same length and of rank at least `rank asg` passes. -/
theorem search_false {m : Nat} (hm : 0 < m) {ok : List Nat → Bool} :
    ∀ (fuel : Nat) (asg : List Nat), Bounded m asg → search m ok fuel asg = false →
      ∀ b, Bounded m b → b.length = asg.length → rank m asg ≤ rank m b → ok b = false
  | 0, _, _, h => by simp [search] at h
  | fuel + 1, asg, ha, h => by
    intro b hb hl hr
    simp only [search, Bool.or_eq_false_iff] at h
    obtain ⟨hok, hrest⟩ := h
    by_cases heq : rank m b = rank m asg
    · rw [rank_inj hm hb ha hl heq]
      exact hok
    · cases hi : incr m asg with
      | none =>
        have h1 := incr_none ha hi
        have h2 := rank_lt hb
        rw [hl] at h2
        omega
      | some asg' =>
        rw [hi] at hrest
        obtain ⟨ha', hl', hr'⟩ := incr_some ha hi
        exact search_false hm fuel asg' ha' hrest b hb (hl.trans hl'.symm) (by omega)

theorem rank_replicate (m : Nat) : ∀ n, rank m (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate, rank, rank_replicate m n]

/-- The search from zero visits every assignment: if it answers
"infeasible", no assignment in `[0, m)ⁿ` passes. -/
theorem search_complete {m : Nat} (hm : 0 < m) {ok : List Nat → Bool} {fuel n : Nat}
    (h : search m ok fuel (List.replicate n 0) = false) {b : List Nat} (hb : Bounded m b)
    (hl : b.length = n) : ok b = false :=
  search_false hm fuel _ (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact hm) h b hb
    (by rw [hl, List.length_replicate]) (by rw [rank_replicate]; exact Nat.zero_le _)

/-- With enough fuel, the search answers "feasible" only if some
assignment passes: the fuel does not run out first. -/
theorem search_true {m : Nat} {ok : List Nat → Bool} :
    ∀ (fuel : Nat) (asg : List Nat), Bounded m asg → m ^ asg.length ≤ fuel + rank m asg →
      search m ok fuel asg = true → ∃ b, Bounded m b ∧ b.length = asg.length ∧ ok b = true
  | 0, asg, ha, hf, _ => by
    have := rank_lt ha
    omega
  | fuel + 1, asg, ha, hf, h => by
    simp only [search, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨asg, ha, rfl, h⟩
    · cases hi : incr m asg with
      | none =>
        rw [hi] at h
        simp at h
      | some asg' =>
        rw [hi] at h
        obtain ⟨ha', hl', hr'⟩ := incr_some ha hi
        obtain ⟨b, hb, hl, hok⟩ := search_true fuel asg' ha' (by rw [hl', hr']; omega) h
        exact ⟨b, hb, hl.trans hl', hok⟩

/-- The search from zero with fuel `m ^ n` is exact: it answers "feasible"
iff some assignment in `[0, m)ⁿ` passes. -/
theorem search_iff {m : Nat} (hm : 0 < m) (ok : List Nat → Bool) (n : Nat) :
    search m ok (m ^ n) (List.replicate n 0) = true ↔
      ∃ b, Bounded m b ∧ b.length = n ∧ ok b = true := by
  constructor
  · intro h
    obtain ⟨b, hb, hl, hok⟩ := search_true (m ^ n) (List.replicate n 0)
      (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact hm)
      (by rw [List.length_replicate, rank_replicate]; omega) h
    exact ⟨b, hb, by rw [hl, List.length_replicate], hok⟩
  · rintro ⟨b, hb, hl, hok⟩
    cases hs : search m ok (m ^ n) (List.replicate n 0)
    · rw [search_complete hm hs hb hl] at hok
      simp at hok
    · rfl

/-! ## The passes -/

/-- A membership that the check reads (`str_mem`): its token list `w`, the
regex of its view, both as the engine's `RE` (`q`) and as the Z3 term that
`profile_abs` reads (`z`), and its dependency. -/
structure MemIn (α σ S C Λ : Type) where
  w : Word σ S C
  q : RE α
  z : ZRE α σ
  dep : List Λ

/-- The fact of a membership: `w` in the membership view of `q`. -/
def MemIn.fact (mi : MemIn α σ S C Λ) : DFact α σ S C I Λ := ⟨.mem mi.w (.memb mi.q), mi.dep⟩

/-- An equation that the check reads, with its dependency. -/
structure EqIn (σ S C Λ : Type) where
  lhs : Word σ S C
  rhs : Word σ S C
  dep : List Λ

/-- The fact of an equation. -/
def EqIn.fact (e : EqIn σ S C Λ) : DFact α σ S C I Λ := ⟨.eq e.lhs e.rhs, e.dep⟩

section Pass

variable [DecidableEq α] [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- The membership rows of a pass (the loop over `mems` after `begin_pass` in
`mem_facet::check_letter_conflict`): `residues_in_pass` for each membership
in turn, threading the memo tables and the budget. A membership whose
residues are all of `[0, m)` gives no row. -/
def memRows (m : Nat) (sig : σ) (ci : α → Option (Bool × Bool)) :
    ProfileAbs.St α σ → List (MemIn α σ S C Λ) → List (Row σ S C Λ)
  | _, [] => []
  | st, mi :: ms =>
    let res := ProfileAbs.residuesIn m sig ci mi.z st
    if res.1 = (1 <<< m) - 1 then memRows m sig ci res.2 ms
    else scanSide sig 1 ⟨[], 0, res.1, mi.dep⟩ mi.w :: memRows m sig ci res.2 ms

/-- The row of an equation (the loop over `eqs` in a pass of
`mem_facet::check_letter_conflict`): `#σ(lhs) - #σ(rhs)` must be `0`, so the
mask is `1`. -/
def eqRow (sig : σ) (e : EqIn σ S C Λ) : Row σ S C Λ :=
  scanSide sig (-1) (scanSide sig 1 ⟨[], 0, 1, e.dep⟩ e.lhs) e.rhs

/-- Add the keys of a row whose coefficients do not vanish modulo `m` and
that are not variables yet (the loop that fills `vars` and `slot` in
`mem_facet::check_letter_conflict`). -/
def addKeys (m : Nat) : List (Tok σ S C) → List (Tok σ S C × Int) → List (Tok σ S C)
  | acc, [] => acc
  | acc, (k, c) :: l => addKeys m (if c % (m : Int) = 0 ∨ k ∈ acc then acc else k :: acc) l

/-- The variables of a pass: the tokens with a coefficient that does not
vanish modulo `m`, each once. -/
def collectVars (m : Nat) : List (Tok σ S C) → List (Row σ S C Λ) → List (Tok σ S C)
  | acc, [] => acc
  | acc, row :: rows => collectVars m (addKeys m acc row.coeff) rows

/-- An assignment of residues to the variables passes (the `ok` test of the
search loop of `mem_facet::check_letter_conflict`) if the residue of every
row, `consts[i] + Σ_j dense[i][j] · asg[j]` modulo `m`, is in its mask. -/
def feasibleAt (m : Nat) (vs : List (Tok σ S C)) (rows : List (Row σ S C Λ))
    (asg : List Nat) : Bool :=
  rows.all fun row =>
    row.mask.testBit (((row.const % (m : Int)).toNat + dot (denseRow m vs row.coeff) asg) % m)

/-- The search of a pass over the variables `vs` (from the `space` check to
the conflict in `mem_facet::check_letter_conflict`): skipped if there are
more than `10⁶` assignments; a conflict, with the join of the rows'
dependencies, if none passes. -/
def solve (m : Nat) (rows : List (Row σ S C Λ)) (vs : List (Tok σ S C)) : Option (List Λ) :=
  if 1000000 < m ^ vs.length then none
  else if search m (feasibleAt m vs rows) (m ^ vs.length) (List.replicate vs.length 0) then none
  else some (rows.flatMap Row.dep)

/-- The pass for the modulus `m` and the letter `sig` (a round of the loops
over `modulus` and `sigma` in `mem_facet::check_letter_conflict`):
`begin_pass`, the membership rows and, if there are any, the equation rows
and the search. -/
def pass (m : Nat) (sig : σ) (ci : α → Option (Bool × Bool)) (mems : List (MemIn α σ S C Λ))
    (eqs : List (EqIn σ S C Λ)) : Option (List Λ) :=
  let mrows := memRows m sig ci ProfileAbs.St.init mems
  if mrows.isEmpty then none
  else
    let rows := mrows ++ eqs.map (eqRow sig)
    solve m rows (collectVars m [] rows)

/-- `mem_facet::check_letter_conflict`: the passes for the moduli `2, …, 5`
and, for each, the letters in order, up to the first conflict. `ci sig` is
the class information for the letter `sig`. -/
def check (letters : List σ) (ci : σ → α → Option (Bool × Bool))
    (mems : List (MemIn α σ S C Λ)) (eqs : List (EqIn σ S C Λ)) : Option (List Λ) :=
  if mems.isEmpty then none
  else ([2, 3, 4, 5].flatMap fun m => letters.map fun sig => (m, sig)).findSome?
    fun p => pass p.1 p.2 (ci p.2) mems eqs

theorem mem_addKeys_of_mem (m : Nat) {v : Tok σ S C} :
    ∀ {acc : List (Tok σ S C)} (l : List (Tok σ S C × Int)), v ∈ acc → v ∈ addKeys m acc l
  | _, [], h => h
  | acc, (k, c) :: l, h => by
    rw [addKeys]
    apply mem_addKeys_of_mem m l
    split
    · exact h
    · exact List.mem_cons_of_mem _ h

theorem nodup_addKeys (m : Nat) :
    ∀ {acc : List (Tok σ S C)} (l : List (Tok σ S C × Int)), acc.Nodup →
      (addKeys m acc l).Nodup
  | _, [], h => h
  | acc, (k, c) :: l, h => by
    rw [addKeys]
    apply nodup_addKeys m l
    split
    · exact h
    · rename_i hk
      exact List.nodup_cons.mpr ⟨fun hm => hk (Or.inr hm), h⟩

theorem cover_addKeys (m : Nat) :
    ∀ {acc : List (Tok σ S C)} (l : List (Tok σ S C × Int)),
      ∀ e ∈ l, e.2 % (m : Int) ≠ 0 → e.1 ∈ addKeys m acc l
  | _, [], _, he, _ => nomatch he
  | acc, (k, c) :: l, e, he, hc => by
    rw [addKeys]
    rcases List.mem_cons.mp he with rfl | he
    · apply mem_addKeys_of_mem
      split
      · rename_i hk
        exact hk.resolve_left hc
      · exact List.mem_cons_self
    · exact cover_addKeys m l e he hc

theorem mem_collectVars_of_mem (m : Nat) {v : Tok σ S C} :
    ∀ {acc : List (Tok σ S C)} (rows : List (Row σ S C Λ)), v ∈ acc →
      v ∈ collectVars m acc rows
  | _, [], h => h
  | _, row :: rows, h => by
    rw [collectVars]
    exact mem_collectVars_of_mem m rows (mem_addKeys_of_mem m row.coeff h)

theorem nodup_collectVars (m : Nat) :
    ∀ {acc : List (Tok σ S C)} (rows : List (Row σ S C Λ)), acc.Nodup →
      (collectVars m acc rows).Nodup
  | _, [], h => h
  | _, row :: rows, h => by
    rw [collectVars]
    exact nodup_collectVars m rows (nodup_addKeys m row.coeff h)

theorem cover_collectVars (m : Nat) :
    ∀ {acc : List (Tok σ S C)} (rows : List (Row σ S C Λ)),
      ∀ row ∈ rows, ∀ e ∈ row.coeff, e.2 % (m : Int) ≠ 0 → e.1 ∈ collectVars m acc rows
  | _, [], _, h, _, _, _ => nomatch h
  | _, row :: rows, row', h, e, he, hc => by
    rw [collectVars]
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_collectVars_of_mem m rows (cover_addKeys m _ e he hc)
    · exact cover_collectVars m rows row' h e he hc

end Pass

/-! Modulo 2, counting the letter `0`: `x ∈ (00)*`, `y ∈ (00)*` and
`x = 0y` have no solution, since `#0(x) = 1 + #0(y)` cannot be even on both
sides. The first pass refutes them, with the dependencies of all three
facts. With `x ∈ Σ*` instead, no pass has a membership row, so the check
does not refute the equation `x = 0x` alone, although it has no solution
either: the C++ leaves equation-only systems to the abelian rule. -/

example : check (S := Nat) (C := Nat) (Λ := Nat) [(0 : Nat)] (fun _ (_ : Unit) => none)
    [⟨[.var 0], .bot, .star (.lit [0, 0]), [0]⟩, ⟨[.var 1], .bot, .star (.lit [0, 0]), [1]⟩]
    [⟨[.var 0], [.ch (.lit 0), .var 1], [2]⟩] = some [0, 1, 2] := by decide

example : check (S := Nat) (C := Nat) (Λ := Nat) [(0 : Nat)] (fun _ (_ : Unit) => none)
    [⟨[.var 0], .bot, .all, [0]⟩] [⟨[.var 0], [.ch (.lit 0), .var 0], [1]⟩] = none := by
  decide

/-! ## Soundness -/

section Sound

variable [DecidableEq α] [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]

/-- The membership rows are sound: each has distinct keys and the
dependency of a membership, and if that membership holds, the residue of
the row's value is in the row's mask. The memo tables stay sound along the
pass. -/
theorem memRows_sound (V : Asg σ S C I) {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)}
    (hm : 2 ≤ m) (hci : ProfileAbs.ClassInfoSound sig ci) :
    ∀ (st : ProfileAbs.St α σ) (mems : List (MemIn α σ S C Λ)), ProfileAbs.MemoOK m sig st →
      ∀ row ∈ memRows m sig ci st mems, (keys row.coeff).Nodup ∧
        ∃ mi ∈ mems, row.dep = mi.dep ∧
          (mi.z.L (evalW V mi.w) →
            row.mask.testBit ((row.val (cnt V sig) % (m : Int)).toNat) = true)
  | _, [], _, _, h => nomatch h
  | st, mi :: ms, hst, row, h => by
    obtain ⟨hres, hst'⟩ := ProfileAbs.residuesIn_sound hm hci mi.z hst
    have ih : ∀ row ∈ memRows m sig ci (ProfileAbs.residuesIn m sig ci mi.z st).2 ms,
        (keys row.coeff).Nodup ∧ ∃ mi' ∈ mi :: ms, row.dep = mi'.dep ∧
          (mi'.z.L (evalW V mi'.w) →
            row.mask.testBit ((row.val (cnt V sig) % (m : Int)).toNat) = true) := by
      intro row h
      obtain ⟨hk, mi', hmi', hd, hv⟩ := memRows_sound V hm hci _ ms hst' row h
      exact ⟨hk, mi', List.mem_cons_of_mem _ hmi', hd, hv⟩
    simp only [memRows] at h
    split at h
    · exact ih row h
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨nodup_scanSide sig 1 _ mi.w List.nodup_nil, mi, List.mem_cons_self,
          scanSide_dep sig 1 _ mi.w, fun hz => ?_⟩
        rw [scanSide_mask, val_scanSide]
        simp only [Row.val, sumC, Int.add_zero, Int.zero_add, Int.one_mul]
        rw [← Int.natCast_emod, Int.toNat_natCast]
        exact hres _ hz
      · exact ih row h

omit [DecidableEq α] [EBA α σ] in
/-- The row of an equation is sound: if the equation holds, the row's value
is `0`, whose residue is in the mask `1`. -/
theorem eqRow_sound (V : Asg σ S C I) (sig : σ) (e : EqIn σ S C Λ) :
    (keys (eqRow sig e).coeff).Nodup ∧ (eqRow sig e).dep = e.dep ∧
      (evalW V e.lhs = evalW V e.rhs → ∀ m : Nat,
        (eqRow sig e).mask.testBit (((eqRow sig e).val (cnt V sig) % (m : Int)).toNat) = true) := by
  refine ⟨nodup_scanSide sig _ _ e.rhs (nodup_scanSide sig _ _ e.lhs List.nodup_nil), ?_,
    fun h m => ?_⟩
  · rw [eqRow, scanSide_dep, scanSide_dep]
  · have hval : (eqRow sig e).val (cnt V sig) = 0 := by
      rw [eqRow, val_scanSide, val_scanSide, h]
      simp only [Row.val, sumC]
      omega
    rw [hval, Int.zero_emod, eqRow, scanSide_mask, scanSide_mask]
    exact Nat.testBit_one_zero

omit [DecidableEq α] [EBA α σ] in
/-- A conflict of the search is sound: letter counts `n` under which every
row with its dependency in the conflict has its residue in its mask give a
passing assignment, `n(v) mod m` for each variable `v`. -/
theorem solve_sound {m : Nat} (hm : 0 < m) {rows : List (Row σ S C Λ)}
    {vs : List (Tok σ S C)} (hvs : vs.Nodup) (hkeys : ∀ row ∈ rows, (keys row.coeff).Nodup)
    (hcov : ∀ row ∈ rows, ∀ e ∈ row.coeff, e.2 % (m : Int) ≠ 0 → e.1 ∈ vs) {d : List Λ}
    (h : solve m rows vs = some d) (n : Tok σ S C → Nat)
    (hrows : ∀ row ∈ rows, row.dep ⊆ d →
      row.mask.testBit ((row.val n % (m : Int)).toNat) = true) : False := by
  unfold solve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hs
      have hd : d = rows.flatMap Row.dep := (Option.some.inj h).symm
      have hb : Bounded m (vs.map fun v => n v % m) := by
        intro a ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        exact Nat.mod_lt _ hm
      have hok := search_complete hm (by simpa using hs) hb (by simp)
      have hpass : feasibleAt m vs rows (vs.map fun v => n v % m) = true := by
        unfold feasibleAt
        rw [List.all_eq_true]
        intro row hrow
        rw [dense_val hm n hvs row (hkeys row hrow) (hcov row hrow)]
        exact hrows row hrow fun x hx => hd ▸ List.mem_flatMap.mpr ⟨row, hrow, hx⟩
      rw [hok] at hpass
      cases hpass

/-- A pass is sound: it cannot refute memberships and equations that hold
whenever their dependencies lie in the conflict. -/
theorem pass_sound (V : Asg σ S C I) {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)}
    (hm : 2 ≤ m) (hci : ProfileAbs.ClassInfoSound sig ci) {mems : List (MemIn α σ S C Λ)}
    {eqs : List (EqIn σ S C Λ)} {d : List Λ} (h : pass m sig ci mems eqs = some d)
    (hmems : ∀ mi ∈ mems, mi.dep ⊆ d → mi.z.L (evalW V mi.w))
    (heqs : ∀ e ∈ eqs, e.dep ⊆ d → evalW V e.lhs = evalW V e.rhs) : False := by
  simp only [pass] at h
  split at h
  · cases h
  · have hmr := memRows_sound V hm hci ProfileAbs.St.init mems (ProfileAbs.memoOK_init m sig)
    refine solve_sound (by omega) (nodup_collectVars m _ List.nodup_nil) ?_
      (fun row hrow e he hc => cover_collectVars m _ row hrow e he hc) h (cnt V sig) ?_
    · intro row hrow
      rcases List.mem_append.mp hrow with hrow | hrow
      · exact (hmr row hrow).1
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hrow
        exact (eqRow_sound V sig e).1
    · intro row hrow hdep
      rcases List.mem_append.mp hrow with hrow | hrow
      · obtain ⟨_, mi, hmi, hd, hv⟩ := hmr row hrow
        exact hv (hmems mi hmi (hd ▸ hdep))
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
        obtain ⟨_, hd, hv⟩ := eqRow_sound V sig e
        exact hv (heqs e he (hd ▸ hdep)) m

/-- `check_letter_conflict` is sound: it cannot refute memberships and
equations that hold whenever their dependencies lie in the conflict. -/
theorem check_sound (V : Asg σ S C I) {letters : List σ} {ci : σ → α → Option (Bool × Bool)}
    (hci : ∀ sig, ProfileAbs.ClassInfoSound sig (ci sig)) {mems : List (MemIn α σ S C Λ)}
    {eqs : List (EqIn σ S C Λ)} {d : List Λ} (h : check letters ci mems eqs = some d)
    (hmems : ∀ mi ∈ mems, mi.dep ⊆ d → mi.z.L (evalW V mi.w))
    (heqs : ∀ e ∈ eqs, e.dep ⊆ d → evalW V e.lhs = evalW V e.rhs) : False := by
  unfold check at h
  split at h
  · cases h
  · obtain ⟨p, hp, hpass⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨m, hm, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨sig, _, rfl⟩ := List.mem_map.mp hp'
    have hm2 : 2 ≤ m := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      omega
    exact pass_sound V hm2 (hci sig) hpass hmems heqs

end Sound

end LetterCount

/-- The letter-count conflict (O3, `check_letter_conflict`): under the walk
invariant, the check cannot refute memberships and equations of the node
whose dependencies lie in `D`. A membership is read twice, as the view of
its fact (`q`) and as the Z3 regex that `profile_abs` reads (`z`); the
caller vouches that `L(q) ⊆ L(z)`. -/
theorem WalkInv.letter_conflict [DecidableEq α] [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {letters : List σ}
    {ci : σ → α → Option (Bool × Bool)} (hci : ∀ sig, ProfileAbs.ClassInfoSound sig (ci sig))
    {mems : List (LetterCount.MemIn α σ S C Λ)} {eqs : List (LetterCount.EqIn σ S C Λ)}
    (hmems : ∀ mi ∈ mems, mi.fact ∈ fs ∧ ∀ u, L mi.q u → mi.z.L u)
    (heqs : ∀ e ∈ eqs, e.fact ∈ fs) {d : List Λ}
    (hcheck : LetterCount.check letters ci mems eqs = some d) (hd : d ⊆ D) : False :=
  LetterCount.check_sound V hci hcheck
    (fun mi hmi hdep => (hmems mi hmi).2 _ ((View.holds_memb (m := .brz) T mi.q _).mp
      (h mi.fact (hmems mi hmi).1 (List.Subset.trans hdep hd))))
    (fun e he hdep => h e.fact (heqs e he) (List.Subset.trans hdep hd))

end Z3SeqProofs.NSeq
