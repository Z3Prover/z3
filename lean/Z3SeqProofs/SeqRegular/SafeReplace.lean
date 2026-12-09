import Z3SeqProofs.SeqRegular.LowerScalar

/-
`expr_safe_replace` (`src/ast/rewriter/expr_safe_replace.cpp`) replaces terms
by terms. `insert(src, dst)` (lines 26–31) adds a pair and clears the cache
`m_cache`. The first call of `operator()(e, res)` (lines 43–197) after that
puts the pairs into the cache with `emplace` (lines 49–52), so that the first
pair for a term wins. Its loop (lines 58–189) then answers the terms from the
top down: a term in the cache keeps its answer (lines 60–63), a variable is
its own answer (lines 64–67), and an application first gets the answers of
its arguments, and is then rebuilt with them, or is its own answer when they
are its arguments (lines 68–95). The result is `m_cache.at(e)` (line 190).
The cache outlives the call, but its answers depend only on the pairs and on
the terms, and the model computes them again on each call.
`seq_regular_simplifier.cpp` replaces with it in `prepare_conversions` (lines
1438 and 1562), in `arithmetic_conflict` (line 1696) and in
`retain_shared_conversions` (line 1759).

* `keysOf` is the cache after the pairs are put into it: the target of the
  first pair for each source.
* `NOps.replaceGo` is the loop, as a recursion over the terms, with the depth
  counted down in `fuel`. The C++ has no bound on the depth, and `none`
  stands for a `fuel` that is too small. `NOps.safeReplace` adds the check
  `empty()` (lines 44–47).
* `replaceGo_sound`: when the targets have the values of their sources
  (`CacheSound val keys`), the answers have the values of the terms.
  `keysOf_sound` gives this for the pairs of a list.

What the model leaves out:

* Quantifiers (lines 96–188). `reduce` (`seq_regular_simplifier.cpp`, line
  1997) skips the formulas when any of them has a quantifier, and
  `has_quantifiers` (`src/ast/ast.h`, line 1479) counts the lambdas as well,
  so that the terms in which the simplifier replaces have none. The model
  answers the terms that are not applications with themselves.
* `push_scope`, `pop_scope`, `apply_substitution` and `reset`, which the
  simplifier does not call.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-- The cache of `expr_safe_replace` after `emplace(m_src[i], m_dst[i])`
(lines 49–52): the target of the first pair for each source. -/
def keysOf {E : Type} [DecidableEq E] (subs : List (E × E)) (x : E) : Option E :=
  (subs.find? fun p => p.1 = x).map (·.2)

/-- The pairs keep the values when each target has the value of its
source. -/
theorem keysOf_sound {E σ Ω : Type} [DecidableEq E] {val : E → Val σ Ω}
    {subs : List (E × E)} (h : ∀ p ∈ subs, val p.2 = val p.1) :
    CacheSound val (keysOf subs) := by
  intro x r hx
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hmem := List.mem_of_find?_eq_some hp
  have hpx : p.1 = x := by simpa using List.find?_some hp
  rw [← hpx]
  exact h p hmem

namespace NOps

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- The loop of `operator()` (lines 58–189) on `e`, with the cache `keys`
after the pairs are put into it, and with the depth counted down in `fuel`:
the answer of a term in `keys` (lines 60–63), the term itself for a term
that is not an application (lines 64–67), and else the term rebuilt with the
answers of its arguments when one of them differs (lines 68–95). -/
def replaceGo (keys : E → Option E) : Nat → E → Option E
  | 0, _ => none
  | fuel + 1, e =>
    match keys e with
    | some d => some d
    | none =>
      match O.args e with
      | none => some e
      | some ts =>
        (ts.mapM (replaceGo keys fuel)).map fun xs => if xs = ts then e else O.rebuild e xs

/-- `operator()(e, res)` (lines 43–197) for the pairs `subs`: `e` itself when
there are none (lines 44–47). -/
def safeReplace (subs : List (E × E)) (fuel : Nat) (e : E) : Option E :=
  if subs = [] then some e else O.replaceGo (keysOf subs) fuel e

variable {O} {A : ReAlg R σ} {Ω : Type} [DecidableEq σ] {val : E → Val σ Ω}

/-- When the targets of the cache have the values of their sources, the
answers of the loop have the values of the terms. -/
theorem replaceGo_val (hO : O.Sound A val) {keys : E → Option E}
    (hk : CacheSound val keys) :
    ∀ {fuel : Nat} {e r : E}, O.replaceGo keys fuel e = some r → val r = val e
  | 0, _, _, h => by simp [replaceGo] at h
  | fuel + 1, e, r, h => by
    simp only [replaceGo] at h
    split at h
    · rename_i d hd
      obtain rfl := Option.some.inj h
      exact hk hd
    · split at h
      · obtain rfl := Option.some.inj h
        rfl
      · rename_i ts hts
        obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
        split
        · rfl
        · exact hO.rebuild_val hts
            (CacheSound.mapM_vals (fun h' => replaceGo_val hO hk (fuel := fuel) h') hxs)

/-- `replaceGo_val` as a `CacheSound`. -/
theorem replaceGo_sound (hO : O.Sound A val) {keys : E → Option E}
    (hk : CacheSound val keys) (fuel : Nat) : CacheSound val (O.replaceGo keys fuel) :=
  replaceGo_val hO hk

/-- `operator()(e, res)` keeps the value of `e` when each target has the
value of its source. -/
theorem safeReplace_sound (hO : O.Sound A val) {subs : List (E × E)}
    (h : ∀ p ∈ subs, val p.2 = val p.1) (fuel : Nat) :
    CacheSound val (O.safeReplace subs fuel) := by
  intro e r he
  unfold safeReplace at he
  split at he
  · obtain rfl := Option.some.inj he
    rfl
  · exact replaceGo_val hO (keysOf_sound h) he

end NOps

end Z3SeqProofs.SeqRegular.Compiler
