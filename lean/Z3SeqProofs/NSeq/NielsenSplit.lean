import Z3SeqProofs.NSeq.LengthRules

/-!
# Nielsen splits of the word-equation facet

`word_eq_split::split` (`seq_eq_facet.cpp`) is the split of the
word-equation facet. It reads the head tokens of an equation in either
direction (its loops over `dir`): forward the first tokens, backward the
last ones. It has four steps, and this module proves each of them sound
for the walk of `Constraint.lean`.

* Length alignment (the edges `length-prefix` and `length-suffix`) reads
  an equation whose heads are a token `x` of variable length and a unit
  `c`. If the arithmetic solver implies `len(x) = 1`
  (`solver_facet_i::implies`, called as `sf.implies`), it substitutes
  `x := c`, with the join of the equation's dependency and the
  implication's. It is a propagation: one branch, committed
  (`WalkInv.lengthAlign`).
* `seq-eq-char` reads an equation whose heads are units `a` and `b`. If
  the ambient context already has `a ≠ b` (`ambient_ref::literal_if_false`),
  the node is in conflict (`WalkInv.charEq_conflict`). Otherwise it
  substitutes one unit by the other and adds `a = b`, both with the
  equation's dependency (`WalkInv.charEq`).
* The five-way split reads an equation `x₁·L = x₂·R` whose heads are both
  of variable length. Its branches are `x₁ := ε`, `x₂ := ε`, `x₁ := x₂`,
  and the extensions `x₁ := x₂·y₁` and `x₂ := x₁·y₂` (the edges
  `v1:=eps`, `v2:=eps`, `v1:=v2`, `v1:=v2.v1'` and `v2:=v1.v2'`), where
  `y₁` and `y₂` are fresh (`word-eq-forward-lhs` and its kin). The last
  three are guarded by `len > 0` (`v1_pos`, `v2_pos`). If the skolems have
  their definitional values (`nielsenSk`), one branch holds of every
  solution (`fiveWay_exhaustive`). `WalkInv.fiveWay` is the split (O2).
* The block split reads an equation `x·r = c₁⋯cₙ·r'`: the head of one side
  is of variable length, and the other side starts with the block `c₁⋯cₙ`
  of units. Its branches are `x := ε` (`v:=eps`), `x := c₁⋯cₖ` for
  `0 < k < n` (`v:=block-prefix`), and `x := c₁⋯cₙ·y` (`v:=c.v'`) with a
  fresh `y` (`word-eq-block-forward`). A middle branch is skipped if the
  token after `x` is a unit distinct from `cₖ₊₁` (`are_distinct`): `x`
  cannot end there. `blockSplit_exhaustive` and `WalkInv.blockSplit`.

Every branch substitutes with `broadcast_subst`, which is `substFacts`,
and adds its guard with the branch's dependency
(`word_eq_split::iterator::next`). `Branch.apply` does both. The
substitutions of the two propagations are justified by `charEq_subst` and
`lengthAlign_subst`; `EqRules.lean` reuses them for the substitution log
of the facet.

A backward step reads words from the end. `orient false` reverses a word,
and `Asg.oriented false` reverses the value of every variable (`Asg.rev`),
so a backward equation is a forward equation under the reversed valuation
(`evalW_orient_eq_iff`). Each step is proved once, for both directions.
`cut fwd n u` cuts `n` characters off `u`, from the front forward and from
the back backward; the skolems have such values.

Modelling choices:

* A token of variable length (`.var`: a variable or an opaque term, see
  `Word.lean`) is sequence-sorted. The C++ also handles character-sorted
  heads, which get no `len > 0` guard and no length equation. Powers are
  not modelled; the split skips them (its `lp || rp` check).
* Soundness does not depend on which equation is split, so the rules are
  stated for any equation of the node. The C++ selects one: length
  alignment reads the first active equation whose sides have at least two
  tokens, and the other steps follow the preferred equation (the index
  `preferred`). It also checks that the equation is normalized, that
  `lh ≠ rh`, that the variable of length alignment is an uninterpreted
  constant that does not occur in the unit, and that the model values of
  the lengths agree. The block is capped by `seq.block_compression`; any
  prefix of the units is a block here.
* The five-way split orders its branches by the length bounds (the array
  `order`). This only permutes them. The branches `x₁ := ε` and
  `x₁ := x₂` are not needed for exhaustiveness; they are sound all the
  same.
* `literal_if_false` and `sf.implies` are oracles. Each returns a
  dependency from the ambient context, and the fact it vouches for,
  `a ≠ b` or `len(x) = len(c)`, is a fact of the walk with that dependency,
  by `WalkInv.derive` or `WalkInv.assume`. In `seq-eq-char`,
  `assumption_facet::add_assumption` records the fact that
  `solver_facet_i::add_constraint` adds.
* `are_distinct` is an oracle with a soundness contract: `dist a b` only if
  the values of `a` and `b` differ. `litDist`, distinct literals, meets it.
* The skolem definitions follow the memo keys of
  `ambient_context_i::mk_fresh_var`. `y₁` and `y₂` read `x₁` and `x₂`. The
  block skolem reads only `x`: its key `block_expr` fixes the length `n` of
  the block.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## Directions -/

/-- A list read in direction `fwd`: forward as it is, backward reversed. -/
def orient {β : Type} : Bool → List β → List β
  | true, l => l
  | false, l => l.reverse

theorem orient_orient {β : Type} (fwd : Bool) (l : List β) : orient fwd (orient fwd l) = l := by
  cases fwd
  · exact List.reverse_reverse l
  · rfl

theorem orient_inj {β : Type} {fwd : Bool} {l l' : List β} :
    orient fwd l = orient fwd l' ↔ l = l' := by
  cases fwd
  · exact List.reverse_inj
  · exact Iff.rfl

theorem length_orient {β : Type} (fwd : Bool) (l : List β) :
    (orient fwd l).length = l.length := by
  cases fwd
  · exact List.length_reverse
  · rfl

theorem orient_singleton {β : Type} (fwd : Bool) (a : β) : orient fwd [a] = [a] := by
  cases fwd <;> rfl

theorem orient_eq_nil {β : Type} {fwd : Bool} {l : List β} : orient fwd l = [] ↔ l = [] := by
  cases fwd
  · exact List.reverse_eq_nil_iff
  · exact Iff.rfl

/-- Cut `n` elements off `u`: off the front forward, off the back
backward. -/
def cut {β : Type} (fwd : Bool) (n : Nat) (u : List β) : List β :=
  orient fwd ((orient fwd u).drop n)

theorem orient_cut {β : Type} (fwd : Bool) (n : Nat) (u : List β) :
    orient fwd (cut fwd n u) = (orient fwd u).drop n :=
  orient_orient fwd _

/-- The valuation under which words read in direction `fwd` are read
forward: `V` itself, or the reversed valuation. -/
def Asg.oriented (V : Asg σ S C I) : Bool → Asg σ S C I
  | true => V
  | false => V.rev

theorem Asg.oriented_str (V : Asg σ S C I) (fwd : Bool) (x : S) :
    (V.oriented fwd).str x = orient fwd (V.str x) := by
  cases fwd <;> rfl

theorem CharTerm.eval_oriented (V : Asg σ S C I) (fwd : Bool) (c : CharTerm σ C) :
    c.eval (V.oriented fwd) = c.eval V := by
  cases fwd <;> cases c <;> rfl

/-- A word read in direction `fwd`: its value is the value of the forward
word under `V.oriented fwd`, read in direction `fwd`. -/
theorem evalW_orient (V : Asg σ S C I) (fwd : Bool) (w : Word σ S C) :
    evalW V (orient fwd w) = orient fwd (evalW (V.oriented fwd) w) := by
  cases fwd
  · have e := evalW_reverse V.rev w
    rw [Asg.rev_rev] at e
    exact e
  · rfl

/-- An equation read in direction `fwd` is the forward equation under
`V.oriented fwd`. -/
theorem evalW_orient_eq_iff (V : Asg σ S C I) (fwd : Bool) (u w : Word σ S C) :
    evalW V (orient fwd u) = evalW V (orient fwd w) ↔
      evalW (V.oriented fwd) u = evalW (V.oriented fwd) w := by
  rw [evalW_orient, evalW_orient, orient_inj]

/-- The substitution `x := r` read in direction `fwd` is justified iff the
forward one is under `V.oriented fwd`. -/
theorem substHolds_orient (V : Asg σ S C I) (fwd : Bool) (x : S) (r : Word σ S C) :
    SubstHolds V (some (.var x, orient fwd r)) ↔
      evalW (V.oriented fwd) r = (V.oriented fwd).str x := by
  show evalW V (orient fwd r) = V.str x ↔ _
  rw [evalW_orient, Asg.oriented_str]
  exact ⟨fun h => by rw [← h, orient_orient], fun h => by rw [h, orient_orient]⟩

theorem lenW_var (V : Asg σ S C I) (x : S) : lenW V [.var x] = (V.str x).length :=
  congrArg List.length (evalW_singleton V (.var x))

theorem evalW_map_ch (V : Asg σ S C I) (cs : List (CharTerm σ C)) :
    evalW V (cs.map (Tok.ch (S := S))) = cs.map (CharTerm.eval V) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (c.eval V :: ·) ih

theorem getElem?_map_of_lt {β γ : Type} (f : β → γ) {l : List β} {k : Nat}
    (hk : k < l.length) : (l.map f)[k]? = some (f l[k]) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]

/-! ## The five-way split -/

/-- The branches of the five-way split of `x₁·L = x₂·R` read in direction
`fwd` (`v1:=eps`, `v2:=eps`, `v1:=v2`, `v1:=v2.v1'` and `v2:=v1.v2'`),
with the fresh `y₁` and `y₂` (`word-eq-forward-lhs` and its kin). -/
def fiveWay (fwd : Bool) (x₁ x₂ y₁ y₂ : S) : List (Branch α σ S C I) :=
  [⟨some (.var x₁, []), []⟩,
    ⟨some (.var x₂, []), []⟩,
    ⟨some (.var x₁, [.var x₂]), [.lenPos [.var x₁]]⟩,
    ⟨some (.var x₁, orient fwd [.var x₂, .var y₁]), [.lenPos [.var x₁]]⟩,
    ⟨some (.var x₂, orient fwd [.var x₁, .var y₂]), [.lenPos [.var x₂]]⟩]

/-- The five-way split is exhaustive: if `y₁` and `y₂` have their
definitional values, one branch holds of every solution of `x₁·L = x₂·R`
read in direction `fwd`. By Levi's lemma one head is a prefix of the other;
if `x₁` is empty the first branch holds, and otherwise one of the
extensions does. -/
theorem fiveWay_exhaustive [EBA α σ] (T : Transitions α) {V : Asg σ S C I} {fwd : Bool}
    {x₁ x₂ y₁ y₂ : S} {L R : Word σ S C}
    (hy₁ : V.str y₁ = cut fwd (V.str x₂).length (V.str x₁))
    (hy₂ : V.str y₂ = cut fwd (V.str x₁).length (V.str x₂))
    (h : evalW V (orient fwd (.var x₁ :: L)) = evalW V (orient fwd (.var x₂ :: R))) :
    ∃ b ∈ fiveWay (α := α) (σ := σ) (C := C) (I := I) fwd x₁ x₂ y₁ y₂, b.Holds T V := by
  have hW₁ : (V.oriented fwd).str y₁ =
      ((V.oriented fwd).str x₁).drop ((V.oriented fwd).str x₂).length := by
    rw [Asg.oriented_str, Asg.oriented_str, Asg.oriented_str, length_orient, hy₁, orient_cut]
  have hW₂ : (V.oriented fwd).str y₂ =
      ((V.oriented fwd).str x₂).drop ((V.oriented fwd).str x₁).length := by
    rw [Asg.oriented_str, Asg.oriented_str, Asg.oriented_str, length_orient, hy₂, orient_cut]
  have h' := (evalW_cons_eq_cons_iff _ _ _ _ _).mp ((evalW_orient_eq_iff V fwd _ _).mp h)
  rcases Nat.eq_zero_or_pos (V.str x₁).length with h0 | hpos
  · refine ⟨_, List.mem_cons_self, ?_, fun _ hc => absurd hc List.not_mem_nil⟩
    exact (List.eq_nil_of_length_eq_zero h0).symm
  · rcases h' with ⟨z, hz, -⟩ | ⟨z, hz, -⟩
    · -- `x₂ = x₁·z`: the extension of `x₂`.
      have hz' : (V.oriented fwd).str x₂ = (V.oriented fwd).str x₁ ++ z := hz
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))), ?_, ?_⟩
      · refine (substHolds_orient V fwd x₂ _).mpr ?_
        show (V.oriented fwd).str x₁ ++ ((V.oriented fwd).str y₂ ++ []) =
          (V.oriented fwd).str x₂
        rw [hW₂, hz', List.drop_left, List.append_nil]
      · intro c hc
        rcases List.mem_singleton.mp hc with rfl
        show 0 < lenW V [.var x₂]
        rw [lenW_var]
        have hl := congrArg List.length hz'
        rw [Asg.oriented_str, Asg.oriented_str, List.length_append, length_orient,
          length_orient] at hl
        omega
    · -- `x₁ = x₂·z`: the extension of `x₁`.
      have hz' : (V.oriented fwd).str x₁ = (V.oriented fwd).str x₂ ++ z := hz
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)), ?_, ?_⟩
      · refine (substHolds_orient V fwd x₁ _).mpr ?_
        show (V.oriented fwd).str x₂ ++ ((V.oriented fwd).str y₁ ++ []) =
          (V.oriented fwd).str x₁
        rw [hW₁, hz', List.drop_left, List.append_nil]
      · intro c hc
        rcases List.mem_singleton.mp hc with rfl
        show 0 < lenW V [.var x₁]
        rw [lenW_var]
        exact hpos

/-! ## Skolems -/

section Skolems
variable [DecidableEq S]

/-- The skolem `y` of an extension (`word-eq-forward-lhs` and its kin):
`x₁` with `|x₂|` characters cut off, in direction `fwd`. It reads `x₁` and
`x₂`, the arguments of its memo key. The skolem of the other extension is
`nielsenSk fwd y₂ x₂ x₁`. -/
def nielsenSk (fwd : Bool) (y x₁ x₂ : S)
    (hy : Var.str y ∉ ([.str x₁, .str x₂] : List (Var S C I))) : Skolem σ S C I :=
  Skolem.ofStr y [.str x₁, .str x₂] (fun V => cut fwd (V.str x₂).length (V.str x₁)) hy
    fun V V' hr => by
      have e₁ : V.str x₁ = V'.str x₁ := hr (.str x₁) List.mem_cons_self
      have e₂ : V.str x₂ = V'.str x₂ := hr (.str x₂) (List.mem_cons_of_mem _ List.mem_cons_self)
      show cut fwd (V.str x₂).length (V.str x₁) = cut fwd (V'.str x₂).length (V'.str x₁)
      rw [e₁, e₂]

theorem nielsenSk_def {fwd : Bool} {y x₁ x₂ : S}
    {hy : Var.str y ∉ ([.str x₁, .str x₂] : List (Var S C I))} {ks : List (Skolem σ S C I)}
    {V : Asg σ S C I} (hk : nielsenSk fwd y x₁ x₂ hy ∈ ks) (hV : SkSat ks V) :
    V.str y = cut fwd (V.str x₂).length (V.str x₁) :=
  hV _ hk

/-- The two skolems of a five-way split, created in this order, form a
well-ordered table if they are distinct and fresh. -/
theorem nielsenSks_wellOrdered {fwd : Bool} {y₁ y₂ x₁ x₂ : S} (hne : y₁ ≠ y₂)
    (hy₁ : Var.str y₁ ∉ ([.str x₁, .str x₂] : List (Var S C I)))
    (hy₂ : Var.str y₂ ∉ ([.str x₂, .str x₁] : List (Var S C I))) :
    SkWellOrdered [nielsenSk (σ := σ) fwd y₁ x₁ x₂ hy₁, nielsenSk fwd y₂ x₂ x₁ hy₂] := by
  rw [SkWellOrdered, List.pairwise_pair]
  refine ⟨fun he => hne (Var.str.inj he).symm, fun hm => hy₂ ?_⟩
  have hm' : Var.str y₂ ∈ ([.str x₁, .str x₂] : List (Var S C I)) := hm
  rw [List.mem_cons, List.mem_singleton] at hm' ⊢
  exact hm'.symm

/-- The skolem `y` of the block extension (`word-eq-block-forward` and
`-backward`): `x` with the `n` characters of the block cut off, in
direction `fwd`. -/
def blockSk (fwd : Bool) (n : Nat) (y x : S) (hy : Var.str y ∉ ([.str x] : List (Var S C I))) :
    Skolem σ S C I :=
  Skolem.ofStr y [.str x] (fun V => cut fwd n (V.str x)) hy fun V V' hr => by
    have e : V.str x = V'.str x := hr (.str x) List.mem_cons_self
    show cut fwd n (V.str x) = cut fwd n (V'.str x)
    rw [e]

theorem blockSk_def {fwd : Bool} {n : Nat} {y x : S}
    {hy : Var.str y ∉ ([.str x] : List (Var S C I))} {ks : List (Skolem σ S C I)}
    {V : Asg σ S C I} (hk : blockSk fwd n y x hy ∈ ks) (hV : SkSat ks V) :
    V.str y = cut fwd n (V.str x) :=
  hV _ hk

end Skolems

/-! ## The block split -/

/-- Whether a middle branch is skipped (the `are_distinct` test before
`v:=block-prefix`): the token after `x` is a unit, and `dist` says that its
character differs from the block's character where `x` would end. -/
def blockSkip (dist : CharTerm σ C → CharTerm σ C → Bool) :
    Tok σ S C → Option (CharTerm σ C) → Bool
  | .ch a, some b => dist a b
  | _, _ => false

/-- The middle branches `x := c₁⋯cₖ` for `0 < k < n` (`v:=block-prefix`).
There are none if `x` is the only token of its side. -/
def blockMids (dist : CharTerm σ C → CharTerm σ C → Bool) (fwd : Bool) (x : S)
    (blk : List (CharTerm σ C)) : Option (Tok σ S C) → List (Branch α σ S C I)
  | none => []
  | some t =>
    ((List.range blk.length).filter fun k => decide (0 < k) && !blockSkip dist t blk[k]?).map
      fun k => ⟨some (.var x, orient fwd ((blk.take k).map Tok.ch)), []⟩

/-- The branches of the block split of `x·r = c₁⋯cₙ·r'` read in direction
`fwd`, where `blk` lists the units of the block in that direction and
`next` is the token after `x` (`next_tok`): `x := ε` (`v:=eps`), the
middle branches, and the extension `x := c₁⋯cₙ·y` (`v:=c.v'`). -/
def blockSplit (dist : CharTerm σ C → CharTerm σ C → Bool) (fwd : Bool) (x y : S)
    (blk : List (CharTerm σ C)) (next : Option (Tok σ S C)) : List (Branch α σ S C I) :=
  ⟨some (.var x, []), []⟩ :: (blockMids dist fwd x blk next ++
    [⟨some (.var x, orient fwd (blk.map Tok.ch ++ [.var y])), []⟩])

/-- Where a value `u` followed by `p` ends against a block `c` followed by
`q`: at the start, strictly inside the block, where `p` then starts with
the block's next element, or past the block. -/
theorem block_cases {β : Type} {u p c q : List β} (h : u ++ p = c ++ q) :
    u = [] ∨ (0 < u.length ∧ u.length < c.length ∧ u = c.take u.length ∧
      p.head? = c[u.length]?) ∨ u = c ++ u.drop c.length := by
  rcases List.append_eq_append_iff.mp h with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, -⟩
  · rcases as with _ | ⟨a, as⟩
    · exact Or.inr (Or.inr (by rw [List.append_nil, List.drop_length, List.append_nil]))
    · rcases u with _ | ⟨b, u⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ⟨Nat.succ_pos _, ?_, List.take_left.symm, ?_⟩)
        · simp only [List.length_append, List.length_cons]
          omega
        · show some a = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · exact Or.inr (Or.inr (by rw [List.drop_left]))

/-- The block split is exhaustive: if `dist` is sound and `y` has its
definitional value, one branch holds of every solution of `x·r = c₁⋯cₙ·r'`
read in direction `fwd`. -/
theorem blockSplit_exhaustive [EBA α σ] (T : Transitions α) {V : Asg σ S C I}
    {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) {fwd : Bool} {x y : S}
    {blk : List (CharTerm σ C)} {r r' : Word σ S C}
    (hy : V.str y = cut fwd blk.length (V.str x))
    (h : evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (blk.map Tok.ch ++ r'))) :
    ∃ b ∈ blockSplit (α := α) (I := I) dist fwd x y blk r.head?, b.Holds T V := by
  have e : (V.oriented fwd).str x ++ evalW (V.oriented fwd) r =
      blk.map (CharTerm.eval (V.oriented fwd)) ++ evalW (V.oriented fwd) r' := by
    have e₀ := (evalW_orient_eq_iff V fwd _ _).mp h
    rw [evalW_append, evalW_map_ch] at e₀
    exact e₀
  have hW : (V.oriented fwd).str y = ((V.oriented fwd).str x).drop blk.length := by
    rw [Asg.oriented_str, Asg.oriented_str, hy, orient_cut]
  rcases block_cases e with h0 | ⟨hpos, hlt, htake, hhead⟩ | hext
  · -- `x` is empty.
    refine ⟨_, List.mem_cons_self, ?_, fun _ hc => absurd hc List.not_mem_nil⟩
    rw [Asg.oriented_str, orient_eq_nil] at h0
    exact h0.symm
  · -- `x` ends strictly inside the block.
    have hk : ((V.oriented fwd).str x).length < blk.length := by
      rw [List.length_map] at hlt
      exact hlt
    rw [getElem?_map_of_lt _ hk] at hhead
    rcases r with _ | ⟨t, r₀⟩
    · exact absurd hhead.symm (Option.some_ne_none _)
    · have hskip : blockSkip dist t blk[((V.oriented fwd).str x).length]? = false := by
        rw [List.getElem?_eq_getElem hk]
        cases t with
        | var z => rfl
        | ch a =>
          cases hd : dist a blk[((V.oriented fwd).str x).length]
          · exact hd
          · have ha : some (a.eval (V.oriented fwd)) =
                some (blk[((V.oriented fwd).str x).length].eval (V.oriented fwd)) := hhead
            have ha' := Option.some.inj ha
            rw [CharTerm.eval_oriented, CharTerm.eval_oriented] at ha'
            exact absurd ha' (hdist _ _ hd)
      have hcond : (decide (0 < ((V.oriented fwd).str x).length) &&
          !blockSkip dist t blk[((V.oriented fwd).str x).length]?) = true := by
        rw [hskip, decide_eq_true hpos]
        rfl
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨_, List.mem_filter.mpr ⟨List.mem_range.mpr hk, hcond⟩, rfl⟩)), ?_,
        fun _ hc => absurd hc List.not_mem_nil⟩
      refine (substHolds_orient V fwd x _).mpr ?_
      rw [evalW_map_ch, List.map_take]
      exact htake.symm
  · -- `x` extends past the block.
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), ?_,
      fun _ hc => absurd hc List.not_mem_nil⟩
    refine (substHolds_orient V fwd x _).mpr ?_
    rw [evalW_append, evalW_map_ch, evalW_singleton]
    show blk.map (CharTerm.eval (V.oriented fwd)) ++ (V.oriented fwd).str y =
      (V.oriented fwd).str x
    rw [hW]
    rw [List.length_map] at hext
    exact hext.symm

/-- `are_distinct` on character terms that are literals. -/
def litDist [DecidableEq σ] : CharTerm σ C → CharTerm σ C → Bool
  | .lit a, .lit b => decide (a ≠ b)
  | _, _ => false

/-- Distinct literals have distinct values. -/
theorem litDist_sound [DecidableEq σ] (V : Asg σ S C I) :
    ∀ a b : CharTerm σ C, litDist a b = true → a.eval V ≠ b.eval V
  | .lit _, .lit _, h => of_decide_eq_true h
  | .lit _, .cvar _, h => absurd h Bool.false_ne_true
  | .cvar _, _, h => absurd h Bool.false_ne_true

/-! ## Unit heads -/

/-- The unit heads `a` and `b` of an equation that holds, read in direction
`fwd`, have equal characters. -/
theorem charEq_heads {V : Asg σ S C I} {fwd : Bool} {a b : CharTerm σ C} {L R : Word σ S C}
    (h : evalW V (orient fwd (.ch a :: L)) = evalW V (orient fwd (.ch b :: R))) :
    a.eval V = b.eval V := by
  have e := (evalW_ch_cons_eq_iff _ a b L R).mp ((evalW_orient_eq_iff V fwd _ _).mp h)
  exact (CharTerm.eval_oriented V fwd a).symm.trans (e.1.trans (CharTerm.eval_oriented V fwd b))

/-- The substitution of `seq-eq-char`, one unit `t` by the other `t'`, is
justified by `a = b`. -/
theorem charEq_subst {V : Asg σ S C I} {a b t t' : CharTerm σ C} (hab : a.eval V = b.eval V)
    (htt : t = a ∧ t' = b ∨ t = b ∧ t' = a) :
    evalW V [.ch t'] = (Tok.ch t : Tok σ S C).eval V := by
  rw [evalW_singleton]
  rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrArg (fun c => [c]) hab.symm
  · exact congrArg (fun c => [c]) hab

/-- The substitution of length alignment is justified: if `len(x) = len(c)`,
the head `x` against the unit head `c` of an equation that holds, read in
direction `fwd`, is `c`. -/
theorem lengthAlign_subst {V : Asg σ S C I} {fwd : Bool} {x : S} {c : CharTerm σ C}
    {r r' : Word σ S C}
    (he : evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (.ch c :: r')))
    (hl : lenW V [.var x] = lenW V [.ch c]) :
    evalW V [.ch c] = (Tok.var x : Tok σ S C).eval V := by
  have hlen : (V.str x).length = 1 := by
    rw [lenW_var] at hl
    exact hl
  have e := (evalW_orient_eq_iff V fwd _ _).mp he
  rw [evalW_cons, evalW_cons] at e
  have hx : (V.oriented fwd).str x = [c.eval (V.oriented fwd)] :=
    (List.append_inj e (by
      show ((V.oriented fwd).str x).length = 1
      rw [Asg.oriented_str, length_orient, hlen])).1
  rw [Asg.oriented_str, CharTerm.eval_oriented] at hx
  rw [evalW_singleton]
  exact (orient_inj.mp (hx.trans (orient_singleton fwd _).symm)).symm

/-! ## The steps keep the walk invariant -/

section Walk
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]

/-- The five-way split (O2, in `word_eq_split::split`) keeps the walk
invariant: if the skolems have their definitional values, the walk can
enter one of its branches with the dependency of the equation, after
dropping any facts. -/
theorem WalkInv.fiveWay {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {fwd : Bool} {x₁ x₂ y₁ y₂ : S}
    {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.eq (orient fwd (.var x₁ :: L)) (orient fwd (.var x₂ :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D)
    (hy₁ : V.str y₁ = cut fwd (V.str x₂).length (V.str x₁))
    (hy₂ : V.str y₂ = cut fwd (V.str x₁).length (V.str x₂)) :
    ∃ b ∈ fiveWay (α := α) (σ := σ) (C := C) (I := I) fwd x₁ x₂ y₁ y₂,
      ∀ fs', fs' ⊆ fs → WalkInv T V D (b.apply d fs') := by
  obtain ⟨b, hb, hB⟩ := fiveWay_exhaustive T hy₁ hy₂ (h _ hf hdD)
  exact ⟨b, hb, fun _ hsub => walkInv_apply (h.mono hsub) fun _ => hB⟩

/-- The block split (O2, in `word_eq_split::split`) keeps the walk
invariant, with the variable on either side of the equation. -/
theorem WalkInv.blockSplit {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) {fwd : Bool} {x y : S}
    {blk : List (CharTerm σ C)} {r r' : Word σ S C} {d : List Λ}
    (hf : (⟨.eq (orient fwd (.var x :: r)) (orient fwd (blk.map Tok.ch ++ r')), d⟩ :
        DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq (orient fwd (blk.map Tok.ch ++ r')) (orient fwd (.var x :: r)), d⟩ :
        DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (hy : V.str y = cut fwd blk.length (V.str x)) :
    ∃ b ∈ blockSplit (α := α) (I := I) dist fwd x y blk r.head?,
      ∀ fs', fs' ⊆ fs → WalkInv T V D (b.apply d fs') := by
  have he : evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (blk.map Tok.ch ++ r')) := by
    rcases hf with hf | hf
    · exact h _ hf hdD
    · exact Eq.symm (h _ hf hdD)
  obtain ⟨b, hb, hB⟩ := blockSplit_exhaustive T hdist hy he
  exact ⟨b, hb, fun _ hsub => walkInv_apply (h.mono hsub) fun _ => hB⟩

/-- `seq-eq-char`: two unit heads `a` and `b` have equal characters.
Substituting one unit by the other, `t := t'`, and adding `a = b`, both
with the dependency of the equation, keeps the walk invariant. -/
theorem WalkInv.charEq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {fwd : Bool} {a b : CharTerm σ C}
    {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.eq (orient fwd (.ch a :: L)) (orient fwd (.ch b :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ fs)
    {t t' : CharTerm σ C} (htt : t = a ∧ t' = b ∨ t = b ∧ t' = a) :
    WalkInv T V D (⟨.chEq a b, d⟩ :: substFacts (.ch t) [.ch t'] d fs) := by
  have hab : d ⊆ D → a.eval V = b.eval V := fun hdD => charEq_heads (h _ hf hdD)
  intro f hf' hfD
  rcases List.mem_cons.mp hf' with rfl | hf'
  · exact hab hfD
  · exact walkInv_substFacts h (fun hdD => charEq_subst (hab hdD) htt) f hf' hfD

omit [DecidableEq σ] [DecidableEq S] [DecidableEq C] in
/-- The conflict of `seq-eq-char`: two unit heads `a` and `b`, where the
ambient context has `a ≠ b` (`ambient_ref::literal_if_false`). -/
theorem WalkInv.charEq_conflict {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {fwd : Bool} {a b : CharTerm σ C}
    {L R : Word σ S C} {d d' : List Λ}
    (hf : (⟨.eq (orient fwd (.ch a :: L)) (orient fwd (.ch b :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ fs)
    (hne : (⟨.chNe a b, d'⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ++ d' ⊆ D) : False := by
  have hdD' := List.append_subset.mp hdD
  exact h _ hne hdD'.2 (charEq_heads (h _ hf hdD'.1))

/-- Length alignment (`length-prefix`, `length-suffix`): if
`len(x) = len(c)` holds with the dependency `dl` (`sf.implies`), the head
`x` against the unit head `c` is `c`. Substituting `x := c` with the join
of the dependencies keeps the walk invariant. -/
theorem WalkInv.lengthAlign {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {fwd : Bool} {x : S}
    {c : CharTerm σ C} {r r' : Word σ S C} {d dl : List Λ}
    (hf : (⟨.eq (orient fwd (.var x :: r)) (orient fwd (.ch c :: r')), d⟩ :
        DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq (orient fwd (.ch c :: r')) (orient fwd (.var x :: r)), d⟩ :
        DFact α σ S C I Λ) ∈ fs)
    (hl : (⟨Cstr.lenEq [.var x] [.ch c], dl⟩ : DFact α σ S C I Λ) ∈ fs) :
    WalkInv T V D (substFacts (.var x) [.ch c] (d ++ dl) fs) := by
  refine walkInv_substFacts h fun hdD => ?_
  have hdD' := List.append_subset.mp hdD
  have he : evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (.ch c :: r')) := by
    rcases hf with hf | hf
    · exact h _ hf hdD'.1
    · exact Eq.symm (h _ hf hdD'.1)
  exact lengthAlign_subst he (h _ hl hdD'.2)

end Walk

/-! ## Examples -/

section Examples

example : cut true 2 [1, 2, 3] = [3] := rfl

example : cut false 2 [1, 2, 3] = [1] := rfl

/-- Forward, `x₀·L = x₁·R` extends to `x₀ := x₁·y₂` or `x₁ := x₀·y₃`. -/
example :
    fiveWay (α := Nat) (σ := Nat) (C := Nat) (I := Nat) true 0 1 2 3 =
      [⟨some (.var 0, []), []⟩, ⟨some (.var 1, []), []⟩,
        ⟨some (.var 0, [.var 1]), [.lenPos [.var 0]]⟩,
        ⟨some (.var 0, [.var 1, .var 2]), [.lenPos [.var 0]]⟩,
        ⟨some (.var 1, [.var 0, .var 3]), [.lenPos [.var 1]]⟩] :=
  rfl

/-- Backward, `L·x₀ = R·x₁` extends to `x₀ := y₂·x₁` or `x₁ := y₃·x₀`. -/
example :
    fiveWay (α := Nat) (σ := Nat) (C := Nat) (I := Nat) false 0 1 2 3 =
      [⟨some (.var 0, []), []⟩, ⟨some (.var 1, []), []⟩,
        ⟨some (.var 0, [.var 1]), [.lenPos [.var 0]]⟩,
        ⟨some (.var 0, [.var 2, .var 1]), [.lenPos [.var 0]]⟩,
        ⟨some (.var 1, [.var 3, .var 0]), [.lenPos [.var 1]]⟩] :=
  rfl

/-- `x₀·6·r = 5·6·7·r'`: `x₀` can end after `5`, where the next token `6`
matches, but not after `5·6`, where it would meet `7`. -/
example :
    blockSplit (α := Nat) (σ := Nat) (S := Nat) (C := Nat) (I := Nat) litDist true 0 1
        [.lit 5, .lit 6, .lit 7] (some (.ch (.lit 6))) =
      [⟨some (.var 0, []), []⟩, ⟨some (.var 0, [.ch (.lit 5)]), []⟩,
        ⟨some (.var 0, [.ch (.lit 5), .ch (.lit 6), .ch (.lit 7), .var 1]), []⟩] :=
  rfl

/-- Backward, with `x₀` the only token of its side: `r·5·6 = x₀` gives
`x₀ := ε` and `x₀ := y₁·5·6`. -/
example :
    blockSplit (α := Nat) (σ := Nat) (S := Nat) (C := Nat) (I := Nat) litDist false 0 1
        [.lit 6, .lit 5] none =
      [⟨some (.var 0, []), []⟩, ⟨some (.var 0, [.var 1, .ch (.lit 5), .ch (.lit 6)]), []⟩] :=
  rfl

end Examples

end Z3SeqProofs.NSeq
