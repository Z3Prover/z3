import Z3SeqProofs.SeqRewriter
import Z3SeqProofs.BisimUF

/-
The symbolic derivative engine `seq::derive` (`src/ast/rewriter/seq_derive.cpp`)
in Brzozowski mode, and its cofactor enumeration, modeled step by step.
`z3CofsS` is `derive::derivative_cofactors`, which
`regex_bisim::are_equivalent_core` calls through
`seq_rewriter::brz_derivative_cofactors`: the symbolic derivative
`operator()(brzozowski_t, r)`, then `get_cofactors`. Where `z3Cofs`
(`BisimUF.lean`) takes the linear form of the raw `sder`, `z3CofsS` builds
the derivative with the engine's operations and the `seq_rewriter`
constructors (`SeqRewriter.lean`), prunes it with the path state, and
cleans its leaves. Equivalent residuals then often coincide syntactically,
so the bisimulation closes where `z3Cofs` runs out of fuel, as on
`0*0 ≡ 00*` (`Example.lean`).

  Z3                                  model
  `m_path`, `m_path_expr`             `Path`, `pathPred`
  `eval_path_cond`, `push`            `DeriveCfg.eval`, `DeriveCfg.push`
  `mk_ite`                            `mkIteP`
  `apply_ite`                         `applyIte`
  `hoist_ite`                         `hoistB`
  `mk_union_core`, `add_union_elem`   `unionD`, `addUnionElem`
  `mk_inter_core`                     `interD`
  `mk_complement_core`                `complD`
  `mk_xor_core`                       `smartXor0` (`BisimUF.lean`)
  `mk_union`, `mk_inter`, `mk_xor`    `unionT`, `interT`, `xorT`
  `mk_complement`                     `complT`, `hoistU`
  `mk_deriv_concat`, `_core`          `derivConcatT`, `derivConcatL`
  `derive_core`                       `deriveCore`, `deriveOp`
  `derive_rec`                        `deriveRec`
  `operator()(brzozowski_t, r)`       `z3Derive`
  `clean_leaf`                        `cleanLeaf`
  `get_cofactors_rec`                 `cofsRec`, `cofsBranch`
  `derivative_cofactors`              `z3CofsS`

`z3Derive_correct`: the derivative is correct at every character.
`z3CofsS_sound`, `z3CofsS_complete`: `z3CofsS` meets `CofsSound` and
`CofsComplete`, so the verdicts of `areEquivalentCore` with `z3CofsS` are
sound (`areEquivalentCore_z3S_true`, `areEquivalentCore_z3S_false`).

The path state. `derive` decides a guard under the current path with
signed atoms and an interval set, and when it hoists two `ite`s it orders
their guards by AST id (`predicate_algebra::less`). `DeriveCfg` takes these
oracles, and the normalization of `mk_ite`, as parameters, and every
theorem assumes only that they are sound (`DeriveCfg.Sound`): a verdict on
a path holds for every character on it. The verdicts change the shape of
the derivative, never its language. `trivialCfg` decides nothing.
`witCfg wit` decides every path with a satisfiability witness, so
`witCfg RangePred.wit` prunes every path Z3 prunes, and also the
unsatisfiable multi-range paths that Z3's path state lets through.

Not modeled:

* the caches (`cache()`, `top_cache()`, the path-keyed operation caches and
  the cofactor caches), which only reuse results;
* the operation-depth bailout (`m_max_op_depth`), past which Z3 stops
  hoisting `ite`s, and the limits of `get_cofactors_rec`
  (`m_max_cofactor_depth`, `m_max_cofactor_leaves`), past which it throws.
  `hoistB` takes the fuel `A.size + B.size`, which always suffices;
* the stuck derivative: at depth `m_max_depth = 512` `derive_rec` returns
  `re.derivative(v, r)`, while `deriveRec` falls back to `sder r` when its
  fuel 512 runs out;
* the Antimirov mode (`antimirov_t`) and `light_ant_derivative_cofactors`;
* symbolic nullability: `null` is total on `RE`, while `is_nullable` can
  return a Boolean term, which `derive_core` turns into an `ite`.
  `is_nullable` first returns `get_info`'s nullability when it is known,
  as it is on `RE`, and `info::loop` agrees with `null`: a loop with
  `hi < lo` is not nullable. The structural loop cases of `is_nullable`,
  which ignore `hi`, are reached only when the info is unknown;
* the guards of character classes: `δ(pred p)` is `mk_ite(p, ε, ∅)`, where
  `derive_range`, `derive_to_re` and `derive_of_pred` build the guard of a
  `re.range`, a one-character `str.to_re` or a `re.of_pred` over the
  derivative variable. `clean_leaf` rebuilds such a node with
  `seq_rewriter::mk_app`, whose rewrites of it are not modeled: `cleanLeaf`
  keeps `pred p`;
* nodes that `RE` lacks, and their cases of `derive_core`: `str.to_re` of
  more than one character, `re.opt`, `re.+` of anything but `re.allchar`,
  `re.diff`, `re.reverse`, regex `ite`s, the unary `re.union`, `re.inter`,
  `re.++` and `re.xor`, and loops whose bounds are terms, which
  `derive_core` rebuilds with `mk_loop` when the bounds are numerals;
* leaves that contain an `ite`. In Brzozowski mode every operation hoists
  the `ite`s of its arguments, so the derivative is an `ite` tree over
  `ite`-free leaves, which is what `TTerm` represents. The exceptions are
  the bailouts and nodes that `RE` lacks, such as `str.to_re(str.at(s, i))`,
  in which `clean_leaf` can expose an `ite`. So the same-condition `ite`
  merge of `add_union_elem` and the splitting of a nested `ite` by
  `decompose_ite` in `get_cofactors_rec` never apply here.

Representation as in `SeqRewriter.lean`: `RE.fullSeq` is `re.all`,
`RE.dotPlus` is `re.+ re.allchar`, `pred ⊤` is `re.allchar`, and
`RE.asConcat` does not match `RE.dotPlus`, as `is_concat` does not match
`re.+`.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Paths and the path oracle -/

/-- The literals pushed by `push`: `(c, true)` asserts `c`, `(c, false)`
asserts `¬c`. The head is the most recent literal. -/
abbrev Path (α : Type) := List (α × Bool)

/-- A character satisfies every literal of a path. -/
def PathSat (P : Path α) (a : σ) : Prop := ∀ q ∈ P, EBA.models q.1 a = q.2

theorem pathSat_nil (a : σ) : PathSat ([] : Path α) a := fun _ h => nomatch h

theorem pathSat_cons {c : α} {b : Bool} {P : Path α} {a : σ} :
    PathSat ((c, b) :: P) a ↔ EBA.models c a = b ∧ PathSat P a := by
  constructor
  · intro h
    exact ⟨h (c, b) (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  · rintro ⟨hc, hP⟩ q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hc
    · exact hP q hq

/-- The predicate of a literal. -/
def litPred (c : α) (b : Bool) : α := if b then c else EBA.compl c

/-- `m_path_expr`: `and(… and(true, ℓ₁) …, ℓₙ)` over the pushed literals. -/
def pathPred : Path α → α
  | [] => EBA.top
  | (c, b) :: P => EBA.inf (pathPred P) (litPred c b)

theorem models_litPred (c : α) (b : Bool) (a : σ) :
    EBA.models (litPred c b) a = true ↔ EBA.models c a = b := by
  cases b <;> simp [litPred, EBA.models_compl]

theorem models_pathPred (P : Path α) (a : σ) :
    EBA.models (pathPred P) a = true ↔ PathSat P a := by
  induction P with
  | nil => simp only [pathPred, EBA.models_top, true_iff]; exact pathSat_nil a
  | cons q P ih =>
    obtain ⟨c, b⟩ := q
    rw [pathPred, EBA.models_inf, Bool.and_eq_true, ih, models_litPred, pathSat_cons]
    exact And.comm

/-- The parameters of the derivative engine that this model leaves abstract.

* `norm`: `predicate_algebra::normalize`, applied by `mk_ite`;
* `eval P c`: `eval_path_cond(c)` under the path `P`, `some b` when the
  path decides `c`;
* `push P c b`: `push(c, !b)`, i.e. the attempt to extend `P` by `(c, b)`:
  `some true` if `P` implies the literal (`l_true`), `some false` if `P`
  contradicts it (`l_false`), `none` if it is pushed (`l_undef`);
* `less`: `predicate_algebra::less`, the AST-id order `hoist_ite` uses to
  pick the condition it hoists first. -/
structure DeriveCfg (α : Type) where
  norm : α → α
  eval : Path α → α → Option Bool
  push : Path α → α → Bool → Option Bool
  less : α → α → Bool

/-- The oracles are sound: normalization preserves the predicate, and every
verdict holds for all characters on the path. Nothing is required of
`less`, nor of the oracles' completeness. -/
structure DeriveCfg.Sound (cfg : DeriveCfg α) : Prop where
  norm_models : ∀ c (a : σ), EBA.models (cfg.norm c) a = EBA.models c a
  eval_sound : ∀ P c b, cfg.eval P c = some b → ∀ a : σ, PathSat P a → EBA.models c a = b
  push_sound : ∀ P c b r, cfg.push P c b = some r → ∀ a : σ, PathSat P a →
    (EBA.models c a == b) = r

/-- No normalization, no path reasoning. -/
def trivialCfg : DeriveCfg α := ⟨id, fun _ _ => none, fun _ _ _ => none, fun _ _ => false⟩

theorem trivialCfg_sound : (trivialCfg : DeriveCfg α).Sound (σ := σ) where
  norm_models _ _ := rfl
  eval_sound _ _ _ h := nomatch h
  push_sound _ _ _ _ h := nomatch h

/-- Path evaluation by a satisfiability witness: `c` is implied when
`P ∧ ¬c` has no witness and refuted when `P ∧ c` has none. -/
def witEval (wit : α → Option σ) (P : Path α) (c : α) : Option Bool :=
  if (wit (EBA.inf (pathPred P) (EBA.compl c))).isNone then some true
  else if (wit (EBA.inf (pathPred P) c)).isNone then some false
  else none

theorem witEval_sound {wit : α → Option σ}
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false)
    {P : Path α} {c : α} {b : Bool} (h : witEval wit P c = some b) (a : σ) (hP : PathSat P a) :
    EBA.models c a = b := by
  have hPa := (models_pathPred P a).mpr hP
  unfold witEval at h
  split at h
  · rename_i hw
    cases h
    have := wit_complete _ (Option.isNone_iff_eq_none.mp hw) a
    rw [EBA.models_inf, hPa, EBA.models_compl] at this
    simpa using this
  split at h
  · rename_i hw
    cases h
    have := wit_complete _ (Option.isNone_iff_eq_none.mp hw) a
    rw [EBA.models_inf, hPa] at this
    simpa using this
  · cases h

/-- The configuration of a decision procedure for the predicates: exact
path evaluation, no normalization, and the given hoisting order. -/
def witCfg (wit : α → Option σ) (less : α → α → Bool) : DeriveCfg α where
  norm := id
  eval := witEval wit
  push P c b := (witEval wit P c).map (· == b)
  less := less

theorem witCfg_sound {wit : α → Option σ}
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false) (less : α → α → Bool) :
    (witCfg wit less).Sound (σ := σ) where
  norm_models _ _ := rfl
  eval_sound _ _ _ h a hP := witEval_sound wit_complete h a hP
  push_sound P c b r h a hP := by
    simp only [witCfg] at h
    cases hv : witEval wit P c with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      cases h
      rw [witEval_sound wit_complete hv a hP]

/-! ## Transition terms -/

/-- The number of nodes of a transition term. -/
def TTerm.size : TTerm α σ → Nat
  | .leaf _ => 1
  | .ite _ t e => t.size + e.size + 1

/-- Syntactic equality of transition terms (`t == e` on hash-consed ASTs). -/
def TTerm.beq [DecidableEq α] : TTerm α σ → TTerm α σ → Bool
  | .leaf r, .leaf s => decide (r = s)
  | .ite c t e, .ite c' t' e' => decide (c = c') && t.beq t' && e.beq e'
  | .leaf _, .ite _ _ _ => false
  | .ite _ _ _, .leaf _ => false

theorem TTerm.eq_of_beq [DecidableEq α] : ∀ {t u : TTerm α σ}, t.beq u = true → t = u
  | .leaf r, .leaf s, h => by
    simp only [TTerm.beq, decide_eq_true_eq] at h
    rw [h]
  | .ite c t e, .ite c' t' e', h => by
    simp only [TTerm.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ht⟩, he⟩ := h
    rw [TTerm.eq_of_beq ht, TTerm.eq_of_beq he]
  | .leaf _, .ite _ _ _, h => by simp [TTerm.beq] at h
  | .ite _ _ _, .leaf _, h => by simp [TTerm.beq] at h

theorem TTerm.eval_ite_true {c : α} {a : σ} (hc : EBA.models c a = true) (t e : TTerm α σ) :
    (TTerm.ite c t e).eval a = t.eval a := by
  simp only [TTerm.eval, hc, ite_true]

theorem TTerm.eval_ite_false {c : α} {a : σ} (hc : EBA.models c a = false) (t e : TTerm α σ) :
    (TTerm.ite c t e).eval a = e.eval a := by
  simp only [TTerm.eval, hc, Bool.false_eq_true, ite_false]

/-! ## `mk_ite` and `apply_ite` -/

section Ite
variable [DecidableEq α]

/-- `mk_ite(c, t, e)` under the path `P`: normalize `c`, then drop the
`ite` when `c` is `true`/`false`, the branches coincide, or the path
decides `c`. -/
def mkIteP (cfg : DeriveCfg α) (P : Path α) (c : α) (t e : TTerm α σ) : TTerm α σ :=
  if cfg.norm c = EBA.top ∨ t.beq e = true then t
  else if cfg.norm c = EBA.bot then e
  else match cfg.eval P (cfg.norm c) with
    | some true => t
    | some false => e
    | none => .ite (cfg.norm c) t e

theorem mkIteP_eval {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {P : Path α} {a : σ}
    (hP : PathSat P a) (c : α) (t e : TTerm α σ) :
    (mkIteP cfg P c t e).eval a = if EBA.models c a then t.eval a else e.eval a := by
  have hn := hcfg.norm_models c a
  unfold mkIteP
  split
  · rename_i h
    rcases h with h | h
    · rw [h, EBA.models_top] at hn
      rw [← hn, ite_eq_left rfl]
    · rw [TTerm.eq_of_beq h]
      split <;> rfl
  split
  · rename_i _ h
    rw [h, EBA.models_bot] at hn
    rw [← hn]
    rfl
  split
  · rename_i _ _ h
    rw [← hn, hcfg.eval_sound P _ true h a hP, ite_eq_left rfl]
  · rename_i _ _ h
    rw [← hn, hcfg.eval_sound P _ false h a hP]
    rfl
  · rw [TTerm.eval, hn]

/-- The last lines of `apply_ite`: build the `ite` if both branches
survived, else return the survivor. -/
def iteOpt (cfg : DeriveCfg α) (P : Path α) (c : α) :
    Option (TTerm α σ) → Option (TTerm α σ) → Option (TTerm α σ)
  | some t, some e => some (mkIteP cfg P c t e)
  | some t, none => some t
  | none, e => e

/-- `apply_ite`: Shannon expansion on `c` with path pruning. `kt P'`/`ke P'`
compute the branch under the path `P'` it runs in. `push(c, false)`
comes first, and an implied literal returns its branch at once, so an
implied `¬c` discards a computed `then` branch. `none` is the C++
`nullptr`: both literals are contradicted. -/
def applyIte (cfg : DeriveCfg α) (P : Path α) (c : α) (kt ke : Path α → TTerm α σ) :
    Option (TTerm α σ) :=
  if cfg.push P c true = some true then some (kt P)
  else if cfg.push P c false = some true then some (ke P)
  else iteOpt cfg P c
    (if cfg.push P c true = some false then none else some (kt ((c, true) :: P)))
    (if cfg.push P c false = some false then none else some (ke ((c, false) :: P)))

theorem iteOpt_true {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {P : Path α} {a : σ}
    (hP : PathSat P a) {c : α} (hc : EBA.models c a = true) (t : TTerm α σ)
    (o : Option (TTerm α σ)) (d : TTerm α σ) :
    ((iteOpt cfg P c (some t) o).getD d).eval a = t.eval a := by
  cases o with
  | none => rfl
  | some e =>
    simp only [iteOpt, Option.getD_some]
    rw [mkIteP_eval hcfg hP, hc, ite_eq_left rfl]

theorem iteOpt_false {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {P : Path α} {a : σ}
    (hP : PathSat P a) {c : α} (hc : EBA.models c a = false) (o : Option (TTerm α σ))
    (e : TTerm α σ) (d : TTerm α σ) :
    ((iteOpt cfg P c o (some e)).getD d).eval a = e.eval a := by
  cases o with
  | none => rfl
  | some t =>
    simp only [iteOpt, Option.getD_some]
    rw [mkIteP_eval hcfg hP, hc]
    rfl

/-- `apply_ite` evaluates, at every character on the path, to the branch
the character selects, computed under a path the character satisfies. -/
theorem applyIte_spec {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {P : Path α} {a : σ}
    (hP : PathSat P a) (c : α) (kt ke : Path α → TTerm α σ) (Q : RE α → Prop)
    (hkt : ∀ P', PathSat P' a → EBA.models c a = true → Q ((kt P').eval a))
    (hke : ∀ P', PathSat P' a → EBA.models c a = false → Q ((ke P').eval a))
    (d : TTerm α σ) : Q (((applyIte cfg P c kt ke).getD d).eval a) := by
  unfold applyIte
  split
  · rename_i h
    have hs := hcfg.push_sound P c true true h a hP
    exact hkt P hP (by simpa using hs)
  split
  · rename_i _ h
    have hs := hcfg.push_sound P c false true h a hP
    exact hke P hP (by simpa using hs)
  cases hc : EBA.models c a with
  | true =>
    have hT : cfg.push P c true ≠ some false := fun h => by
      have := hcfg.push_sound P c true false h a hP
      simp [hc] at this
    rw [ite_eq_right hT, iteOpt_true hcfg hP hc]
    exact hkt _ (pathSat_cons.mpr ⟨hc, hP⟩) hc
  | false =>
    have hF : cfg.push P c false ≠ some false := fun h => by
      have := hcfg.push_sound P c false false h a hP
      simp [hc] at this
    rw [ite_eq_right hF, iteOpt_false hcfg hP hc]
    exact hke _ (pathSat_cons.mpr ⟨hc, hP⟩) hc

end Ite

/-! ## `hoist_ite` -/

section Hoist
variable [DecidableEq α]

/-- `applyIte_spec` for a language: every branch denotes `G` on the
characters that select it. -/
theorem applyIte_lang {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {P : Path α} {a : σ}
    (hP : PathSat P a) (c : α) (kt ke : Path α → TTerm α σ) (G : List σ → Prop)
    (hkt : ∀ P', PathSat P' a → EBA.models c a = true → ∀ w, L ((kt P').eval a) w ↔ G w)
    (hke : ∀ P', PathSat P' a → EBA.models c a = false → ∀ w, L ((ke P').eval a) w ↔ G w)
    (d : TTerm α σ) : ∀ w, L (((applyIte cfg P c kt ke).getD d).eval a) w ↔ G w :=
  applyIte_spec hcfg hP c kt ke (fun r => ∀ w, L r w ↔ G w) hkt hke d

/-- `mk_core` for a binary operator: `hoist_ite`, with `core` (`mk_union_core`,
`mk_inter_core`, `mk_xor_core`) on two leaves. `hoist_ite` hoists the `ite`
of the left argument, or the one with the `less` condition when both are
`ite`s, and merges two `ite`s on the same condition. Hoisting the right
argument's `ite`, or the left one after the swap, applies the operator to
swapped arguments, as Z3 does. Every recursive call is `mk_union` (etc.)
under the path `apply_ite` extends. A contradicted `apply_ite` yields `∅`.
The fuel `A.size + B.size` always suffices; on exhaustion the operator is
applied pointwise. -/
def hoistB (core : RE α → RE α → RE α) (cfg : DeriveCfg α) :
    Nat → Path α → TTerm α σ → TTerm α σ → TTerm α σ
  | 0, _, A, B => A.liftB core B
  | _ + 1, _, .leaf x, .leaf y => .leaf (core x y)
  | n + 1, P, .ite c t e, .leaf y =>
    (applyIte cfg P c (fun P' => hoistB core cfg n P' t (.leaf y))
      (fun P' => hoistB core cfg n P' e (.leaf y))).getD (.leaf .bot)
  | n + 1, P, .leaf x, .ite c t e =>
    (applyIte cfg P c (fun P' => hoistB core cfg n P' t (.leaf x))
      (fun P' => hoistB core cfg n P' e (.leaf x))).getD (.leaf .bot)
  | n + 1, P, .ite c1 t1 e1, .ite c2 t2 e2 =>
    if cfg.less c2 c1 then
      if c2 = c1 then
        (applyIte cfg P c2 (fun P' => hoistB core cfg n P' t2 t1)
          (fun P' => hoistB core cfg n P' e2 e1)).getD (.leaf .bot)
      else
        (applyIte cfg P c2 (fun P' => hoistB core cfg n P' t2 (.ite c1 t1 e1))
          (fun P' => hoistB core cfg n P' e2 (.ite c1 t1 e1))).getD (.leaf .bot)
    else
      if c1 = c2 then
        (applyIte cfg P c1 (fun P' => hoistB core cfg n P' t1 t2)
          (fun P' => hoistB core cfg n P' e1 e2)).getD (.leaf .bot)
      else
        (applyIte cfg P c1 (fun P' => hoistB core cfg n P' t1 (.ite c2 t2 e2))
          (fun P' => hoistB core cfg n P' e1 (.ite c2 t2 e2))).getD (.leaf .bot)

/-- `hoistB` applies a symmetric operator `op` pointwise, given that `core`
does so on leaves. -/
theorem hoistB_correct {core op : RE α → RE α → RE α} {cfg : DeriveCfg α}
    (hcfg : cfg.Sound (σ := σ)) (hcore : ∀ x y (w : List σ), L (core x y) w ↔ L (op x y) w)
    (hsymm : ∀ x y (w : List σ), L (op x y) w ↔ L (op y x) w) (a : σ) :
    ∀ (n : Nat) (P : Path α) (A B : TTerm α σ), PathSat P a →
      ∀ w, L ((hoistB core cfg n P A B).eval a) w ↔ L (op (A.eval a) (B.eval a)) w := by
  intro n
  induction n with
  | zero =>
    intro P A B _ w
    rw [hoistB, liftB_correct]
    exact hcore _ _ w
  | succ n ih =>
    intro P A B hP
    cases A with
    | leaf x =>
      cases B with
      | leaf y => exact hcore x y
      | ite c t e =>
        rw [hoistB]
        refine applyIte_lang hcfg hP c _ _ _ ?_ ?_ _
        · intro P' hP' hc w
          refine (ih P' t (.leaf x) hP' w).trans ?_
          rw [TTerm.eval_ite_true hc]
          exact hsymm _ _ w
        · intro P' hP' hc w
          refine (ih P' e (.leaf x) hP' w).trans ?_
          rw [TTerm.eval_ite_false hc]
          exact hsymm _ _ w
    | ite c1 t1 e1 =>
      cases B with
      | leaf y =>
        rw [hoistB]
        refine applyIte_lang hcfg hP c1 _ _ _ ?_ ?_ _
        · intro P' hP' hc w
          rw [ih P' t1 (.leaf y) hP' w, TTerm.eval_ite_true hc]
        · intro P' hP' hc w
          rw [ih P' e1 (.leaf y) hP' w, TTerm.eval_ite_false hc]
      | ite c2 t2 e2 =>
        rw [hoistB]
        split
        · split
          · rename_i _ h
            subst h
            refine applyIte_lang hcfg hP c2 _ _ _ ?_ ?_ _
            · intro P' hP' hc w
              refine (ih P' t2 t1 hP' w).trans ?_
              rw [TTerm.eval_ite_true hc, TTerm.eval_ite_true hc]
              exact hsymm _ _ w
            · intro P' hP' hc w
              refine (ih P' e2 e1 hP' w).trans ?_
              rw [TTerm.eval_ite_false hc, TTerm.eval_ite_false hc]
              exact hsymm _ _ w
          · refine applyIte_lang hcfg hP c2 _ _ _ ?_ ?_ _
            · intro P' hP' hc w
              refine (ih P' t2 _ hP' w).trans ?_
              rw [TTerm.eval_ite_true (c := c2) hc]
              exact hsymm _ _ w
            · intro P' hP' hc w
              refine (ih P' e2 _ hP' w).trans ?_
              rw [TTerm.eval_ite_false (c := c2) hc]
              exact hsymm _ _ w
        · split
          · rename_i _ h
            subst h
            refine applyIte_lang hcfg hP c1 _ _ _ ?_ ?_ _
            · intro P' hP' hc w
              rw [ih P' t1 t2 hP' w, TTerm.eval_ite_true hc, TTerm.eval_ite_true hc]
            · intro P' hP' hc w
              rw [ih P' e1 e2 hP' w, TTerm.eval_ite_false hc, TTerm.eval_ite_false hc]
          · refine applyIte_lang hcfg hP c1 _ _ _ ?_ ?_ _
            · intro P' hP' hc w
              rw [ih P' t1 _ hP' w, TTerm.eval_ite_true (c := c1) hc]
            · intro P' hP' hc w
              rw [ih P' e1 _ hP' w, TTerm.eval_ite_false (c := c1) hc]

/-- `mk_complement` on a transition term: `apply_ite` through each `ite`,
with `core` (`mk_complement_core`) on the leaves. A contradicted
`apply_ite` yields `dflt` (`Σ*`). -/
def hoistU (core : RE α → RE α) (dflt : RE α) (cfg : DeriveCfg α) :
    Path α → TTerm α σ → TTerm α σ
  | _, .leaf x => .leaf (core x)
  | P, .ite c t e =>
    (applyIte cfg P c (fun P' => hoistU core dflt cfg P' t)
      (fun P' => hoistU core dflt cfg P' e)).getD (.leaf dflt)

/-- `hoistU` complements pointwise, given that `core` complements leaves. -/
theorem hoistU_correct {core : RE α → RE α} {dflt : RE α} {cfg : DeriveCfg α}
    (hcfg : cfg.Sound (σ := σ)) (hcore : ∀ x (w : List σ), L (core x) w ↔ ¬ L x w) (a : σ) :
    ∀ (A : TTerm α σ) (P : Path α), PathSat P a →
      ∀ w, L ((hoistU core dflt cfg P A).eval a) w ↔ ¬ L (A.eval a) w := by
  intro A
  induction A with
  | leaf x => intro _ _; exact hcore x
  | ite c t e iht ihe =>
    intro P hP
    rw [hoistU]
    refine applyIte_lang hcfg hP c _ _ _ ?_ ?_ _
    · intro P' hP' hc w
      rw [iht P' hP' w, TTerm.eval_ite_true hc]
    · intro P' hP' hc w
      rw [ihe P' hP' w, TTerm.eval_ite_false hc]

end Hoist

/-! ## Leaf operations

What `mk_union`, `mk_inter`, `mk_complement` and `mk_deriv_concat` do when
no argument is an `ite`: `mk_union_core`, `mk_inter_core` and
`mk_complement_core` in Brzozowski mode, and the last lines of
`mk_deriv_concat_core`. -/

theorem L_union_iff (a b : RE α) (w : List σ) : L (.union a b) w ↔ L a w ∨ L b w := Iff.rfl

/-- A set of regexes denotes the union of its members. -/
def LAny (S : List (RE α)) (w : List σ) : Prop := ∃ s ∈ S, L s w

theorem LAny_nil (w : List σ) : ¬ LAny ([] : List (RE α)) w := fun ⟨_, h, _⟩ => nomatch h

theorem LAny_cons {s : RE α} {S : List (RE α)} {w : List σ} :
    LAny (s :: S) w ↔ L s w ∨ LAny S w := by
  constructor
  · rintro ⟨x, hx, hw⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hw
    · exact Or.inr ⟨x, hx, hw⟩
  · rintro (hw | ⟨x, hx, hw⟩)
    · exact ⟨s, List.mem_cons_self .., hw⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hw⟩

theorem LAny_singleton {s : RE α} {w : List σ} : LAny [s] w ↔ L s w := by
  rw [LAny_cons]
  exact ⟨fun h => h.elim id fun h' => (LAny_nil w h').elim, Or.inl⟩

theorem LAny_append {S T : List (RE α)} {w : List σ} :
    LAny (S ++ T) w ↔ LAny S w ∨ LAny T w := by
  constructor
  · rintro ⟨x, hx, hw⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl ⟨x, hx, hw⟩
    · exact Or.inr ⟨x, hx, hw⟩
  · rintro (⟨x, hx, hw⟩ | ⟨x, hx, hw⟩)
    · exact ⟨x, List.mem_append.mpr (Or.inl hx), hw⟩
    · exact ⟨x, List.mem_append.mpr (Or.inr hx), hw⟩

/-- The disjuncts of a regex, left to right: the order in which the
worklist of `mk_union_core` visits them. -/
def flatU : RE α → List (RE α)
  | .union x y => flatU x ++ flatU y
  | .eps => [.eps]
  | .bot => [.bot]
  | .pred p => [.pred p]
  | .inter x y => [.inter x y]
  | .concat x y => [.concat x y]
  | .star x => [.star x]
  | .compl x => [.compl x]
  | .xor x y => [.xor x y]
  | .loop x lo hi => [.loop x lo hi]

theorem flatU_lang (r : RE α) (w : List σ) : LAny (flatU r) w ↔ L r w := by
  induction r with
  | union x y ihx ihy =>
    show LAny (flatU x ++ flatU y) w ↔ (L x w ∨ L y w)
    rw [LAny_append, ihx, ihy]
  | eps => exact LAny_singleton
  | bot => exact LAny_singleton
  | pred _ => exact LAny_singleton
  | inter _ _ _ _ => exact LAny_singleton
  | concat _ _ _ _ => exact LAny_singleton
  | star _ _ => exact LAny_singleton
  | compl _ _ => exact LAny_singleton
  | xor _ _ _ _ => exact LAny_singleton
  | loop _ _ _ _ => exact LAny_singleton

/-- `set[i] = set.back(); set.pop_back()` on the members from `i` on, the
first of which is removed. -/
def swapTail : List (RE α) → List (RE α)
  | [] => []
  | x :: xs => (x :: xs).getLast (List.cons_ne_nil x xs) :: (x :: xs).dropLast

theorem LAny_swapTail (S : List (RE α)) (w : List σ) : LAny (swapTail S) w ↔ LAny S w := by
  cases S with
  | nil => exact Iff.rfl
  | cons x xs =>
    have e : LAny (x :: xs) w ↔
        LAny ((x :: xs).dropLast ++ [(x :: xs).getLast (List.cons_ne_nil x xs)]) w := by
      rw [List.dropLast_concat_getLast]
    rw [e, LAny_append, LAny_singleton]
    show LAny (_ :: _) w ↔ _
    rw [LAny_cons]
    exact Or.comm

/-- The outcome of a pass of the loop of `add_union_elem` over the set. -/
inductive UScan (α : Type) where
  /-- No member is related to the element: insert it. -/
  | append
  /-- A member is the element or contains it: drop the element. -/
  | absorbed
  /-- The first member contained in the element is swap-removed, giving
  this set. -/
  | removed (S : List (RE α))

section Union
variable [DecidableEq α]

/-- A pass of the loop of `add_union_elem`: the first member `s` with
`s == e` or `is_subset(e, s)` absorbs `e`; failing that, the first member
with `is_subset(s, e)` is swap-removed. Elements are leaves, so the
same-condition `ite` merge never applies. -/
def unionScan (e : RE α) : List (RE α) → UScan α
  | [] => .append
  | s :: rest =>
    if s = e ∨ isSubset e s = true then .absorbed
    else if isSubset s e = true then .removed (swapTail rest)
    else match unionScan e rest with
      | .append => .append
      | .absorbed => .absorbed
      | .removed S' => .removed (s :: S')

theorem unionScan_absorbed (e : RE α) :
    ∀ S, unionScan e S = .absorbed → ∀ w : List σ, L e w → LAny S w := by
  intro S
  induction S with
  | nil => intro h; cases h
  | cons s rest ih =>
    intro h w hw
    rw [unionScan] at h
    split at h
    · rename_i hs
      refine LAny_cons.mpr (Or.inl ?_)
      rcases hs with rfl | hs
      · exact hw
      · exact isSubset_sound hs w hw
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hr
      exact LAny_cons.mpr (Or.inr (ih hr w hw))
    · cases h

theorem unionScan_removed (e : RE α) :
    ∀ S S', unionScan e S = .removed S' →
      ∀ w : List σ, (LAny S' w ∨ L e w ↔ LAny S w ∨ L e w) := by
  intro S
  induction S with
  | nil => intro S' h; cases h
  | cons s rest ih =>
    intro S' h w
    rw [unionScan] at h
    split at h
    · cases h
    split at h
    · rename_i hs
      cases h
      rw [LAny_swapTail, LAny_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inr (isSubset_sound hs w h)
        · exact Or.inl h
        · exact Or.inr h
    split at h
    · cases h
    · cases h
    · rename_i S'' hr
      cases h
      rw [LAny_cons, LAny_cons, or_assoc, or_assoc, ih S'' hr w]

/-- `add_union_elem`: repeat the pass until `e` is absorbed or inserted.
Each removal shrinks the set, so the fuel `S.length + 1` that `unionSet`
provides does not run out; `addUnionElem_lang` does not depend on that. -/
def addUnionElem (e : RE α) : Nat → List (RE α) → List (RE α)
  | 0, S => S ++ [e]
  | n + 1, S => match unionScan e S with
    | .append => S ++ [e]
    | .absorbed => S
    | .removed S' => addUnionElem e n S'

theorem addUnionElem_lang (e : RE α) (w : List σ) :
    ∀ n S, LAny (addUnionElem e n S) w ↔ LAny S w ∨ L e w := by
  intro n
  induction n with
  | zero => intro S; rw [addUnionElem, LAny_append, LAny_singleton]
  | succ n ih =>
    intro S
    rw [addUnionElem]
    split
    · rw [LAny_append, LAny_singleton]
    · rename_i h
      exact ⟨Or.inl, fun h' => h'.elim id (unionScan_absorbed e S h w)⟩
    · rename_i S' h
      rw [ih S']
      exact unionScan_removed e S S' h w

/-- The loop of `mk_union_core` over the flattened disjuncts: skip `∅`,
`add_union_elem` the rest. -/
def unionSet : List (RE α) → List (RE α) → List (RE α)
  | S, [] => S
  | S, e :: es => unionSet (if e.isEmpty then S else addUnionElem e (S.length + 1) S) es

theorem unionSet_lang (w : List σ) :
    ∀ (es S : List (RE α)), LAny (unionSet S es) w ↔ LAny S w ∨ LAny es w := by
  intro es
  induction es with
  | nil =>
    intro S
    rw [unionSet]
    exact ⟨Or.inl, fun h => h.elim id fun h' => (LAny_nil w h').elim⟩
  | cons e es ih =>
    intro S
    rw [unionSet, ih, LAny_cons]
    split
    · rename_i he
      rw [RE.isEmpty_true_iff.mp he]
      exact ⟨fun h => h.elim Or.inl fun h' => Or.inr (Or.inr h'),
        fun h => h.elim Or.inl fun h' => h'.elim False.elim Or.inr⟩
    · rw [addUnionElem_lang, or_assoc]

end Union

section Leaf
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `r = set[0]`, then `r = m_re.mk_union_base(r, set[i])` for the other
members; `∅` for the empty set. -/
def foldUnion : List (RE α) → RE α
  | [] => .bot
  | r :: rs => rs.foldl unionBase r

theorem foldl_unionBase_lang (w : List σ) :
    ∀ (rs : List (RE α)) (acc : RE α), L (rs.foldl unionBase acc) w ↔ L acc w ∨ LAny rs w := by
  intro rs
  induction rs with
  | nil =>
    intro acc
    show L acc w ↔ L acc w ∨ LAny [] w
    exact ⟨Or.inl, fun h => h.elim id fun h' => (LAny_nil w h').elim⟩
  | cons r rs ih =>
    intro acc
    rw [List.foldl_cons, ih, unionBase_correct, L_union_iff, LAny_cons, or_assoc]

theorem foldUnion_lang (S : List (RE α)) (w : List σ) : L (foldUnion S) w ↔ LAny S w := by
  cases S with
  | nil => exact ⟨False.elim, fun h => (LAny_nil w h).elim⟩
  | cons r rs => rw [foldUnion, foldl_unionBase_lang, LAny_cons]

/-- `mk_union_core`. -/
def unionD (a b : RE α) : RE α :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else if a = b then a
  else if a.isFullSeq || b.isFullSeq then RE.fullSeq
  else if (flatU a ++ flatU b).any RE.isFullSeq then RE.fullSeq
  else foldUnion (unionSet [] (flatU a ++ flatU b))

theorem unionD_correct (a b : RE α) (w : List σ) : L (unionD a b) w ↔ L (.union a b) w := by
  unfold unionD
  split
  · rename_i h
    rw [RE.isEmpty_true_iff.mp h]
    exact ⟨Or.inr, fun h' => h'.elim False.elim id⟩
  split
  · rename_i _ h
    rw [RE.isEmpty_true_iff.mp h]
    exact ⟨Or.inl, fun h' => h'.elim id False.elim⟩
  split
  · rename_i _ _ h
    subst h
    exact ⟨Or.inl, fun h' => h'.elim id id⟩
  split
  · rename_i _ _ _ h
    refine ⟨fun _ => ?_, fun _ => L_fullSeq w⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (L_of_isFullSeq h w)
    · exact Or.inr (L_of_isFullSeq h w)
  split
  · rename_i _ _ _ _ h
    refine ⟨fun _ => ?_, fun _ => L_fullSeq w⟩
    obtain ⟨x, hx, hfx⟩ := List.any_eq_true.mp h
    have hl : LAny (flatU a ++ flatU b) w := ⟨x, hx, L_of_isFullSeq hfx w⟩
    rw [LAny_append, flatU_lang, flatU_lang] at hl
    exact hl
  · rw [foldUnion_lang, unionSet_lang, LAny_append, flatU_lang, flatU_lang]
    exact ⟨fun h => h.elim (fun h' => (LAny_nil w h').elim) id, Or.inr⟩

/-- `mk_inter_core` in Brzozowski mode. -/
def interD (a b : RE α) : RE α :=
  if isSubset a b then a
  else if isSubset b a then b
  else if RE.areComplements a b then .bot
  else interR a b

theorem interD_correct (a b : RE α) (w : List σ) : L (interD a b) w ↔ L (.inter a b) w := by
  unfold interD
  split
  · rename_i h
    exact ⟨fun ha => ⟨ha, isSubset_sound h w ha⟩, And.left⟩
  split
  · rename_i _ h
    exact ⟨fun hb => ⟨isSubset_sound h w hb, hb⟩, And.right⟩
  split
  · rename_i _ _ h
    refine ⟨False.elim, fun hab => ?_⟩
    have hab' : L a w ∧ L b w := hab
    rcases RE.areComplements_true_iff.mp h with rfl | rfl
    · exact hab'.1 hab'.2
    · exact hab'.2 hab'.1
  · exact interR_correct a b w

/-- `mk_complement_core` on a leaf: `~~r → r`, `~∅ → Σ*`, De Morgan
through union and intersection, else `mk_complement` (which maps `~Σ*`
to `∅`). -/
def complD : RE α → RE α
  | .compl r => r
  | .bot => RE.fullSeq
  | .union x y => interD (complD x) (complD y)
  | .inter x y => unionD (complD x) (complD y)
  | .eps => complR .eps
  | .pred p => complR (.pred p)
  | .concat x y => complR (.concat x y)
  | .star x => complR (.star x)
  | .xor x y => complR (.xor x y)
  | .loop x lo hi => complR (.loop x lo hi)

theorem complD_correct (r : RE α) (w : List σ) : L (complD r) w ↔ ¬ L r w := by
  induction r generalizing w with
  | compl e _ => rw [complD]; exact Classical.not_not.symm
  | bot => rw [complD]; exact ⟨fun _ h => h, fun _ => L_fullSeq w⟩
  | union x y ihx ihy =>
    rw [complD, interD_correct]
    show (L (complD x) w ∧ L (complD y) w) ↔ ¬ (L x w ∨ L y w)
    rw [ihx, ihy]
    exact not_or.symm
  | inter x y ihx ihy =>
    rw [complD, unionD_correct]
    show (L (complD x) w ∨ L (complD y) w) ↔ ¬ (L x w ∧ L y w)
    rw [ihx, ihy]
    exact ⟨fun h ⟨h1, h2⟩ => h.elim (· h1) (· h2),
      fun h => (Classical.em (L x w)).elim (fun h1 => .inr fun h2 => h ⟨h1, h2⟩) .inl⟩
  | eps => rw [complD]; exact complR_correct _ w
  | pred _ => rw [complD]; exact complR_correct _ w
  | concat _ _ _ _ => rw [complD]; exact complR_correct _ w
  | star _ _ => rw [complD]; exact complR_correct _ w
  | xor _ _ _ _ => rw [complD]; exact complR_correct _ w
  | loop _ _ _ _ => rw [complD]; exact complR_correct _ w

/-- `mk_deriv_concat_core` on a leaf, in Brzozowski mode: `∅·t → ∅`,
`ε·t → t`, else `mk_re_append`. -/
def derivConcatL (d tail : RE α) : RE α :=
  if d.isEmpty then d
  else if d.isEpsilon then tail
  else appendR d tail

theorem derivConcatL_correct (d tail : RE α) (w : List σ) :
    L (derivConcatL d tail) w ↔ L (.concat d tail) w := by
  unfold derivConcatL
  split
  · rename_i h
    rw [RE.isEmpty_true_iff.mp h]
    exact ⟨False.elim, fun h' => L_concat_bot_left tail w h'⟩
  split
  · rename_i _ h
    rw [RE.isEpsilon_true_iff.mp h]
    exact (L_concat_eps_left tail w).symm
  · exact appendR_correct d tail w

end Leaf

/-! ## The derivative

`derive_rec` and `derive_core` in Brzozowski mode. -/

theorem L_concat_congr_left {a a' b : RE α} (h : ∀ w : List σ, L a w ↔ L a' w)
    (w : List σ) : L (.concat a b) w ↔ L (.concat a' b) w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact ⟨w1, w2, rfl, (h w1).mp h1, h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact ⟨w1, w2, rfl, (h w1).mpr h1, h2⟩

theorem L_xor_comm (a b : RE α) (w : List σ) : L (.xor a b) w ↔ L (.xor b a) w := by
  show (L a w ↔ ¬ L b w) ↔ (L b w ↔ ¬ L a w)
  constructor
  · intro h
    exact ⟨fun hb ha => h.mp ha hb,
      fun hna => Classical.byContradiction fun hnb => hna (h.mpr hnb)⟩
  · intro h
    exact ⟨fun ha hb => h.mp hb ha,
      fun hnb => Classical.byContradiction fun hna => hnb (h.mpr hna)⟩

section Derive
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `mk_deriv_concat` in Brzozowski mode: `mk_ite` through the `ite`s of
the derivative, `mk_deriv_concat_core` on its leaves. Only `derive_core`
calls it, and the path is empty there. -/
def derivConcatT (cfg : DeriveCfg α) (tail : RE α) : TTerm α σ → TTerm α σ
  | .leaf d => .leaf (derivConcatL d tail)
  | .ite c t e => mkIteP cfg [] c (derivConcatT cfg tail t) (derivConcatT cfg tail e)

theorem derivConcatT_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (tail : RE α)
    (a : σ) : ∀ (D : TTerm α σ) (w : List σ),
      L ((derivConcatT cfg tail D).eval a) w ↔ L (.concat (D.eval a) tail) w := by
  intro D
  induction D with
  | leaf d => exact derivConcatL_correct d tail
  | ite c t e iht ihe =>
    intro w
    rw [derivConcatT, mkIteP_eval hcfg (pathSat_nil a)]
    cases hc : EBA.models c a with
    | true =>
      rw [ite_eq_left rfl, TTerm.eval_ite_true hc]
      exact iht w
    | false =>
      rw [TTerm.eval_ite_false hc]
      exact ihe w

/-- `mk_union` on transition terms: `hoist_ite` from the empty path, and
`mk_union_core` on two leaves. -/
def unionT (cfg : DeriveCfg α) (A B : TTerm α σ) : TTerm α σ :=
  hoistB unionD cfg (A.size + B.size) [] A B

/-- `mk_inter` on transition terms. -/
def interT (cfg : DeriveCfg α) (A B : TTerm α σ) : TTerm α σ :=
  hoistB interD cfg (A.size + B.size) [] A B

/-- `mk_xor` on transition terms; `mk_xor_core` is `mk_xor0`. -/
def xorT (cfg : DeriveCfg α) (A B : TTerm α σ) : TTerm α σ :=
  hoistB smartXor0 cfg (A.size + B.size) [] A B

/-- `mk_complement` on transition terms. -/
def complT (cfg : DeriveCfg α) (A : TTerm α σ) : TTerm α σ :=
  hoistU complD RE.fullSeq cfg [] A

theorem unionT_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ)
    (A B : TTerm α σ) (w : List σ) :
    L ((unionT cfg A B).eval a) w ↔ L (A.eval a) w ∨ L (B.eval a) w :=
  hoistB_correct (op := RE.union) hcfg unionD_correct (fun _ _ _ => Or.comm) a _ [] A B
    (pathSat_nil a) w

theorem interT_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ)
    (A B : TTerm α σ) (w : List σ) :
    L ((interT cfg A B).eval a) w ↔ L (A.eval a) w ∧ L (B.eval a) w :=
  hoistB_correct (op := RE.inter) hcfg interD_correct (fun _ _ _ => And.comm) a _ [] A B
    (pathSat_nil a) w

omit [TotalOrder (RE α)] in
theorem xorT_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ)
    (A B : TTerm α σ) (w : List σ) :
    L ((xorT cfg A B).eval a) w ↔ (L (A.eval a) w ↔ ¬ L (B.eval a) w) :=
  hoistB_correct (op := RE.xor) hcfg smartXor0_correct L_xor_comm a _ [] A B
    (pathSat_nil a) w

theorem complT_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ)
    (A : TTerm α σ) (w : List σ) : L ((complT cfg A).eval a) w ↔ ¬ L (A.eval a) w :=
  hoistU_correct hcfg complD_correct a A [] (pathSat_nil a) w

/-- The cases of `derive_core` past the base cases; `dr` is `derive_rec`.
A concatenation whose head is a concatenation is first right-associated
by `mk_re_append`, and derived again if that changed it. A loop derives to
`∅` once `hi = 0` or `hi < lo`, else to `δ(r1)·mk_loop(r1, lo-1, hi-1)`,
where `Nat`'s `lo - 1` is Z3's `lo == 0 ? 0 : lo - 1`. -/
def deriveOp (cfg : DeriveCfg α) (dr : RE α → TTerm α σ) : RE α → TTerm α σ
  | .pred p => mkIteP cfg [] p (.leaf .eps) (.leaf .bot)
  | .concat r1 r2 =>
    if r1.asConcat.isSome ∧ appendR r1 r2 ≠ .concat r1 r2 then dr (appendR r1 r2)
    else if null r1 then unionT cfg (derivConcatT cfg r2 (dr r1)) (dr r2)
    else derivConcatT cfg r2 (dr r1)
  | .union r1 r2 => unionT cfg (dr r1) (dr r2)
  | .xor r1 r2 => xorT cfg (dr r1) (dr r2)
  | .inter r1 r2 => interT cfg (dr r1) (dr r2)
  | .compl r1 => complT cfg (dr r1)
  | .star r1 => derivConcatT cfg (starR r1) (dr r1)
  | .loop r1 lo none => derivConcatT cfg (loopR r1 (lo - 1) none) (dr r1)
  | .loop r1 lo (some hi) =>
    if hi = 0 ∨ hi < lo then .leaf .bot
    else derivConcatT cfg (loopR r1 (lo - 1) (some (hi - 1))) (dr r1)
  | .eps => .leaf .bot
  | .bot => .leaf .bot

theorem deriveOp_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {dr : RE α → TTerm α σ} {a : σ} (hrec : ∀ r v, L ((dr r).eval a) v ↔ L r (a :: v))
    (r : RE α) (v : List σ) : L ((deriveOp cfg dr r).eval a) v ↔ L r (a :: v) := by
  have hrec' : ∀ r v, L ((dr r).eval a) v ↔ L (derivative a r) v :=
    fun r v => (hrec r v).trans (derivative_correct r a v).symm
  cases r with
  | pred p =>
    rw [deriveOp, mkIteP_eval hcfg (pathSat_nil a)]
    refine Iff.trans ?_ (derivative_correct (.pred p) a v)
    rw [derivative]
    exact Iff.rfl
  | concat r1 r2 =>
    rw [deriveOp]
    split
    · rw [hrec]
      exact appendR_correct r1 r2 (a :: v)
    refine Iff.trans ?_ (derivative_correct (.concat r1 r2) a v)
    split
    · rename_i _ hn
      rw [unionT_correct hcfg, derivConcatT_correct hcfg, L_concat_congr_left (hrec' r1),
        hrec' r2, derivative, ite_eq_left hn]
      exact Iff.rfl
    · rename_i _ hn
      rw [derivConcatT_correct hcfg, L_concat_congr_left (hrec' r1), derivative,
        ite_eq_right hn]
  | union r1 r2 => exact (unionT_correct hcfg a _ _ v).trans (or_congr (hrec r1 v) (hrec r2 v))
  | xor r1 r2 =>
    exact (xorT_correct hcfg a _ _ v).trans (iff_congr (hrec r1 v) (not_congr (hrec r2 v)))
  | inter r1 r2 =>
    exact (interT_correct hcfg a _ _ v).trans (and_congr (hrec r1 v) (hrec r2 v))
  | compl r1 => exact (complT_correct hcfg a _ v).trans (not_congr (hrec r1 v))
  | star r1 =>
    exact (derivConcatT_correct hcfg (starR r1) a (dr r1) v).trans
      ((L_concat_congr_right (starR_correct r1) v).trans
        ((L_concat_congr_left (hrec' r1) v).trans (derivative_correct (.star r1) a v)))
  | loop r1 lo hi =>
    cases hi with
    | none =>
      exact (derivConcatT_correct hcfg (loopR r1 (lo - 1) none) a (dr r1) v).trans
        ((L_concat_congr_right (loopR_correct r1 (lo - 1) none) v).trans
          ((L_concat_congr_left (hrec' r1) v).trans
            (derivative_correct (.loop r1 lo none) a v)))
    | some n =>
      refine Iff.trans ?_ (derivative_correct (.loop r1 lo (some n)) a v)
      rw [deriveOp, derivative]
      by_cases hc : n = 0 ∨ n < lo
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact Iff.rfl
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact (derivConcatT_correct hcfg _ a (dr r1) v).trans
          ((L_concat_congr_right (loopR_correct r1 (lo - 1) (some (n - 1))) v).trans
            (L_concat_congr_left (hrec' r1) v))
  | eps => exact ⟨False.elim, fun h => absurd h (List.cons_ne_nil a v)⟩
  | bot => exact ⟨False.elim, False.elim⟩

/-- `derive_core`: `δ(∅) = δ(ε) = ∅`, `δ(Σ*) = δ(Σ⁺) = Σ*`, `δ(Σ) = ε`,
then `deriveOp`. -/
def deriveCore (cfg : DeriveCfg α) (dr : RE α → TTerm α σ) (r : RE α) : TTerm α σ :=
  if r.isEmpty || r.isEpsilon then .leaf .bot
  else if r.isFullSeq || r.isDotPlus then .leaf RE.fullSeq
  else if r.isFullChar then .leaf .eps
  else deriveOp cfg dr r

theorem deriveCore_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {dr : RE α → TTerm α σ} {a : σ} (hrec : ∀ r v, L ((dr r).eval a) v ↔ L r (a :: v))
    (r : RE α) (v : List σ) : L ((deriveCore cfg dr r).eval a) v ↔ L r (a :: v) := by
  unfold deriveCore
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [RE.isEmpty_true_iff.mp h]
      exact ⟨False.elim, False.elim⟩
    · rw [RE.isEpsilon_true_iff.mp h]
      exact ⟨False.elim, fun h' => absurd h' (List.cons_ne_nil a v)⟩
  split
  · rename_i _ h
    refine ⟨fun _ => ?_, fun _ => L_fullSeq v⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact L_of_isFullSeq h _
    · exact (RE.isDotPlus_lang h _).mpr (List.cons_ne_nil a v)
  split
  · rename_i _ _ h
    rw [RE.isFullChar_true_iff.mp h]
    constructor
    · intro hv
      have hv' : v = [] := hv
      subst hv'
      exact ⟨a, rfl, EBA.models_top a⟩
    · rintro ⟨c, hc, -⟩
      exact (List.cons.inj hc).2
  · exact deriveOp_correct hcfg hrec r v

/-- `derive_rec` with fuel `512 - m_depth`. When the fuel runs out, Z3
returns the stuck derivative `re.derivative(v, r)`; here it is `sder r`. -/
def deriveRec (cfg : DeriveCfg α) : Nat → RE α → TTerm α σ
  | 0, r => sder r
  | n + 1, r => deriveCore cfg (deriveRec cfg n) r

theorem deriveRec_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ) :
    ∀ (n : Nat) (r : RE α) (v : List σ), L ((deriveRec cfg n r).eval a) v ↔ L r (a :: v) := by
  intro n
  induction n with
  | zero =>
    intro r v
    rw [deriveRec, sder_correct]
    exact derivative_correct r a v
  | succ n ih =>
    intro r v
    rw [deriveRec]
    exact deriveCore_correct hcfg ih r v

/-- `derive(brzozowski_t, v, r)`: `derive_rec` from depth 0, i.e. with
fuel `m_max_depth = 512`. -/
def z3Derive (cfg : DeriveCfg α) (r : RE α) : TTerm α σ := deriveRec cfg 512 r

/-- The derivative is correct at every character. -/
theorem z3Derive_correct {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (r : RE α) (a : σ)
    (v : List σ) : L ((z3Derive cfg r).eval a) v ↔ L r (a :: v) :=
  deriveRec_correct hcfg a 512 r v

end Derive

/-! ## Cofactor enumeration

`clean_leaf` and `get_cofactors_rec`. -/

/-- One branch of `get_cofactors_rec`: `push(c, !b)`, then the enumeration
`k` of the branch, under the same path if the path implies the literal
(`l_true`), under the extended path if it is undecided (`l_undef`), and
not at all if the path contradicts it (`l_false`). -/
def cofsBranch (cfg : DeriveCfg α) (k : Path α → List (α × RE α)) (P : Path α) (c : α)
    (b : Bool) : List (α × RE α) :=
  match cfg.push P c b with
  | some true => k P
  | some false => []
  | none => k ((c, b) :: P)

theorem cofsBranch_sound {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {k : Path α → List (α × RE α)} (Φ : α × RE α → σ → Prop)
    (hk : ∀ Q, ∀ x ∈ k Q, ∀ a : σ, EBA.models x.1 a = true → PathSat Q a ∧ Φ x a)
    (P : Path α) (c : α) (b : Bool) :
    ∀ x ∈ cofsBranch cfg k P c b, ∀ a : σ, EBA.models x.1 a = true →
      PathSat P a ∧ EBA.models c a = b ∧ Φ x a := by
  intro x hx a ha
  unfold cofsBranch at hx
  split at hx
  · rename_i h
    obtain ⟨hP, hΦ⟩ := hk P x hx a ha
    have hs := hcfg.push_sound P c b true h a hP
    exact ⟨hP, by simpa using hs, hΦ⟩
  · exact (List.not_mem_nil hx).elim
  · obtain ⟨hcP, hΦ⟩ := hk _ x hx a ha
    obtain ⟨hc, hP⟩ := pathSat_cons.mp hcP
    exact ⟨hP, hc, hΦ⟩

theorem cofsBranch_complete {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {k : Path α → List (α × RE α)} {a : σ} {Φ : α × RE α → Prop}
    (hk : ∀ Q, PathSat Q a → ∃ x ∈ k Q, Φ x) {P : Path α} (hP : PathSat P a) {c : α}
    {b : Bool} (hc : EBA.models c a = b) : ∃ x ∈ cofsBranch cfg k P c b, Φ x := by
  unfold cofsBranch
  split
  · exact hk P hP
  · rename_i h
    have := hcfg.push_sound P c b false h a hP
    simp [hc] at this
  · exact hk _ (pathSat_cons.mpr ⟨hc, hP⟩)

section Cofactors
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `clean_leaf`: rebuild a leaf bottom-up. Union, intersection, xor and
complement go through the engine's `mk_union`, `mk_inter`, `mk_xor` and
`mk_complement`, which on leaves are `mk_union_core`, `mk_inter_core`,
`mk_xor0` and `mk_complement_core`; concatenation, star and loops go
through `seq_rewriter::mk_app`, i.e. `mk_re_append`, `mk_star` and
`mk_re_loop`. -/
def cleanLeaf : RE α → RE α
  | .union x y => unionD (cleanLeaf x) (cleanLeaf y)
  | .inter x y => interD (cleanLeaf x) (cleanLeaf y)
  | .xor x y => smartXor0 (cleanLeaf x) (cleanLeaf y)
  | .compl x => complD (cleanLeaf x)
  | .concat x y => appendR (cleanLeaf x) (cleanLeaf y)
  | .star x => starR (cleanLeaf x)
  | .loop x lo hi => loopR (cleanLeaf x) lo hi
  | .eps => .eps
  | .bot => .bot
  | .pred p => .pred p

theorem cleanLeaf_correct (r : RE α) (w : List σ) : L (cleanLeaf r) w ↔ L r w := by
  induction r generalizing w with
  | union x y ihx ihy =>
    rw [cleanLeaf, unionD_correct]
    exact or_congr (ihx w) (ihy w)
  | inter x y ihx ihy =>
    rw [cleanLeaf, interD_correct]
    exact and_congr (ihx w) (ihy w)
  | xor x y ihx ihy =>
    rw [cleanLeaf, smartXor0_correct]
    exact iff_congr (ihx w) (not_congr (ihy w))
  | compl x ihx =>
    rw [cleanLeaf, complD_correct]
    exact not_congr (ihx w)
  | concat x y ihx ihy =>
    rw [cleanLeaf, appendR_correct]
    exact (L_concat_congr_left ihx w).trans (L_concat_congr_right ihy w)
  | star x ihx =>
    rw [cleanLeaf, starR_correct]
    exact L_star_congr ihx w
  | loop x lo hi ihx =>
    rw [cleanLeaf, loopR_correct]
    exact loopL_congr ihx lo hi w
  | eps => exact Iff.rfl
  | bot => exact Iff.rfl
  | pred _ => exact Iff.rfl

/-- `get_cofactors_rec` under the path `P`: a leaf is cleaned, and kept
with the path predicate `m_path_expr` unless it is `∅`; at `ite(c, t, e)`
the `c` branch is enumerated before the `¬c` branch. -/
def cofsRec (cfg : DeriveCfg α) : Path α → TTerm α σ → List (α × RE α)
  | P, .leaf r => if (cleanLeaf r).isEmpty then [] else [(pathPred P, cleanLeaf r)]
  | P, .ite c t e =>
    cofsBranch cfg (fun Q => cofsRec cfg Q t) P c true ++
      cofsBranch cfg (fun Q => cofsRec cfg Q e) P c false

/-- Every cofactor holds only on its path, and denotes there the
transition term's leaf. -/
theorem cofsRec_sound {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    ∀ (T : TTerm α σ) (P : Path α), ∀ x ∈ cofsRec cfg P T, ∀ a : σ,
      EBA.models x.1 a = true → PathSat P a ∧ ∀ v, L x.2 v ↔ L (T.eval a) v := by
  intro T
  induction T with
  | leaf r =>
    intro P x hx a ha
    rw [cofsRec] at hx
    split at hx
    · exact (List.not_mem_nil hx).elim
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨(models_pathPred P a).mp ha, cleanLeaf_correct r⟩
  | ite c t e iht ihe =>
    intro P x hx a ha
    rw [cofsRec, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨hP, hc, hx⟩ := cofsBranch_sound hcfg
        (fun x a => ∀ v, L x.2 v ↔ L (t.eval a) v) iht P c true x hx a ha
      refine ⟨hP, fun v => ?_⟩
      rw [TTerm.eval_ite_true hc]
      exact hx v
    · obtain ⟨hP, hc, hx⟩ := cofsBranch_sound hcfg
        (fun x a => ∀ v, L x.2 v ↔ L (e.eval a) v) ihe P c false x hx a ha
      refine ⟨hP, fun v => ?_⟩
      rw [TTerm.eval_ite_false hc]
      exact hx v

/-- Every non-empty residual on the path is denoted by a cofactor whose
guard admits the character. -/
theorem cofsRec_complete {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (a : σ) :
    ∀ (T : TTerm α σ) (P : Path α), PathSat P a → ∀ w, L (T.eval a) w →
      ∃ x ∈ cofsRec cfg P T, EBA.models x.1 a = true ∧ ∀ v, L x.2 v ↔ L (T.eval a) v := by
  intro T
  induction T with
  | leaf r =>
    intro P hP w hw
    rw [cofsRec]
    split
    · rename_i h
      have hc := (cleanLeaf_correct r w).mpr hw
      rw [RE.isEmpty_true_iff.mp h] at hc
      exact False.elim hc
    · exact ⟨_, List.mem_cons_self .., (models_pathPred P a).mpr hP, cleanLeaf_correct r⟩
  | ite c t e iht ihe =>
    intro P hP w hw
    rw [cofsRec]
    cases hc : EBA.models c a with
    | true =>
      rw [TTerm.eval_ite_true hc] at hw ⊢
      obtain ⟨x, hx, hxa⟩ := cofsBranch_complete hcfg (fun Q hQ => iht Q hQ w hw) hP hc
      exact ⟨x, List.mem_append.mpr (Or.inl hx), hxa⟩
    | false =>
      rw [TTerm.eval_ite_false hc] at hw ⊢
      obtain ⟨x, hx, hxa⟩ := cofsBranch_complete hcfg (fun Q hQ => ihe Q hQ w hw) hP hc
      exact ⟨x, List.mem_append.mpr (Or.inr hx), hxa⟩

/-- `derivative_cofactors`: the cofactors of `derive(brzozowski, r)`,
enumerated from the empty path (`get_cofactors` resets `m_path_expr` to
`true`). This is the cofactor function of `regex_bisim`. -/
def z3CofsS (cfg : DeriveCfg α) (r : RE α) : List (α × RE α) :=
  cofsRec cfg [] (z3Derive (σ := σ) cfg r)

theorem z3CofsS_sound {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    CofsSound (σ := σ) (z3CofsS (σ := σ) cfg) := by
  intro r x hx a ha v
  exact ((cofsRec_sound hcfg (z3Derive cfg r) [] x hx a ha).2 v).trans
    (z3Derive_correct hcfg r a v)

theorem z3CofsS_complete {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    CofsComplete (σ := σ) (z3CofsS (σ := σ) cfg) := by
  intro r a w hw
  obtain ⟨x, hx, ha, hxr⟩ := cofsRec_complete hcfg a (z3Derive cfg r) [] (pathSat_nil a) w
    ((z3Derive_correct hcfg r a w).mpr hw)
  exact ⟨x, hx, ha, fun v => (hxr v).trans (z3Derive_correct hcfg r a v)⟩

end Cofactors

/-! ## Bisimulation with the derivative engine -/

section Z3S
variable [DecidableEq α] [TotalOrder α]

/-- With Z3's cofactor function under sound oracles, and a guard
evaluation that refutes only unsatisfiable guards, `l_true` from
`are_equivalent_core` means `p` and `q` are equivalent. -/
theorem areEquivalentCore_z3S_true {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {ev : α → Option Bool} (hev : EvUnsat (σ := σ) ev) {cd : RE α → Bool} (fuel : Nat)
    (p q : RE α) (h : areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some true) :
    ∀ w : List σ, L p w ↔ L q w :=
  areEquivalentCore_true (z3CofsS_complete hcfg) hev fuel p q h

/-- With Z3's cofactor function under sound oracles, a guard evaluation
that proves only satisfiable guards satisfiable, and a sound
`classical_distinguishing`, `l_false` from `are_equivalent_core` means
`p` and `q` differ on some word. -/
theorem areEquivalentCore_z3S_false {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {ev : α → Option Bool} (hsat : EvSat (σ := σ) ev) {cd : RE α → Bool}
    (hcd : CdSound (σ := σ) cd) (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) :=
  areEquivalentCore_false (z3CofsS_sound hcfg) hsat hcd fuel p q h

/-- Completeness with Z3's cofactor function: on a list `C` of states that contains `p ⊕ q`
and is closed under cofactors, and on whose guards `ev` is decisive, a run with fuel
`2 * C.length` answers, and its answer is exact. What is left to show is that such a `C`
exists, i.e. that the cofactor closure of `smartXor p q` is finite. -/
theorem areEquivalentCore_z3S_complete {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ))
    {ev : α → Option Bool} (hsat : EvSat (σ := σ) ev) (hev : EvUnsat (σ := σ) ev)
    {cd : RE α → Bool} (hcd : CdSound (σ := σ) cd) {C : List (RE α)}
    (hC : CofsClosed (z3CofsS (σ := σ) cfg) C) (hdec : EvDecides (z3CofsS (σ := σ) cfg) ev C)
    {p q : RE α} (hr0 : smartXor p q ∈ C) {fuel : Nat} (hfuel : 2 * C.length ≤ fuel) :
    (areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some true ↔
        ∀ w : List σ, L p w ↔ L q w) ∧
      (areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some false ↔
        ∃ w : List σ, ¬ (L p w ↔ L q w)) := by
  have hE : ∀ l ∈ C, (pairOf l).1 ∈ pairSides C ∧ (pairOf l).2 ∈ pairSides C :=
    fun _ hl => mem_pairSides hl
  have hfuel' : (pairSides C).length ≤ fuel := by
    rw [pairSides_length]
    exact hfuel
  exact ⟨areEquivalentCore_eq_true_iff (z3CofsS_sound hcfg) (z3CofsS_complete hcfg) hsat hev
      hcd hC hdec hE hr0 hfuel',
    areEquivalentCore_eq_false_iff (z3CofsS_sound hcfg) (z3CofsS_complete hcfg) hsat hev
      hcd hC hdec hE hr0 hfuel'⟩

end Z3S

end Z3SeqProofs
