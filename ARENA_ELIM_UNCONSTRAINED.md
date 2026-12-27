# Aligning `elim-unconstrained-arena` with `elim-unconstrained`

**Goal.** `elim-unconstrained-arena` should accept the same inputs and
eliminate the same variables as `elim-unconstrained`, with respect to
quantifiers, recursive functions, polymorphism and proof mode. Alignment
means one shared acceptance rule for both passes. Where the legacy rule is
unsound, the plan fixes the legacy pass in the same change rather than
copying the bug into the arena pass. Step 3 is the one such case.

This plan is based on reading the `arena` working tree at `d88db39a9` and
one repro run with the checkout `build\z3.exe` (Step 3). No code has been
changed. The passes are:

- legacy: [`elim_unconstrained.cpp`](src/ast/simplifiers/elim_unconstrained.cpp),
  used by default solver preprocessing
  ([`solver_preprocess.cpp`](src/solver/solver_preprocess.cpp#L67)) and the
  `elim-unconstrained` simplifier/tactic;
- arena: [`elim_unconstrained_arena.cpp`](src/ast/simplifiers/elim_unconstrained_arena.cpp),
  opt-in as `elim-unconstrained-arena`.

## Current differences

| Area | Legacy `elim-unconstrained` | Arena `elim-unconstrained-arena` | Action |
| --- | --- | --- | --- |
| Quantifiers | [`get_node()`](src/ast/simplifiers/elim_unconstrained.cpp#L234-L260) disables every subterm of a quantifier **body**, so constants under a binder are never eliminable. Constants outside binders in the same formula remain eligible. The parent must also be [ground](src/ast/simplifiers/elim_unconstrained.cpp#L157-L159). | [`reduce()`](src/ast/simplifiers/elim_unconstrained_arena.cpp#L45-L48) disables every uninterpreted constant in **any formula that contains a quantifier**, including constants outside every binder. There is no parent groundness check. | Step 1: disable by binder scope. |
| Quantifier children | Only the body is traversed; patterns are not nodes. | [Import](src/ast/arena/rewrite_arena_bridge.cpp#L76-L82) adds body, patterns and no-patterns as children. They count as uses and can be parents. | Step 1: disable constants under patterns too; never treat a pattern node as a parent. |
| Recursive functions | `freeze_suffix()` calls [`freeze_recfun()`](src/ast/simplifiers/dependent_expr_state.cpp#L71-L89), which freezes every symbol in non-macro recursive-function bodies. `expr_inverter` has no recursive-function plugin, so `f(x)` for a recursive `f` is never inverted. | Same: [`freeze_suffix()`](src/ast/simplifiers/elim_unconstrained_arena.cpp#L35) and the same inverter. | Step 2: no code change expected; add tests. |
| Declaration parameters | `freeze_suffix()` freezes `g` in `(_ as-array g)`, `(_ map g)` and similar. | Same. | Step 2: tests only. |
| Polymorphism | [Returns](src/ast/simplifiers/elim_unconstrained.cpp#L400-L410) if a suffix formula has type variables. Its [`is_var`](src/ast/simplifiers/elim_unconstrained.cpp#L124-L126) accepts any unfrozen `is_uninterp_const`, so instance constants such as `c<(_ BitVec 8)>` remain eligible. **This is unsound** (repro in Step 3). | [Returns](src/ast/simplifiers/elim_unconstrained_arena.cpp#L28-L33) the same way, **and** [excludes](src/ast/simplifiers/elim_unconstrained_arena.cpp#L53-L56) declarations with `is_polymorphic()`. Instances inherit that flag through [`instantiate_polymorphic`](src/ast/ast.cpp#L2752-L2757). | Step 3 (required): exclude instances in **both** passes. |
| Proof mode | Collects `def_intro`/`apply_def` proofs in `m_trail` but [writes `nullptr` proofs](src/ast/simplifiers/elim_unconstrained.cpp#L379-L391) into the updated formulas; the header calls proofs work in progress. It does not override `supports_proofs()` (default [`false`](src/ast/simplifiers/dependent_expr_state.h#L250)). | [Returns immediately](src/ast/simplifiers/elim_unconstrained_arena.cpp#L26-L27) when proofs are enabled; [`rewrite_arena::eliminate`](src/ast/arena/rewrite_arena.cpp) rejects proof mode. Also `supports_proofs() == false`. | Step 4: keep the effective pass-through behavior. |
| Model reconstruction | One `generic_model_converter` per round (at most three rounds); changed formulas are pushed onto the model trail. | One converter; entries from each successful inversion are merged; changed root formulas are pushed onto the model trail. | Covered by the tests in every step. |
| Effort | Heap by parent count, up to three rebuild rounds when a compound term is created. | Worklist driven by live `query_uses`, bounded by `arena_max_steps` (throws a `rewriter_exception`). | Not part of this alignment. |

In proof mode the two passes already behave the same at both integration
points: [`then_simplifier`](src/ast/simplifiers/then_simplifier.h#L71-L74)
skips simplifiers without `supports_proofs()`, and
[`dependent_expr_state_tactic`](src/tactic/dependent_expr_state_tactic.h#L135-L139)
passes the goal through unchanged. Only a direct call to legacy `reduce()`
in proof mode would drop proofs.

## Steps

### Step 1: Quantifiers - disable by binder scope, not by formula

Why: a constant that occurs under a binder is not unconstrained, because
quantifier instantiation can create further occurrences. A constant that
occurs only outside every binder is safe to eliminate, even if the same
formula contains a quantifier. The legacy pass already makes this
distinction; the arena pass gives up on the whole formula.

1. Replace the `has_quantifiers(f)` loop in `reduce()` with a pass that marks
   only constants under binders. Walk the imported query graph: for each
   reachable `AST_QUANTIFIER` node (forall, exists and lambda), mark the
   declaration of every uninterpreted constant reachable from **all** its
   children, including patterns and no-patterns. Use a visited set, since
   bodies share subterms. Marking is per declaration, as today, so a
   constant that occurs both inside and outside a binder stays disabled.
2. Only `AST_APP` nodes that are not pattern applications may be parents.
   Skip a candidate whose live parent is a quantifier or pattern node.
3. Add a defensive check that the parent has no free de Bruijn variables,
   matching the legacy `is_ground(e)` check. With step 1 it should never
   fire, so count it in a statistic and assert it in debug builds.
4. Confirm that exporting rebuilt quantifiers through
   `rewrite_arena_bridge` preserves patterns, no-patterns, weights, qid and
   skolem ids. A quantified root that does not change must be exported as
   the identical expression.
5. Keep cancellation checks and `arena_max_steps` behavior unchanged.

Tests (add to `src\test\elim_unconstrained_arena.cpp`, and mirror each in
`src\test\elim_uncnstr.cpp` to compare with legacy):

- `(and (= (bvnot x) #x03) (forall ((y Int)) (p y c)))`: `x` is eliminated,
  `c` and `p` are kept. Both passes should give the same result.
- `x` used once outside and once under a binder: not eliminated.
- A constant that appears only in a pattern or no-pattern: not eliminated,
  and the pattern is preserved.
- A lambda body: `(= (select (lambda ((i Int)) (+ i c)) 0) x)` keeps `c`.
- Nested binders and an existential body: no binder-scoped constant is
  promoted.
- A model check on every satisfiable case: the converted model satisfies
  the original formulas, as the existing `validate()` helper does.

### Step 2: Recursive functions and declaration parameters - test, don't change

Both passes rely on `freeze_suffix()`. No code change is expected unless a
test fails.

1. Add a test with a recursive definition (`define-fun-rec`) whose body
   mentions constant `c`, and an assertion where `c` is otherwise
   unconstrained: `c` must stay.
2. Add a test where `x` is the argument of a recursive function application
   used once: `x` is not eliminated (no inverter), and the result matches
   legacy.
3. Add a test where a definition is added in a later incremental scope
   (`freeze_recfun()` is incremental through `m_num_recfun`).
4. Add tests for `as-array` and `map` parameters: `g` is frozen, so it is
   never abstracted.
5. If any case differs, fix the arena pass to use the same freeze predicate.
   Do not add a separate recursive-function check.

### Step 3: Polymorphism - exclude instance constants in both passes (required)

Both passes skip the call when a suffix formula contains type variables.
Only the arena pass also refuses constants whose declaration
`is_polymorphic()`, which includes instances such as `c<(_ BitVec 8)>`.
Instances can be constrained by polymorphic axioms that the SMT core
instantiates lazily (`theory_polymorphism`), or by axioms in an already
processed prefix. Freezing the prefix freezes the polymorphic root `c`, not
the instance declaration, so eliminating the instance detaches it from those
axioms.

This repro was run with the checkout `build\z3.exe` (build hashcode
`d88db39a9`), once with no simplifier and once with each pass set through
`(set-simplifier ...)`:

```smt2
(declare-type-var A)
(declare-fun c () A)
(declare-fun q (A) Bool)
(assert (q c))
(check-sat)
(assert (= (bvnot (as c (_ BitVec 8))) #x03))
(assert (not (q #xfc)))
(check-sat)
```

| Simplifier | First `check-sat` | Second `check-sat` |
| --- | --- | --- |
| none | sat | unsat |
| `elim-unconstrained` | sat | **sat (wrong)** |
| `elim-unconstrained-arena` | sat | unsat |

The second query is unsat: the instance of `(q c)` gives `q(c<BV8>)`, the
inversion forces `c<BV8> = #xfc`, and `(not (q #xfc))` contradicts it.
Legacy eliminates the single suffix occurrence of `c<BV8>` and loses that
link. The shared rule is therefore the arena rule: **a constant whose
declaration `is_polymorphic()` is never a candidate.** Steps:

1. In legacy [`elim_unconstrained`](src/ast/simplifiers/elim_unconstrained.cpp#L124-L126),
   add `!to_app(e)->get_decl()->is_polymorphic()` to `is_var`. Also skip such
   constants where they enter the heap
   ([L192-L193](src/ast/simplifiers/elim_unconstrained.cpp#L192-L193),
   [L299-L301](src/ast/simplifiers/elim_unconstrained.cpp#L299-L301)), so they
   cost nothing. This matches `solve_eqs`'s
   [`is_polymorphic_const`](src/ast/simplifiers/solve_eqs.h#L73-L74).
   Put the predicate in one shared helper used by both passes so they can't
   drift apart again.
2. Keep the arena exclusion
   ([L53-L56](src/ast/simplifiers/elim_unconstrained_arena.cpp#L53-L56)),
   rewritten to use the shared helper.
3. Keep both early returns for suffix formulas with type variables. Do not
   widen them to the manager-wide `has_type_vars()` flag; the legacy comment
   explains why.
4. Regression tests, required in both `src\test\elim_uncnstr.cpp` and
   `src\test\elim_unconstrained_arena.cpp`:
   - the repro above through the simplifier-solver path: the second
     `check-sat` is `unsat` for both passes (legacy currently fails this);
   - a direct `reduce()` on a suffix using `c<(_ BitVec 8)>` once in an
     invertible position, after a prefix with the polymorphic axiom: neither
     pass eliminates the instance;
   - a control with an ordinary monomorphic constant in the same position:
     both passes eliminate it, so the fix does not disable elimination
     wholesale;
   - a suffix containing a type-variable term: both passes return without
     changes.
5. Add the repro as a public fixture under `arena_rewriter_unit_tests\`
   (or the existing SMT-LIB regression location used for simplifier
   fixtures) so the CLI path is also covered.

### Step 4: Proof mode - keep pass-through

The legacy pass does not produce usable proofs, and its integrations skip it
in proof mode. The arena pass already returns immediately.

1. Keep the `proofs_enabled()` early return. Leave `supports_proofs()` as
   `false`, but state it explicitly in the header so it cannot change
   accidentally.
2. Add a test through `mk_elim_unconstrained_arena_tactic` with proofs
   enabled: the goal is unchanged and keeps its proofs. A direct `reduce()`
   call makes no update.
3. Do not implement proof generation as part of this alignment. Elimination
   preserves satisfiability, not equivalence: replacing `t[x]` with a fresh
   symbol needs a definition-introduction step (`def_intro` and
   `apply_def`, as the legacy comment sketches). The arena currently records
   only equality replacements. Supporting proofs needs a new arena proof
   record for definitions, export through the assertion bridge, and checks
   with the proof checker. Plan it separately if needed.

### Step 5: Differential check against legacy

1. Add a test helper that runs both passes on copies of the same
   `base_dependent_expr_state` and compares, for each fixture:
   - the set of eliminated constants;
   - satisfiability of the output;
   - that the reconstructed model satisfies the original formulas.

   Allowed differences: different but valid inversion results only. After
   Step 3, the polymorphic-instance cases must agree.
2. Run it on all fixtures from steps 1 through 4 and on the existing
   `elim_uncnstr` inputs.
3. Update [ARENA_PORTING_GUIDE.md](ARENA_PORTING_GUIDE.md#L37) and
   [Arena.md](Arena.md) to describe the shared acceptance rule. Proof mode
   stays pass-through (Step 4); there is no other intentional divergence.

## Validation

The change cone is both unconstrained-elimination passes and their tests.
Step 3 changes legacy `elim-unconstrained`, which runs in default solver
preprocessing, so the CLI repro is part of the cone. Build `test-z3` and
`shell` with the existing CMake/Ninja configuration and run:

```powershell
cmake --build build --target test-z3 shell --parallel $jobs
.\build\test-z3.exe /j:4 elim_unconstrained_arena elim_uncnstr rewrite_arena
# Step 3 repro: both must print "sat" then "unsat".
.\build\z3.exe <repro-with-(set-simplifier elim-unconstrained)>.smt2
.\build\z3.exe <repro-with-(set-simplifier elim-unconstrained-arena)>.smt2
```

`rewrite_arena` covers import/export and rollback of quantifier nodes if step
1 changes the bridge. Run the porting guide's
[public fixtures](ARENA_PORTING_GUIDE.md#L388) for elimination if any arena
replacement or rollback code changes. No F*, producer regeneration or
Pulse replay is in scope: this pass has no certified producer.

## Out of scope

- Proof generation for elimination (step 4.3).
- Changing the inversion rules in `expr_inverter`.
- Making the arena pass the default.
