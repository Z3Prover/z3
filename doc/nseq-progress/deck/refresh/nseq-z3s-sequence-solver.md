---
name: cracktro-refresh-nseq-z3s-sequence-solver
description: Recompute the measured data on the cracktro "nseq: Z3's sequence solver" slide and update deck/title.js.
---

# Refresh plan: nseq: Z3's sequence solver (`#title`)

## Workflows mined

| Workflow file | Repo | Role in the slide's flow | Signal mined |
|---|---|---|---|
| none: no workflow is mined | `$REPO` | n/a | Solver runs of one public formula, t1, at the pin `3d30d3a1a` (§4) |

## 1. Slide

- Module `doc/nseq-progress/deck/deck/title.js` (id `title`, CSS under `.tt`). Data strings, updated together:
  - Core panel: answer `"unsat"`, clause `"¬eq ∨ ¬mem"`, witnesses `'alone: sat, X = "bab"'` and
    `'alone: sat, X = "a"'`, each with a run panel (`t1-eq · …`, `t1-mem · …`) with Q3's file, command and output.
  - Tree, from the trace (Q4) in the asserted orientation and stage notation (§7): root `X a b = b a X` then
    `aⁿ a b = b a aⁿ`, power tile `X = aⁿ`, arithmetic tile `|X| = |aⁿ|, n ≥ 0`, pills `"power-peel split"`,
    `"n ≤ 0, |aⁿ| = 0"` and `"n ≥ 1, |aⁿ| = 1 + |aⁿ⁻¹|"`, children `a b = b a` and `a aⁿ⁻¹ a b = b a a aⁿ⁻¹`,
    child statuses `"a clashes with b"`, root status `"refuted · dependency core"` (tags eq, mem), arrow
    `"conflict clause"`.
  - Strip: `"MEASURED"` + `" · one tiny public formula, build of 3d30d3a1a · snapshot 2026-12-22"`.
  - Run panel `t1 · z3 -st smt.string_solver=nseq`: Q1's file, command, `unsat`, `(eq mem)` and four statistics lines.
  - `DESCRIBE`, `LABELS`, `notes` (`What:` Q1's counts, Q3's witnesses, Q4's facet sizes, Q2's rules; `When:` §7).
  - Diff cards (§3): the unsat case of `theory_nseq::final_check_eh` and the clause of `report_conflict`.
- Slide text `doc/nseq-progress/deck/slides/title.md`: Captions, Steps and Reading repeat the walk; the Reading's
  two tables hold Q1's answer, core and four counters (strip window) and Q3's answers and models (rerun window).

## 2. Window & snapshot

- Window: one tiny public formula (t1) on a build of the pin `3d30d3a1ac0d59f46dfb429952bd77d05049e925`.
  Snapshot: 2026-12-22; a CLI rerun on 2026-12-25 (src/ and lean/ equal to 3d30d3a1a's) gave identical values.
- Roll forward: choose the new pin, build Z3 from source (Release), run §4 and replace `3d30d3a1a` and
  `2026-12-22` in the strip, the notes, the Reading's table captions and the `## Story` evidence.
- Data delivery: snapshot (exact values of local runs of a source build, which no live query can produce).

## 3. Sources

- t1 (Q1): one word equation and one regex membership over one string variable; each literal alone in Q3.
- Z3 built from source at the pin: `-st` statistics, `(get-unsat-core)`, `(get-model)`, `(get-proof)`, and nseq's
  search trace from the dot-trace hooks of `src/smt/theory_nseq.cpp` (compiled out at the pin; Q4).
- §1's diff cards: `src/smt/theory_nseq.cpp` at the pin, lines 1626-1632 and 1140-1146 (links in `ev-mechanism`).

## 4. Queries

Q1. Answer, core and counters. Save as `t1.smt2`:

```smt2
(set-option :produce-unsat-cores true)
(declare-const x String)
(assert (! (= (str.++ x "ab") (str.++ "ba" x)) :named eq))
(assert (! (str.in_re x (re.* (str.to_re "a"))) :named mem))
(check-sat)
(get-unsat-core)
```

```sh
z3 -st smt.string_solver=nseq t1.smt2
```

Output: the answer, the core, then the `-st` block `(:key value …)`; an absent key counts as 0. Baseline:

| Read | Baseline | On the slide |
|---|---|---|
| answer | `unsat` | core panel answer, run panel |
| core | `(eq mem)` | clause `¬eq ∨ ¬mem`, root status tags |
| `:seq-stx-num-dfs-nodes` | 3 | three node cards, notes |
| `:seq-stx-num-solve-calls` | 1 | one search (notes) |
| `:seq-power-peel-num-splits` | 1 | one split, two children |
| `:seq-word-template-num-rewrites` | 1 | the membership tile becomes the power tile |
| `:nseq-conflicts` | 1 | one conflict clause |

Q2. Proofs on: `z3 -st proof=true smt.string_solver=nseq t1.smt2`. Baseline: Q1's answer, core and counters.
With `(get-proof)` in place of `(get-unsat-core)`, `z3 proof=true smt.string_solver=nseq t1-proof.smt2` names the
notes' length rules: `seq-mem-word-template-lower`, `seq-length-equality`, `power-nonpositive-unfold`,
`power-peel-positive-unfold`.

Q3. Each literal alone. Save as `t1-eq.smt2` and `t1-mem.smt2`:

```smt2
(declare-const x String)
(assert (= (str.++ x "ab") (str.++ "ba" x)))
(check-sat)
(get-model)
```

```smt2
(declare-const x String)
(assert (str.in_re x (re.* (str.to_re "a"))))
(check-sat)
(get-model)
```

```sh
z3 smt.string_solver=nseq t1-eq.smt2
z3 smt.string_solver=nseq t1-mem.smt2
```

Baseline: `sat`, then a four-line model with `(define-fun x () String "bab")` (t1-eq) or
`(define-fun x () String "a")` (t1-mem); the witness run panels copy these lines.

Q4. Search trace. In `src/smt/theory_nseq.cpp` at the pin, change the three `#if 0` blocks around the
`NSEQ_DOT_FILE` hooks (in the `theory_nseq` constructor and the two dumps in `theory_nseq::final_check_eh`) to
`#if 1`, rebuild, then run `NSEQ_DOT_FILE=t1.dot z3 smt.string_solver=nseq t1.smt2` and restore the file.
Output: a graphviz file with one record per `dfs()` call (parent, edge rule, facets after propagation, result as
colour). Baseline, all three nodes red (unsat):

- n0 (root): equation facet `b a aⁿ = aⁿ a b`; power facet, one obligation on `aⁿ` (n = `word-template-n!2`);
  solver facet, 12 constraints, among them n ≥ 0 and |x| = |aⁿ| (drawn).
- n1 via `power-peel:n<=0`: equation `b a = a b`; solver facet adds n ≤ 0 and |aⁿ| = 0 (14 in all).
- n2 via `power-peel:n>=1`: equation `b a a aⁿ⁻¹ = a aⁿ⁻¹ a b`; power facet, one obligation on `aⁿ⁻¹`; solver
  facet adds n ≥ 1, |aⁿ| = 1 + |aⁿ⁻¹| and |aⁿ⁻¹| ≥ 0 (15 in all; count a `let`-wrapped one once).

## 5. Update steps

1. Run Q1 to Q4 on a build of the new pin (§2).
2. If the answer, the core, a counter or the trace's nodes, edges, equations or drawn length facts change, re-plan
   the walk first (`reconsider` in `## Story`): the tiles, pills and clause are drawn from Q4.
3. Otherwise update §1's strings: the strip, the run panel's statistics lines, the notes, the Reading's tables,
   and the witnesses with their run panels if Q3 prints others.
4. If `final_check_eh` or `report_conflict` changed, regenerate both diff cards for the changed lines.
5. Update `## Story`: evidence values, windows, snapshots and a new `intent.evolution` entry.

## 6. Validation

- `node --check doc/nseq-progress/deck/deck/title.js`
- `node <skill-dir>/refresh/evidence.mjs check`: the run panel and diff cards match their sources.
- `node <skill-dir>/story/check.mjs doc/nseq-progress/deck/refresh/nseq-z3s-sequence-solver.md`
- `node <skill-dir>/card/finish.mjs title --story doc/nseq-progress/deck/refresh/nseq-z3s-sequence-solver.md`,
  then check both themes' final frames: the strip sits under the tree, clear of the dots and dock.
- No Lean file: no derived figure.

## 7. Pitfalls

- Read `seq-power-peel-num-splits`, not `seq-stx-split-<name>` (calls of a plugin's `split()`); `seq-stx-max-depth`
  (4) is the largest deepening bound tried, not the tree's depth.
- The core needs `:produce-unsat-cores true` and named assertions; it is sound, not minimal. Any model shows sat:
  another witness in Q3 is not a regression, only a string to update.
- The trace prints characters as `seq.unit` terms and powers as `str.power` (the slide writes letters and aⁿ),
  holds the last deepening round of the last search (t1's 3 nodes) and does not record why a node closes: the
  clash of a against b is read from the child equations.
- The solver stores the equation with its sides swapped (seq-input turns `x·"ab" = "ba"·x` into `"ba"·x = x·"ab"`;
  Q4's root is `b a aⁿ = aⁿ a b`); the slide draws equations as asserted (§1), so swap Q4's sides. Stage notation:
  x is written X (the exponent n stays lowercase); run panels keep the SMT-LIB text verbatim.

## Story

```json story
{
  "id": "title",
  "workflows": ["theory-nseq-final-check", "stx-search-tree"],
  "status": "measured",
  "intent": {
    "source": "prompt",
    "provenance": [
      "Deck request: an interactive Cracktro slide deck that explains the nseq architecture; this slide is its title",
      "The deck thesis and the title band question: can one search tree carry everything a string solver must answer for?",
      "Code at the deck pin 3d30d3a1ac0d59f46dfb429952bd77d05049e925: src/smt/theory_nseq.cpp (final_check_eh, report_conflict)",
      "Recorded runs of t1 and of its two single-literal checks (§4 Queries of this plan)",
      "nseq's search trace of t1, recorded with the dot-trace hooks of theory_nseq.cpp turned on (§4 Queries of this plan)",
      "t1's proof, for the rules behind the drawn length facts (§4 Queries of this plan, Q2)"
    ],
    "problem": "Z3 contributors and string-solving researchers meet nseq as a list of parts (word equations, regexes, lengths, a cache, proofs, a Lean model) with no single picture of how the parts fit together.",
    "outcome": "Before any term is defined, the audience has seen the deck's main picture: one search tree whose refuted nodes name the input literals they rest on, ending in one conflict clause for the SMT core.",
    "mechanism": "In final check, theory_nseq searches one tree of nodes; each node holds facets (equations, memberships, powers, lengths) whose facts carry dependency leaves. When the search refutes the root, final_check_eh reads the root's conflict dependency and report_conflict adds a clause over those literals to the SMT core.",
    "beneficiaries": "Z3 contributors opening theory_nseq for the first time; SMT and string-solving researchers comparing solver designs; viewers of the later bands, each of which zooms into one part of this walk.",
    "success": [
      "A viewer predicts sat or unsat, then sees why the pair is unsat while each literal alone is sat.",
      "A viewer can say what the SMT core receives from a refuted tree: one clause over the literals the refutation used.",
      "The finale's tree with its open branches dashed reads as a return to this one."
    ],
    "questions": [
      "Can one search tree carry everything a string solver must answer for?",
      "What does nseq hand back to the SMT core when its tree is refuted?",
      "Which input literals does the refutation of t1 rest on?"
    ],
    "evolution": [
      {
        "when": "2026-12-25",
        "change": "Built the title as a live walk of t1's search tree, with values from recorded runs on a build of the snapshot's source."
      },
      {
        "when": "2026-12-25",
        "change": "Rank fixes: captions re-indexed to their frames, equations drawn in the asserted orientation, tree text at 18 px or more, a thesis tagline from the first frame, one focal point per step, and the witnesses opened as single-literal CLI runs."
      },
      {
        "when": "2026-12-25",
        "change": "Deck notation and tone: the string variable written X on stage (run panels keep the SMT-LIB x), concept names only on stage (the split pill reads power-peel split), and one caption pair per step in scene order."
      },
      {
        "when": "2026-12-25",
        "change": "Added the public Reading field: what the tree shows, the walk step by step, two measured tables (t1's answer, core and counters; each literal alone with its witness) and the limits."
      },
      {
        "when": "2026-12-25",
        "change": "Lengths drawn: from the propagation step an arithmetic facet tile at the root (|X| = |aⁿ|, n ≥ 0, tagged mem), and on each split edge the length fact its child adds; the facet and literal keys and the MEASURED strip show from the first frame, the refuted key from the clash step."
      }
    ]
  },
  "evidence": [
    {
      "id": "ev-mechanism",
      "level": "mechanism",
      "claim": "When the search refutes the root, final_check_eh reads the root's conflict dependency and calls report_conflict, which adds the conflict clause to the SMT core as a theory axiom and counts one nseq conflict.",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1626-L1632 (final_check_eh, unsat case) and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1140-L1146 (report_conflict adds the clause and counts the conflict)"
    },
    {
      "id": "ev-outcome",
      "level": "outcome",
      "claim": "On t1, x·\"ab\" = \"ba\"·x (eq) with x ∈ a* (mem), nseq answers unsat with unsat core (eq mem) after one search of 3 nodes, with 1 power-peel split, 1 word-template rewrite and 1 nseq conflict.",
      "value": "unsat; core (eq mem); :seq-stx-num-dfs-nodes 3; :seq-stx-num-solve-calls 1; :seq-power-peel-num-splits 1; :seq-word-template-num-rewrites 1; :nseq-conflicts 1",
      "source": "§4 Queries of this plan: t1.smt2 with z3 -st smt.string_solver=nseq. CLI rerun on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a): identical answers and counters; with proof=true the answer, core and these counters are the same.",
      "window": "one tiny public formula, build of 3d30d3a1a",
      "snapshot": "2026-12-22",
      "uncertainty": "One tiny formula and one run: the counts describe t1 only, not nseq's behaviour in general."
    },
    {
      "id": "ev-alone",
      "level": "context",
      "claim": "Each literal alone is sat: eq alone has the model x = \"bab\" and mem alone has the model x = \"a\".",
      "value": "eq alone: sat, x = \"bab\"; mem alone: sat, x = \"a\"",
      "source": "§4 Queries of this plan (Q3: t1-eq.smt2 and t1-mem.smt2, one literal per file, with z3 smt.string_solver=nseq). CLI rerun on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a).",
      "window": "each literal of one tiny public formula alone, CLI rerun on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a)",
      "snapshot": "2026-12-22",
      "uncertainty": "Any model witnesses sat; another build may print another witness."
    },
    {
      "id": "ev-trace",
      "level": "activity",
      "claim": "nseq's search of t1 has three nodes: the root holds b·a·aⁿ = aⁿ·a·b once the word template has turned x ∈ a* into the power aⁿ; the power peel splits on n ≤ 0 (b·a = a·b) and n ≥ 1 (b·a·a·aⁿ⁻¹ = a·aⁿ⁻¹·a·b); all three nodes close unsat. Their solver facets hold 12, 14 and 15 length and arithmetic constraints.",
      "value": "3 nodes, all unsat; edges power-peel:n<=0 and power-peel:n>=1; solver facet 12, 14 and 15 constraints at nodes 0, 1 and 2",
      "source": "§4 Queries of this plan (search trace): Z3 built from source at 3d30d3a1a with the three #if 0 blocks around the NSEQ_DOT_FILE hooks of theory_nseq.cpp (in the constructor and in theory_nseq::final_check_eh) changed to #if 1, solving t1 with NSEQ_DOT_FILE set and smt.string_solver=nseq; tracing changes none of the recorded values.",
      "window": "one tiny public formula, build of 3d30d3a1a",
      "snapshot": "2026-12-22",
      "uncertainty": "The trace records each node's edge, facets and result, not the reason a node closes, and it stores each equation with its sides swapped (the seq-input step turns x·\"ab\" = \"ba\"·x into \"ba\"·x = x·\"ab\"). The slide draws every equation in the asserted orientation, with the string variable x written X (X·a·b = b·a·X, a·b = b·a, a·aⁿ⁻¹·a·b = b·a·a·aⁿ⁻¹), which equality's symmetry allows; the clash of a against b is read from the two child equations, whose sides start with a and b."
    },
    {
      "id": "ev-lengths",
      "level": "activity",
      "claim": "The drawn length facts are recorded ones: the root's solver facet holds |x| = |aⁿ| and n ≥ 0, both resting only on mem; the n ≤ 0 child adds |aⁿ| = 0 and the n ≥ 1 child adds |aⁿ| = 1 + |aⁿ⁻¹|. |x| = n follows from the root's solver facet, which also holds n ≥ 1 ∨ |aⁿ| = 0 and n ≥ 1 → |aⁿ| = n·1, but it is not recorded, so the slide does not draw it.",
      "value": "root: |x| = |aⁿ|, n ≥ 0 (of 12); n ≤ 0 child: n ≤ 0, |aⁿ| = 0 (14 in all); n ≥ 1 child: n ≥ 1, |aⁿ| = 1 + |aⁿ⁻¹|, |aⁿ⁻¹| ≥ 0 (15 in all); proof rules seq-length-equality, seq-mem-word-template-lower, power-nonpositive-unfold, power-peel-positive-unfold",
      "source": "§4 Queries of this plan: the search trace (Q4) for each node's solver facet, and t1's proof (Q2: t1-proof.smt2, t1.smt2 with (get-proof) in place of (get-unsat-core), run as z3 proof=true smt.string_solver=nseq t1-proof.smt2 on 2026-12-25 on a build of the snapshot's source, src/ and lean/ identical to 3d30d3a1a) for the rules and the premises.",
      "window": "one tiny public formula, build of 3d30d3a1a",
      "snapshot": "2026-12-22",
      "uncertainty": "One tiny formula: the facts and counts describe t1 only. The trace counts a constraint wrapped in a let once; the word template's exponent n is an internal skolem whose printed name differs between the trace and the proof."
    }
  ],
  "narrative": {
    "patterns": ["discovery", "transformation"],
    "thesis": "nseq answers string constraints with one search tree whose facts carry their dependencies: a refuted tree hands the SMT core one conflict clause over the literals it used.",
    "structure": "recognition",
    "techniques": ["motif", "callback", "specificity"],
    "limits": [
      "One tiny formula: 3 nodes and 1 conflict describe t1 only, not nseq on real workloads; the slide makes no performance claim.",
      "The stage shows the walk, not its proof: node and proof-step counts stay in the speaker notes.",
      "The power tile shows the word template's rewrite X = aⁿ; in the trace the power facet holds the obligation on aⁿ, with X already substituted into the equation.",
      "The solver facet is drawn in part: nseq's trace holds 12, 14 and 15 length and arithmetic constraints at nodes 0, 1 and 2; the stage shows the root's |X| = |aⁿ| and n ≥ 0 on the arithmetic tile and, on each split edge, the case with the length fact its child adds. |X| = n follows from the root's solver facet, which also holds n ≥ 1 ∨ |aⁿ| = 0 and n ≥ 1 → |aⁿ| = n·1, but it is not recorded, so it is not drawn.",
      "The dependency core here is both input literals; a core joins every conflict one search recorded, so it is sound but not minimal."
    ],
    "beats": [
      {
        "assertion": "Two input literals reach nseq, and the slide asks whether the pair is sat or unsat.",
        "visual": "The tagline states the point of view from the first frame; the SMT core panel shows the chips eq and mem and the prompt 'sat or unsat?'; the root card holds an equation tile X·a·b = b·a·X tagged eq and a membership tile X ∈ a* tagged mem; the legend explains facets and literal tags, and the MEASURED strip names the window.",
        "evidence": ["ev-trace"]
      },
      {
        "assertion": "Propagation turns the membership into the power X = aⁿ with the lengths |X| = |aⁿ| and n ≥ 0, and the equation becomes aⁿ·a·b = b·a·aⁿ, resting on both literals.",
        "visual": "The membership tile gives way to a power tile X = aⁿ and an arithmetic tile |X| = |aⁿ|, n ≥ 0, both tagged mem; the equation tile rewrites in place and the mem tag joins the eq tag on it.",
        "evidence": ["ev-trace", "ev-lengths", "ev-outcome"]
      },
      {
        "assertion": "One power-peel split covers every case with two children, n ≤ 0 with |aⁿ| = 0 and n ≥ 1 with |aⁿ| = 1 + |aⁿ⁻¹|, and both clash on their first letters, a against b.",
        "visual": "Two edges grow two child cards, each edge labelled with its case and the length fact its child adds; on the next press clash boxes mark a and b on each equation, both cards close red and the legend's refuted key appears.",
        "evidence": ["ev-trace", "ev-lengths", "ev-outcome"]
      },
      {
        "assertion": "With both children refuted, the root closes red and its dependency core is their union, the two input literals eq and mem, though each literal alone is sat (X = \"bab\", X = \"a\").",
        "visual": "The root card turns red; its status shows the dependency core with both tags and opens the final_check_eh code card; the single-literal witnesses appear beside the chips and open their runs.",
        "evidence": ["ev-trace", "ev-mechanism", "ev-alone"]
      },
      {
        "assertion": "The refuted root hands the SMT core one conflict clause, ¬eq ∨ ¬mem, and check-sat answers unsat.",
        "visual": "A red arrow labelled conflict clause climbs to the core panel, the clause chip appears and 'unsat' replaces the prompt, the step's one focal point.",
        "evidence": ["ev-mechanism", "ev-outcome"]
      }
    ]
  },
  "concepts": [
    {
      "stars": 5,
      "name": "Still title tree",
      "metaphor": "none",
      "mechanics": "The heading and thesis line beside the final tree of t1, already red with the clause on top; no steps and no prediction.",
      "scores": { "intent": 2, "mapping": 2, "evidence": 2, "surprise": 0, "comprehension": 3, "originality": 1, "feasibility": 3 },
      "visual": {
        "techniques": ["tree-diagram"],
        "composition": "single",
        "animation": "none",
        "scores": { "perception": 3, "accuracy": 3, "memorability": 1, "accessibility": 3, "originality": 1, "performance": 3 }
      }
    },
    {
      "stars": 7,
      "name": "Courtroom verdict",
      "metaphor": "courtroom",
      "mechanics": "The two literals testify as witnesses with alibis (their single-literal models); the search cross-examines them and the verdict 'unsat' names both witnesses.",
      "scores": { "intent": 2, "mapping": 2, "evidence": 2, "surprise": 2, "comprehension": 2, "originality": 2, "feasibility": 2 },
      "visual": {
        "techniques": ["illustration", "flow-diagram"],
        "composition": "juxtaposed",
        "animation": "progressive-reveal",
        "scores": { "perception": 2, "accuracy": 2, "memorability": 2, "accessibility": 2, "originality": 2, "performance": 3 }
      }
    },
    {
      "stars": 9,
      "name": "Live facet-tile search tree",
      "metaphor": "facet-tile search tree",
      "mechanics": "The deck motif drawn from t1's recorded trace: node cards with facet tiles and leaf tags; five presses rewrite the tiles, grow the power-peel children, close them red on the clash and send the root's clause up to the SMT core.",
      "selected": true,
      "rationale": "It beats the courtroom runner-up: it shows nseq's own data structure from the recorded trace, it is the motif later bands zoom into and the finale echoes, and the red tree under the clause holds as a still; the courtroom is vivid but invents roles nseq does not have.",
      "scores": { "intent": 3, "mapping": 3, "evidence": 3, "surprise": 2, "comprehension": 2, "originality": 2, "feasibility": 3 },
      "visual": {
        "techniques": ["tree-diagram"],
        "composition": "nested",
        "animation": "staged-transition",
        "scores": { "perception": 3, "accuracy": 3, "memorability": 3, "accessibility": 2, "originality": 2, "performance": 3 }
      }
    },
    {
      "stars": 11,
      "name": "Marble run",
      "metaphor": "marble run",
      "mechanics": "Each literal is a marble dropped into a machine of facet chutes; a split is a fork, a clash is a blocked chute, and the jam ticket that pops out names both marbles.",
      "scores": { "intent": 2, "mapping": 1, "evidence": 1, "surprise": 3, "comprehension": 1, "originality": 3, "feasibility": 1 },
      "visual": {
        "techniques": ["custom:marble-run"],
        "composition": "superposed",
        "animation": "morph",
        "scores": { "perception": 1, "accuracy": 1, "memorability": 3, "accessibility": 1, "originality": 3, "performance": 1 }
      }
    }
  ],
  "metaphor": {
    "world": "facet-tile search tree",
    "mapping": [
      { "source": "a search-tree node", "target": "node card" },
      { "source": "one facet's constraints at that node", "target": "tile on a card" },
      { "source": "the split case taken and the length fact its child adds", "target": "edge label" },
      { "source": "a refuted node with its core", "target": "red closure" },
      { "source": "the dependency leaves a fact rests on", "target": "leaf tags" }
    ],
    "mechanics": [
      "animation: tiles rewrite in place when propagation runs, and a committed split grows child cards along labelled edges",
      "revelation: the prediction 'sat or unsat?' is answered only when the root's clause reaches the SMT core",
      "evidence: the MEASURED strip opens the recorded run, the witnesses open the single-literal runs, and the root status and the clause chip open the code of final_check_eh and report_conflict",
      "composition: the title column states the point of view beside the tree, which stays readable as a still"
    ]
  },
  "layout": "custom: title column beside a stepped tree",
  "interaction": "Quiet: five presses walk the search; Show evidence opens the recorded run from the MEASURED strip, the single-literal runs from the witnesses, and the code cards of final_check_eh (root status) and report_conflict (clause chip).",
  "band": {
    "id": "title",
    "role": "Opener (solo band): states the deck's thesis over a live walk of the search tree, so every later slide reads as a step of this walk or a guarantee about it."
  },
  "reconsider": [
    "Reopen if a rerun of t1 at a later snapshot changes the answer, the core or any counter read (search nodes, solve calls, power-peel splits, word-template rewrites, nseq conflicts).",
    "Reopen if the word template stops turning X ∈ a* into a power or the power-peel split stops being the split taken: the walk then changes shape.",
    "Reopen if the root's solver facet stops holding |x| = |aⁿ| and n ≥ 0, or a child's new length fact changes.",
    "Reopen if final_check_eh or report_conflict changes how a refuted root becomes a clause.",
    "Reopen if open-problems stops echoing this tree or what-is-nseq changes its opening callback."
  ],
  "visualization": {
    "takeaway": "One search tree holds the string constraints as facets, and a refuted tree hands the SMT core one clause over the literals it rests on.",
    "audience": "Z3 contributors and SMT and string-solving researchers who know SMT-LIB strings and DPLL(T) but not nseq.",
    "data": "One recorded search of t1: 3 nodes (the root and two power-peel children) with their facet contents and leaf tags, including the root's length facts |X| = |aⁿ| and n ≥ 0 and each child's new length fact (|aⁿ| = 0; |aⁿ| = 1 + |aⁿ⁻¹|); answer unsat, core (eq mem), 1 nseq conflict; each literal alone sat with a witness.",
    "intent": ["hierarchy", "flow"],
    "patterns": ["reveal", "journey"],
    "inventory": "Title slide, exempt from repetition checks. The facet-tile search tree is the deck motif: the search-core slides and the open-problems finale redraw it; what-is-nseq follows with a router fan-out that ends on a node card."
  },
  "review": {
    "stage": "plan",
    "reviewer": "self",
    "scores": { "intent": 3, "mechanism": 3, "grounding": 3, "significance": 3, "metaphor": 2, "delight": 2, "visual": 3, "originality": 2, "honesty": 3, "coherence": 3 },
    "notes": "Every value comes from recorded runs and the recorded trace of t1 on a build of the snapshot's source; the code cards are verbatim; red marks refutation only.",
    "tests": {
      "removal": "PASS: without the tree the slide is a title and a claim; the tree is what shows a refutation turning into a clause.",
      "substitution": "PASS: the node cards, tiles, power-peel labels and the clause come from t1's recorded trace and run; another solver or formula would need other tiles and edges.",
      "causality": "PASS: no claim beyond the mechanism: the clause is the root's recorded dependency, as the report_conflict code shows; no performance or impact claim.",
      "diversity": "PASS: the four concepts differ in technique set or composition (tree-diagram single; illustration and flow-diagram juxtaposed; tree-diagram nested; custom marble run superposed).",
      "encoding": "PASS: one card per search node (3 of 3), one edge per branch of the committed split, one tag per input literal a fact rests on; red encodes refuted only; no quantity is encoded by size."
    }
  }
}
```
