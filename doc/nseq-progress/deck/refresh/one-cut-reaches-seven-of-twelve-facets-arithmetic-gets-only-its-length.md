---
name: cracktro-refresh-one-cut-reaches-seven-of-twelve-facets-arithmetic-gets-only-its-length
description: Recompute the measured data on the cracktro "One cut reaches seven of twelve facets; arithmetic gets only its length" slide and update deck/word-equations.js.
---

# Refresh: One cut reaches seven of twelve facets; arithmetic gets only its length

## Workflows mined

| Workflow file | Repo | Role in the slide's flow | Signal mined |
| --- | --- | --- | --- |
| none | `$REPO` | No agentic workflow is mined: the values come from a solver run and `git grep` at the pinned source. | none |

## 1. Slide

- Module `doc/nseq-progress/deck/deck/word-equations.js`, marker `// One cut reaches seven of twelve facets; arithmetic gets only its length (#word-equations)`,
  CSS prefix `.we` (module-local, `scope: true`).
- Constants: `DATA = { snapshot: "2026-12-22", nodes: 6, splits: 1 }`; `FACETS` (the 12 facets in registration order with
  their on-stage names; `kind: "sink"` on the 7 that implement `subst_sink_i`, `"len"` on the solver facet, which gets only
  the length equation, `"none"` on the 4 that receive nothing, each with a `why` naming what it holds instead; `NSINK`
  derives 7; the rows keep registration order until a cut plugs in, then regroup: the 7 sinks under one brace,
  arithmetic, the 4 dark rows); `ROOT` and `CUTS` (the trace's root as the eq facet stores it and the five Nielsen cuts
  with their guards and fresh variables; `NODES` derives each child's rewritten equation, disequation and length facts
  from them).
- Strings holding data: the strip `MEASURED · w1, build of 3d30d3a1a · snapshot 2026-12-22`; the two
  `kind: "run"` evidence literals (`w1 · z3 -st smt.string_solver=nseq` on the verdict, `Facets at 3d30d3a1a · git grep` on
  the hub). The hub, verdict, `describe`, live region and `notes` build their numbers from `DATA`, `NSINK` and
  `FACETS.length`; the Reading field of `slides/word-equations.md` repeats the values as text (the five-cut table and the
  measured table).

## 2. Window & snapshot

- Snapshot 2026-12-22: source at `3d30d3a1ac0d59f46dfb429952bd77d05049e925` (then the tip of master).
- Window: w1 solved once from the CLI on 2026-12-25 by a Release build of the snapshot's source (`z3 --version` build
  hashcode `fbc3ef2609351230c3c79532cf438242c0afbb36`; `git diff 3d30d3a1a fbc3ef260 -- src lean` is empty). Earlier
  Python-API runs (public `z3-solver==5.5.0.0` wheel on 2026-12-21, a build of the snapshot's source on 2026-12-22) gave
  the same answer and counters. Facet counts: `git grep` at the snapshot.
- Roll forward: pick the new pin, build Z3 from it, rerun §4, then follow §5; move the snapshot date in `DATA.snapshot`,
  the strip, the notes and `## Story`.
- Data delivery: snapshot. Exact counters of one pinned build carry the claim; a live region would need a solver run
  per view and could not show the search trace.

## 3. Sources

- Solver statistics (`-st`) of z3 with `smt.string_solver=nseq`. Key meanings: `stx::search_tree::collect_statistics`
  ([stx_search_tree.h](https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1421-L1435)).
- Facets: `register_facet_bound<seq::…>` calls in the `theory_nseq` constructor (`src/smt/theory_nseq.cpp`); the
  `subst_sink_i` mixin and `broadcast_subst` in `src/ast/seq/seq_eq_facet.h` and `.cpp`.
- Search trace of w1 (optional): nseq's dot hooks in `src/smt/theory_nseq.cpp` (§4).
- Disequation rules: `deq_facet::simplify` (rule `seq-deq-identical`) and `deq_propagation` (rule `seq-deq-nonempty`) in
  `src/ast/seq/seq_eq_facet.cpp`.
- Lean: `lean/README.md` module table; `NielsenSplit.lean` (`fiveWay_exhaustive`, `blockSplit_exhaustive`).

## 4. Queries

w1.smt2 (x·y = y·x, |x| = |y|, x ≠ y):

```smt2
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x y) (str.++ y x)))
(assert (= (str.len x) (str.len y)))
(assert (not (= x y)))
(check-sat)
```

```sh
z3 -st smt.string_solver=nseq w1.smt2
```

Read the answer and two keys; an absent key counts as 0. Baseline:

| Key | Meaning | Baseline |
| --- | --- | --- |
| answer | first output line | `unsat` |
| `:seq-stx-num-dfs-nodes` | search nodes | 6 |
| `:seq-nielsen-split-num-splits` | committed Nielsen splits | 1 |

Facet counts (run in a clone; baselines are the panel lines):

```sh
git grep -h -o -E 'register_facet_bound<seq::[a-z_]+>' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp
git grep -h 'public subst_sink_i' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src
```

Baseline: 12 registrations (eq, deq, solver, power, mem, ncontains, replace_all, assumption, req, lex, stoi, ho) and 7
sink classes (eq, deq, lex, mem, ncontains, power, replace_all).

Search trace (optional; the five children on the slide): build Z3 from source at the pin with the three `#if 0` blocks
around the `NSEQ_DOT_FILE` hooks of `theory_nseq.cpp` (in the constructor and in `theory_nseq::final_check_eh`)
changed to `#if 1`, then run `NSEQ_DOT_FILE=w1.dot z3 smt.string_solver=nseq w1.smt2`. Baseline: 6 nodes, all unsat;
the root holds `y x = x y` and `x != y`; its children `v1:=eps`, `v2:=eps`, `v1:=v2`, `v1:=v2.v1'` and `v2:=v1.v2'`
add the constraints in the five-cut table of the Reading field in `slides/word-equations.md`. The trace records no
conflict reasons. The stage writes the variables as capitals (X, Y, Y′, X′) and shows the stored orientation
Y·X = X·Y; the run panels keep the SMT lowercase.

## 5. Update steps

1. Rerun §4 at the new pin and compare the answer, the two keys and both grep outputs with the baselines.
2. Update `DATA`, and `FACETS` (order, `kind`) if the lineup changed; paste the new output lines verbatim into the two
   `run` literals; update the strip's window text, `DATA.snapshot` and the measured table of the slides.md Reading.
3. If the trace changed, update `ROOT` (the stored orientation) and `CUTS` (guards, fresh variables), then `describe`,
   notes, captions, the slides.md Steps and the Reading's five-cut table that name the children; keep every closing
   reason that is not read from the code marked as inferred (⊥*).
4. Re-pin the markdown excerpts (`lean/README.md`, `RELEASE_NOTES.md`) and regenerate the diff cards if the quoted
   code moved.
5. Update `## Story` (values, windows, snapshot); rerun the story stages when a `reconsider` condition fires.

## 6. Validation

- `node --check doc/nseq-progress/deck/deck/word-equations.js`.
- `node .agents/skills/cracktro/card/finish.mjs word-equations --story doc/nseq-progress/deck/refresh/one-cut-reaches-seven-of-twelve-facets-arithmetic-gets-only-its-length.md`
  (syntax, story, evidence, both themes); look at the final frame in both themes, then at step 1 drag one cut chip onto
  the tape and press Enter on another: the hub, cables and facet rows must show that child.
- No Lean companion: the slide shows pure counts, no derived figure.

## 7. Pitfalls

- `:seq-stx-split-nielsen-split` counts calls of the plugin's `split()`, not committed splits: read
  `:seq-nielsen-split-num-splits`.
- Solve w1 alone in a fresh process; counters of a shared context depend on the formulas solved before.
- The solver facet (arithmetic on stage) is no `subst_sink_i`: a cut gives it only the length equation, so 8 of 12 facets
  get something; the slide counts the 7 that receive the substitution and draws the eighth as a ruler cable.
- On w1 only eq, deq and the solver facet hold constraints: the other five sinks are reached but empty (∅); never draw
  content for them.
- The eq facet stores the asserted x·y = y·x as y·x = x·y (`theory_nseq::new_eq_eh` files the sides in the order the
  core passes them), so the first cut lands on y; keep that orientation on the tape.
- The dot hooks are compiled out at the snapshot; tracing changed no recorded value (baseline, traced and restored
  builds agreed).

## Story

```json story
{
  "id": "word-equations",
  "workflows": [
    "eq-facet",
    "deq-facet"
  ],
  "status": "measured",
  "intent": {
    "source": "inferred",
    "provenance": [
      "Header and class comments in src/ast/seq/seq_eq_facet.h and seq_eq_facet.cpp at 3d30d3a1a (subst_sink_i, broadcast_subst, word_eq_split, deq_facet, deq_split)",
      "Disequation rules seq-deq-identical (deq_facet::simplify) and seq-deq-nonempty (deq_propagation) in src/ast/seq/seq_eq_facet.cpp at 3d30d3a1a",
      "Facet and plugin registration in the theory_nseq constructor, src/smt/theory_nseq.cpp at 3d30d3a1a",
      "RELEASE_NOTES.md, Version 5.5.0: word equations and disequalities",
      "lean/README.md module table; module docs of NSeq/NielsenSplit.lean and NSeq/DeqRules.lean",
      "w1, a tiny public formula (§4 Queries of this plan): a CLI run on a build of the snapshot's source and its search trace with nseq's dot hooks turned on"
    ],
    "problem": "Splitting word equations such as x·y = y·x need not terminate, and every substitution must reach each facet that mentions the variable. Before adding or reordering a rule, contributors need to know which steps are deterministic, which branch, and which branches cost search depth.",
    "outcome": "Equations and disequations are simplified deterministically first; only then do split rules branch: the Nielsen and block splits of word_eq_split for equations and deq_split for disequations. Each substitution reaches the seven facets that work on tokens, the solver (arithmetic) facet gets only its length equation, and depth is charged only to branches that introduce a fresh variable.",
    "mechanism": "eq_propagation, the 1st of twelve propagators, runs eq_facet's simplification: it strips common prefixes and suffixes, makes forced substitutions and detects symbol clashes. When propagation is stuck, the split plugins are tried in registration order and the first that commits wins: eq_split (11th of 20) cuts an equation at a balanced point into two shorter ones, and word_eq_split (13th, the nielsen-split rule) branches at either end of an equation, with the five Nielsen cases when both heads have variable length or the block split when a variable faces a run of characters. Only v1:=v2·v1', v2:=v1·v2' and v:=c·v' introduce a fresh variable and cost one depth unit. Every branch substitutes through broadcast_subst, which calls apply_subst on each facet implementing subst_sink_i and adds the length equation. deq_facet keeps disequations up to date under these substitutions (deq_propagation, 2nd propagator); deq_split (20th, last) branches on the two strict length orders or on an equal-length decomposition.",
    "beneficiaries": "Contributors adding or reordering word-equation rules; maintainers reading nielsen-split and deq-split counts in statistics; researchers comparing Nielsen-style string solvers and checking the Lean statements against the code.",
    "success": [
      "A viewer can name which facets receive a substitution (the seven substitution sinks), what arithmetic gets instead (the length equation) and that four facets hear nothing.",
      "Every cut shown carries its depth cost as set by the progress flags in seq_eq_facet.cpp.",
      "The w1 counts carry a MEASURED strip with window and snapshot and reproduce from §4 Queries of this plan."
    ],
    "questions": [
      "Which word-equation steps branch, and which branches cost search depth?",
      "Which facets hear a substitution, and what does arithmetic get instead?",
      "How much search does a small commuting equation need?",
      "What does the Lean model prove about these rules?"
    ],
    "evolution": [
      {
        "when": "2026-09-01",
        "change": "eq_facet and Nielsen word-equation solving land on the c3mv branch together with the stx search-tree core (8e8ea348d)."
      },
      {
        "when": "2026-09-03",
        "change": "deq_split ports the earlier axiomatize_diseq as a three-way disequation case split (acd5fd0a7, c3mv branch)."
      },
      {
        "when": "2026-12-04",
        "change": "nseq merges into master (1711fac2d); the z3-5.5.0 tag (a73b5d76a) follows the same day."
      },
      {
        "when": "2026-12-07",
        "change": "The Lean model gains Word.lean with the first formalized nseq search rules (0acb70a2d)."
      },
      {
        "when": "2026-12-09",
        "change": "EqRules.lean, NielsenSplit.lean and DeqRules.lean are added (e8a9263c2, 95178a7de, a28bf0e65)."
      },
      {
        "when": "2026-12-22",
        "change": "Snapshot 3d30d3a1a (then the tip of master): split positions, branch guards and progress flags, the seven sinks and the Lean counts verified for this dossier."
      }
    ]
  },
  "evidence": [
    {
      "id": "ev-mechanism",
      "level": "mechanism",
      "claim": "When both heads of an equation have variable length, word_eq_split (the nielsen-split rule) offers the five Nielsen cases: v1:=eps, v2:=eps, v1:=v2 and the two extensions v1:=v2·v1' and v2:=v1·v2'. The equal and extension cases are guarded by len(v) > 0. Only the two extensions introduce a fresh variable, and only they cost search depth (their edges are not progress edges). Length bounds in the ambient arithmetic only reorder the five branches.",
      "source": "Branch table with guards and progress flags: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L618-L644; reordering by ambient length bounds: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L646-L652; registered as the 13th of 20 split plugins: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L274-L274; rule name: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L322-L322",
      "symbol": "seq::word_eq_split::split",
      "excerpt": {
        "kind": "cpp",
        "title": "word_eq_split::split: the five Nielsen cases",
        "file": "src/ast/seq/seq_eq_facet.cpp",
        "first": 583,
        "lines": [
          "                if ((lv || !lu) && (rv || !ru)) {",
          "                    // Two variables use the standard five Nielsen cases:",
          "                    // either side is empty, the variables are equal, or",
          "                    // one properly extends the other. The non-empty cases",
          "                    // are guarded by len(v) > 0 to keep branches disjoint."
        ],
        "mark": [
          584,
          585,
          586,
          587
        ],
        "note": "The comment that opens the two-variable case: five Nielsen cases, the non-empty ones guarded by len(v) > 0. On the slide as a diff card.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L583-L587"
      }
    },
    {
      "id": "ev-depth",
      "level": "mechanism",
      "claim": "The search's depth bound counts only edges that introduce fresh variables: progress edges (a variable eliminated, an arithmetic decision) are free.",
      "source": "dfs in stx::search_tree: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1309-L1311",
      "symbol": "stx::search_tree::dfs",
      "excerpt": {
        "kind": "cpp",
        "title": "stx::search_tree::dfs: the depth charge",
        "file": "src/util/stx_search_tree.h",
        "first": 1309,
        "lines": [
          "                        // progress edges (a variable eliminated, an arithmetic decision) are",
          "                        // free; only edges introducing fresh variables count towards the bound",
          "                        cr = dfs(depth + (cur_edge.is_progress() ? 0 : 1), &cur_edge, child_pure);"
        ],
        "mark": [
          1309,
          1310,
          1311
        ],
        "note": "Progress edges are free; only edges that introduce fresh variables count. On the slide as a diff card.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1309-L1311"
      }
    },
    {
      "id": "ev-block",
      "level": "mechanism",
      "claim": "When a variable faces a block of characters, word_eq_split commits v:=eps at once, with no clash check, then offers v:=c1…ck for each proper prefix of the block (skipping a prefix where the token after v cannot match the next block character) and finally v:=c1…cn·v' with a fresh v', the only one of these branches that costs depth. smt.seq.block_compression caps the block length; its default 0 means unlimited.",
      "source": "Branches: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L750-L759; cap: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L725-L726; parameter: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/params/smt_params_helper.hpp?plain=1#L226-L226",
      "symbol": "seq::word_eq_split::split (block split)",
      "excerpt": {
        "kind": "cpp",
        "title": "word_eq_split::split: the block split",
        "file": "src/ast/seq/seq_eq_facet.cpp",
        "first": 750,
        "lines": [
          "                    if (u.str.is_unit(next_tok, a) && u.str.is_unit(block.get(k), b) && m.are_distinct(a, b))",
          "                        continue; // the token after v cannot match the block where v would end",
          "                    it->push_back(\"v:=block-prefix\", var, prefix_repl(k, nullptr), eq_dep);",
          "                }",
          "                it->push_back(fwd ? \"v:=c.v'\" : \"v:=v'.c\", var, prefix_repl(block.size(), var2), eq_dep, nullptr, false);",
          "",
          "                // Materialize the first branch now in the caller's scope.",
          "                expr_ref_vector empty(m);",
          "                broadcast_subst(n, var, empty, eq_dep, nullptr, symbol(\"v:=eps\"));",
          "                out = eq_tree::edge(\"v:=eps\", eq_dep, true, 0);"
        ],
        "mark": [
          751,
          752,
          754,
          759
        ],
        "note": "Block split: a prefix branch per admissible cut, the non-progress v:=c.v' branch, and v:=eps committed first in the caller's scope. Not a card on the slide: the note of the depth note's split card names the fresh-tail branch.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L750-L759"
      }
    },
    {
      "id": "ev-broadcast",
      "level": "context",
      "claim": "Substitutions reach the facets only through broadcast_subst, the single production call site of apply_subst: it calls apply_subst on every facet of the node that implements the subst_sink_i mixin; each sink rewrites its constraints and joins the substitution's dependency into them, and broadcast_subst also adds the length equation of a sequence-sorted variable. Seven of the twelve registered facets are sinks.",
      "value": "7 of 12 registered facets receive substitutions: eq, deq, power, mem, ncontains, replace_all, lex",
      "window": "code at 3d30d3a1a",
      "snapshot": "2026-12-22",
      "source": "git grep -h -o -E 'register_facet_bound<seq::[a-z_]+>' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp (12 facets); git grep -h 'public subst_sink_i' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src (7 classes: eq_facet, deq_facet, lex_facet, mem_facet, ncontains_facet, power_facet, replace_all_facet); git grep -n 'apply_subst(' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/ast/seq (one call, inside broadcast_subst); facet registration: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L190-L201; broadcast_subst: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L399-L428; declaration: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L264-L265",
      "uncertainty": "Static grep at 3d30d3a1a: the solver, assumption, req, stoi and ho facets implement no subst_sink_i, so broadcast_subst never calls apply_subst on them; the solver facet receives the length equation instead. On w1 only the eq, deq and solver facets hold constraints, so five of the seven sinks are reached but hold nothing (∅ on stage).",
      "symbol": "seq::subst_sink_i, seq::broadcast_subst",
      "excerpt": {
        "kind": "cpp",
        "title": "seq::subst_sink_i",
        "file": "src/ast/seq/seq_eq_facet.h",
        "first": 67,
        "lines": [
          "    // Mixin for facets that must stay synchronized with token",
          "    // substitutions chosen elsewhere.",
          "    class subst_sink_i {",
          "    public:",
          "        virtual ~subst_sink_i() = default;",
          "        // `subst_dep` justifies the substitution itself. Each sink joins",
          "        // it into the dependencies of the constraints it mutates.",
          "        virtual void apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) = 0;",
          "    };"
        ],
        "mark": [
          67,
          68,
          72,
          74
        ],
        "note": "The mixin every token-list facet implements; its comment states the dependency contract. On the slide as a diff card.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L67-L75"
      },
      "markdown_alternative": {
        "kind": "markdown",
        "title": "RELEASE_NOTES.md, 5.5.0: word equations and disequalities",
        "file": "RELEASE_NOTES.md",
        "first": 49,
        "lines": [
          "- **Word equations and disequalities:** `eq_facet` applies Nielsen",
          "  transformations directly to `expr_ref`/`seq_util` terms, stripping",
          "  common prefixes, making forced substitutions, and detecting symbol",
          "  clashes. A separate split plugin makes Nielsen choices. `deq_facet`",
          "  consumes broadcast substitutions to discharge disequalities or detect",
          "  conflicts without branching itself. Token-list facets share the",
          "  `subst_sink_i` substitution interface."
        ],
        "mark": [
          52,
          53,
          54,
          55
        ],
        "note": "Release notes for 5.5.0: deq_facet consumes broadcast substitutions, and the token-list facets share the subst_sink_i interface.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L49-L55"
      }
    },
    {
      "id": "ev-deq",
      "level": "mechanism",
      "claim": "Disequations live in deq_facet, which rewrites them as substitutions arrive and reports a conflict when both sides become empty (rule seq-deq-identical: at n3, x ≠ x cancels to ε ≠ ε). deq_propagation, the 2nd of twelve propagators, never branches: it moves a disequation with one empty side to the solver facet as len(other side) > 0 (rule seq-deq-nonempty: at n4, x ≠ x·y' cancels to ε ≠ y' and becomes |y'| > 0). deq_split, the last of the twenty split plugins, branches on lengths; w1 never calls it.",
      "source": "deq_facet: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L389-L395; seq-deq-identical in deq_facet::simplify: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L1089-L1097; seq-deq-nonempty in deq_propagation: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L1195-L1205; deq_propagation: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L485-L496; deq_split: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L503-L507; rule name: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L536-L538; registration: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L213-L213 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L284-L284",
      "symbol": "seq::deq_facet, seq::deq_propagation, seq::deq_split",
      "excerpt": {
        "kind": "cpp",
        "title": "seq::deq_facet",
        "file": "src/ast/seq/seq_eq_facet.h",
        "first": 389,
        "lines": [
          "    /**",
          "     * Facet holding pending word disequations (`lhs != rhs`). It reacts",
          "     * to substitutions broadcast from other facets, discharges a",
          "     * disequation once distinct leading constants are exposed, and",
          "     * reports a conflict if both sides reduce to empty.",
          "     */",
          "    class deq_facet : public stx::facet_i, public subst_sink_i {"
        ],
        "mark": [
          390,
          391,
          392,
          393
        ],
        "note": "deq_facet rewrites disequations as substitutions arrive and reports a conflict when both sides reduce to empty. On the slide as a diff card on the disequations row, beside a diff card of seq-deq-nonempty on the arithmetic row; w1 never calls deq_split.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L389-L395"
      }
    },
    {
      "id": "ev-outcome",
      "level": "outcome",
      "claim": "On w1 (x·y = y·x with |x| = |y| and x ≠ y) the solver answers unsat after a single Nielsen split, in 6 search nodes. The search trace shows the root holding y x = x y (the eq facet stores the asserted equation with its sides swapped) and x != y, and its five children, one per Nielsen cut, all unsat.",
      "value": "w1: unsat, 6 search nodes, 1 nielsen split",
      "window": "1 formula: 2 Python-API runs on 2026-12-21 with the public z3-solver==5.5.0.0 wheel (a73b5d76a), byte-identical; rerun three times on 2026-12-22 and once from the CLI on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a): identical answers and counters",
      "snapshot": "2026-12-22",
      "source": "§4 Queries of this plan: w1.smt2 inlined, z3 -st smt.string_solver=nseq w1.smt2, keys seq-stx-num-dfs-nodes (search nodes) and seq-nielsen-split-num-splits (committed Nielsen splits); an absent key counts as 0. seq-stx-split-<name> counts calls of that plugin's split(), counted by m_stats.m_split_counts[sp->name()]++ in stx::search_tree::extend_node (https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1133-L1133 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1164-L1164) and reported by collect_statistics (https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1421-L1435). Search trace: the dot recipe in §4 Queries of this plan.",
      "uncertainty": "Illustrative: one tiny public formula, n = 1; a build of the snapshot's source gives identical answers and counters to the release wheel. The trace records each child's new constraints but no conflict reason. n3's closing reason is read from the code (y := x turns x ≠ y into x ≠ x, which deq_facet::simplify cancels to ε ≠ ε, rule seq-deq-identical); the length clashes of n1, n2, n4 and n5 against |x| = |y| are inferred."
    },
    {
      "id": "ev-lean",
      "level": "context",
      "claim": "The Lean model states these rules as theorems over its own definitions: Word.lean models token words and subst_in, EqRules.lean the substitution log, simplification and eq_split, NielsenSplit.lean the five-way and block splits (fiveWay_exhaustive, blockSplit_exhaustive, proved for this model of the split, not for the C++) and DeqRules.lean deq_facet and deq_split. No .lean file contains sorry. Powers are not modelled; the modelled split skips them.",
      "value": "138 theorem/lemma declarations (Word 30, EqRules 51, NielsenSplit 29, DeqRules 28), 0 sorry",
      "window": "Lean sources at 3d30d3a1a",
      "snapshot": "2026-12-22",
      "source": "git grep -c -E '^(private )?(protected )?(theorem|lemma) ' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- lean/Z3SeqProofs/NSeq/Word.lean lean/Z3SeqProofs/NSeq/EqRules.lean lean/Z3SeqProofs/NSeq/NielsenSplit.lean lean/Z3SeqProofs/NSeq/DeqRules.lean; git grep -w sorry 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- '*.lean' (no match in any .lean file); module table: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L319-L319 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L331-L333; fiveWay_exhaustive: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/NielsenSplit.lean?plain=1#L196-L201; blockSplit_exhaustive: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/NielsenSplit.lean?plain=1#L348-L351; scope: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/NielsenSplit.lean?plain=1#L57-L59",
      "uncertainty": "Counted with git grep; no Lean build was run, so the counts do not show that the files check. Declarations that do not start a line are not counted. The slide shows no Lean count; it says that the Lean model of the split admits no sixth cut.",
      "symbol": "Z3SeqProofs.NSeq.Word, EqRules, NielsenSplit, DeqRules",
      "excerpt": {
        "kind": "markdown",
        "title": "lean/README.md: module table (word equations)",
        "file": "lean/README.md",
        "first": 331,
        "lines": [
          "| `NielsenSplit.lean` | `word_eq_split::split`: length alignment, `seq-eq-char`, the five-way split and the block split, forward and backward | `fiveWay_exhaustive`, `blockSplit_exhaustive`, `WalkInv.fiveWay`, `WalkInv.blockSplit`, `WalkInv.charEq`, `WalkInv.lengthAlign` |",
          "| `EqRules.lean` | the substitution log (`apply_subst`, `eliminate`), `simplify_equation`, `reduce_eq` (`reduce_front`, `reduce_back`, `split_bag`), `eq_split` | `NodeInv`, `elim_sound`, `ReduceSound.andThen`, `WalkInv.reduce_clash`, `WalkInv.eqSplit`, `NodeInv.solve`, `NodeInv.fiveWay` |",
          "| `DeqRules.lean` | `deq_facet` (`simplify`, `deq_propagation`, `deq_split`) and the disequations of `new_diseq_eh` | `cancelDeq_neq_iff`, `deqSplit_exhaustive`, `deqSplit_sound`, `WalkInv.deqSplit`, `NodeInv.deqSplit`, `NodeInv.deqEmptySide` |"
        ],
        "mark": [
          331,
          332,
          333
        ],
        "note": "The Lean README module table maps NielsenSplit, EqRules and DeqRules to the C++ functions they model.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L331-L333"
      }
    }
  ],
  "narrative": {
    "patterns": [
      "transformation",
      "discovery"
    ],
    "thesis": "One Nielsen cut is one substitution: it reaches the seven facets that work on tokens, arithmetic gets only its length, and on w1 one split and 6 search nodes decide unsat.",
    "structure": "recognition",
    "techniques": [
      "extended-metaphor",
      "motif",
      "specificity"
    ],
    "limits": [
      "Closing reasons of n1, n2, n4 and n5 are inferred: the search trace records each child's new constraints but no conflict reason; n3's (x ≠ x) is read from the code.",
      "The eq facet stores the asserted x·y = y·x as y·x = x·y; the tape shows the stored form, and the cuts start at y.",
      "w1 is one tiny public formula (n = 1); its counts illustrate the mechanism, not performance.",
      "w1 never takes the block split: the slide leaves it to the note of the depth evidence card and the speaker notes, with no trace data.",
      "The solver facet is no subst_sink_i; it receives the length equation, so 8 of 12 facets get something from a cut and the slide counts the 7 that receive the substitution. On w1 five of the seven sinks are reached but hold nothing.",
      "fiveWay_exhaustive is proved for a Lean model of the split, not for the C++; powers are not modelled in Lean. Powers and the second traced formula belong to the next slide."
    ],
    "beats": [
      {
        "assertion": "When both heads are variables of unknown length, word_eq_split offers five Nielsen cuts: either head empty, the heads equal, or one extending the other with a fresh variable.",
        "evidence": [
          "ev-mechanism"
        ],
        "visual": "five cut chips hang off a small n0 root chip (Y·X = X·Y, as stored); the tape panel is a viewer that shows n0 until a chip is dropped, then that child of n0, named in its eyebrow and linked to its chip; the two extension chips carry a stamped cell; a dashed cut line marks the heads (diff card on the n0 root chip)"
      },
      {
        "assertion": "One cut is one substitution: broadcast_subst sends it to the 7 of 12 facets that implement subst_sink_i, the solver facet gets only the length equation, and four facets hear nothing.",
        "evidence": [
          "ev-broadcast",
          "ev-deq"
        ],
        "visual": "drag a chip onto the tape: it plugs into the hub and the facet rows regroup; one cable and a brace reach the seven rows that work on tokens, a ruler cable carries |Y| = |X| + |Y′| to arithmetic (tagged holds lengths) and the four rows with no token lists stay dark, each naming what it holds; then the tape changes in place (the fresh Y′ cell arrives, the shared X is struck and the root's commuting shape returns), word equations keep Y′·X = X·Y′, the disequation ε ≠ Y′ is struck as it moves to arithmetic as |Y′| > 0, and five sinks show ∅"
      },
      {
        "assertion": "On w1 all five children close: y := x leaves x ≠ x in the disequation facet and, by our reading, lengths close the other four; one Nielsen split and 6 search nodes give unsat, and the Lean model of the split admits no sixth cut.",
        "evidence": [
          "ev-outcome",
          "ev-lean"
        ],
        "visual": "each chip greys out under a large closing mark (X≠X ⊥ for n3, ⊥* inferred for the rest); the verdict panel shows unsat, 6 search nodes and 1 Nielsen split with its run panel, the ⊥* legend and the Lean line"
      },
      {
        "assertion": "Only cuts that stamp a fresh variable count toward the search's depth bound; progress edges are free.",
        "evidence": [
          "ev-depth",
          "ev-block"
        ],
        "visual": "n4 and n5 slide one column right into the +1 toward bound column, each with a +1 badge in the stamp style, while n1, n2 and n3 stay in the free column (depth-bound cost, not tree level: all five are children of n0); the tape, hub, facets and verdict step back to muted ink and the cables dim; the depth note carries two labelled diff cards (split: the extension branches pushed as non-progress, with the block split's fresh-tail branch in its note; bound: the depth bound)"
      }
    ]
  },
  "concepts": [
    {
      "stars": 5,
      "name": "Code beside the count",
      "metaphor": "none",
      "mechanics": "the five-case comment of word_eq_split beside a table of the five children and a checklist of the 12 facets with 7 ticked",
      "scores": {
        "intent": 3,
        "mapping": 2,
        "evidence": 3,
        "surprise": 1,
        "comprehension": 2,
        "originality": 1,
        "feasibility": 3
      },
      "visual": {
        "techniques": [
          "code-listing",
          "table"
        ],
        "composition": "juxtaposed",
        "animation": "progressive-reveal",
        "scores": {
          "perception": 2,
          "accuracy": 3,
          "memorability": 1,
          "accessibility": 3,
          "originality": 1,
          "performance": 3
        }
      }
    },
    {
      "stars": 7,
      "name": "Operator's switchboard",
      "metaphor": "telephone switchboard",
      "mechanics": "a cut is a call placed at the root; the operator patches it into seven facet jacks while five lines stay dark",
      "scores": {
        "intent": 3,
        "mapping": 2,
        "evidence": 2,
        "surprise": 2,
        "comprehension": 2,
        "originality": 2,
        "feasibility": 3
      },
      "visual": {
        "techniques": [
          "network-graph",
          "unit-chart"
        ],
        "composition": "single",
        "animation": "progressive-reveal",
        "scores": {
          "perception": 2,
          "accuracy": 2,
          "memorability": 2,
          "accessibility": 2,
          "originality": 2,
          "performance": 3
        }
      }
    },
    {
      "stars": 9,
      "selected": true,
      "name": "Token tape with a patch bay",
      "metaphor": "token tape",
      "mechanics": "the root's stored equation is two token tapes over a ruler; the viewer drags a cut chip onto the tape, the cut plugs into a hub, and the patch bay of twelve facet rows regroups: one trunk cable and a brace reach the seven that take the substitution, a ruler cable reaches arithmetic, four rows stay dark",
      "rationale": "The tape is the deck motif and maps tokens, cuts, ruler and stamped cells one to one, so powers can reuse it; the hub and bay draw where one substitution goes, and seven braced rows against four dark rows keep 7 of 12 countable at thumbnail size. The switchboard shows the fan-out but loses the tape; the film bench is bolder, but a splice hides where the substitution goes.",
      "scores": {
        "intent": 3,
        "mapping": 3,
        "evidence": 3,
        "surprise": 2,
        "comprehension": 3,
        "originality": 2,
        "feasibility": 2
      },
      "visual": {
        "techniques": [
          "illustration",
          "flow-diagram",
          "unit-chart"
        ],
        "composition": "single",
        "animation": "staged-transition",
        "scores": {
          "perception": 3,
          "accuracy": 3,
          "memorability": 3,
          "accessibility": 2,
          "originality": 2,
          "performance": 2
        }
      }
    },
    {
      "stars": 11,
      "name": "Film-editing bench",
      "metaphor": "film-editing bench",
      "mechanics": "the equation is a filmstrip; each Nielsen cut is a splice, the five spliced reels are projected at once and the facets are screens that light when a reel reaches them",
      "scores": {
        "intent": 2,
        "mapping": 2,
        "evidence": 2,
        "surprise": 3,
        "comprehension": 1,
        "originality": 3,
        "feasibility": 1
      },
      "visual": {
        "techniques": [
          "illustration",
          "small-multiples"
        ],
        "composition": "superposed",
        "animation": "morph",
        "scores": {
          "perception": 1,
          "accuracy": 2,
          "memorability": 3,
          "accessibility": 1,
          "originality": 3,
          "performance": 1
        }
      }
    }
  ],
  "metaphor": {
    "world": "token tape",
    "mapping": [
      {
        "source": "a token: a character, a variable or a power",
        "target": "tape cell"
      },
      {
        "source": "a Nielsen split",
        "target": "a cut at the heads of the two tapes"
      },
      {
        "source": "length arithmetic (|x| = |y|, the length equation of a cut)",
        "target": "the ruler under the tape and the ruler cable"
      },
      {
        "source": "a fresh variable introduced by a cut",
        "target": "a stamped cell"
      },
      {
        "source": "broadcast_subst to the subst_sink_i facets",
        "target": "one trunk cable from the hub to a brace over the seven lit rows of the patch bay"
      }
    ],
    "mechanics": [
      "interaction: the viewer drags a cut chip onto the tape (or clicks it, or presses Enter on it); the cut plugs into the hub and the facet rows show its child",
      "animation: the rows regroup; one cable and a brace run from the hub to the seven token rows and a ruler cable to arithmetic; then the tape rewrites in place (the fresh cell arrives, the shared front is struck, the root's shape returns) and the disequation moves to arithmetic",
      "revelation: the opening question, which seven facets hear a cut, is answered by the braced rows while four stay dark, each naming what it holds instead",
      "pacing: at the last step the two stamped chips slide one column right into the +1 toward bound column while the rest of the frame steps back, the depth-bound cost"
    ]
  },
  "layout": "Router / hub fan-out: the root's token tape and five cut chips feed a hub whose trunk and ruler cables reach a patch bay of twelve facet rows",
  "interaction": "From step 1 the viewer drags any of the five cut chips onto the root's tape (or clicks it, or focuses it and presses Enter): the cut plugs into the hub, the cables redraw, the facet rows show that child's constraints and a live region announces it; Next or Back restores the scripted frame.",
  "band": {
    "id": "facets",
    "role": "Establisher of the facets band: the cutting rule and the substitution broadcast every word facet answers to."
  },
  "reconsider": [
    "Reopen if the split lineup in theory_nseq changes, a facet starts or stops implementing subst_sink_i, a progress flag in seq_eq_facet.cpp changes, or the Lean model starts to cover powers.",
    "Reopen if a rerun of §4 changes the w1 answer or counters, or if the dot trace starts recording conflict reasons (then replace the inferred closing reasons).",
    "The release notes say deq_facet discharges disequalities 'without branching itself'; that holds for the facet, but deq_split branches on lengths, so a slide quoting the sentence should show deq_split beside it.",
    "Reopen if broadcast_subst starts giving the solver facet more than the length equation, or if a sink other than eq and deq holds constraints on w1.",
    "The search-tree slides show the same broadcast (same seven sinks); keep the full broadcast story on this slide only."
  ],
  "visualization": {
    "takeaway": "One Nielsen cut is one substitution: it reaches the seven facets that work on tokens, arithmetic gets only its length, four facets hear nothing, and only cuts that stamp a fresh variable count toward the depth bound.",
    "audience": "Z3 contributors and SMT/string researchers who know word equations but not nseq's facets; the slide explains a search node and a facet before using them.",
    "data": "w1: unsat, 6 search nodes, 1 Nielsen split (one CLI run on a build of the snapshot's source); 12 registered facets, 7 of them subst_sink_i and the solver facet fed only the length equation (git grep and broadcast_subst at 3d30d3a1a); the root and five children with their new constraints from the search trace.",
    "intent": [
      "flow",
      "part-to-whole"
    ],
    "patterns": [
      "reveal",
      "transformation"
    ],
    "inventory": "title draws a nested facet-tile search tree; powers (next) reuses the token tape for power tokens and facet-zoo follows. This slide adds the band's drag-to-apply simulation and a patch bay: a unit chart of the 12 facets fed by one hub."
  },
  "review": {
    "stage": "plan",
    "reviewer": "self",
    "scores": {
      "intent": 3,
      "mechanism": 3,
      "grounding": 3,
      "significance": 2,
      "metaphor": 3,
      "delight": 2,
      "visual": 3,
      "originality": 2,
      "honesty": 3,
      "coherence": 3
    },
    "notes": "Self review of the plan before slide review. Every count on stage has Show evidence and a MEASURED strip; closing reasons other than n3's are marked inferred (⊥*).",
    "tests": {
      "removal": "Without the tape and hub the slide reads as a checklist of 12 facets with 7 ticked and a verdict; the tape shows where the cut happens and which cells are fresh, and the hub shows that one substitution feeds all seven, so both earn their place.",
      "substitution": "Specific to nseq: the seven sinks, the solver facet's length equation and the progress flags come from seq_eq_facet at the snapshot; a Nielsen solver without facets has no broadcast to show.",
      "causality": "No causal claim beyond the code: the counts are what one run reports and git grep finds; n3's closing reason is read from the code and the other four are marked inferred (⊥*).",
      "diversity": "Four concepts differ in technique set and composition: code-listing and table juxtaposed; network-graph and unit-chart single; illustration, flow-diagram and unit-chart single with staged transitions; illustration and small-multiples superposed.",
      "encoding": "One row per registered facet (registration order until a cut plugs in, then grouped by what it receives), so 7 of 12 is an exact unit count; cable style encodes what a facet receives (substitution, length only, nothing); one chip per cut in branch order; a stamped cell marks exactly the fresh variables; the column (free, or +1 toward the depth bound) encodes the depth-bound cost, not the tree level."
    }
  }
}
```
