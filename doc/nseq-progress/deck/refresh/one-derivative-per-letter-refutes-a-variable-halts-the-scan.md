---
name: cracktro-refresh-one-derivative-per-letter-refutes-a-variable-halts-the-scan
description: Recompute the measured data on the cracktro "One derivative per letter: ∅ refutes, a variable halts the scan" slide and update deck/regex-membership.js.
---

# Refresh: One derivative per letter: ∅ refutes, a variable halts the scan

## Workflows mined

| Workflow file | Repo | Role in the slide's flow | Signal mined |
| --- | --- | --- | --- |
| none | `$REPO` | None: the values come from one solver run and `git grep` at the pinned source. | none |

## 1. Slide

- Module `doc/nseq-progress/deck/deck/regex-membership.js`, marker
  `// One derivative per letter: ∅ refutes, a variable halts the scan (#regex-membership)`, CSS prefix `.rm`
  (module-local, `scope: true`).
- Not data: the derivative board and the bridge. `R0 = (aa|b)*`, its three states and their moves on `a`, `b` and any
  other letter are computed in the browser (smart constructors, `nullable`, `derive`), as the caption says. No MEASURED
  strip or run panel on them; change `R0` only with the board layout, ghost labels, captions and reading.
- Data (step 5): the lines `unsat, 0 search nodes` and `Refuted by: a letter count at the root`; their `kind: "run"`
  literal (`z3 -st smt.string_solver=nseq · default settings`: the formula, the command, the answer and output lines
  11-17, `:nseq-root-letter-count-refutations` to `:solve-eqs-elim-vars`); the strip
  `MEASURED · 1 run, build 3d30d3a1a · snapshot 2026-12-22`; `describe[4]`, the notes and the captions that quote them.
- Code facts (§4, second block): the flow of step 4 (the root count, then the check order on each node, witnesses as
  completion only). Evidence: six diff cards (PR #9965 `seq_derive.h`; PR #11966 `seq_mem_facet.cpp` four times,
  `theory_nseq.cpp` once) and the `lean/README.md` panel pinned at the snapshot.

## 2. Window & snapshot

- Snapshot 2026-12-22: source at `3d30d3a1ac0d59f46dfb429952bd77d05049e925` (then the tip of master).
- Window: the formula solved once under default settings (proofs off) from the CLI on 2026-12-25 by a Release build of
  the snapshot's source (`z3 --version` build hashcode `fbc3ef2609351230c3c79532cf438242c0afbb36`;
  `git diff 3d30d3a1a fbc3ef260 -- src lean` is empty), one fresh process. Code facts: `git grep` at the snapshot.
- Roll forward: build Z3 at the new pin, rerun §4, follow §5 and move the snapshot date (strip, notes, story).
- Data delivery: snapshot. One answer and two counters of one pinned build carry the claim; a live solver run per view
  gains nothing.

## 3. Sources

Solver statistics (`-st`) of z3 with `smt.string_solver=nseq` (printed with hyphens; zero counters are not printed,
[statistics.cpp L26-L29](https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/statistics.cpp?plain=1#L26-L29)):

| Key | Meaning | Defined |
| --- | --- | --- |
| `:seq-stx-num-dfs-nodes` | search nodes; absent = 0 | [stx_search_tree.h L1421-L1435](https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1421-L1435) |
| `:nseq-root-letter-count-refutations` | refutations by the letter count at the root | [theory_nseq.cpp L1775](https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1775) |

- Code: `mem_propagation::propagate` in `src/ast/seq/seq_mem_facet.cpp` (L620-L902; the scan L771-L875); the root count
  (`final_check_eh`, L1442-L1447, proofs off only) and plugin registration in `src/smt/theory_nseq.cpp`; completions in
  `src/util/stx_search_tree.h` (L577); `seq::derive` in `src/ast/rewriter/seq_derive.h`.
- Lean: `lean/README.md` (Z3SeqProofs paragraph, L176-L182); the step list of `lean/Z3SeqProofs/NSeq/MemRules.lean`.
- Diff cards: PR #9965 (the derivative engine) and PR #11966 (nseq merged into master).

## 4. Queries

m6.smt2 (on the slide: X = Y·a·Y ∧ X ∈ (aa|b)*):

```smt2
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.* (re.union (str.to_re "aa") (str.to_re "b")))))
(assert (= x (str.++ y "a" y)))
(check-sat)
```

Run it alone in a fresh process, default settings (proofs off):

```sh
z3 -st smt.string_solver=nseq m6.smt2
```

Read the answer (first output line), `:nseq-root-letter-count-refutations` and `:seq-stx-num-dfs-nodes`; an absent key
counts as 0. Baseline (the run literal shows output lines 11-17):

| Run | Answer | `:nseq-root-letter-count-refutations` | `:seq-stx-num-dfs-nodes` |
| --- | --- | --- | --- |
| m6, default settings | `unsat` | 1 | absent (0) |

Code facts (run in a clone):

```sh
git grep -n 'check_letter_conflict' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp
git grep -n -F 'add_propagation_plugin(alloc(seq::mem_propagation' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp
git grep -n 'add_completion_plugin(' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp
git grep -n 'tried only after ordinary splits' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/util/stx_search_tree.h
git grep -n -E '^[0-9]+\. ' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- lean/Z3SeqProofs/NSeq/MemRules.lean
```

Baselines: the root count at line 1443, guarded by `!m.proofs_enabled()`; `seq::mem_propagation, …, false` at line 220
(`false`: witness extraction off); `mem_witness_split` is the first completion (285), then `model_completion_split`
(286) and `m_ncontains_equal` (1721, registered on first use); `m_completion_plugins` is "tried only after ordinary
splits are exhausted" (line 577); 6 numbered steps in MemRules.lean (lines 11, 16, 18, 23, 25, 31), in the order of
`mem_propagation::propagate`. Step 4 draws them as 5 node chips (steps 2 and 3 form "length abstractions · next
slide").

Lean counts (in the story only, not on the slide): `git grep -c -E '^(private )?(protected )?(theorem|lemma) '
3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- lean/Z3SeqProofs/Derivatives.lean lean/Z3SeqProofs/NSeq/LightAntimirov.lean
lean/Z3SeqProofs/NSeq/MemRules.lean` gives 7, 21 and 21 (49); `git grep -w sorry 3d30d3a1ac0d59f46dfb429952bd77d05049e925
-- '*.lean'` finds nothing.

## 5. Update steps

1. Rerun §4 at the new pin and compare the answer, the two keys and the grep outputs with the baselines.
2. Paste the new output lines into the `run` literal (formula, command, answer, lines 11-17). If the root key vanishes
   or a search node appears, update the stage lines, step 4's flow, `describe[4]`, notes, captions and story.
3. If the root count, the registration or the check order changed, update step 4's flow and `describe[3]`; regenerate
   a diff card if its code changed (pinned permalinks are in the story).
4. Re-pin the `lean/README.md` panel if the paragraph moved.
5. Update the story below (value, window, snapshot); rerun its stages when a `reconsider` condition fires.

## 6. Validation

- `node --check doc/nseq-progress/deck/deck/regex-membership.js`.
- `node .agents/skills/cracktro/card/finish.mjs regex-membership --story doc/nseq-progress/deck/refresh/one-derivative-per-letter-refutes-a-variable-halts-the-scan.md`
  (syntax, story, evidence, both themes); check both final frames, then type `aba` and `YaY`.
- No Lean companion: one answer, two counters and code facts, no derived figure; the board is computed, not measured.

## 7. Pitfalls

- Solve the formula alone in a fresh process: the counters of a shared context depend on earlier formulas.
- Default settings only: with `proof=true` the root count is skipped, the search opens one node and the preprocessing
  differs (`:seq-regular-skipped 1`); proof-dag owns that path.
- No `:seq-stx-num-dfs-nodes` line means 0 search nodes: zero counters are not printed.
- The board is a teaching model (Brzozowski derivatives over three letter classes), not nseq output.
- Name the letter count at the root, never how it refutes (parity of the letter a): length-abstraction opens with that.

## Story

```json story
{
  "id": "regex-membership",
  "workflows": [
    "mem-facet",
    "regex-derivative-backend"
  ],
  "status": "measured",
  "intent": {
    "source": "inferred",
    "provenance": [
      "Class and method comments in src/ast/rewriter/seq_derive.h and src/ast/seq/seq_mem_facet.h/.cpp at 3d30d3a1a (seq::derive, mem_propagation::propagate, mem_witness_split)",
      "Plugin registration and the letter count at the root (final_check_eh) in src/smt/theory_nseq.cpp at 3d30d3a1a (mem_propagation as a propagation plugin, mem_witness_split as a completion plugin) and the completion rule of src/util/stx_search_tree.h",
      "RELEASE_NOTES.md, Version 5.5.0: regex membership",
      "lean/README.md (Z3SeqProofs paragraph, module table); module docs of Derivatives.lean, NSeq/LightAntimirov.lean, NSeq/MemRules.lean and NSeq/LetterCount.lean",
      "One tiny formula, X = Y·a·Y ∧ X ∈ (aa|b)*, solved once from the command line under default settings by a Release build of the snapshot's source (§4 Queries of this plan)"
    ],
    "problem": "A regex membership is decided only once its word is known, yet the search must refute impossible memberships early and should not build automata for large or symbolic regexes. Contributors need to know how one membership is scanned, which membership checks run on every search node and in which order, and which run only once nothing else can split.",
    "outcome": "Every search node runs a fixed sequence of cheap membership checks, from letter counts and lengths to derivatives and dead states; each conflict carries the dependencies of the memberships it used, and witnesses are built only once the ordinary splits are exhausted.",
    "mechanism": "seq::derive computes symbolic derivatives as ITE-trees and serves Brzozowski or light Antimirov cofactors; the scan of mem_propagation derives concrete letters in Brzozowski mode. With proofs off (the default), theory_nseq::final_check_eh first runs the letter-count refutation on the root, and a conflict there is reported before the search opens a node. mem_propagation runs six steps in order on each search node: two disequation rules, the letter-count refutation, the length loop, the view_witness precheck, the derivative scan (unit derivatives, nullable test, dead-state test) and witnesses. The registered instance has witness extraction off; mem_witness_split, the first completion plugin, runs its own instance with witnesses on, and the search tries completion plugins only after the ordinary splits are exhausted.",
    "beneficiaries": "Contributors who add a membership rule or change its order; maintainers who read the mem-propagate statistics; researchers comparing derivative-based regex solving with automata-based string solvers.",
    "success": [
      "The slide shows the letter count at the root, then the membership checks of a search node in code order as one flow, with the derivative scan highlighted and the witness step marked as a completion.",
      "The held frame poses the hand-off as a question: the walk halts at the variable of X = Y·a·Y ∧ X ∈ (aa|b)*, while nseq answers unsat with 0 search nodes under default settings, refuted by the letter count at the root; the slide does not say how the count refutes it.",
      "The measured value reproduces from the formula and command in §4 of this plan, and the board is labelled as computed in the browser, not as nseq output."
    ],
    "questions": [
      "Where do the derivatives come from, and how does one letter step the regex?",
      "What decides a membership when the letters run out, and what when a derivative is empty?",
      "What does the scan do when the word holds a variable?",
      "Which membership checks run at the root and on every search node, and in what order?",
      "What does the Lean model prove about these checks?"
    ],
    "evolution": [
      {
        "when": "2026-06-25",
        "change": "Derive with ranges (#9963, 22c263578) adds seq_derive.h; it is reverted the same day (#9964, f03461695)."
      },
      {
        "when": "2026-06-26",
        "change": "The derivative engine lands again (#9965, 15f33f458)."
      },
      {
        "when": "2026-09-01",
        "change": "mem_facet arrives on the c3mv branch together with ncontains_facet (fb3f8d21f)."
      },
      {
        "when": "2026-12-04",
        "change": "PR #11966 (C3mv, 1711fac2d) merges nseq into master; the z3-5.5.0 tag (a73b5d76a) follows the same day."
      },
      {
        "when": "2026-12-04",
        "change": "The same merge brings seq_mem_facet.h to master and adds Derivatives.lean."
      },
      {
        "when": "2026-12-07",
        "change": "The Lean model gains LightAntimirov.lean with the first formalized nseq search rules (0acb70a2d)."
      },
      {
        "when": "2026-12-09",
        "change": "MemRules.lean states the steps of mem_propagation::propagate (792893c46)."
      },
      {
        "when": "2026-12-22",
        "change": "Snapshot 3d30d3a1a (then the tip of origin/master): the step order of mem_propagation::propagate, the plugin registration, the transition modes and the Lean counts verified for this dossier."
      }
    ]
  },
  "evidence": [
    {
      "id": "ev-derive",
      "level": "mechanism",
      "claim": "The membership checks take their derivatives from seq::derive, the symbolic derivative engine that the rewriter owns. It represents δ(r) as an ITE-tree over character predicates; the leaves are the Brzozowski derivatives for each class of characters the regex cannot tell apart. It has two transition modes: Brzozowski cofactors, which mem_char_split uses, and light Antimirov cofactors, which split unions into arms and are the default of seq::monadic (mem_leaf_split and the monadic endgame keep that default).",
      "source": "Engine comment: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_derive.h?plain=1#L45-L53; the two modes: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_derive.h?plain=1#L39-L40; owned by the rewriter: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_rewriter.h?plain=1#L85-L85; default mode of seq::monadic: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_monadic.h?plain=1#L354-L355; constructed with the default by mem_leaf_split and mem_propagation: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.h?plain=1#L763-L763 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.h?plain=1#L245-L245; Brzozowski cofactors in mem_char_split: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L1377-L1377; the light Antimirov post-processing: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/LightAntimirov.lean?plain=1#L6-L13",
      "symbol": "seq::derive",
      "excerpt": {
        "kind": "cpp",
        "title": "seq::derive: the symbolic derivative engine",
        "file": "src/ast/rewriter/seq_derive.h",
        "first": 45,
        "lines": [
          "     * Symbolic derivative engine for regular expressions.",
          "     *",
          "     * Given a regex r, operator()(r) computes a symbolic derivative δ(r)",
          "     * represented as an ITE-tree over character predicates (using de Bruijn",
          "     * variable 0 for the character). Evaluating the ITE-tree for a concrete",
          "     * character 'a' yields the classical Brzozowski derivative δ_a(r).",
          "     *",
          "     * The ITE-tree structure implicitly defines minterms (equivalence classes",
          "     * of characters indistinguishable by the regex)."
        ],
        "mark": [
          45,
          47,
          48,
          52
        ],
        "note": "The class comment of seq::derive: one symbolic derivative as an ITE-tree whose leaves are the Brzozowski derivatives per class of characters.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_derive.h?plain=1#L45-L53"
      }
    },
    {
      "id": "ev-mechanism",
      "level": "mechanism",
      "claim": "mem_propagation runs six steps in order on the memberships of a search node; a step adds facts, removes facts or ends the node with a conflict, and the first conflict ends the node. The steps: two disequation rules (only when the eq facet is satisfied and the mem facet is structurally satisfied; each replaces a disequation with a length constraint or a membership, and a conflict in the solver facet is reported only after the length loop), the letter-count refutation, the length loop (minimum and maximum lengths, then the visit-count encoding of the length set), the view_witness precheck (smt.seq.regex_precheck, on by default), the derivative scan, and witnesses. theory_nseq registers it with witness extraction off, so the witness step runs only in mem_witness_split, the first completion plugin registered; the search tries completion plugins only after the ordinary splits are exhausted.",
      "source": "Registration: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L220-L220; propagate: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L620-L620; 1 disequation rules: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L628-L628, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L660-L660, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L694-L694; 2 letter count: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L699-L704; 3 length loop: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L705-L751; the solver-facet conflict check after the length loop: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L748-L751; 4 precheck: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L752-L770; 5 scan: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L771-L875; 6 witnesses: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L876-L902 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L914-L961; the flag: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.h?plain=1#L243-L245; mem_witness_split owns a propagator with the default: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.h?plain=1#L260-L265 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L1013-L1028; registered as a completion: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L285-L285; completion plugins only after the ordinary splits: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L577-L577; defaults: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/params/smt_params_helper.hpp?plain=1#L224-L224 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/params/smt_params_helper.hpp?plain=1#L225-L225; the Lean step list: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/MemRules.lean?plain=1#L7-L38",
      "symbol": "seq::mem_propagation::propagate",
      "excerpt": {
        "kind": "cpp",
        "title": "mem_propagation::propagate: a conflict ends the node, and lengths come first",
        "file": "src/ast/seq/seq_mem_facet.cpp",
        "first": 699,
        "lines": [
          "        eq_tree::dep_tracker letter_dep = nullptr;",
          "        if (f.check_letter_conflict(ac.eq_facet_ref(), letter_dep)) {",
          "            ++m_stats.m_num_letter_refuted;",
          "            n.set_conflict(stx::br_plugin_base, letter_dep);",
          "            return stx::simplify_result::conflict;",
          "        }",
          "        // Check length consequences before derivative products or witness search.",
          "        for (unsigned i = f.qhead(); i < f.memberships().size(); ++i) {"
        ],
        "mark": [
          702,
          703,
          705
        ],
        "note": "The order in code: a conflict closes the node at once, and lengths are checked before derivative products or witness search.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L699-L706"
      }
    },
    {
      "id": "ev-scan",
      "level": "mechanism",
      "claim": "The scan works on derivatives. For each plain membership (reach views are skipped) it derives the regex by the leading unit tokens of its word, concrete characters through seq::derive in Brzozowski mode and symbolic ones through the rewriter, and reports a conflict as soon as a derivative is empty. If the whole word was units, the nullable test of the last derivative decides: false is a conflict, true removes the membership, and an open condition goes to arithmetic as a constraint. At the first token that is not a unit, such as a variable, the scan of that membership stops; unless the precheck found the one-variable views feasible, the dead-state test (live_states::reachable_live, then seq::is_dead) on the membership's view refutes a membership that cannot reach acceptance. A ground word with a non-unit token or more than 256 tokens is first checked by regex_witness.",
      "source": "Ground words: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L785-L803; derivatives by units: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L805-L822; nullable test: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L846-L863; dead-state test: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L864-L870; Lean step list: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/MemRules.lean?plain=1#L25-L30",
      "symbol": "seq::mem_propagation::propagate (scan)",
      "excerpt": {
        "kind": "cpp",
        "title": "mem_propagation::propagate: derivatives by units",
        "file": "src/ast/seq/seq_mem_facet.cpp",
        "first": 813,
        "lines": [
          "                VERIFY(u.str.is_unit(t, elem));",
          "                // Keep concrete witness checks factored instead of distributing intersections over unions.",
          "                cur = m.is_value(elem) ?",
          "                    m_rw.get_derive()(derivative_kind::brzozowski_t, elem, cur) :",
          "                    m_rw.mk_derivative(elem, cur);",
          "                if (u.re.is_empty(cur)) {",
          "                    n.set_conflict(stx::br_plugin_base, sm.m_dep);",
          "                    return stx::simplify_result::conflict;",
          "                }"
        ],
        "mark": [
          815,
          816,
          817,
          818
        ],
        "note": "Each leading unit of the word derives the regex, and an empty derivative is an immediate conflict.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L813-L821"
      }
    },
    {
      "id": "ev-root-gate",
      "level": "context",
      "claim": "With proofs off (the default), theory_nseq::final_check_eh runs the letter-count refutation, mem_facet::check_letter_conflict, on the root before the search opens any node; a conflict there is reported at once and counted by :nseq-root-letter-count-refutations, and the search does not run. With proofs on, this root check is skipped, and the same letter count runs inside the search as step 2 of mem_propagation::propagate.",
      "source": "The letter count at the root: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1442-L1447; the search starts later in final_check_eh: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1494-L1494; the counter: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1775-L1775; the same count inside the search: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L699-L704",
      "symbol": "smt::theory_nseq::final_check_eh",
      "excerpt": {
        "kind": "cpp",
        "title": "theory_nseq::final_check_eh: the letter count at the root",
        "file": "src/smt/theory_nseq.cpp",
        "first": 1442,
        "lines": [
          "        seq::eq_tree::dep_tracker letter_dep = nullptr;",
          "        if (!m.proofs_enabled() && m_ambient->mem_facet(*m_root).check_letter_conflict(m_ambient->eq_facet(*m_root), letter_dep)) {",
          "            ++m_num_letter_refuted;",
          "            report_conflict(letter_dep);",
          "            return FC_CONTINUE;",
          "        }"
        ],
        "mark": [
          1443,
          1444,
          1445
        ],
        "note": "With proofs off, a letter-count conflict at the root is reported before the search opens a node.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1442-L1447"
      }
    },
    {
      "id": "ev-outcome",
      "level": "outcome",
      "claim": "On X = Y·a·Y ∧ X ∈ (aa|b)*, solved once under default settings (proofs off), nseq answers unsat before its search opens a node: the letter count at the root refutes it (:nseq-root-letter-count-refutations 1), and the statistics print no search-node counter, which counts as 0. The walk of this slide halts at the variable on the same formula; the slide names the refuting check and leaves how it refutes the formula to the next slide.",
      "value": "unsat, 0 search nodes (no :seq-stx-num-dfs-nodes line); :nseq-root-letter-count-refutations 1",
      "window": "One run on 2026-12-25 from the command line, one fresh process, by a Release build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a); earlier Python-API runs (the public z3-solver 5.5.0.0 wheel on 2026-12-21, a build of the snapshot's source on 2026-12-22) gave the same answer and node count",
      "snapshot": "2026-12-22",
      "source": "§4 Queries of this plan: the formula inline (m6.smt2) and z3 -st smt.string_solver=nseq m6.smt2, one fresh process. Keys read (an absent key counts as 0): :nseq-root-letter-count-refutations, the refutations by the letter count at the root (https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1775-L1775), and :seq-stx-num-dfs-nodes, the search nodes (https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1423-L1423).",
      "uncertainty": "Illustrative, not a benchmark: one tiny public formula, n = 1, one build; the answer, the root counter and the node count only, no timing. With proof=true the root check is skipped and the search opens one node, which the same letter count refutes; the proof-dag slide tells that path."
    },
    {
      "id": "ev-lean",
      "level": "context",
      "claim": "The Lean development states the regex semantics behind these checks as theorems over its own definitions: Derivatives.lean proves Brzozowski derivatives correct against a reference semantics (derivative_correct, null_correct), LightAntimirov.lean proves the light Antimirov cofactors sound and complete (lantCofs_soundA, lantCofs_completeA), and MemRules.lean maps each step of mem_propagation::propagate to a Lean statement. No .lean file contains sorry.",
      "value": "49 theorem/lemma declarations (Derivatives 7, LightAntimirov 21, MemRules 21), 0 sorry",
      "window": "Lean sources at 3d30d3a1a",
      "snapshot": "2026-12-22",
      "source": "§4 Queries of this plan (optional Lean count): git grep -c -E '^(private )?(protected )?(theorem|lemma) ' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- lean/Z3SeqProofs/Derivatives.lean lean/Z3SeqProofs/NSeq/LightAntimirov.lean lean/Z3SeqProofs/NSeq/MemRules.lean; git grep -w sorry 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- '*.lean' (no match). README paragraph: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L176-L182; module table: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L318-L318 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L334-L334; derivative_correct and null_correct: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/Derivatives.lean?plain=1#L158-L158 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/Derivatives.lean?plain=1#L91-L91; lantCofs_soundA and lantCofs_completeA: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/LightAntimirov.lean?plain=1#L271-L271 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/LightAntimirov.lean?plain=1#L279-L279; the step map: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/MemRules.lean?plain=1#L7-L34",
      "uncertainty": "Counted with git grep; no Lean build was run, so the counts do not show that the files check. Declarations that do not start a line are not counted. The slide shows only the README's derivatives claim, not the count.",
      "symbol": "Z3SeqProofs.Derivatives, Z3SeqProofs.NSeq.LightAntimirov, Z3SeqProofs.NSeq.MemRules",
      "excerpt": {
        "kind": "markdown",
        "title": "lean/README.md: Sequence and regex semantics (Z3SeqProofs)",
        "file": "lean/README.md",
        "first": 176,
        "lines": [
          "The `Z3SeqProofs` library is a separate, growing Lean development providing",
          "the semantic backing for c3mv's sequence/regex engine (`src/ast/rewriter/",
          "seq_derive.*`, `src/ast/seq/seq_mem_facet.*`, `src/ast/rewriter/",
          "seq_range_predicate.*`): an `EffectiveBooleanAlgebra` (EBA) typeclass, a",
          "closed regex type `RE` with reference language semantics, Brzozowski",
          "derivatives (`null`/`derivative`) proved sound and complete against that",
          "semantics, a concrete EBA instance modeling `seq::range_predicate`"
        ],
        "mark": [
          176,
          177,
          180,
          181
        ],
        "note": "The Lean README introduces Z3SeqProofs as the semantic backing of the derivative engine and the mem facet, with derivatives proved sound and complete.",
        "href": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L176-L182"
      }
    }
  ],
  "narrative": {
    "patterns": [
      "discovery",
      "unfinished"
    ],
    "thesis": "nseq checks a membership by derivatives: each letter takes one, an empty derivative refutes immediately, nullability decides when the letters run out, and a variable, which stands for any word, halts the scan.",
    "structure": "aristotelian",
    "techniques": [
      "motif",
      "extended-metaphor",
      "foreshadowing"
    ],
    "limits": [
      "The board and the bridge are a teaching model computed in the browser for one fixed regex, (aa|b)*, with Brzozowski derivatives on three letter classes (a, b, any other letter); they are not nseq output, and nseq's symbolic derivatives work on character predicates.",
      "One tiny formula, X = Y·a·Y ∧ X ∈ (aa|b)*, solved once under default settings: the slide reports its answer, its node count and the check that refutes it, the letter count at the root, with no cost or timing, and does not say how the count refutes it (length-abstraction does).",
      "With proof=true the root letter count is skipped and the search opens one node, which the same count refutes; the proof-dag slide tells that path, and this slide shows default settings only.",
      "The flow shows the letter count at the root and the order of the checks inside one propagator, mem_propagation; the other propagators and their order are not drawn. It merges the letter-count refutation and the length loop into one chip, length abstractions, which the next slide tells.",
      "The witness step is drawn as a completion only; the dead-state test and regex_witness's cases (ground words with a non-unit token or more than 256 tokens) are named in the notes, not drawn. For (aa|b)* the only dead state is ∅.",
      "C++ excerpts appear as diff cards from the pull requests that added them, so their line numbers differ from the pin; the pinned permalinks are in the evidence sources."
    ],
    "beats": [
      {
        "assertion": "A derivative is the regex that remains after one letter: seq::derive builds it as a tree of tests on the next letter whose leaves are Brzozowski derivatives, and repeated derivatives of (aa|b)* close into a board of three states, two squares and a pit, that a word walks letter by letter. In the Lean proof assistant, derivatives and the nullable test are proved sound and complete.",
        "evidence": [
          "ev-derive",
          "ev-lean"
        ],
        "visual": "step 0: the board of (aa|b)*, computed in the browser, beside the if-then-else tree of its derivative and the Lean note; below them a bridge of three blank planks between two cliffs, over the ∅ pit"
      },
      {
        "assertion": "When the letters run out, the nullable test of the last derivative decides: a word is in the language exactly when what remains accepts the empty word.",
        "evidence": [
          "ev-scan"
        ],
        "visual": "step 1: aab crosses, each plank stamped with its derivative, and the gate opens on the nullable (aa|b)*; a table sets it beside aaa, which ends on a·(aa|b)*, not nullable, so the gate stays shut"
      },
      {
        "assertion": "An empty derivative refutes immediately: no word of the language continues the letters read so far, and the scan closes the search node with a conflict whose reason is the membership.",
        "evidence": [
          "ev-scan"
        ],
        "visual": "step 2: aba's second plank is a trapdoor stamped ∅ and the walker drops into the pit; a search-node card shows the membership as the reason of the conflict that closes the node"
      },
      {
        "assertion": "A variable halts the scan without a verdict: it stands for any word and offers no letter to take a derivative by. Under default settings a letter count runs at the root before the search opens a node; on each node the scan is one check in a fixed order, and witnesses run only as a completion, after the ordinary splits are exhausted.",
        "evidence": [
          "ev-scan",
          "ev-root-gate",
          "ev-mechanism"
        ],
        "visual": "step 3: YaY halts at the fog over its planks, beside the formula X = Y·a·Y ∧ X ∈ (aa|b)*; step 4: a flow: the root chip (letter count) with its conflict exit, no node opens, then a node frame of five chips (disequations, length abstractions, precheck, derivative scan, witnesses) with the scan lit and witnesses dashed as completion only"
      },
      {
        "assertion": "On X = Y·a·Y ∧ X ∈ (aa|b)* the walk halts at the variable, though nseq answers unsat with 0 search nodes under default settings, refuted by the letter count at the root; the slide hands that gap to the next one as a question: how can a letter count refute a word the walk cannot read?",
        "evidence": [
          "ev-outcome",
          "ev-root-gate"
        ],
        "visual": "step 5: the held frame: the walker at the fog, the two live squares ghost-labelled even a's read and odd a's read, the measured line and the refuting check with the run panel and the MEASURED strip, and the question in the panel"
      }
    ]
  },
  "concepts": [
    {
      "stars": 5,
      "name": "Code ↔ consequence split",
      "metaphor": "none",
      "mechanics": "The membership checks of a search node as code excerpts on the left; on the right, what each check does to a few words, revealed one check at a time.",
      "scores": {
        "intent": 2,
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
      "name": "Checkpoint lane",
      "metaphor": "security checkpoint",
      "mechanics": "A membership walks a lane of checkpoints (the membership checks in order); at the scanner its word is read letter by letter and a red light stops it.",
      "scores": {
        "intent": 2,
        "mapping": 2,
        "evidence": 2,
        "surprise": 2,
        "comprehension": 3,
        "originality": 2,
        "feasibility": 2
      },
      "visual": {
        "techniques": [
          "swimlane",
          "illustration"
        ],
        "composition": "single",
        "animation": "playhead",
        "scores": {
          "perception": 3,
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
      "name": "Derivative board",
      "metaphor": "derivative board",
      "mechanics": "Type a word: its letters become the planks of a rope bridge that a walker crosses while a marker steps through the derivatives of (aa|b)* on the board. Each plank is stamped with its derivative; an empty one is a trapdoor into the ∅ pit, a variable is fog where the walk halts, and the gate at the far end opens only on a nullable derivative. Next walks three words, the letter count at the root and the order of the checks, and one measured hand-off.",
      "rationale": "It wins on mechanism and memorability: typing a word takes real derivatives, each verdict is its own physical event (the gate opens, a trapdoor drops, fog halts the walk), and the board is the deck motif that monadic-decomposition, membership-splits and lean-regex-models reuse. After the first review the bridge replaced a plain tape of letters, which made every verdict look alike. The marble run was more surprising but shows one derivative at a time, not a scan; its switch tree survives as the small if-then-else tree of step 0. The checkpoint lane explained the order well but not the derivatives.",
      "scores": {
        "intent": 3,
        "mapping": 3,
        "evidence": 3,
        "surprise": 3,
        "comprehension": 3,
        "originality": 2,
        "feasibility": 3
      },
      "visual": {
        "techniques": [
          "custom:derivative-board",
          "custom:trapdoor-walk",
          "flow-diagram"
        ],
        "composition": "juxtaposed",
        "animation": "staged-transition",
        "scores": {
          "perception": 3,
          "accuracy": 3,
          "memorability": 3,
          "accessibility": 2,
          "originality": 3,
          "performance": 3
        }
      }
    },
    {
      "stars": 11,
      "name": "Marble run",
      "metaphor": "marble run",
      "mechanics": "Each character is a marble dropped into the if-then-else tree of seq::derive: switches test it against character classes and drop it into the bin of its derivative; a bin with no way out is the empty language.",
      "scores": {
        "intent": 2,
        "mapping": 2,
        "evidence": 2,
        "surprise": 3,
        "comprehension": 2,
        "originality": 3,
        "feasibility": 1
      },
      "visual": {
        "techniques": [
          "custom:marble-run",
          "illustration"
        ],
        "composition": "single",
        "animation": "outcome-loop",
        "scores": {
          "perception": 2,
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
    "world": "derivative board",
    "mapping": [
      {
        "source": "a regex state",
        "target": "a square of the board"
      },
      {
        "source": "the derivative by one letter",
        "target": "a marker move along an arrow, and the stamp on that letter's plank"
      },
      {
        "source": "a character class",
        "target": "an arrow label (a, b, other)"
      },
      {
        "source": "a nullable state",
        "target": "a double-ringed square; the gate at the end of the bridge opens on it"
      },
      {
        "source": "the empty language ∅",
        "target": "the hatched pit; a plank stamped ∅ is a trapdoor into it"
      },
      {
        "source": "a variable in the word",
        "target": "fog over the bridge where the walk halts"
      }
    ],
    "mechanics": [
      "interaction: the viewer types a word (or picks aab, aba, aaa, YaY) and the walker crosses the bridge plank by plank while the marker steps square by square",
      "animation: each hop stamps one derivative on its plank; a plank stamped ∅ opens as a two-leaf trapdoor into the pit below the ground line, fog stops the walk at a variable, and the gate opens or shuts at the end",
      "revelation: on Next, each word's explanation stays hidden until its walk settles (predict, then reveal)",
      "evidence: each claim's Show evidence opens the code excerpt or the recorded run behind it"
    ]
  },
  "layout": "Clickable explorer: a derivative board and a rope bridge of letter planks the viewer drives by typing a word, beside one panel per step",
  "interaction": "After the stepped story the viewer types any word of up to 10 letters, or picks aab, aba, aaa or YaY: the walker crosses the bridge plank by plank while the marker replays the scan on the board, capitals become variables under fog, Enter walks at once and Escape hands the keyboard back to the deck; each claim's Show evidence opens its code excerpt or recorded run.",
  "band": {
    "id": "regex-engine",
    "role": "Establisher of the regex-engine band: how one membership is scanned by derivatives and where that scan sits among the membership checks; its last frame hands length-abstraction the question how a letter count can refute a word the walk cannot read."
  },
  "reconsider": [
    "Reopen if the order of the checks in mem_propagation::propagate changes, or mem_propagation is registered with witness extraction on (witnesses would then run on every node, not only as a completion).",
    "Reopen if the scan stops deriving concrete letters in Brzozowski mode, or the default transition mode of seq::monadic changes.",
    "Reopen if a rerun of §4 changes the answer for X = Y·a·Y ∧ X ∈ (aa|b)*, drops :nseq-root-letter-count-refutations or reports a search node.",
    "Redraw the YaY step if the scan starts taking derivatives past a variable (the disabled block that strips trailing units through the reversed regex).",
    "Name the letter count at the root, but keep how it refutes the formula (the parity of the letter a) off this slide: length-abstraction opens with that and owns the letter-count and length internals."
  ],
  "visualization": {
    "takeaway": "Each letter of a word takes one derivative: an empty derivative refutes at once, nullability decides when the letters run out, and a variable halts the scan; a letter count at the root still refutes such a formula, which leaves the question how.",
    "audience": "Z3 contributors and SMT/string researchers who know regular expressions and Brzozowski derivatives, but not nseq's mem facet or the order of its membership checks.",
    "data": "A teaching model: the three derivative states of (aa|b)* and their transitions on a, b and any other letter, computed in the browser. Measured: 1 solver run (X = Y·a·Y ∧ X ∈ (aa|b)*, default settings) giving the answer, the root letter-count counter and the search-node count; one build of the snapshot's source, snapshot 2026-12-22.",
    "intent": [
      "flow"
    ],
    "patterns": [
      "journey",
      "contextualization"
    ],
    "inventory": "First slide of the regex-engine band. The facets band before it draws token tapes and trees (word-equations: tree-diagram, unit-chart and illustration in panels); this slide adds a custom derivative board and a trapdoor walk, juxtaposed with a flow diagram, and no tree-diagram. monadic-decomposition, membership-splits and lean-regex-models reuse the board as the deck motif."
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
      "delight": 3,
      "visual": 3,
      "originality": 2,
      "honesty": 3,
      "coherence": 3
    },
    "notes": "Self-review of the plan after the second rank review: each card is a headline and one visual, the walk strip has a ground line and a pit floor, step 4 draws the letter count at the root before the checks on each node, and the held frame names the refuting check without saying how it works; a fresh rank review follows.",
    "tests": {
      "removal": "PASS: without the board and the bridge the slide still states the scan but loses its lever: the viewer can no longer predict where a word stops and how, so both earn their place.",
      "substitution": "PASS: the board is specific to derivatives: its squares are the derivative states of (aa|b)*, its arrows the transitions by a, b and any other letter, and each plank's stamp is a computed derivative; another regex gives another board from the same code.",
      "causality": "PASS: the measured line is one answer and one node count for one formula, with the refuting check named from its own counter; the slide claims no cost or speed-up for it and poses how the count refutes the formula as a question for the next slide.",
      "diversity": "PASS: four concepts with four signatures (code-listing and table, juxtaposed; swimlane and illustration, single; derivative board, trapdoor walk and flow-diagram, juxtaposed; marble run and illustration, single); the selected one differs from word-equations' panels of tree-diagram, unit-chart and illustration.",
      "encoding": "PASS: one square per derivative state, a double ring exactly when nullable, a hatched pit for ∅, one arrow per transition labelled with its letter classes; one plank per letter, stamped with its derivative; the node count is a printed number, not a length or an area."
    }
  }
}
```
