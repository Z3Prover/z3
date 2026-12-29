---
name: cracktro-refresh-each-proof-step-yields-one-obligation-an-audit-found-none-invalid-and-leans-walk-proof-assumes-each-holds
description: Recompute the measured data on the cracktro "Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds" slide and update deck/feature-checked.js.
---

# Refresh plan: Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds (`#feature-checked`)

## Workflows mined

| Workflow file | Repo | Role in the slide's flow | Signal mined |
|---|---|---|---|
| none: no workflow is mined | `$REPO` | n/a | The certificate audit in the body of PR #12199 (Q2) and z3's proof of one public formula, t1, at the pin `3d30d3a1a` (Q1) |

## 1. Slide

- Module `doc/nseq-progress/deck/deck/feature-checked.js` (id `feature-checked`, CSS under `.fc`). Data strings,
  updated together:
  - Yard (Q2): `AUD` holds per commit `4`, `6`, `7` the count `2,858` `2,906` `1,817` (`obligations checked`),
    stack heights to scale (`MAX` = the largest count = 230 px), a stamp `0` `invalid`, and at each tower's foot
    `2` `8` `5` grey unstamped dots (`unknown at the check's time limit`; the first pile labelled `unknown`), key
    `1 dot = 1 obligation · towers to scale`; axis `PR #12199 · after commit`; note `core closures shrink proofs`;
    strip `MEASURED` + `" sample: the same 86 proofs after each commit · judge: Z3 5.4.1, old string solver ·
    snapshot 2026-12-22"`.
  - Step block (Q1): tab `rule seq-length-equality`, premise `b·a·X = X·a·b`, tag `tokenized from "ba"·X =
    X·"ab"`, fact `1+1+|X| = |X|+1+1`; checker box `builds premises ⇒ fact`; closure `"ba"·X = X·"ab" ∧ X ∈ a*
    ⇒ false`; keystone `PREMISES ⇒ FACT`.
  - Run panel `t1 · z3 proof=true smt.string_solver=nseq`: Q1's file, command, `unsat`, then the proof lines that
    define `@x100` and `@x192` (marked) and the lets they read (`@x73` among them), other lines elided with `…`.
  - Cards: PR #11966's diff of `check1_seq` (the side condition) and PR #12199's audit table (body lines 103-111);
    panels: `lean/README.md` lines 365-376 on the plate and 300-311 beside the inscription.
  - Arch (§3): plate `Lean's walk proof assumes` / `all premises hold` / `⇒ the fact holds` (`WalkInv.derive`'s
    hypothesis in words), plaque `refuted walk ⇒ valid conflict clause` over `under stated assumptions` at the same
    size (`Refuted.sound`); the What note carries pinned Lean permalinks.
  - `DESCRIBE`, `LABELS`, `notes` (`What:` Q1's step and closure, Q2's table, seq proof steps and commit 7; `Why:`
    limits).
- Slide text `doc/nseq-progress/deck/slides/feature-checked.md`: Captions, Steps and Reading repeat these values;
  the Reading's measured table holds Q2's three columns (caption: the audit, 86 proofs, the snapshot).

## 2. Window & snapshot

- Window: the audit reported in the body of PR #12199 (merged 2026-12-21): 86 proofs, after the PR's commits 4, 6
  and 7; and one tiny public formula, t1, on a build of the pin `3d30d3a1ac0d59f46dfb429952bd77d05049e925`.
  Snapshot: 2026-12-22. Q1 ran on 2026-12-25 on a build whose src/ and lean/ equal 3d30d3a1a's.
- Roll forward: re-run Q1 on a build of the new pin; replace Q2's table only when a PR body or a re-run reports a
  new audit (§7). Replace `3d30d3a1a` and `2026-12-22` in the strip, notes, Reading and `## Story` evidence.
- Data delivery: snapshot (a PR body's table and a run of a source build; no live query produces them).

## 3. Sources

- PR #12199's body: the **Certificate audit** item and its table (Q2) and the "Not in this PR" list (limits).
- `src/ast/proofs/proof_checker.cpp` at the pin: `check1_seq` (lines 154-175; the stage puts line 172's call in
  words, premises ⇒ fact) and `is_seq_closure` (29-34); PR #11966 added the side condition (diff card: lines
  164-173 at `1711fac2d`).
- `src/ast/seq_decl_plugin.cpp` at the pin: `seq_util::mk_proof` (738-745).
- `lean/Z3SeqProofs/NSeq/`: `Constraint.lean` (`WalkInv` 283-287, `WalkInv.derive` 303-312), `Search.lean`
  (`Sound`, `Refuted.sound` 186-202), `Soundness.lean` (`NContract` 373-397, `solve_valid` 456-472);
  `lean/README.md` 300-311, 365-376 and 377-382.

## 4. Queries

Q1. One proof step and the closure. Save as `t1-proof.smt2`:

```smt2
(set-option :produce-unsat-cores true)
(declare-const x String)
(assert (! (= (str.++ x "ab") (str.++ "ba" x)) :named eq))
(assert (! (str.in_re x (re.* (str.to_re "a"))) :named mem))
(check-sat)
(get-proof)
```

```sh
z3 proof=true smt.string_solver=nseq t1-proof.smt2
```

Baseline: `unsat`, then a proof whose steps read `((_ seq.proof <rule>) <premise proofs> <fact>)`:

- `@x100`, rule `seq-length-equality`, premise `@x73` (rule `seq-eq-add` over `seq-eq-tokenize`, which turns the
  hypothesis `(= ?x27 ?x25)` into `$x70`: `b·a·x = x·a·b` as `seq.unit` characters), fact
  `(= (+ (+ ?x92 1) ?x94) (+ (+ (+ 0 ?x94) 1) 1))`, `?x92 = (+ 0 1)`, `?x94 = (str.len x)`.
- `@x192`, rule `seq-search` (the root's closure), fact `(=> (and (= ?x27 ?x25) $x40) false)`, with
  `?x27 = (str.++ "ba" x)`, `?x25 = (str.++ x "ab")` and `$x40` the membership.

Q2. The audit:

```sh
gh pr view 12199 -R Z3Prover/z3 --json body --jq .body
```

Baseline, the **Certificate audit** item: 86 proofs (every fourth of the 341 proofs that commit 4 changes), each
step checked as an SMT obligation by pip z3-solver 5.4.1 with the old string solver:

| Row | commit 4 | commit 6 | commit 7 | On the slide |
|---|---|---|---|---|
| seq proof steps | 26,695 | 15,412 | 6,137 | notes, audit card |
| obligations checked | 2,858 | 2,906 | 1,817 | yard counts, stack heights |
| invalid | 0 | 0 | 0 | stamps |
| unknown at the check's time limit | 2 | 8 | 5 | grey dots, keyed |

## 5. Update steps

1. Run Q1 on a build of the new pin, and Q2.
2. If `check1_seq`, `mk_proof`, `WalkInv.derive`, `Refuted.sound`, `solve_valid` or `NContract` changed, or Q2
   reports another audit, re-plan first (`reconsider` in `## Story`).
3. Otherwise update §1's strings: Q1's step and closure (step block, run panel), Q2's table (yard: `AUD`, `MAX`,
   strip, audit card), the notes and the Reading.
4. Regenerate a diff card whose source lines moved; move the notes' Lean permalinks and both README panels
   (`first`, `lines`, `href`) to the new pin.
5. Update `## Story`: evidence values, windows, snapshots and a new `intent.evolution` entry.

## 6. Validation

- `node --check doc/nseq-progress/deck/deck/feature-checked.js`
- `node <skill-dir>/refresh/evidence.mjs check`: the run panel, both cards and both README panels match their
  sources.
- `node <skill-dir>/story/check.mjs <this plan>`
- `node <skill-dir>/card/finish.mjs feature-checked --story <this plan>`, then check both themes' final frames.
- No Lean figure is derived: the plate states `WalkInv.derive`'s hypothesis in words (all premises hold ⇒ the fact
  holds), and its README panel quotes `lean/README.md` verbatim.

## 7. Pitfalls

- Never sum the three columns or turn them into shares: each audits the same 86 proofs after a later commit.
- Obligations checked are fewer than seq proof steps, and the body does not say how steps map to obligations.
- The audit is reported, not re-run here, and its judge is another Z3; an outside checker changes the caveat.
- The PR does not publish the audit's time limit (its 20 s limit is the benchmark runs'): never write one. Draw
  each unknown as one grey unstamped dot, keyed, never as a brick (one brick is about 100 obligations), a crack or a
  failure; the audit tests the keystone, it does not rest on it.
- Let names (`@x100`, `?x92`) may change between builds: find the step by rule and fact. The stage drops the
  proof's zeros, writes x as X, keeps the proof's orientation (the solver swaps the asserted sides) and both forms:
  the tokenized premise and the closure's `"ba"·X = X·"ab"`.
## Story

```json story
{
  "id": "feature-checked",
  "workflows": ["seq-proof-checker", "lean-nseq-model"],
  "status": "measured",
  "intent": {
    "source": "prompt",
    "provenance": [
      "Deck request: an interactive Cracktro slide deck that explains the nseq architecture; this slide closes its Features band",
      "The band question, what is nseq, and what can it do?, and this slide's incoming question: can anyone check those refutations?",
      "Code at the deck pin 3d30d3a1ac0d59f46dfb429952bd77d05049e925: src/ast/proofs/proof_checker.cpp (check1_seq, is_seq_closure) and src/ast/seq_decl_plugin.cpp (seq_util::mk_proof)",
      "The Lean model at the pin: lean/Z3SeqProofs/NSeq/Constraint.lean (WalkInv, WalkInv.derive), Search.lean (Sound, Refuted.sound), Soundness.lean (solve_valid) and lean/README.md",
      "The certificate audit in the body of PR #12199, merged 2026-12-21 (§4 Queries of this plan, Q2)",
      "z3's proof of the opening formula t1, for the drawn step and closure (§4 Queries of this plan, Q1)"
    ],
    "problem": "A string solver's unsat answer is only as trustworthy as its rules, and nseq has close to two hundred proof-rule labels; Z3 contributors and SMT researchers need to know whether anything outside the search itself checks its refutations.",
    "outcome": "The audience leaves knowing that each proof step owes one checkable obligation, premises imply fact, that an audit of 86 proofs found none invalid, and that the Lean model's walk proof takes that same obligation as its hypothesis, with its limits named.",
    "mechanism": "With proofs on, nseq records each step as a seq.proof term: rule name as the parameter, the proofs of its premises as arguments, its fact last. proof_checker::check1_seq turns a step into one side condition, the conjunction of the premises' facts implying the fact; a closure (seq-search, seq-split) must state assumptions ⇒ false on its own. In Lean, WalkInv.derive keeps the walk invariant under exactly that hypothesis, Refuted.sound shows a refuted node violates every invariant the rules preserve, and solve_valid concludes the conflict clause is valid under stated assumptions.",
    "beneficiaries": "Z3 contributors who change nseq's rules and want a per-step check; SMT and proof-checking researchers judging what nseq's proofs and its Lean model guarantee; viewers of the later proofs and Lean bands, which zoom into the audit, the proof DAG and the walk invariant.",
    "success": [
      "A viewer can state the obligation a proof step owes: its premises imply its fact, and a closure's assumptions imply false on their own.",
      "A viewer can read the audit's three columns: obligations checked, none invalid, a few unknown at the check's time limit, and knows it is a sample of the same 86 proofs judged by another Z3.",
      "A viewer recognises the hypothesis of Lean's walk proof as the checker's side condition and can say what the walk proof concludes and under which limits."
    ],
    "questions": [
      "Can anyone check those refutations?",
      "What does a proof checker need from each nseq proof step?",
      "Has anyone judged those obligations, and with what result?",
      "What does the Lean model prove about the walk, and how does it relate to the checker?"
    ],
    "evolution": [
      {
        "when": "2026-12-25",
        "change": "Built the Release slide of the Features band as a code ↔ consequence split: three registers (the checker's C++, one step of t1's proof, Lean's hypothesis) ring the same three parts, and two plates answer with the audit of PR #12199 and the proved walk."
      },
      {
        "when": "2026-12-28",
        "change": "Review round 2 (79, capped by memorability 1, text-heavy): redrawn as a keystone arch. The obligation PREMISES ⇒ FACT is the keystone; a yard of stacks to scale, stamped 0 invalid with grey unstamped blocks for the unknowns, is the audit (same 86 proofs, header PR #12199 · after commit, commit 7's core closures in the notes); the arch of Lean's walk proof rises around it with hrule on a plate. Heading reworded so that the hypothesis is the obligation, plan renamed, about 160 words at the last step."
      },
      {
        "when": "2026-12-28",
        "change": "Review round 3 (86.4): one tower brick stands for about 100 obligations, so the unknowns became grey dots, one per obligation, with the key 1 dot = 1 obligation · towers to scale. Under stated assumptions moved onto the plaque's main lines at full size. The Lean captions now state the invariant's condition (an assignment that makes the literals true) and the two steps from a refuted walk to a valid clause."
      },
      {
        "when": "2026-12-29",
        "change": "Integrated review (86.4; thesis 2): heading reworded to Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds; plan renamed. The stage shows no source: the checker row is a box, builds premises ⇒ fact, the plate says in words what the walk proof assumes, all premises hold ⇒ the fact holds, and both file links are gone. Two lean/README.md panels quote what solve_valid assumes (on the plate) and the walk invariant with its lifting to solve_valid (beside the inscription). NContract joins solve_valid's assumptions in the notes and limits. The unknown piles lie at their towers' feet, the first labelled unknown as well. At the last step the step rows recede to secondary weight (muted ink, quiet borders), so the arch and the inscription keep the accent."
      }
    ]
  },
  "evidence": [
    {
      "id": "fc-step",
      "level": "mechanism",
      "claim": "With proofs on, nseq builds each proof step with seq_util::mk_proof: the rule name is the step's parameter, the proofs of its premises are its arguments and its fact comes last.",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq_decl_plugin.cpp?plain=1#L738-L745 (seq_util::mk_proof)"
    },
    {
      "id": "fc-check1",
      "level": "mechanism",
      "claim": "proof_checker::check1_seq turns a seq.proof step into one side condition, the conjunction of its premises' facts implying its fact. It reads the rule name only through is_seq_closure, to spot a closure (rule seq-search or seq-split): a closure's fact must have the form assumptions ⇒ false and is pushed alone as its side condition, since a closure discharges local hypotheses.",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/proofs/proof_checker.cpp?plain=1#L154-L175 (check1_seq; the diff card marks L172, and the stage says it in words) and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/proofs/proof_checker.cpp?plain=1#L29-L34 (is_seq_closure)"
    },
    {
      "id": "fc-example",
      "level": "activity",
      "claim": "In z3's proof of t1, x·\"ab\" = \"ba\"·x (eq) with x ∈ a* (mem), step @x100 (rule seq-length-equality) reads the proof @x73 of b·a·x = x·a·b, the solver's tokenized form of the equation, and concludes ((0+1)+1)+|x| = ((0+|x|)+1)+1; the root's closure @x192 (rule seq-search) has the fact (\"ba\"·x = x·\"ab\" ∧ x ∈ a*) ⇒ false.",
      "value": "unsat; @x100 = ((_ seq.proof seq-length-equality) @x73 (= (+ (+ ?x92 1) ?x94) (+ (+ (+ 0 ?x94) 1) 1))) with ?x92 = (+ 0 1) and ?x94 = (str.len x); @x192 = ((_ seq.proof seq-search) … (=> (and (= ?x27 ?x25) $x40) false))",
      "source": "§4 Queries of this plan (Q1: t1-proof.smt2 with z3 proof=true smt.string_solver=nseq), run on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a)",
      "window": "one tiny public formula, build of 3d30d3a1a",
      "snapshot": "2026-12-22",
      "uncertainty": "One proof of one tiny formula; the let names (@x100, ?x92) may differ on another build. The slide drops the proof's zeros, writes x as X and keeps the proof's orientation of the equation (the solver swaps the sides of x·\"ab\" = \"ba\"·x)."
    },
    {
      "id": "fc-audit",
      "level": "outcome",
      "claim": "A certificate audit reported in the body of PR #12199 checked the seq proof steps of 86 proofs (every fourth of the 341 proofs that the PR's commit 4 changes) as SMT obligations with pip z3-solver 5.4.1 and its old string solver: after each of commits 4, 6 and 7 no obligation was invalid, and a few were unknown at the check's time limit.",
      "value": "0 invalid of 2,858 / 2,906 / 1,817 obligations checked (after commits 4 / 6 / 7); unknown at the check's time limit 2 / 8 / 5; 86 proofs",
      "source": "gh pr view 12199 -R Z3Prover/z3 --json body --jq .body: the Certificate audit item and its table (§4 Queries of this plan, Q2)",
      "window": "audit reported in the body of PR #12199 (merged 2026-12-21): 86 proofs, after commits 4, 6 and 7 of the PR",
      "snapshot": "2026-12-22",
      "uncertainty": "Reported in the PR body and not re-run here; a sample, not every proof, judged by another Z3. Commit 7 is the PR's last commit (f0ebaab76); between it and 3d30d3a1a nseq changes only in model construction (#12139). The obligations checked are fewer than the seq proof steps (26,695 / 15,412 / 6,137), and the body does not say how steps map to obligations. The proof terms leave out split exhaustiveness, rule parameters and skolem definitions (the body's Not in this PR list)."
    },
    {
      "id": "fc-walkinv",
      "level": "mechanism",
      "claim": "In the Lean model, WalkInv says every fact whose dependency lies in D, a list of literals that ⊆ reads as a set, holds under the valuation; WalkInv.derive (O1) adds a fact concluded from premises of the node, with a dependency that contains theirs, and keeps the invariant under the hypothesis hrule : (∀ p ∈ ps, p.cstr.Holds T V) → c.Holds T V, the counterpart of the checker's side condition.",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Constraint.lean?plain=1#L283-L287 (WalkInv) and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Constraint.lean?plain=1#L303-L312 (WalkInv.derive)"
    },
    {
      "id": "fc-sound",
      "level": "mechanism",
      "claim": "Refuted.sound proves that a refuted node violates every invariant the rules preserve (Sound: a step keeps it, a split keeps it in some branch, a conflict whose leaves lie in D excludes it). solve_valid concludes that when solve reports unsat, starting with an empty cache at a root whose facts and log entries are entailed, no valuation satisfies its dependency, so the conflict clause is valid, provided the skolem table is well-ordered, the dependency's literals read no skolem, and the engine meets its contract NContract (its steps, splits and conflicts are rules of the node invariant, a lookup returns a hit, and every entry it caches covers the node it is taken at and is refuted relative to that node's log).",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Search.lean?plain=1#L186-L202 (Sound, Refuted.sound), https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Soundness.lean?plain=1#L456-L472 (solve_valid), https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Soundness.lean?plain=1#L373-L397 (NContract), https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L365-L376 (what solve_valid assumes) and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L300-L311 (the walk invariant and the lifting to solve_valid)"
    },
    {
      "id": "fc-coverage",
      "level": "context",
      "claim": "The Lean library models nseq's search, not its C++ code: it names only a minority of nseq's proof-rule labels, and naming a rule is not modelling it; powers, which the walk of t1 uses, are not modelled yet, so the slide draws no walk of t1.",
      "source": "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382 (the engine model's assumptions and what is not modelled yet), and the rule names that python scripts/check_lean_cpp_refs.py -v lists at 3d30d3a1ac0d59f46dfb429952bd77d05049e925, a minority of the proof-rule labels in the nseq sources (counted on the slide lean-walk-invariant)"
    }
  ],
  "narrative": {
    "patterns": ["transformation", "discovery"],
    "thesis": "Each proof step yields one obligation, its premises imply its fact; an audit of 86 proofs found none invalid, and Lean's walk proof assumes each such obligation holds.",
    "structure": "recognition",
    "techniques": ["juxtaposition", "specificity", "callback"],
    "limits": [
      "The audit is a sample of 86 proofs, reported with the PR and not re-run here, and its judge is another Z3 (z3-solver 5.4.1 with its old string solver); no checker outside Z3 reads nseq proofs yet.",
      "Proof terms leave out split exhaustiveness, rule parameters and skolem definitions, so a valid obligation per step does not make a whole proof checked.",
      "solve_valid holds under stated assumptions (an empty cache at the start, a root whose facts and log entries are entailed, a well-ordered skolem table, dependency literals that read no skolem, the engine's contract NContract), and the Lean model names only a minority of the rule labels: it is a model of the search, not the C++ code."
    ],
    "beats": [
      {
        "assertion": "With proofs on, a proof step records its rule, the proofs of its premises and the one fact it concludes.",
        "visual": "One step of the opening formula's proof, top left: the tab rule seq-length-equality, the premise b·a·X = X·a·b, tagged tokenized from \"ba\"·X = X·\"ab\", and the fact 1+1+|X| = |X|+1+1. Below, a dashed yard asks: each step checked? On the right, the dashed outline of an arch asks: the whole walk proved?",
        "evidence": ["fc-step", "fc-example"]
      },
      {
        "assertion": "The proof checker turns each step into one side condition, premises ⇒ fact, and reads the rule name only to spot a closure, whose assumptions must imply false on their own.",
        "visual": "The checker's box, builds premises ⇒ fact, appears; ⇒ replaces concludes, the rule tab dims (used only to spot closures) and the closure \"ba\"·X = X·\"ab\" ∧ X ∈ a* ⇒ false must hold alone. An arrow drops the keystone PREMISES ⇒ FACT into the crown of the dashed arch.",
        "evidence": ["fc-check1", "fc-example"]
      },
      {
        "assertion": "An audit judged the side conditions of the same 86 nseq proofs after each of three commits, with an older Z3 release and its old string solver: none was invalid, and a few stayed unknown at the check's time limit.",
        "visual": "The yard fills: after commits 4, 6 and 7, stacks of tested keystones drawn to scale hold 2,858, 2,906 and 1,817 obligations checked, each stamped 0 invalid; at each tower's foot lie 2, 8 and 5 grey unstamped dots, unknown at the check's time limit (the first pile labelled unknown), keyed 1 dot = 1 obligation · towers to scale; core closures shrink proofs; the MEASURED strip names the sample, the judge and the snapshot.",
        "evidence": ["fc-audit"]
      },
      {
        "assertion": "In Lean, the walk invariant says that under any assignment that makes a set of literals true, every fact whose dependency lies in that set holds, and a derived fact keeps it under a hypothesis that is the checker's side condition.",
        "visual": "The arch of Lean's walk proof rises around the keystone, voussoirs settling from the springing to the crown; a plate hanging from the keystone says what the proof assumes, all premises hold ⇒ the fact holds, and its lean/README.md panel quotes what solve_valid assumes.",
        "evidence": ["fc-walkinv", "fc-sound"]
      },
      {
        "assertion": "An assignment that made every literal in the root's dependency true would keep the invariant down one branch of a refuted walk to a conflict, whose facts cannot all hold; so no assignment does, and the conflict clause of an unsat answer is valid, under stated assumptions and for a model that names only a minority of the rule labels.",
        "visual": "An inscription settles on top of the arch in two full-size lines, refuted walk ⇒ valid conflict clause and under stated assumptions; a small line notes that the model names a minority of the rule labels; a lean/README.md panel beside the inscription quotes the walk invariant and solve_valid; the step rows on the left recede to muted ink and quiet borders, leaving the accent to the arch; the cue to the next slide appears under the arch.",
        "evidence": ["fc-sound", "fc-coverage"]
      }
    ]
  },
  "concepts": [
    {
      "stars": 5,
      "name": "Two code cards",
      "metaphor": "none",
      "mechanics": "The C++ check and the Lean lemma side by side as two code cards, with the audit as a footnote.",
      "scores": { "intent": 2, "mapping": 2, "evidence": 3, "surprise": 0, "comprehension": 2, "originality": 0, "feasibility": 3 },
      "visual": {
        "techniques": ["code-listing"],
        "composition": "juxtaposed",
        "animation": "none",
        "scores": { "perception": 2, "accuracy": 3, "memorability": 0, "accessibility": 3, "originality": 0, "performance": 3 }
      }
    },
    {
      "stars": 7,
      "name": "Lantern walk",
      "metaphor": "a lantern carried down a search tree",
      "mechanics": "A lantern (the invariant) is carried from the root; each derived fact must keep it lit, and a refuted leaf blows it out.",
      "scores": { "intent": 2, "mapping": 2, "evidence": 2, "surprise": 2, "comprehension": 2, "originality": 2, "feasibility": 2 },
      "visual": {
        "techniques": ["tree-diagram", "custom:lantern-walk"],
        "composition": "single",
        "animation": "playhead",
        "scores": { "perception": 2, "accuracy": 2, "memorability": 2, "accessibility": 2, "originality": 2, "performance": 2 }
      }
    },
    {
      "stars": 7,
      "selected": true,
      "name": "Keystone arch",
      "metaphor": "a keystone arch beside a yard of tested keystones",
      "mechanics": "The obligation PREMISES ⇒ FACT is the keystone. It drops into the crown of a dashed arch; a yard of tested keystones, stacks to scale stamped 0 invalid with grey unstamped dots at each tower's foot, one per unknown obligation and keyed, is the audit; the arch of Lean's walk proof rises around the keystone, the obligation it assumes, and carries the inscription refuted walk ⇒ valid conflict clause, under stated assumptions.",
      "rationale": "An arch cannot stand without its keystone, and the walk proof cannot conclude without its hypothesis: the image says that the hypothesis is the obligation. The audit is a test yard, not part of the arch, because it tests the obligation on a sample and does not rest on it; unknowns are unstamped, not cracked. One silhouette carries the band's guarantee, and its counts are drawn to scale.",
      "scores": { "intent": 3, "mapping": 3, "evidence": 3, "surprise": 2, "comprehension": 3, "originality": 3, "feasibility": 3 },
      "visual": {
        "techniques": ["custom:keystone", "illustration", "bar-chart", "unit-chart", "big-number"],
        "composition": "juxtaposed",
        "animation": "staged-transition",
        "scores": { "perception": 3, "accuracy": 3, "memorability": 3, "accessibility": 3, "originality": 3, "performance": 3 }
      }
    },
    {
      "stars": 9,
      "name": "Rosetta stone: one obligation, three scripts",
      "metaphor": "Rosetta stone",
      "mechanics": "Three registers write one obligation in three scripts (the checker's C++, a recorded step, Lean's hypothesis); rings mark premises, implies and fact in each, and arrows lead to its two consequences, an audit and a proved walk.",
      "rationale": "The same three rings in three scripts make the slide's claim visible: the Lean hypothesis is the checker's side condition. The audit stays an exact table, the code stays verbatim, and the walk is shown only as far as the theorem goes.",
      "scores": { "intent": 3, "mapping": 3, "evidence": 3, "surprise": 2, "comprehension": 2, "originality": 2, "feasibility": 3 },
      "visual": {
        "techniques": ["code-listing", "table", "big-number", "tree-diagram"],
        "composition": "juxtaposed",
        "animation": "staged-transition",
        "scores": { "perception": 2, "accuracy": 3, "memorability": 1, "accessibility": 3, "originality": 2, "performance": 3 }
      }
    },
    {
      "stars": 11,
      "name": "Receipt storm",
      "metaphor": "a till printing receipts",
      "mechanics": "Every proof step prints a receipt (premises, fact); receipts fly into an auditor's tray stamped valid, and thousands pile up into the audit's counts.",
      "scores": { "intent": 2, "mapping": 1, "evidence": 1, "surprise": 3, "comprehension": 2, "originality": 3, "feasibility": 1 },
      "visual": {
        "techniques": ["unit-chart", "custom:receipt-storm"],
        "composition": "single",
        "animation": "outcome-loop",
        "scores": { "perception": 2, "accuracy": 1, "memorability": 3, "accessibility": 1, "originality": 3, "performance": 1 }
      }
    }
  ],
  "metaphor": {
    "world": "a keystone arch beside a yard of tested keystones",
    "mapping": [
      { "source": "the keystone, the one wedge the arch cannot stand without", "target": "the obligation each proof step owes: its premises imply its fact (check1_seq's mk_implies)" },
      { "source": "a yard where cut keystones are tested before use", "target": "the certificate audit: each step's obligation in the same 86 proofs, after commits 4, 6 and 7, judged by Z3 5.4.1" },
      { "source": "stacks of tested keystones and the inspector's stamp", "target": "obligations checked, drawn to scale, and 0 invalid each time" },
      { "source": "grey dots left unstamped, one per obligation", "target": "obligations left unknown at the check's time limit: undecided, not failed" },
      { "source": "the arch rising around its keystone", "target": "Lean's walk proof, which assumes that obligation holds" },
      { "source": "the inscription over the arch", "target": "its conclusion: refuted walk ⇒ valid conflict clause, under stated assumptions" }
    ],
    "mechanics": [
      "composition: the proof step and the checker top left, the audit yard below them, the arch on the right with the keystone at its crown, one arrow from the checker's box to the keystone",
      "revelation: the yard and the arch start as dashed outlines with a question each and fill in their steps",
      "transition: the keystone drops into the outline, stacks rise to scale and stamps thump on, voussoirs settle from the springing to the crown, the inscription settles on top",
      "typography: formulas in the monospace face, labels in small capitals, counts in the display face"
    ]
  },
  "layout": "Physical metaphor on canvas: step and checker, audit yard ↔ keystone arch",
  "interaction": "Stepping drops the keystone (step 1), fills the yard (2), raises the arch (3) and settles the inscription (4); stepping back restores the dashed outlines and questions. Show evidence opens t1's recorded proof from the step's fact, check1_seq's diff from the checker's box (from step 1), the PR body's audit table from the MEASURED strip (from step 2), lean/README.md on what solve_valid assumes from the plate (from step 3) and lean/README.md on the walk invariant and solve_valid beside the inscription (from step 4).",
  "band": {
    "id": "features",
    "role": "Release: answers the incoming question, can anyone check those refutations?, with checked steps and a proved walk, closes the band's list of features and hands over to the setting"
  },
  "reconsider": [
    "Reopen if check1_seq stops reducing a step to one side condition (premises ⇒ fact) or reads the rule name for more than spotting closures.",
    "Reopen if a new certificate audit replaces the one in PR #12199, or if a checker outside Z3 starts reading nseq proofs (the caveat then changes).",
    "Reopen if WalkInv.derive's hypothesis, Refuted.sound, solve_valid or NContract changes, or if the Lean model covers powers (the walk of t1 could then be drawn)."
  ],
  "visualization": {
    "takeaway": "Each proof step yields one obligation, premises imply fact; an audit found none invalid, and Lean's walk proof assumes each holds.",
    "audience": "Z3 contributors and SMT researchers who have just seen refutations become conflict clauses; they know proofs and SMT obligations, not nseq's proof format or its Lean model.",
    "data": "One audit table from the PR body, three columns (the same 86 proofs after commits 4, 6 and 7) by three rows (obligations checked 2,858 / 2,906 / 1,817; invalid 0 / 0 / 0; unknown at the check's time limit 2 / 8 / 5), snapshot 2026-12-22; check1_seq's diff card, two lean/README.md excerpts in panels and one recorded proof step.",
    "intent": ["flow", "comparison"],
    "patterns": ["reveal", "transformation"],
    "inventory": "Band neighbours: what-is-nseq is a router fan-out, feature-one-tree a graph explorer, feature-regex-engine a trace across panels, feature-sound-conflicts a transform pipeline with a refutation tree; this slide is the band's illustration, a keystone arch beside a yard of stacks drawn to scale, and draws no tree. The proofs and Lean bands go deeper (proof-audit has the audit's full table, lean-walk-invariant the walk proof); this slide keeps to one step, three counts and one theorem."
  },
  "review": {
    "stage": "plan",
    "reviewer": "self",
    "scores": { "intent": 3, "mechanism": 3, "grounding": 3, "significance": 2, "metaphor": 2, "delight": 2, "visual": 2, "originality": 2, "honesty": 3, "coherence": 3 },
    "tests": {
      "removal": "Without the arch the audit is the only assurance and it is a sample; without the yard the theorem has no contact with real proofs; without the step the keystone stands for nothing concrete. Each part carries one beat.",
      "substitution": "The keystone is check1_seq's actual mk_implies(antecedent, fact) and WalkInv.derive's actual hypothesis hrule; another theory's checker or another invariant would not put the same one obligation at the crown.",
      "causality": "No causal overreach: the slide says the same obligation is checked per step and is the hypothesis in Lean, the audit found none invalid in a sample, and the theorem holds under stated assumptions for a model that names a minority of the rule labels; the audit is drawn as a yard that tests keystones, not as part of the arch, and the slide never says nseq is proved correct.",
      "diversity": "The band's other slides use a router fan-out, a graph explorer, a trace across panels and a transform pipeline; this one alone is an illustration, a keystone arch beside a yard of stacks.",
      "encoding": "Stack heights are to scale from one baseline (2,906 = 230 px) with the exact counts above them, the stamps give 0 invalid, and each unknown is one grey dot, a unit about 100 times smaller than a tower brick, which the key states (1 dot = 1 obligation · towers to scale); nothing is summed or turned into a share."
    }
  }
}
```
