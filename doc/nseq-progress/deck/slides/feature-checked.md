### Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds {#feature-checked}

#### Summary

With proofs on, every step of nseq's search records its rule, the proofs of its premises and the one fact it concludes, and Z3's proof checker turns the step into one obligation: the premises imply the fact. The checker reads the rule name only to spot a closure, whose assumptions must contradict each other on their own. A certificate audit reported with PR #12199 handed those obligations, from the same sample of proofs after each of three commits, to an older Z3 release with its old string solver: none was invalid, and a few stayed undecided at the check's time limit. In the Lean model of the search, the same obligation is the hypothesis under which a derived fact keeps the walk invariant, so a refuted walk yields a valid conflict clause, under stated assumptions. The audit is a sample, the model names only a minority of the rule labels, and no checker outside Z3 reads nseq proofs yet.

#### Keywords

proofs, proof step, rule, premises, fact, side condition, obligation, proof checker, closure, tokenized, seq-eq-tokenize, keystone, arch, certificate audit, same 86 proofs, core closures, invalid, unknown, unit dots, time limit, z3-solver 5.4.1, Lean, hypothesis, hrule, walk invariant, assignment, WalkInv.derive, Refuted.sound, solve_valid, NContract, conflict clause, valid, show evidence

#### Captions

- Can anyone check those refutations?
- Only if the search writes its reasoning down. With proofs on, every step records the rule it applied, the proofs of the premises it read, and the one fact it concluded.
- Does a checker then have to understand every rule?
- No. The checker asks the rule name one thing, closure or not, and keeps one side condition: the premises imply the fact. A closure's assumptions must contradict each other on their own.
- And has anyone actually judged those side conditions?
- An audit reported with a recent pull request did: the same 86 proofs after each of three commits, every step handed to an older Z3 release with its old string solver. None was invalid; a few stayed undecided at the check's time limit.
- A sample is reassuring. What about the whole walk?
- That is Lean's job. Its walk invariant: under any assignment that makes a chosen set of literals true, every fact resting only on them holds, and deriving a fact keeps it when the premises imply the fact: the same obligation, taken as the proof's hypothesis.
- So does an unsat answer come with a guarantee?
- Under stated assumptions, yes. Take the literals in the root's dependency: an assignment that made them all true would keep the invariant down one branch to a conflict, whose facts cannot all hold. So no assignment does, and the clause negating them is valid. The Lean model covers only some rules. Next: where nseq comes from.

#### Steps

- The proof checker turns the step into one side condition, premises ⇒ fact. The rule tab dims: the checker reads a rule's name only to spot a closure, whose fact, "ba"·X = X·"ab" ∧ X ∈ a* ⇒ false, must hold alone. An arrow sets that obligation as the keystone of the dashed arch: PREMISES ⇒ FACT.
- A yard of tested keystones: the audit reported with PR #12199 checked the same 86 proofs after commits 4, 6 and 7. Stacks drawn to scale hold 2,858, 2,906 and 1,817 obligations checked, each stamped 0 invalid; at each tower's foot lie 2, 8 and 5 grey, unstamped dots, one per obligation unknown at the check's time limit, as the key says: 1 dot = 1 obligation, towers to scale; the first pile is labelled unknown. Commit 7's core closures shrink the proofs. Measured on a sample, judged by Z3 5.4.1 with its old string solver.
- The arch of Lean's walk proof rises around the keystone, and a plate hanging from the keystone says what the proof assumes: all premises hold ⇒ the fact holds.
- An inscription settles on the keystone in two lines: refuted walk ⇒ valid conflict clause, under stated assumptions. A smaller line adds that the model names a minority of the rule labels, and the step rows recede to muted ink. Next: where nseq comes from.

#### Reading

[
  {"type": "text", "text": "One proof step at the top left, an audit yard below it and an arch on the right. The step comes from Z3's proof of the opening formula, X·\"ab\" = \"ba\"·X ∧ X ∈ a*: a tab with its rule, seq-length-equality; its premise b·a·X = X·a·b, tagged as tokenized from \"ba\"·X = X·\"ab\" (the solver's swapped form of the equation); and the fact it concludes, 1 + 1 + |X| = |X| + 1 + 1, drawn without the proof's zeros. Below it, the proof checker builds one obligation from the step, premises ⇒ fact; the rule name is read only to spot a closure, such as \"ba\"·X = X·\"ab\" ∧ X ∈ a* ⇒ false, which must hold alone. An arrow leads from the checker's box to the keystone at the crown of the arch, labelled PREMISES ⇒ FACT. The yard holds three stacks of tested keystones, one for each commit of PR #12199 after which the audit ran, with heights to scale, each stamped 0 invalid, and at each tower's foot a pile of grey, unstamped dots, one per obligation left unknown at the check's time limit, the first labelled unknown; a key reads 1 dot = 1 obligation · towers to scale. The arch of Lean's walk proof rises around the keystone: a plate hanging from the keystone says what the proof assumes, all premises hold ⇒ the fact holds, and the inscription on top reads, in two full-size lines, refuted walk ⇒ valid conflict clause, under stated assumptions. Two evidence buttons quote lean/README.md: on the plate, what solve_valid assumes; beside the inscription, the walk invariant and its lifting to solve_valid."},
  {"type": "table", "caption": "What each step shows", "columns": ["Step", "Left", "Right"], "rows": [["0", "One proof step: rule name, premise (tokenized from the equation) and fact; a dashed yard asks: each step checked?", "The dashed outline of an arch asks: the whole walk proved?"], ["1", "The checker's box, builds premises ⇒ fact; ⇒ replaces concludes; the rule name dims, since the checker reads it only to spot a closure; the closure appears, which must hold alone", "The keystone PREMISES ⇒ FACT drops into the crown, reached by an arrow from the checker's box"], ["2", "The audit yard: after commits 4, 6 and 7, stacks drawn to scale hold 2,858, 2,906 and 1,817 obligations checked, each stamped 0 invalid, with 2, 8 and 5 grey dots unknown at the check's time limit at their feet (the first pile labelled unknown), keyed 1 dot = 1 obligation · towers to scale; the MEASURED strip names the sample, the judge and the snapshot", "unchanged"], ["3", "unchanged", "The arch of Lean's walk proof rises around the keystone; a plate says what the proof assumes: all premises hold ⇒ the fact holds; its evidence button quotes lean/README.md on what solve_valid assumes"], ["4", "The step rows recede to secondary weight: muted ink and quiet borders", "The inscription, two full-size lines: refuted walk ⇒ valid conflict clause, under stated assumptions; a small line: the model names a minority of the rule labels; an evidence button beside it quotes lean/README.md on the walk invariant and solve_valid; next: where nseq comes from"]]},
  {"type": "table", "caption": "Measured: certificate audit reported in PR #12199 (merged 2026-12-21), the same 86 proofs after each commit, snapshot 2026-12-22", "columns": ["PR #12199 · after commit", "Obligations checked", "Invalid", "Unknown at the check's time limit"], "rows": [["4", "2,858", "0", "2"], ["6", "2,906", "0", "8"], ["7", "1,817", "0", "5"]]},
  {"type": "text", "text": "Each proof step owes one obligation, the premises imply the fact, and the same obligation, read in Lean, is the hypothesis under which a derived fact keeps the walk invariant: under an assignment that makes a set of literals true, every fact resting only on them holds. An assignment that made every literal in the root's dependency true would keep that invariant down one branch of the refuted walk to a conflict, whose facts cannot all hold; so no assignment does, and the conflict clause that negates those literals is valid. The audit checked the same sample after each commit. Commit 7's core closures close a refuted node over the leaves of its conflict dependency instead of its full state, so its proofs are smaller (6,137 seq proof steps instead of 15,412) and fewer obligations are left to check. Unknown means undecided at the check's time limit, not a failure, and the PR does not publish that limit. Limits: the audit is a sample (every fourth of the 341 proofs that the PR's commit 4 changes), reported with the PR and not re-run here, and judged by another Z3; the PR leaves split exhaustiveness, rule parameters and skolem definitions out of the proof terms, and no checker outside Z3 reads nseq proofs yet. The Lean theorem assumes an empty cache at the start, a root whose facts and log entries are entailed, a well-ordered skolem table, dependency literals that read no skolem and the engine's contract NContract, and the model names only a minority of the rule labels. The next slide, the-setting, asks where nseq comes from and where it stands."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, comparison
narrative-pattern: reveal, transformation
techniques: custom:keystone, illustration, bar-chart, unit-chart, big-number
composition: juxtaposed
animation: staged-transition
devices: direct-labels, predict-reveal, highlight, evidence-drill

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: 115d2029250b
rubric: 3
ranked: 2026-12-29
why: Total 92, boringness 1. Every clause of the title now appears on the last frame: the checker's 'builds premises ⇒ fact' arrow into the keystone, three towers drawn to scale and stamped 0 invalid with their unknowns at each tower's foot, and the plate stating what Lean's walk proof assumes. The source code and file links are now behind evidence buttons. The keystone arch makes the shared obligation memorable. Focus is still divided on the last step: the towers' caps, stamps and numbers stay at full weight next to the arch and its inscription.
fix: Highlight (visual-language.md): at step 4, also mute the towers' bricks, stamps and numbers but keep their keystone caps, so the arch and its inscription carry the last step. Title: keep 'Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds'.

