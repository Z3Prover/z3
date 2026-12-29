### Refutations become clauses; their cores close later nodes {#feature-sound-conflicts}

#### Summary

Feature (b) on a schematic search over four asserted literals: a refuted node's dependency joins its children's, the cache stores its core (the facts whose tags lie in that dependency) with the dependency, a later node that holds the core closes at once by a cache hit with no split, and the root's dependency becomes one conflict clause for the SMT core: every literal in it negated, the split choices dropped. Sound, not minimal.

#### Keywords

conflict clause, dependency, dependency join, unsat cache, cache entry, core, core key, tooth mark, padlock, cache hit, subset check, split choice, rewrite split, case edge, external guess, asserted literal, search node, report_conflict, sound not minimal, show evidence

#### Captions

- The last node was refuted with both tiles as its reason. What does the SMT core get back, and can one refutation close other nodes?
- Four asserted literals feed one search, and each fact carries a tag: the literal it rests on. Each case of the root rewrites one fact, which keeps its tag; node 1 comes first, node 4 later.
- Node 1's split guesses, so each case adds a choice tag; the root's split only rewrites, so it adds none. What happens to node 1's children?
- Both clash and close red, so node 1 is refuted. Its dependency joins theirs: two asserted literals plus both choices.
- Is node 1's refutation thrown away once its subtree is done?
- No. It cuts a key: the teeth are its core, the two facts whose tags lie in its dependency, and the key's tag holds that dependency. The key hangs for one search; with proofs on, none is cut.
- The search walks on to node 4, the root's other case, its lock still open. It lacks one of node 1's facts. Will the key fit anyway?
- Predict before the next press: does a hit need node 1's whole state, or only its core?
- Node 4 holds both core facts, matched by content. What happens to its split?
- Only the core: the teeth drop into node 4's matching facts, and its other facts do not matter. The hit locks it with no split; its dependency joins the key's tag and those facts' tags.
- Both children of the root are now refuted. What does the SMT core get back?
- One conflict clause: every literal in the root's dependency comes back negated (the fourth literal never took part), the split choices are torn off, and check-sat answers unsat. Sound, not minimal. Can anyone check those refutations?

#### Steps

- Node 1's split guesses, so its two cases add the choice tags c1 and c2; the root's split only rewrites a fact, so it adds no choice tag. Both children of node 1, nodes 2 and 3, clash and close red, resting on a1, a2, c1 and on a1, a2, c2. Node 1 is refuted: its dependency joins theirs, a1, a2, c1, c2.
- Node 1's refutation cuts a key that hangs on the cache's hook: its teeth are the core, φ1 tagged a1 and ψ tagged a2, the facts whose tags lie in node 1's dependency, and its tag holds that dependency, a1, a2, c1, c2. φ3 and φ4 rest on other literals and are left out. The key hangs for one search only, and with proofs on no key is cut.
- The search walks to node 4, the root's other case, where φ3 became ψ: it holds φ1 tagged a1, φ2 tagged a2, ψ tagged a3 and φ4 tagged a4, but not φ3. Its padlock is open, and a split would come next. Predict: is node 1's whole state needed to close it from the cache, or only its core?
- Only the core: the key's teeth, φ1 and ψ, drop into node 4's matching facts by content and leave the key's tooth mark on each; its other facts do not matter. A cache hit locks node 4 at once, and the split never happens. Its dependency joins the key's tag with its matching facts' tags: a1, a2, a3, c1, c2, with a3 new and a2 carried along by the key's tag, not by φ2.
- The root closes red: its dependency joins its children's, a1, a2, a3, c1, c2. Every literal in it comes back negated in one conflict clause for the SMT core, ¬a1 ∨ ¬a2 ∨ ¬a3; the split choices c1 and c2 are torn off, and a4 never took part. check-sat answers unsat. Sound, not minimal: no pass shrinks a core or a clause.

#### Reading

[
  {"type": "text", "text": "A schematic search over four asserted literals of the SMT core, a1 to a4; it is drawn for this slide, with no run and no counts. Final check builds the root, node 0, whose facts φ1 to φ4 each carry a tag: the literal the fact rests on, its dependency. The root's split rewrites φ2 into ψ for node 1, explored first, and φ3 into ψ for node 4, visited later; a case edge φ ↦ ψ marks the rewrite, and ψ keeps φ's tag. The root's split adds no choice tag because it rewrites rather than guesses: like power-peel, it writes each case's guard and rewritten fact into the node under the dependency of the fact it rewrites, and makes no new leaf. A split that guesses, as node 1's does, registers each guess as a split-local choice, here c1 and c2. A refuted node's core is the set of its facts whose tags all lie in its dependency, and the cache keeps it as a key: the teeth are the core's facts, the key's tag is the dependency, and the key hangs on the cache's hook for one search. The title called a refuted node's dependency its dependency core; here the core is the set of facts the cache stores. Facts are drawn as tiles, as on the title, and refuted nodes close red. An accent ring marks a core fact; the key's tooth mark marks each fact of a later node that one of the key's teeth fits."},
  {"type": "table", "caption": "The walk, step by step", "columns": ["Step", "On stage", "Result"], "rows": [["Start", "The SMT core holds the asserted literals a1 to a4. The root, node 0, holds φ1 to φ4, tagged a1 to a4. Its case edges φ2 ↦ ψ and φ3 ↦ ψ lead to node 1, holding φ1 a1, ψ a2, φ3 a3, φ4 a4, and to node 4, dashed, visited later.", "The question: sat or unsat?"], ["1. Node 1 refuted", "Node 1's split guesses, so its cases add the choice tags c1 and c2; the root's split only rewrites, so it adds none. Node 1's children, nodes 2 and 3, clash; their dependencies are a1, a2, c1 and a1, a2, c2.", "Node 1 is refuted; its dependency joins its children's: a1, a2, c1, c2."], ["2. Key cut", "Node 1's refutation cuts a key that hangs on the cache's hook. Its teeth are the core, φ1 tagged a1 and ψ tagged a2, whose tags lie in node 1's dependency; its tag holds that dependency, a1, a2, c1, c2. φ3 and φ4 rest on a3 and a4 and are left out.", "The key hangs for one search, and with proofs on no key is cut."], ["3. Node 4", "The search walks to node 4, the root's other case: φ1 a1, φ2 a2, ψ a3, φ4 a4. Its padlock is open: it lacks φ3, and a split would come next.", "Prediction: does closing node 4 from the cache need node 1's whole state, or only its core?"], ["4. Cache hit", "The key's teeth, φ1 and ψ, drop into node 4's matching facts and leave the key's tooth mark on each. The lookup matches by content, as a subset check, so node 4's other facts do not matter.", "The padlock shuts: node 4 closes at once with no split. Its dependency joins the key's tag with its matching facts' tags: a1, a2, a3, c1, c2. a2 comes with the key's tag, not from φ2, which stays unmarked."], ["5. Conflict clause", "The root closes red; its dependency joins its children's: a1, a2, a3, c1, c2. The choice stubs c1 and c2 tear off.", "The SMT core gets ¬a1 ∨ ¬a2 ∨ ¬a3: every literal in the root's dependency negated, the split choices c1 and c2 dropped; a4 never took part. check-sat answers unsat."]]},
  {"type": "text", "text": "Show evidence opens the code beside each claim: why the root's split adds no choice tag, the join of the children's dependencies, the narrowing of a stored core, the subset lookup, a hit's dependency, the split choices that drop out of the clause, and the clause handed to the SMT core. Limits: sound, not minimal. No pass shrinks a core or a clause, so a literal can ride along, as a2 does at node 4. Of the choice leaves, only external guesses, which guard the enclosing SMT clause, become literals; a split's own choices drop out. With proofs on, the cache stores nothing, since a hit has no proof step yet; each search starts with an empty cache, so no entry outlives one search. With proofs on, a rewriting split's guard still enters the proof as a hypothesis, which the proof counts as the split's choice; it adds no choice tag to the dependency. Nodes 2 and 3 leave entries too, which the stage does not draw. How leaves are encoded, and the cache's watch lists and statistics, come on later slides."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, hierarchy
narrative-pattern: transformation, reveal
techniques: tree-diagram, illustration, custom:core-key
composition: nested
animation: staged-transition
devices: predict-reveal, direct-labels, evidence-drill, annotation
continuity: reuses the title's facet-tile search tree, its tags, red closure and conflict clause; node 1's refutation cuts a key whose teeth fit node 4's padlock, and the root's dependency becomes the clause with its choice stubs torn off

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: 3cb76cacdea5
rubric: 3
ranked: 2026-12-29
why: Total 92, boringness 1. Tag chips let the viewer trace each dependency join, the dropped choices and the clause, and the key cut from node 1 that locks node 4 shows faithfully how a stored core is matched by content. The last frame is busy: every refuted node has a red outline that competes with the clause.
fix: Apply the visual-language.md highlight technique: at the last step, mute the refuted-node outlines so the clause and the root's dependency are the only red. New title: 'A refuted node's core locks later nodes; the root's dependency returns as one clause'.

