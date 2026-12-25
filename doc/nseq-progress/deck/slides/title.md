### nseq: Z3's sequence solver {#title}

#### Summary

The deck's title and thesis over a live walk: nseq's search tree for one tiny unsat formula grows, closes red and hands the SMT core one conflict clause over the two literals it rests on.

#### Keywords

nseq, sequence solver, string solver, Z3, search tree, search node, facet, word equation, regex membership, length constraint, arithmetic facet, word template, power-peel split, dependency core, conflict clause, show evidence

#### Captions

- Two assertions about one string X: an equation, eq, and a regex membership, mem. Before we step through the search: sat or unsat?
- nseq settles it with one search tree. Final check builds the root, node 0: one tile per kind of constraint, a facet, tagged with the assertion it rests on.
- First press: the membership tile gives way to two new tiles, and the equation picks up a second tag. What happened?
- Propagation: a word template rewrites the membership as a power, n copies of the letter a, with lengths in the arithmetic facet: X is as long as the power, and n is at least 0. Substituting the power makes the equation rest on both eq and mem.
- But n is still unknown. How can one search cover every possible n?
- With one power-peel split. If n is at most 0, the power is empty, length 0; if n is at least 1, one letter a peels off its front, so its length is 1 plus the rest's. Nodes 1 and 2 take the two cases.
- Two children, two cases. Can either one survive?
- Neither. In both, the left side starts with the letter a and the right side with b: a first-letter clash. Both close red, refuted.
- So the root is refuted too. Which assertions does that refutation rest on?
- Those form its dependency core: the union of its children's cores, here eq and mem. Yet each alone is satisfiable, with a witness beside it.
- And what goes back to the SMT core?
- One conflict clause, not eq or not mem, over the literals the dead ends rest on. They cannot both hold, so check-sat answers unsat.

#### Steps

- Propagation: the word template rewrites X ∈ a* to the power X = aⁿ, and the arithmetic facet records |X| = |aⁿ| and n ≥ 0, all resting on mem; substituting the power turns the equation into aⁿ·a·b = b·a·aⁿ, which now rests on both eq and mem.
- One power-peel split covers every case: n ≤ 0 gives node 1, where |aⁿ| = 0 and the equation reads a·b = b·a; n ≥ 1 gives node 2, where |aⁿ| = 1 + |aⁿ⁻¹| and the equation reads a·aⁿ⁻¹·a·b = b·a·a·aⁿ⁻¹.
- Both children clash on their first letters, a against b, and close red.
- The root closes red: its dependency core is the union of its children's, eq and mem, and each literal alone is sat (X = "bab", X = "a").
- The root's conflict clause ¬eq ∨ ¬mem goes back to the SMT core, and check-sat answers unsat.

#### Reading

[
  {"type": "text", "text": "A live walk of nseq's search tree for one tiny formula, t1, drawn from nseq's search trace for it. On the left, the SMT core holds two asserted literals about one string X: eq, the word equation X·\"ab\" = \"ba\"·X, and mem, the regex membership X ∈ a*; check-sat asks whether both can hold. When the SMT core calls nseq's final check, nseq answers with one search tree. A search node is one case of the search, with the facts that case assumes. Each fact sits on a facet tile (a facet is one kind of constraint: an equation, a membership, a power, or lengths and arithmetic), tagged with the input literals the fact rests on. A node whose case is impossible closes red, refuted, and the input literals its refutation rests on form its dependency core. The stage writes the SMT variable x as X, and n copies of the letter a as aⁿ."},
  {"type": "table", "caption": "The walk, step by step", "columns": ["Step", "On stage", "Result"], "rows": [["Start", "Final check builds the root, node 0: an equation facet X·a·b = b·a·X tagged eq and a membership facet X ∈ a* tagged mem.", "The question: sat or unsat?"], ["1. Propagation", "A word template rewrites the membership as the power X = aⁿ, and the arithmetic facet records |X| = |aⁿ| and n ≥ 0, all resting on mem; substituting the power turns the equation into aⁿ·a·b = b·a·aⁿ.", "The equation now rests on both eq and mem; n is still unknown."], ["2. Power-peel split", "The edge n ≤ 0 leads to node 1, where aⁿ is empty, so |aⁿ| = 0, and the equation reads a·b = b·a. The edge n ≥ 1 leads to node 2, where one letter a is peeled off the front of aⁿ, so |aⁿ| = 1 + |aⁿ⁻¹|, and the equation reads a·aⁿ⁻¹·a·b = b·a·a·aⁿ⁻¹. Each edge carries its case and the length fact its child adds.", "Two cases cover every n."], ["3. First-letter clash", "In both children the left side starts with the letter a and the right side with b.", "Both children are refuted and close red."], ["4. Root refuted", "The root closes red with its dependency core, the union of its children's cores: eq and mem. Beside each literal in the SMT core, a witness shows that it alone is sat: X = \"bab\" for eq, X = \"a\" for mem.", "Only the two literals together are contradictory."], ["5. Conflict clause", "The conflict clause ¬eq ∨ ¬mem goes back to the SMT core.", "eq and mem cannot both hold, so check-sat answers unsat."]]},
  {"type": "table", "caption": "Measured: one tiny public formula, build of 3d30d3a1a, snapshot 2026-12-22", "columns": ["Formula", "Answer", "Unsat core", "Search nodes", "Word-template rewrites", "Power-peel splits", "nseq conflicts"], "rows": [["t1: eq ∧ mem", "unsat", "eq, mem", 3, 1, 1, 1]]},
  {"type": "table", "caption": "Measured: each literal alone, CLI rerun on 2026-12-25 on a build of the snapshot's source (src/ and lean/ identical to 3d30d3a1a)", "columns": ["Literal", "Answer", "Model"], "rows": [["eq: X·\"ab\" = \"ba\"·X", "sat", "X = \"bab\""], ["mem: X ∈ a*", "sat", "X = \"a\""]]},
  {"type": "text", "text": "The first table is read from z3 -st smt.string_solver=nseq t1.smt2, the second from z3 smt.string_solver=nseq on each literal alone; Show evidence opens these runs and the code that turns the refuted root into the conflict clause. Limits: the counts describe t1 only and make no performance claim. A dependency core joins every conflict one search recorded, so it is sound but need not be minimal; here neither literal can be dropped, since each alone is sat. The arithmetic facet is drawn in part: nseq's trace holds 12, 14 and 15 length and arithmetic constraints at nodes 0, 1 and 2, and the stage shows the root's |X| = |aⁿ| and n ≥ 0 and, on each split edge, the length fact its child adds. nseq stores the equation with its sides swapped, as \"ba\"·X = X·\"ab\"; the stage keeps the asserted orientation, which equality's symmetry allows."}
]

#### Visualization

slide-type: title
analytical-intent: hierarchy, flow
narrative-pattern: reveal, journey
techniques: tree-diagram
composition: nested
animation: staged-transition
devices: predict-reveal, evidence-drill, annotation, direct-labels
continuity: opens the deck motif, the facet-tile search tree; what-is-nseq opens with this walk, and open-problems redraws the tree with its open branches dashed

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: a933bc664267
rubric: 3
ranked: 2026-12-25
why: The measured walk now shows every part of the subtitle: an equation and a regex at step 0, lengths in the root's arithmetic facet and on both split edges, two first-letter clashes, a root core of eq and mem, and ¬eq ∨ ¬mem returned as unsat, with witnesses, a MEASURED line from step 0 and legend keys at first use (boringness 1: a tree specific to this formula that closes red). Focus stays at 2 because at the end the gradient wordmark and the all-red tree, whose root now spans the full width, compete with 'unsat'.
fix: Apply a visual-language.md staged-transition with annotation: at step 5, thin the refuted tree's red outlines and have both leaves' eq/mem chips rise and merge into ¬eq ∨ ¬mem, so handing the clause back is the single focal moment. New thesis line: 'One search tree answers for equations, regexes and lengths, and its dead ends hand the SMT core one clause.'

