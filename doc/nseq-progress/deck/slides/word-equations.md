### One cut reaches seven of twelve facets; arithmetic gets only its length {#word-equations}

#### Summary

w1 (X·Y = Y·X with |X| = |Y| and X ≠ Y) on a token tape wired to a patch bay of the twelve facets: one Nielsen cut is one substitution that reaches the seven facets that work on tokens, arithmetic gets only its length and four facets hear nothing; the tape then rewrites in place into the root's commuting shape over a fresh variable. One Nielsen split and 6 search nodes give unsat, and only cuts that stamp a fresh variable count toward the search's depth bound.

#### Keywords

Nielsen split, word equations, substitution, substitution sink, facet, search node, disequation, length arithmetic, fresh variable, search depth, show evidence

#### Captions

- A search node is one state of the string search. It files each constraint in a facet by kind, and lays every word out on a token tape, one cell per token.
- The word-equation facet keeps this equation with its sides swapped, so the tape starts with the variable Y. The ruler is the length fact, and the disequation waits in a facet of its own.
- Five chips now hang off the root node, one per Nielsen cut. Drag any of them onto the tape, and the tape and the facets show the child node it makes.
- Both sides open with a variable of unknown length. Either one is empty, the two are equal, or one extends the other by a fresh variable, stamped on its chip.
- Take the fourth chip: the variable Y becomes the variable X followed by a fresh variable. The facets regroup, and the seven that work on tokens get it through one brace.
- Commuting variables are the textbook Nielsen loop. An extension cut like this one brings the same equation back over a fresh variable, so word rules alone could keep cutting forever.
- Now the tape shows that child, linked to its chip, and changes in place. The fresh cell appears, the shared front token is struck on both sides, and the disequation hands a length fact to arithmetic.
- What is left has the root's commuting shape again, so cutting it would only repeat. Here, by our reading of the trace, the length facts end the branch.
- Every child closes. The equal cut leaves a variable unequal to itself; for the other four, the recorded lengths cannot all hold, which we mark as inferred.
- So nothing survives and the input is unsat. No case is missing either: for a Lean model of this split, the five cuts are proved to cover everything.
- The two stamped chips move to the right column, each with a plus-one badge: one step toward the search's depth bound. The other three cuts are free.
- The bound counts only the edges that bring in a fresh variable; edges that make progress, such as eliminating a variable, are free. Next: powers stay one token.

#### Steps

- Five cut chips hang off n0: Y or X empty, Y equal to X, or one extending the other with a stamped fresh variable. Drag one onto the tape.
- n4, the cut Y:=X·Y′, plugs into the hub: the facets regroup, the 7 that work on tokens get the substitution through one brace, arithmetic gets only the length, and four with no token lists stay dark.
- The tape now shows n4, a child of n0, and changes in place: Y becomes X·Y′, the shared X is struck, and Y′·X = X·Y′ has n0's shape; ε ≠ Y′ leaves the disequations as |Y′| > 0 in arithmetic.
- All five children close: n3 on X ≠ X, the others on lengths (inferred from the trace). Unsat in 6 search nodes and 1 Nielsen split.
- n4 and n5 each add +1 toward the depth bound, which counts only edges that bring in a fresh variable; n1, n2 and n3 are free. Next: powers.

#### Reading

[
  {"type": "text", "text": "A search node is one state of nseq's string search; it files each constraint in one of twelve facets, one per kind of constraint. The panel on the left is a tape viewer: it first shows the root search node n0, which holds w1; w1 asserts X·Y = Y·X, |X| = |Y| and X ≠ Y. The word-equation facet stores the equation with its sides swapped, as Y·X = X·Y, and the slide lays each side out on a token tape: a cell is a token, a stamped (dashed) cell is a fresh variable, and the ruler under the tapes is length arithmetic. In the middle, five chips, one per Nielsen cut of the two head variables, hang off a small root chip for n0. A cut dropped on the tape plugs into a hub, the tape panel switches to that child of n0 (its eyebrow names the node, and a dashed link runs from the chip to the panel), and cables run from the hub to the twelve facet rows on the right: a thick cable and a brace carry the substitution itself, a ruler cable carries only a length equation, and ∅ marks a facet that is reached but holds nothing."},
  {"type": "table", "caption": "The five Nielsen cuts on w1 (from the search trace)", "columns": ["Cut", "Word equations after", "Disequations after", "Arithmetic gains", "Closes on"], "rows": [["n1: Y:=ε", "X = X (solved)", "X ≠ ε, handed to arithmetic", "|Y| = 0, |X| > 0", "lengths (inferred)"], ["n2: X:=ε", "Y = Y (solved)", "ε ≠ Y, handed to arithmetic", "|X| = 0, |Y| > 0", "lengths (inferred)"], ["n3: Y:=X", "X·X = X·X (solved)", "X ≠ X, a conflict", "|Y| = |X|, |Y| > 0 (guard)", "X ≠ X in the disequations"], ["n4: Y:=X·Y′", "Y′·X = X·Y′", "ε ≠ Y′, handed to arithmetic", "|Y| = |X| + |Y′|, |Y| > 0 (guard), |Y′| > 0", "lengths (inferred)"], ["n5: X:=Y·X′", "Y·X′ = X′·Y", "X′ ≠ ε, handed to arithmetic", "|X| = |Y| + |X′|, |X| > 0 (guard), |X′| > 0", "lengths (inferred)"]]},
  {"type": "text", "text": "Who hears a cut: word equations, disequations, powers, memberships, not-contains, replace-all and lexicographic order work on tokens, so each is a substitution sink and gets the substitution itself. Arithmetic holds lengths and gets only the length equation (for n4, |Y| = |X| + |Y′|). Branch assumptions (Boolean facts), regex equations (regex pairs), string-to-int (to-int terms) and higher-order ops (map/fold terms) hold no token lists and get nothing. On w1 only the word-equation, disequation and arithmetic facets hold constraints, so five of the seven sinks are reached but empty."},
  {"type": "text", "text": "Then the tape changes in place: Y:=X·Y′ turns the tapes into X·Y′·X = X·X·Y′, and striking the shared front X leaves Y′·X = X·Y′, the root's commuting shape over the fresh variable Y′. Commuting variables are the textbook Nielsen loop: word rules alone could keep cutting. The disequation X ≠ Y becomes ε ≠ Y′; the disequation facet drops it and adds |Y′| > 0 to arithmetic. By our reading of the trace, the length facts then close the branch: |Y| = |X| + |Y′| with |Y′| > 0 cannot hold together with |X| = |Y|."},
  {"type": "table", "caption": "Measured: w1, build of 3d30d3a1a, snapshot 2026-12-22", "columns": ["Measure", "Value", "Source"], "rows": [["result", "unsat", "one run with the nseq string solver and statistics on"], ["search nodes", "6", "the run's statistics"], ["Nielsen splits", "1", "the run's statistics"], ["facets a cut reaches", "7 of 12", "git grep of the source at 3d30d3a1a"]]},
  {"type": "text", "text": "All five children close. The equal cut Y:=X leaves X ≠ X, a conflict in the disequation facet. For the other four the trace lists only the new constraints; their lengths cannot all hold with |X| = |Y|, which is our inference, marked ⊥*. So w1 is unsat. For a Lean model of the split, the five cuts are proved to cover every case; the proof is about the model, not the C++ code. Depth bound: on each path from the root, the search counts the edges that bring in a fresh variable toward its depth bound, and edges that make progress are free. At the last step n4 and n5 move into the +1 toward bound column, each with a +1 badge, and n1, n2 and n3 stay in the free column; all five are children of n0, so the columns show that cost, not tree level. The tape, hub, facets and verdict step back there. The next slide, powers, keeps a power as one token."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, part-to-whole
narrative-pattern: reveal, transformation
techniques: illustration, flow-diagram, unit-chart
composition: single
animation: staged-transition
devices: predict-reveal, direct-labels, highlight, evidence-drill
continuity: opens the facets band with the token-tape motif (a cell is a token, a cut is a Nielsen split, the ruler is length arithmetic, a stamped cell is a fresh variable); powers, axioms and length abstraction reuse the tape

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: c2dd8f788e7f
rubric: 3
ranked: 2026-12-25
why: A fixed n0 root, +1-badged depth columns and step-5 dimming make every mapping truthful and the last step focal, but steps 0 and 2 still add five to seven things each and the held frame carries about 170 words across ten panels.
fix: Apply the visual-language.md staged-transition and highlight techniques: bring the fresh-variable and Nielsen-cut legend entries in with the chips at step 1 so step 0 adds about four things, and keep the seven token-facet jacks lit at step 5 so the held frame still shows the fan-out; title: 'A Nielsen cut reaches seven of twelve facets; only its length reaches arithmetic'.

