### One cut reaches seven of twelve facets; arithmetic gets only its length {#word-equations}

#### Summary

w1 (X·Y = Y·X with |X| = |Y| and X ≠ Y) on a token tape wired to a patch bay of the twelve facets: one Nielsen cut is one substitution that reaches the seven facets that work on tokens, arithmetic gets only its length and four facets hear nothing; the tape then rewrites in place into the root's commuting shape over a fresh variable. One Nielsen split and 6 search nodes give unsat, and only cuts that stamp a fresh variable cost search depth.

#### Keywords

Nielsen split, word equations, substitution, substitution sink, facet, search node, disequation, length arithmetic, fresh variable, search depth, show evidence

#### Captions

- A search node is one state of the string search. It files each constraint in a facet by kind, and lays every word out on a token tape, one cell per token.
- The word-equation facet keeps this equation with its sides swapped, so the tape starts with the variable Y. The ruler is the length fact, and the disequation waits in a facet of its own.
- Five chips now hang off the tape, one per Nielsen cut. Drag any of them onto the tape, and the facets show the child node it makes.
- Both sides open with a variable of unknown length. Either one is empty, the two are equal, or one extends the other by a fresh variable, stamped on its chip.
- Take the fourth chip: the variable Y becomes the variable X followed by a fresh variable. The facets regroup, and the seven that work on tokens get it through one brace.
- Commuting variables are the textbook Nielsen loop. An extension cut like this one brings the same equation back over a fresh variable, so word rules alone could keep cutting forever.
- Now the tape changes in place. The fresh cell appears, the shared front token is struck on both sides, and the disequation hands a length fact to arithmetic.
- What is left has the root's commuting shape again, so cutting it would only repeat. Here, by our reading of the trace, the length facts end the branch.
- Every child closes. The equal cut leaves a variable unequal to itself; for the other four, the recorded lengths cannot all hold, which we mark as inferred.
- So nothing survives and the input is unsat. No case is missing either: for a Lean model of this split, the five cuts are proved to cover everything.
- The two stamped chips now sit one column to the right, at depth one; the other three stay at depth zero.
- Edges that keep making progress are free; each edge that brings in a fresh variable counts once against the search's depth bound. Next: powers stay one token.

#### Steps

- Five cut chips hang off n0: Y or X empty, Y equal to X, or one extending the other with a stamped fresh variable. Drag one onto the tape.
- n4, the cut Y:=X·Y′, plugs into the hub: the facets regroup, the 7 that work on tokens get the substitution through one brace, arithmetic gets only the length, and four with no token lists stay dark.
- The tape changes in place: Y becomes X·Y′, the shared X is struck, and Y′·X = X·Y′ has n0's shape; ε ≠ Y′ leaves the disequations as |Y′| > 0 in arithmetic.
- All five children close: n3 on X ≠ X, the others on lengths (inferred from the trace). Unsat in 6 search nodes and 1 Nielsen split.
- Depth marks: n4 and n5 sit at depth 1, the other three at depth 0; only a cut that stamps a fresh variable costs depth. Next: powers.

#### Reading

[
  {"type": "text", "text": "A search node is one state of nseq's string search; it files each constraint in one of twelve facets, one per kind of constraint. On the left, search node n0 holds w1, which asserts X·Y = Y·X, |X| = |Y| and X ≠ Y. The word-equation facet stores the equation with its sides swapped, as Y·X = X·Y, and the slide lays each side out on a token tape: a cell is a token, a stamped (dashed) cell is a fresh variable, and the ruler under the tapes is length arithmetic. In the middle hang five chips, one per Nielsen cut of the two head variables. A cut dropped on the tape plugs into a hub, and cables run from the hub to the twelve facet rows on the right: a thick cable and a brace carry the substitution itself, a ruler cable carries only a length equation, and Ø marks a facet that is reached but holds nothing."},
  {"type": "table", "caption": "The five Nielsen cuts on w1 (from the search trace)", "columns": ["Cut", "Word equations after", "Disequations after", "Arithmetic gains", "Closes on"], "rows": [["n1: Y:=ε", "X = X (solved)", "X ≠ ε, handed to arithmetic", "|Y| = 0, |X| > 0", "lengths (inferred)"], ["n2: X:=ε", "Y = Y (solved)", "ε ≠ Y, handed to arithmetic", "|X| = 0, |Y| > 0", "lengths (inferred)"], ["n3: Y:=X", "X·X = X·X (solved)", "X ≠ X, a conflict", "|Y| = |X|, |Y| > 0 (guard)", "X ≠ X in the disequations"], ["n4: Y:=X·Y′", "Y′·X = X·Y′", "ε ≠ Y′, handed to arithmetic", "|Y| = |X| + |Y′|, |Y| > 0 (guard), |Y′| > 0", "lengths (inferred)"], ["n5: X:=Y·X′", "Y·X′ = X′·Y", "X′ ≠ ε, handed to arithmetic", "|X| = |Y| + |X′|, |X| > 0 (guard), |X′| > 0", "lengths (inferred)"]]},
  {"type": "text", "text": "Who hears a cut: word equations, disequations, powers, memberships, not-contains, replace-all and lexicographic order work on tokens, so each is a substitution sink and gets the substitution itself. Arithmetic holds lengths and gets only the length equation (for n4, |Y| = |X| + |Y′|). Branch assumptions (Boolean facts), regex equations (regex pairs), string-to-int (to-int terms) and higher-order ops (map/fold terms) hold no token lists and get nothing. On w1 only the word-equation, disequation and arithmetic facets hold constraints, so five of the seven sinks are reached but empty."},
  {"type": "text", "text": "Then the tape changes in place: Y:=X·Y′ turns the tapes into X·Y′·X = X·X·Y′, and striking the shared front X leaves Y′·X = X·Y′, the root's commuting shape over the fresh variable Y′. Commuting variables are the textbook Nielsen loop: word rules alone could keep cutting. The disequation X ≠ Y becomes ε ≠ Y′; the disequation facet drops it and adds |Y′| > 0 to arithmetic. By our reading of the trace, the length facts then close the branch: |Y| = |X| + |Y′| with |Y′| > 0 cannot hold together with |X| = |Y|."},
  {"type": "table", "caption": "Measured: w1, build of 3d30d3a1a, snapshot 2026-12-22", "columns": ["Measure", "Value", "Source"], "rows": [["result", "unsat", "one run with the nseq string solver and statistics on"], ["search nodes", "6", "the run's statistics"], ["Nielsen splits", "1", "the run's statistics"], ["facets a cut reaches", "7 of 12", "git grep of the source at 3d30d3a1a"]]},
  {"type": "text", "text": "All five children close. The equal cut Y:=X leaves X ≠ X, a conflict in the disequation facet. For the other four the trace lists only the new constraints; their lengths cannot all hold with |X| = |Y|, which is our inference, marked ⊥*. So w1 is unsat. For a Lean model of the split, the five cuts are proved to cover every case; the proof is about the model, not the C++ code. Depth: edges that make progress are free, and each edge that brings in a fresh variable counts once against the search's depth bound; n4 and n5 sit at depth 1, the other three at depth 0. The next slide, powers, keeps a power as one token."}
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
