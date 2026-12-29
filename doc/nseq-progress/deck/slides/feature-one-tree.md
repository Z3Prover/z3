### Every constraint kind is a tile on one node; a split tries branches on it and undoes each {#feature-one-tree}

#### Summary

Feature (a), one tree of many facets: a search node in nseq holds one state of the search, and every kind of constraint sits on it as a facet tile. A length bound added to X Y = a b becomes an arithmetic tile on the same node, not a solver of its own. Propagation runs to a fixpoint; then a split lays each branch on the one live node in turn and undoes it, and in this split only the branch that brings in a fresh variable counts toward the depth bound. A visit that propagation leaves open at the depth bound is cut off with no verdict; if no branch fits and a visit was cut off, the depth bound doubles and the search restarts. A split gives up when it stops before covering every case (a resource bound, or a branch it could not decide): its failed branches then prove nothing, so it never refutes its node.

#### Keywords

search node, search tree, facet, facet tile, word equation, membership constraint, length bound, arithmetic facet, propagation, fixpoint, split, branch, trail scope, undo, depth bound, iterative deepening, sat snapshot

#### Captions

- The last slide left an equation and a membership in the root node. How can one node hold both side by side?
- Open the card: a search node holds one state of the search, and each kind of constraint lives on its own tile, a facet: here equations and memberships.
- Take a smaller formula: two variables that spell the letters a then b. Add a bound on the length of the first. Does that bound get a solver of its own?
- Guess before the next step. The membership tile drops into a drawer of facets registered on this node but empty here, where a chip still names it; the lever below adds the bound.
- So where does the bound land?
- On the same card, as a new tile: the arithmetic facet. No second solver and no second node: one node keeps every kind of constraint, each on its own tile.
- Two tiles on one card. Do they ever talk to each other?
- Through propagation: round after round, the equation tells the arithmetic tile the lengths sum to two. A round that changes nothing ends it, with no conflict and no model, so the node splits.
- The split offers three branches. Which one fits the bound first, and where is it tried?
- Each waits as a sheet in a rack beside the card, tied to it, and is laid on the one live node in turn. First the empty word: length zero breaks the bound, so that branch is refuted.
- Is the refuted branch's node thrown away?
- Nothing to throw away: the sheet is peeled off and goes back to the rack, stamped undone. The next sheet, the single letter a, fits: sat, read from a snapshot. The third branch is never tried.
- Raise the bound to two. What survives now?
- The search starts again from the root. Both short branches clash and are peeled off; only the last fits, and its fresh variable counts one toward the depth bound.
- A fresh variable can bring in another, and another. What stops the search from going ever deeper?
- The last sheet comes off too, so every branch lies undone beside the card. A depth bound stops the descent, and none of these runs was cut off. A split can also give up: it stops before covering every case (a resource bound, or a branch it could not decide), so its failed branches prove nothing and it never refutes its node. Next: the membership facet.

#### Steps

- A tiny formula of the slide's own, X Y = a b, takes the equation tile of the same card; the membership tile drops into the drawer of registered, empty facets, where a small chip names its facet; the lever bench appears and the prompt asks for a prediction.
- The lever adds |X| ≥ 1: a new arithmetic-facet tile rises on the same node card, marked new, same node; the answer: a tile on this node, not a solver of its own.
- Propagation sweeps from the equation tile to the arithmetic tile, which gains |X| + |Y| = 2; at the fixpoint there is no conflict and no model, so the node splits; the prompt asks which branch is the first to fit |X| ≥ 1.
- The split offers three branches, all children of the root, as sheets in the rack, each tethered to the one card: X := ε and X := a in the free lane, at no depth cost, and X := a b X′ in the +1 toward depth bound lane, for its fresh X′; the X := ε sheet is laid on the card, |X| = 0 clashes with the length bound and the branch is refuted.
- The refuted sheet is peeled off and goes back to its place, stamped undone; the X := a sheet gives Y := b and |X| = 1, which fits: sat, X = a and Y = b, read from the snapshot; X := a b X′ is never tried; the prompt hands over the lever: each bound reruns the search from the root.
- |X| ≥ 2 reruns the search from the root: X := ε and X := a clash and are peeled off, stamped undone; X := a b X′, the one branch of this split that counts toward the depth bound, gives X′ := ε and Y := ε: sat, X = a b and Y = ε.
- The last sheet is peeled off too, stamped undone and marked with the snapshot that keeps its answer, so the card is back as it was and all three sheets lie fanned beside it, tethered to it; the card and the lever bench drop to muted grey until a lever is pressed; the limits appear: a plaque under the dashed depth-bound line gives the rule, a visit that propagation leaves open at the depth bound is cut off with no verdict, and if no branch fits and a visit was cut off, the depth bound doubles and the search restarts; next: when the membership facet holds a regex, how does nseq search it without listing its words?

#### Reading

[
  {"type": "text", "text": "A node card beside a search tree. The card, tabbed inside nseq, is one search node of nseq's search: a search node holds one state of the search, and each facet keeps one kind of its constraints, drawn as a tile (equation, membership, arithmetic). A dashed drawer at the foot of the card stands for the facets registered on the node but empty here; once the membership tile has dropped into it, a small chip there names the membership facet. The search tree at the right is a rack of branch sheets, each tethered to the one card, because every branch is a visit of that same live node: before a split two faint outlines wait there; after it, X := ε and X := a sit in the free lane, at no depth cost, and X := a b X′ in the +1 toward depth bound lane, for its fresh X′. All three are children of the root; the lanes show what each branch counts toward the depth bound, not tree depth: a progress edge keeps the depth and any other edge adds one, and in this split only the edge that brings in the fresh X′ is not a progress edge. A sheet leaves its slot to be laid on the card and comes back peeled off, stamped undone, with ✗ for a clash, ✓ and a camera for the fit whose answer the snapshot keeps, or never tried. A lever under the card adds a length bound to the formula, and a readout beside it gives the answer. Under the dashed depth-bound line in the tree, a plaque states the depth bound's rule; it is not a visit of these runs. At the last step the accent outline moves from the card to the search tree, and the card and the lever bench drop to muted grey until a lever is pressed."},
  {"type": "text", "text": "The entry opens what-is-nseq's root node: its word equation X a b = b a X and its membership X ∈ a* sit on an equation-facet tile and a membership-facet tile. From step 1 on the slide uses a formula of its own, with no membership constraint, so the membership facet waits empty in the drawer: two string variables whose concatenation is ab, with a lower bound on the length of x (the tiles write x as X and y as Y)."},
  {"type": "code", "text": "(declare-const x String)\n(declare-const y String)\n(assert (= (str.++ x y) \"ab\"))\n(assert (>= (str.len x) 1))"},
  {"type": "table", "caption": "What each step shows", "columns": ["Step", "On stage", "Result"], "rows": [["Entry", "The root-node card opens with an equation tile, X a b = b a X, and a membership tile, X ∈ a*; beside it two faint sheet outlines wait in the tree, tethered to the card.", "Both constraints sit on one node, each on the tile of its facet."], ["Formula", "X Y = a b takes the equation tile, the membership tile drops into the drawer, where a small chip names its facet, the lever appears and the prompt asks for a prediction.", "The question: does a length bound get a solver of its own, or a tile on this node?"], ["Length bound", "The lever adds |X| ≥ 1: an arithmetic-facet tile rises on the same card, marked new, same node.", "A new kind of constraint is a new tile on the same node."], ["Propagation", "A sweep runs from the equation tile to the arithmetic tile, which gains |X| + |Y| = 2; the prompt asks which branch fits first.", "At the fixpoint there is no conflict and no model, so the node splits."], ["Split", "Three branch sheets fill the rack, all children of the root and each tethered to the card: X := ε and X := a in the free lane, at no depth cost, and X := a b X′ in the +1 toward depth bound lane, for its fresh X′; the X := ε sheet is laid on the card.", "|X| = 0 clashes with the length bound: the branch is refuted."], ["Undo", "The refuted sheet is peeled off and goes back to the rack, stamped undone; the X := a sheet gives Y := b and |X| = 1.", "sat with X = a and Y = b, read from the sat snapshot; X := a b X′ is never tried."], ["Length bound 2", "|X| ≥ 2 reruns the search from the root; X := ε and X := a clash and are peeled off, stamped undone; X := a b X′ gives X′ := ε and Y := ε.", "sat with X = a b and Y = ε; its edge brings in the fresh X′ and is not a progress edge, so in this split only this branch counts one toward the depth bound."], ["Limits", "The last sheet is peeled off too, stamped undone with a camera for the snapshot, so all three sheets lie fanned beside the card, which is back as it was; under the dashed depth-bound line a plaque states the depth bound's rule; the accent outline moves from the card to the search tree, and the card and the lever bench drop to muted grey until a lever is pressed.", "A visit that propagation leaves open at the depth bound is cut off with no verdict; if no branch fits and a visit was cut off, the depth bound doubles and the search restarts; a split gives up when it stops before covering every case (a resource bound, or a branch it could not decide): its failed branches then prove nothing, so it never refutes its node."]]},
  {"type": "table", "caption": "What the lever does: each length bound reruns the search from the root", "columns": ["Length bound", "Branches tried", "Answer"], "rows": [["none", "X := ε fits at once", "sat: X = ε, Y = a b"], ["|X| ≥ 1", "X := ε is refuted, then X := a fits; X := a b X′ is never tried", "sat: X = a, Y = b"], ["|X| ≥ 2", "X := ε and X := a are refuted, then X := a b X′ fits, the one branch that counts toward the depth bound", "sat: X = a b, Y = ε"], ["|X| ≥ 3", "none: the lengths clash at the root, before any split", "unsat"]]},
  {"type": "text", "text": "Takeaway: nseq keeps every kind of constraint on one search node, each as a facet tile; propagation runs to a fixpoint, and a split tries its branches on the one live node, undoing each before the next; a branch counts toward the depth bound only if its edge is not a progress edge, which in this split is the one that brings in a fresh variable. Each sat answer is read from a snapshot, because the search undoes every branch before it returns. Limits: a visit that propagation leaves open at the depth bound ends as a depth cutoff, with no split and no verdict; when no branch fits and some visit was cut off, the root ends as a cutoff, so the depth bound doubles, up to a maximum, and the search restarts at the root; a split gives up when it stops before covering every case (a resource bound, or a branch it could not decide): its failed branches then prove nothing, so it never refutes its node. The slide computes this teaching model in the browser rather than replaying a recorded run, and nseq runs more plugins than it shows; none of the slide's runs is cut off. Next: when the membership facet holds a regex, how does nseq search it without listing its words? feature-regex-engine answers."}
]

#### Visualization

slide-type: diagram
analytical-intent: hierarchy, flow
narrative-pattern: overview-to-detail, transformation
techniques: illustration, tree-diagram, custom:facet-tile-sheets, custom:sheet-rack
composition: juxtaposed
animation: staged-transition, semantic-zoom, custom:sheet-peel
devices: predict-reveal, direct-labels, annotation, evidence-drill
continuity: opens what-is-nseq's root-node card, the same tab and tiles, as the node whose facets this slide explains

#### Rank

total: 97
scores: thesis 3, arc 3, focus 3, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: a133624f5a55
rubric: 3
ranked: 2026-12-29
why: Total 97, boringness 1. The title holds on the last frame. The laid sheet shows each branch tried and undone on the one node: a tab over the facets, a dashed slot in the rack while it is out, and an UNDONE stamp when it returns. Each step's change has one meaning colour (the red clash at step 4, the green fit at steps 5–6). The maths checks at every bound shown, including the |X| ≥ 1 rerun. The rack's rows now read as headings and say 'depth bound', so a bare 'bound' always means the lever's length bound. At the settled last step the card and lever turn grey, leaving the outlined rack as the single focus. Memorability stays at 2 because the strongest image, the sheet laid over the facets, appears only mid-sequence.
fix: Highlight (visual-language.md): at step 7, keep the MEMBERSHIP FACET chip at full colour, because the Next box names it. Change caption 15 to ask what a visit returns when it reaches the depth bound, rather than what stops the descent; the row label has shown that answer since step 4. Title: keep 'Every constraint kind is a tile on one node; a split tries branches on it and undoes each'.

