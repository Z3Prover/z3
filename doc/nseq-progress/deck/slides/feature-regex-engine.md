### Derivative states find a word; letter counts refute without one {#feature-regex-engine}

#### Summary

A worked example follows one regex membership tile, b·X·X ∈ a*(bbb)*, from a search node through nseq's regex engine: derivatives turn the pattern into states, a tree of tests on the next letter; views pin each occurrence of the variable X to those states; and a depth-first search tries one state at a time and stops at the first fit, X = b, without building the disjunction. Letter counts, drawn as punched cards on a light table, then refute the node once the equation X = Y·Y·Y joins: no remainder of #b(X) modulo 3 fits both cards, so the search's X = b greys out as a fit for the membership alone, the node is refuted with both tiles as its reason, and the slide asks what the SMT core gets back.

#### Keywords

regular expression, regex membership, tile, search node, symbolic derivative, if-then-else tree, Brzozowski derivative, view, reach view, membership view, live state, depth-first search, monadic decomposition, letter count, Parikh profile, residue, modulus, punched card, conflict, dependency, worked example, show evidence

#### Captions

- The membership tile holds a regex. What does nseq do with it?
- It never lists the pattern's words: it asks what remains after one letter, the derivative, a tree of tests on the next letter.
- After the letter b comes the variable X, twice. The engine cannot read a variable, so what does it do?
- It pins each occurrence to states, not words: the first ends at some state, a reach view; the second where the pattern accepts, a membership view. Both must hold.
- So which state does the first occurrence end at?
- The search tries one live state at a time and stops at the first fit, where the variable X is the letter b. The either-or is never written out.
- Can anything rule a node out without searching at all?
- Counting can. Tally the letter b in the variable X, modulo three: the membership allows one remainder. The word found fits it, and a fit proves nothing.
- Now an equation joins the node: the variable X is the variable Y written three times.
- Then no remainder fits: the membership needs remainder one, the equation forces zero. The count refutes the node without building a word, and the membership drives it.
- The node is refuted. What reason does it carry?
- Both tiles, joined: the membership and the equation. And when a node is refuted, what does the SMT core get back?

#### Steps

- The trace enters the views panel: after the constant b the state is bb(bbb)*. The first X must end at an unknown state ?, a reach view; the second X must end in an accepting state, a membership view; both views constrain the same X.
- The search tries the live states for ? one at a time: bb(bbb)* admits no X that fits both views; b(bbb)* admits X = b, giving the word bbb, and the search stops at this first fit, so (bbb)* is not tried. The disjunction of the cases is never built.
- Letter counts as punched cards on a light table: a lamp lights the three remainders of #b(X) modulo 3. Every word of a*(bbb)* has a multiple of three b's, so the membership's card reads 1 + 2·#b(X) ≡ 0 and has one hole, at remainder 1. Light reaches the floor in that column; X = b fits it, and a fit proves nothing.
- The equation X = Y·Y·Y joins the node and slides in as a second card: #b(X) = 3·#b(Y) ≡ 0, one hole at remainder 0. No column passes both cards, so the floor stays dark: a conflict, found without building a word. Memberships drive the count; equations join it. Then the search panel greys out, tagged membership alone: its X = b, with #b(X) = 1, fails X = Y·Y·Y, which needs #b(X) ≡ 0 modulo 3.
- The node card turns red: refuted, with both tiles as its reason, carried back by a red wire from the letter-count panel. The slide asks what the SMT core gets back when a node is refuted.

#### Reading

[
  {"type": "text", "text": "A worked example, not a recorded run. A search node card across the top holds one tile, the regex membership b·X·X ∈ a*(bbb)*, in which X is a variable; four panels below follow the tile through nseq's regex engine along one trace wire. Derivatives: the word starts with the letter b, which enters a tree of tests on the next letter, the symbolic derivative of a*(bbb)*. A derivative is what the pattern leaves after one letter."},
  {"type": "table", "caption": "Derivative of a*(bbb)* by the next letter", "columns": ["Next letter", "What remains"], "rows": [["b", "bb(bbb)*"], ["a", "a*(bbb)*"], ["any other letter", "∅: nothing left"]]},
  {"type": "text", "text": "Views: after b the rest of the word is X·X and the state is bb(bbb)*. A variable cannot be read letter by letter, so each occurrence is pinned to derivative states instead: the first X must end at an unknown state ?, a reach view; the second X, starting from ?, must end in an accepting state, a membership view. Both views constrain the same X, so both must hold. Search: the engine tries the live states for ? one at a time, depth first, and stops at the first fit; the disjunction of the cases is never built."},
  {"type": "table", "caption": "The search over the state ?", "columns": ["State tried for ?", "Words for X allowed by the two views", "Verdict"], "rows": [["bb(bbb)*", "reach view (bbb)*, membership view bb(bbb)*", "no X fits both"], ["b(bbb)*", "reach view b(bbb)*, membership view b(bbb)*", "X = b fits, giving b·X·X = bbb; the search stops"], ["(bbb)*", "not tried", "the search stopped at the first fit"]]},
  {"type": "text", "text": "Letter counts, drawn as punched cards on a light table: a lamp lights the three remainders of #b(X), the number of b's in X, modulo 3. Each tile becomes a card with a hole at each remainder it allows, and a column of light that reaches the floor is a remainder every card allows. Every word of a*(bbb)* has a multiple of three b's, so the membership's card reads 1 + 2·#b(X) ≡ 0 and has one hole, at remainder 1: X = b fits it, and a fit proves nothing. The equation X = Y·Y·Y then joins as a second card, #b(X) = 3·#b(Y) ≡ 0, with one hole at remainder 0. No column passes both cards, so the node is refuted without building a word, with both tiles as its reason. The search panel greys out, tagged membership alone: X = b has #b(X) = 1, not 0 modulo 3, so it fails X = Y·Y·Y."},
  {"type": "table", "caption": "Letter counts for the letter b, modulo 3", "columns": ["Card", "Row", "Allowed #b(X) mod 3"], "rows": [["b·X·X ∈ a*(bbb)*", "1 + 2·#b(X) ≡ 0", "1"], ["X = Y·Y·Y", "#b(X) − 3·#b(Y) ≡ 0", "0"], ["both cards", "—", "none: a conflict whose reason is both tiles"]]},
  {"type": "text", "text": "The engine tries up to six letters and the moduli 2 to 5, with at most 1,000,000 residue assignments per pass. A pass in which no membership restricts the remainders is skipped, as modulo 2 is here: memberships drive the count, and equations join it. A feasible assignment proves nothing. When a node is refuted, what does the SMT core get back? The next slide answers."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow
narrative-pattern: journey, contextualization
techniques: flow-diagram, tree-diagram, custom:punch-card-residues
composition: panels
animation: staged-transition
devices: direct-labels, highlight, annotation, evidence-drill

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: bc685f786588
rubric: 3
ranked: 2026-12-29
why: Total 92, boringness 1. A correct worked example in four staged panels (derivative tree, views, first-fit search, mod-3 cards), and the punched-card light table shows the refutation faithfully. The four equal panels compete for attention, and the main image fills only a quarter of the final frame.
fix: Apply the visual-language.md semantic-zoom technique: shrink panels 1–3 into a strip that feeds an enlarged light table carrying the refutation. New title: 'Derivative states fit X = b to the membership; a mod-3 letter count refutes the node'.

