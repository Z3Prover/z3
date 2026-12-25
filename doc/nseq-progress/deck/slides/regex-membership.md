### One derivative per letter: ∅ refutes, a variable halts the scan {#regex-membership}

#### Summary

nseq checks a regex membership by taking one derivative per letter of its word: an empty derivative refutes the search node at once, nullability decides when the letters run out, and a variable halts the scan with no verdict. The slide ends on a formula the walk cannot decide but a letter count at the root refutes with 0 search nodes, and asks how a count can do that.

#### Keywords

Brzozowski derivative, nullable, regular expression, str.in_re, membership, derivative scan, search node, conflict, variable, letter count, root, check order, completion, teaching model, show evidence

#### Captions

- A membership asks whether a string fits a pattern. How does nseq read the string?
- One letter at a time. Each letter trims the pattern to what may still follow, its derivative, which nseq builds as a tree of tests on the next letter. This pattern has just three leftovers: two squares and a pit.
- What happens when the letters run out before anything goes wrong?
- The gate asks one thing of the last stamp: can it match the empty word? That test is nullability. Here it can, so the gate opens; a word that ends on the other square stays out.
- And when a letter leaves nothing at all?
- Then the plank is a trapdoor: no word of the pattern starts that way. The search drops its current case, a search node, at once and records this membership as the reason. That conflict is cheap: two letters read, no split tried, one membership to blame.
- Real problems put variables into the word. What does the walker do with one?
- It stops. A variable could stand for any word, so there is no letter to read: the walk halts at the fog, with no verdict either way.
- Is this letter-by-letter walk the whole membership check?
- No. Under default settings, a letter count runs at the root before the search opens a node. On each node, the walk is one check in a fixed line-up, and the first conflict closes the node; witnesses wait until nothing else can split.
- So the walk is stuck on this formula. Does the solver get further?
- Yes: unsat, and the search never opens a node; the count at the root settles it. Count the letter a as you walk the board: one square holds the even counts, the other the odd ones. The next slide picks up from there.

#### Steps

- The word aab crosses the bridge: its planks are stamped a·(aa|b)*, (aa|b)* and (aa|b)*; the last stamp is nullable, so the gate opens and aab is a member. A table sets it beside aaa, whose last stamp a·(aa|b)* is not nullable, so the gate stays shut.
- The word aba: after a, the letter b leaves ∅, so its plank is a trapdoor and the walker drops into the pit. A search node card shows the membership aba ∈ (aa|b)* as the reason of the conflict that closes the node.
- The word YaY comes from X = Y·a·Y ∧ X ∈ (aa|b)*: Y is a variable, drawn as fog, so the walk halts on the start cliff with no letter read; the membership stays open, with no verdict.
- A flow diagram: under default settings a letter count runs at the root first, and a conflict there means no search node opens. With no conflict, each search node runs its checks in order: disequations, length abstractions (next slide), a precheck that asks whether the memberships share a word, the derivative scan (this walk), and witnesses, which run only as a completion.
- Back to X = Y·a·Y ∧ X ∈ (aa|b)* under default settings: the walk halts at Y with no verdict, while nseq, in one measured run, answers unsat with 0 search nodes, refuted by a letter count at the root. The two squares of the board are labelled even a's read and odd a's read. The slide asks how a letter count can refute a word the walk cannot read.

#### Reading

[
  {"type": "text", "text": "A derivative board for the regular expression (aa|b)* and, below it, a bridge of letter planks, both computed in the browser as a teaching model, not nseq output. A derivative is the regex that remains after reading one letter. The board has three squares: the start (aa|b)*, which is nullable (it accepts the empty word); a·(aa|b)*, which is not nullable; and the empty pit ∅. From (aa|b)*, the letter a moves to a·(aa|b)* and b loops back; from a·(aa|b)*, a returns to (aa|b)* and b falls into ∅; any other letter falls into ∅ from either square. Each plank is stamped with the derivative after its letter: a plank stamped ∅ is a trapdoor, a capital letter is a variable drawn as fog, and the gate at the far end opens only on a nullable derivative. In the last step the two live squares are labelled even a's read and odd a's read."},
  {"type": "table", "caption": "Words on the board", "columns": ["Word", "Path", "Verdict"], "rows": [["aab", "(aa|b)* → a·(aa|b)* → (aa|b)* → (aa|b)*", "a member: it ends on a nullable square and the gate opens"], ["aba", "(aa|b)* → a·(aa|b)* → ∅", "refuted at letter 2: an empty derivative, so the plank is a trapdoor"], ["aaa", "(aa|b)* → a·(aa|b)* → (aa|b)* → a·(aa|b)*", "not a member: it ends on a square that is not nullable and the gate stays shut"], ["YaY", "halts at Y", "no verdict: Y is a variable, so no letter is read"]]},
  {"type": "text", "text": "In nseq, the derivative of a regex is built as a tree of tests on the next letter; its leaves are the derivatives for each class of letters the regex cannot tell apart. In the Lean proof assistant, derivatives and the nullable test are proved sound and complete against a reference semantics. A search node is one case in nseq's search tree, with the facts that case assumes; an empty derivative closes the current node with a conflict whose reason is the membership. Under default settings, a letter count runs at the root before the search opens any node, and a conflict there means no node opens. Otherwise the membership checks run in a fixed order on each search node, and the first conflict closes it: disequations, length abstractions (told on the next slide), a precheck that asks whether the memberships share a word, the derivative scan drawn here, and witnesses, which run only as a completion, after the ordinary splits are exhausted."},
  {"type": "table", "caption": "Measured: 1 run, build 3d30d3a1a, snapshot 2026-12-22", "columns": ["Formula", "This walk", "nseq, default settings", "Refuted by"], "rows": [["X = Y·a·Y ∧ X ∈ (aa|b)*", "halts at Y: no verdict", "unsat, 0 search nodes", "a letter count at the root"]]},
  {"type": "text", "text": "How can a letter count refute a word the walk cannot read? The next slide, length-abstraction, answers. The board is a teaching model; the measured row reports one answer and one node count, not a cost."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow
narrative-pattern: journey, contextualization
techniques: custom:derivative-board, custom:trapdoor-walk, flow-diagram
composition: juxtaposed
animation: staged-transition, custom:marker-scan
devices: predict-reveal, direct-labels, highlight, evidence-drill

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: 1c397b987698
rubric: 3
ranked: 2026-12-25
why: Clear action title, accurate plank/trapdoor/fog walk tied to the diagram, fully labelled measured verdict and a clean hand-off to the next slide; but the held frame is a three-panel dashboard where four highlights compete (teal start box, red ∅ pit, yellow fog, teal question), and steps 0 and 4 each add more than four new items.
fix: Apply visual-language.md highlight (focus+context) at step 5: grey out the diagram and the ∅ pit, keep only the paused walker at a denser fog bank and the 'no verdict' vs 'unsat, 0 search nodes' rows lit; title: 'Each letter costs one derivative: ∅ refutes at once, a variable stops the walk'.

