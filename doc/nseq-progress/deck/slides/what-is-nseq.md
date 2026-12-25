### seq, nseq or auto: string equalities and memberships land in nseq's root node {#what-is-nseq}

#### Summary

Where strings go inside Z3: at setup, smt.string_solver's values seq, nseq and auto each install nseq (empty installs a stub solver, none no string solver; 5.5.0 removed the legacy string solver). The SMT core then routes string equalities and regex memberships to nseq, which takes them in as word equations and membership constraints at the root node of its search tree.

#### Keywords

nseq, string solver, smt.string_solver, setup, SMT core, theory solver, word equation, membership constraint, root node, search tree, Z3 5.5.0

#### Captions

- The opening walked a small formula through a search tree. Before its strings can go anywhere, which solver is waiting for them?
- Nothing yet. Z3 installs its string solver at setup, and one option, smt.string_solver, decides which. Until setup reads that option, the slot stays empty.
- So when does Z3 read the switch?
- Once, at setup, before any atom reaches a theory. Its default, nseq, installs the nseq solver, and the choice holds for the whole run: the switch wires a solver in; it never sorts atoms.
- Scripts written for the legacy solver still set seq. Why do they still run?
- 5.5.0 removed the legacy solver but kept the value seq as another name for nseq, so seq, nseq and auto all install it. Only empty and none differ: empty installs a stub solver, none no string solver at all.
- Now the formula's atoms flow. Who takes the equality and the membership?
- The SMT core hands each atom to the theory that owns its family. Both are seq-family atoms, so both reach nseq: the switch only picked the owner, and the routing does the rest.
- In what form does nseq take them in?
- In shapes its search can work on directly. Cut into tokens, here characters and variables, the equality becomes a word equation; a false membership enters with its regex complemented, so a negated membership becomes an ordinary one.
- Why does it matter where they land?
- Because nseq's search starts there: every branch it explores grows from the root node. But how can one node hold an equation and a membership side by side? Opening it comes next.

#### Steps

- Setup reads the switch once: the knife latch snaps shut with the knob still on nseq, the default; the weld and the cable light and nseq drops into the string solver slot, its lamp lit.
- A screwed plate marks the legacy solver, removed in 5.5.0; the knob sweeps seq, nseq and auto, a spark runs over the weld into nseq at each stop and nseq stays installed; then empty, wired to a stub solver, and none, with no solver, appear.
- The SMT-LIB card arrives and the SMT core routes its equality and membership, both seq-family atoms, along the line to nseq; the other theories hang dark off the core, and the switch, its job done, fades to grey.
- nseq takes both in: the equality prints as the word equation X a b = b a X, a cell per token, and the membership as the slip X ∈ a*.
- The tape and the slip drop into the root node, the start of nseq's search tree, on a card tabbed inside nseq: a close-up of nseq's inside, joined to the nseq box by dashed callout lines; the card points to the next slide: open the node.

#### Reading

[
  {"type": "text", "text": "A wiring picture of where strings go inside Z3. The SMT core has a line to a string-solver slot that starts empty. Below it, a setup board draws the option smt.string_solver as a rotary switch: its positions seq, nseq and auto are welded by one copper strap to a single cable that runs up into the slot, because setup treats the three values alike; the knob rests on nseq, the option's default, and a knife latch on the cable stands open. Z3 reads the option once, at setup, before any atom reaches a theory: the latch closes, the cable lights and nseq, Z3's solver for strings, sequences and regexes, drops into the slot for the whole run. The switch wires a solver in; it never sorts atoms."},
  {"type": "table", "caption": "What each value of smt.string_solver installs at setup", "columns": ["Value", "Installs", "On the switch"], "rows": [["seq", "nseq", "welded to the cable into nseq; 5.5.0 kept seq as another name for nseq"], ["nseq", "nseq (the default)", "welded to the cable into nseq; the knob starts here"], ["auto", "nseq", "welded to the cable into nseq"], ["empty", "a stub string solver", "wired to a box marked stub solver"], ["none", "no string solver", "an open lead marked no solver"]]},
  {"type": "text", "text": "A screwed blank plate reads legacy solver, removed in 5.5.0: that release made nseq the default and removed the legacy string solver. Any other value of the option is rejected; what the stub and none mean in full comes on string-solver-selection. From the routing step on, a card shows the example script: a string x, an equality and a regex membership."},
  {"type": "code", "text": "(declare-const x String)\n(assert (= (str.++ x \"ab\") (str.++ \"ba\" x)))\n(assert (str.in_re x (re.* (str.to_re \"a\"))))"},
  {"type": "table", "caption": "What each step shows", "columns": ["Step", "On stage", "Result"], "rows": [["Entry", "The SMT core, the empty string-solver slot and the switch, its latch open and its knob on nseq.", "No string solver is installed yet."], ["Setup", "The latch snaps shut with the knob unmoved; the weld and the cable light and nseq drops into the slot, its lamp lit.", "The option is read once, and its default installs nseq for the whole run."], ["Sweep", "The legacy plate appears; the knob visits seq, nseq and auto, and at each stop a spark runs over the weld into nseq; then empty and none appear on their own leads.", "seq, nseq and auto all install nseq; empty installs a stub solver and none no string solver."], ["Routing", "The script card arrives; the SMT core routes its equality and its membership, labelled seq-family atoms, along the line to nseq, while the other theories (arithmetic, bit-vectors, arrays, datatypes) stay dark and the switch fades to grey.", "Both atoms belong to the seq family, so both reach nseq: the switch only chose the owner."], ["Intake", "nseq prints the equality as a tape of token cells, X a b = b a X, and the membership as a slip, X ∈ a*.", "The equality becomes a word equation over characters and variables, and the membership a membership constraint; a false membership would enter with its regex complemented."], ["Root node", "The tape and the slip drop into a card tabbed inside nseq, a close-up of nseq's inside that dashed callout lines join to the nseq box; the card reads next: open the node.", "Both now sit in the root node, the start of nseq's search tree, which nseq builds and holds itself."]]},
  {"type": "text", "text": "A search node is one case in nseq's search tree, with the facts that case assumes; the root node is the first, and every branch the search explores grows from it. The tape writes the script's variable x as X, the deck's notation for a variable, and keeps the script's order. Preprocessing can remove an equality before the SMT core reports it, so not every equality in a script reaches the root. How can one node hold an equation and a membership side by side? The next slide, feature-one-tree, answers."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, hierarchy
narrative-pattern: overview-to-detail, transformation
techniques: illustration, flow-diagram
composition: single
animation: staged-transition
continuity: the root-node card, a close-up of nseq's inside that catches the tape and the slip, sets up feature-one-tree's node card and its facet tiles

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: 946cd5b4f1eb
rubric: 3
ranked: 2026-12-25
why: Strong: the action title states both the alias finding and where the constraints land; each of the six build states (empty slot → nseq wired in → stub, no-solver and legacy plate → seq-family atoms routed → word equation and membership tiles → root node) answers its caption's question and leads into feature-one-tree; the selector dial with seq, nseq and auto joined onto one cable into nseq is a truthful image of the aliasing you can sketch from memory (boringness 1); the dashed zoom lines from nseq's now-bare right edge clearly show the root node as nseq's inside; claims have Show evidence buttons. Weak: the final frame is still dense (about 10 groups and five evidence buttons), and the dimmed dial panel is still the largest shape, competing with the root-node payoff at the right edge.
fix: Apply the overview-to-detail pattern as a focus pass: after step 3, shrink the dial panel to a small faded plate under nseq and enlarge the root-node close-up so the word equation and membership are the single focal point; new title: 'seq, nseq and auto all wire in nseq, so string equalities and memberships start at its root node'.

