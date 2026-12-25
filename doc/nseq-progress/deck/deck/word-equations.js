window.CracktroDeck.slide({
  id: "word-equations",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("facets", {
      cls: "ck-stub",
      kick: "Word facets · Establisher · Physical metaphor on canvas",
      heading: "Nielsen cuts on the token tape",
      status: "Measured",
      live: {
        lever: "drag a substitution onto the tape",
        observable: "the facet tiles that hold the variable rewrite",
        prediction: "how many facets does one substitution touch?",
      },
      thesis: "nseq solves word equations by cutting tokens: a Nielsen split compares the two heads, only cuts that add a fresh variable cost depth, and each substitution is broadcast to seven facets.",
      beats: [
        {
          text: "When both heads are variables of unknown length, the Nielsen split offers five cases: either variable empty, the two equal, or one extending the other; only the two extensions introduce a fresh variable and cost depth.",
          visual: "code-listing of the Nielsen cases; scissors cut the tape five ways and the two extension cuts step down a level",
        },
        {
          text: "Against a block of characters, the variable is first set empty, then to each proper prefix of the block, and last to the whole block followed by a fresh variable, the only branch that costs depth.",
          visual: "code-listing of the block split; the cut slides along the character block",
        },
        {
          text: "Every substitution goes through one broadcast: seven of the 12 registered facets rewrite their constraints with it and join its dependency.",
          visual: "panel “RELEASE_NOTES.md, 5.5.0: word equations and disequalities”; live: drag a substitution onto the tape and seven facet tiles rewrite",
        },
        {
          text: "Disequations wait in their own facet: it rewrites them as substitutions arrive, discharges one when distinct leading constants appear, and branches only as the last of the 20 split plugins.",
          visual: "code-listing of the disequation facet; a disequation card waits beside the tape until the last split",
        },
        {
          text: "Why it matters: for x·y = y·x with equal lengths and x ≠ y, a single Nielsen split decides unsat in 6 search nodes, and the Lean model proves the five-way and block splits exhaustive.",
          visual: "panel “lean/README.md: module table (word equations)”; notes: w1 on the release; 138 declarations in four modules",
        },
      ],
      intro: [
        ["Layout", "Physical metaphor on canvas: the token tape and its cuts"],
        ["World", "token tape"],
        [
          "Rendering",
          "the split rules appear as code-listing lines; Markdown excerpts inside .lean files are not panels; panels are the release-notes and lean/README.md excerpts.",
        ],
      ],
      limits: [
        "Powers are not modelled in Lean; the modelled split skips them.",
        "The second traced formula is told on powers, where its power splits belong; this slide uses w1 only.",
      ],
      chips: [
        {
          label: "word_eq_split::split: the five Nielsen cases",
          badge: "C++",
          tip: "When both heads of an equation have variable length, word_eq_split (the nielsen-split rule) offers the five Nielsen cases: v1:=eps, v2:=eps, v1:=v2 and the two extensions v1:=v2·v1' and v2:=v1·v2'. The equal and extension cases are guarded by len(v) > 0.",
          lit: "1",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L583-L587",
        },
        {
          label: "word_eq_split::split: the block split",
          badge: "C++",
          tip: "When a variable faces a block of characters, word_eq_split commits v:=eps at once, then offers v:=c1…ck for each proper prefix of the block (skipping a cut where the next character cannot match) and finally v:=c1…cn·v' with a fresh v', the only one of these branches that costs depth.…",
          lit: "2",
          ev: "ev-block",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.cpp?plain=1#L750-L759",
        },
        {
          label: "seq::subst_sink_i",
          badge: "C++",
          tip: "Substitutions reach the facets only through broadcast_subst, the single production call site of apply_subst: it calls apply_subst on every facet of the node that implements the subst_sink_i mixin; each sink rewrites its constraints and joins the substitution's dependency into them, and…",
          lit: "3",
          ev: "ev-broadcast",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L67-L75",
        },
        {
          label: "seq::deq_split",
          badge: "C++",
          tip: "Disequations live in deq_facet, which rewrites them as substitutions arrive, discharges one once distinct leading constants appear and reports a conflict when both sides become empty; deq_propagation runs it as the 2nd of twelve propagators and never branches. deq_split, the last of the twenty…",
          lit: "4",
          ev: "ev-deq",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_eq_facet.h?plain=1#L503-L507",
        },
        {
          label: "Two word-equation runs",
          badge: "Measured",
          tip: "On two tiny formulas the release build answers unsat. For x·y = y·x with |x| = |y| and x ≠ y, a single Nielsen split decides the problem in 6 search nodes.",
          lit: "5",
          ev: "ev-outcome",
        },
        {
          label: "lean/README.md: module table (word equations)",
          badge: "Markdown",
          tip: "The Lean model states these rules as theorems over its own definitions: Word.lean models token words and subst_in, EqRules.lean the substitution log, simplification and eq_split, NielsenSplit.lean the five-way and block splits (fiveWay_exhaustive, blockSplit_exhaustive) and DeqRules.lean deq_facet…",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L331-L333",
        },
      ],
      panels: [
        {
          lit: "3",
          title: "RELEASE_NOTES.md, 5.5.0: word equations and disequalities",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "RELEASE_NOTES.md, 5.5.0: word equations and disequalities",
            file: "RELEASE_NOTES.md",
            first: 49,
            lines: [
              "- **Word equations and disequalities:** `eq_facet` applies Nielsen",
              "  transformations directly to `expr_ref`/`seq_util` terms, stripping",
              "  common prefixes, making forced substitutions, and detecting symbol",
              "  clashes. A separate split plugin makes Nielsen choices. `deq_facet`",
              "  consumes broadcast substitutions to discharge disequalities or detect",
              "  conflicts without branching itself. Token-list facets share the",
              "  `subst_sink_i` substitution interface.",
            ],
            mark: [52, 53, 54, 55],
            note: "Release notes for 5.5.0: deq_facet consumes broadcast substitutions, and the token-list facets share the subst_sink_i interface.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L49-L55",
          }),
        },
        {
          lit: "5",
          title: "lean/README.md: module table (word equations)",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: module table (word equations)",
            file: "lean/README.md",
            first: 331,
            lines: [
              "| `NielsenSplit.lean` | `word_eq_split::split`: length alignment, `seq-eq-char`, the five-way split and the block split, forward and backward | `fiveWay_exhaustive`, `blockSplit_exhaustive`, `WalkInv.fiveWay`, `WalkInv.blockSplit`, `WalkInv.charEq`, `WalkInv.lengthAlign` |",
              "| `EqRules.lean` | the substitution log (`apply_subst`, `eliminate`), `simplify_equation`, `reduce_eq` (`reduce_front`, `reduce_back`, `split_bag`), `eq_split` | `NodeInv`, `elim_sound`, `ReduceSound.andThen`, `WalkInv.reduce_clash`, `WalkInv.eqSplit`, `NodeInv.solve`, `NodeInv.fiveWay` |",
              "| `DeqRules.lean` | `deq_facet` (`simplify`, `deq_propagation`, `deq_split`) and the disequations of `new_diseq_eh` | `cancelDeq_neq_iff`, `deqSplit_exhaustive`, `deqSplit_sound`, `WalkInv.deqSplit`, `NodeInv.deqSplit`, `NodeInv.deqEmptySide` |",
            ],
            mark: [331, 332, 333],
            note: "The Lean README module table maps NielsenSplit, EqRules and DeqRules to the C++ functions they model.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L331-L333",
          }),
        },
      ],
    });
    return { group: "facets", notes: "What: Storyboard stub for Nielsen cuts on the token tape: Physical metaphor on canvas: the token tape and its cuts.\nWhy: nseq solves word equations by cutting tokens: a Nielsen split compares the two heads, only cuts that add a fresh variable cost depth, and each substitution is broadcast to seven facets.\nWhen: Live: drag a substitution onto the tape; predict: how many facets does one substitution touch?", el: sb.el, ...sb.hooks };
  },
});
