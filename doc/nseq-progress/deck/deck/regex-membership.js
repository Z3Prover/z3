window.CracktroDeck.slide({
  id: "regex-membership",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("regex-engine", {
      cls: "ck-stub",
      kick: "Regex engine · Establisher · Story-driven trace explorer",
      heading: "Memberships by derivatives",
      status: "Measured",
      live: {
        lever: "type a word",
        observable: "the marker steps square by square and turns red on an empty or dead square",
        prediction: "is the word in the language, and where does the scan stop?",
      },
      thesis: "nseq checks regex memberships with derivatives: a word's leading letters step the regex, an empty or dead state refutes, and counting checks can refute before the scan.",
      beats: [
        {
          text: "A derivative is the regex that remains after reading a letter; one symbolic engine computes them as a tree over character classes, in two modes: plain cofactors, and light Antimirov cofactors that split unions into arms.",
          visual: "code-listing of the derivative engine's header; the board's squares are regex states and its arrows letter classes",
        },
        {
          text: "Membership propagation, the 8th of twelve propagators, runs six steps in order, any of which can close the node: disequation rules, a letter-count refutation, length bounds and the length set, a precheck, the derivative scan, and witnesses, which run only as a completion.",
          visual: "code-listing of the propagation steps; six stations along the board's edge, the last drawn apart as a completion",
        },
        {
          text: "The scan steps each plain membership by its word's leading letters and refutes as soon as a derivative is empty; when the letters run out, the nullable test decides, and a state that cannot reach acceptance is refuted as dead.",
          visual: "code-listing of the scan; live: type a word and the marker moves square by square, turning red on an empty or dead square",
        },
        {
          text: "With proofs off, a letter-count check and a membership ask run at the root before any search; with proofs on both are skipped there and the search decides in its first node, the letter-count check still running inside propagation.",
          visual: "notes: m6 and m1, 0 search nodes with proofs off and 1 with proofs on; the proofs-on runs also skip the seq-regular pass, so the pair mixes two effects",
        },
        {
          text: "Why it matters: the Lean development proves the derivatives correct against a reference semantics and the light Antimirov cofactors sound and complete, and maps each propagation step to a Lean statement.",
          visual: "panel “lean/README.md: Sequence and regex semantics (Z3SeqProofs)”; notes: 49 declarations in three modules",
        },
      ],
      intro: [
        ["Layout", "Story-driven trace explorer: a membership traced across the derivative board"],
        ["World", "derivative board"],
        [
          "Rendering",
          "derivative and scan code appear as code-listing lines; Markdown excerpts inside .lean files are not panels; the panel is the lean/README.md excerpt.",
        ],
      ],
      limits: [
        "A proofs-on vs proofs-off comparison also skips the seq-regular preprocessing pass, so it mixes two effects; the slide reports node counts only, never a cost.",
        "With proofs on, the letter-count check still runs inside propagation; only the root shortcuts are skipped.",
        "The witness step is drawn as a completion, not as part of every round.",
      ],
      chips: [
        {
          label: "seq::derive: the symbolic derivative engine",
          badge: "C++",
          tip: "The membership checks take their derivatives from seq::derive, the symbolic derivative engine that the rewriter owns. It represents δ(r) as an ITE-tree over character predicates; the leaves are the Brzozowski derivatives for each class of characters the regex cannot tell apart.",
          lit: "1",
          ev: "ev-derive",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_derive.h?plain=1#L45-L53",
        },
        {
          label: "mem_propagation::propagate: letter count, then lengths",
          badge: "C++",
          tip: "mem_propagation, the 8th of twelve propagators, runs six steps in order on the memberships of a node, and each step can end the node with a conflict: two disequation rules (only when the eq facet is satisfied and the mem facet is structurally satisfied), the letter-count refutation, the length loop…",
          lit: "2",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L699-L706",
        },
        {
          label: "mem_propagation::propagate: derivatives by units",
          badge: "C++",
          tip: "The scan works on derivatives. It derives the regex of each plain membership by the leading unit tokens of its word, concrete characters through seq::derive in Brzozowski mode and symbolic ones through the rewriter, and reports a conflict as soon as a derivative is empty.",
          lit: "3",
          ev: "ev-scan",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L813-L821",
        },
        {
          label: "theory_nseq::final_check_eh: the root shortcuts",
          badge: "C++",
          tip: "With proofs off, theory_nseq::final_check_eh tries two shortcuts at the root before any search: the letter-count refutation and mem_leaf_split::root_refute (when smt.seq.monadic_leaf and smt.seq.monadic_leaf_root are on, the defaults).",
          lit: "4",
          ev: "ev-root-gate",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1442-L1451",
        },
        {
          label: "Two root refutations",
          badge: "Measured",
          tip: "On two tiny unsat formulas the root shortcuts decide before any search node when proofs are off; with proofs on, the search decides in its first node.",
          lit: "4",
          ev: "ev-outcome",
        },
        {
          label: "lean/README.md: Sequence and regex semantics (Z3SeqProofs)",
          badge: "Markdown",
          tip: "The Lean development states the regex semantics behind these checks as theorems over its own definitions: Derivatives.lean proves Brzozowski derivatives correct against a reference semantics, LightAntimirov.lean proves the light Antimirov cofactors sound and complete (lantCofs_soundA…",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L176-L182",
        },
      ],
      panels: [
        {
          lit: "5",
          title: "lean/README.md: Sequence and regex semantics (Z3SeqProofs)",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: Sequence and regex semantics (Z3SeqProofs)",
            file: "lean/README.md",
            first: 176,
            lines: [
              "The `Z3SeqProofs` library is a separate, growing Lean development providing",
              "the semantic backing for c3mv's sequence/regex engine (`src/ast/rewriter/",
              "seq_derive.*`, `src/ast/seq/seq_mem_facet.*`, `src/ast/rewriter/",
              "seq_range_predicate.*`): an `EffectiveBooleanAlgebra` (EBA) typeclass, a",
              "closed regex type `RE` with reference language semantics, Brzozowski",
              "derivatives (`null`/`derivative`) proved sound and complete against that",
              "semantics, a concrete EBA instance modeling `seq::range_predicate`",
            ],
            mark: [176, 177, 180, 181],
            note: "The Lean README introduces Z3SeqProofs as the semantic backing of the derivative engine and the mem facet, with derivatives proved sound and complete.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L176-L182",
          }),
        },
      ],
      dense: true,
    });
    return { group: "regex-engine", notes: "What: Storyboard stub for Memberships by derivatives: Story-driven trace explorer: a membership traced across the derivative board.\nWhy: nseq checks regex memberships with derivatives: a word's leading letters step the regex, an empty or dead state refutes, and counting checks can refute before the scan.\nWhen: Live: type a word; predict: is the word in the language, and where does the scan stop?", el: sb.el, ...sb.hooks };
  },
});
