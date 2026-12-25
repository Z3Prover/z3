window.CracktroDeck.slide({
  id: "models-from-snapshots",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Release · Scenario console",
      heading: "Models from snapshots",
      status: "Illustrative",
      live: {
        lever: "a refusal-rate slider (illustrative rates)",
        observable: "rounds and returned letters before the round closes",
        prediction: "what happens to the rounds when the core refuses more proposals?",
      },
      thesis: "A model comes from the snapshot of the sat leaf; nseq answers sat only after the SMT core accepts every proposal pinned to it, and a new arithmetic fact discards a pending snapshot.",
      beats: [
        {
          text: "A string value is assembled from the snapshot of the satisfying leaf: the substitution that eliminated the variable gives its tokens, or else the term's own units do.",
          visual: "panel “Release notes 5.5.0: the winning branch”; the leaf's snapshot is sealed into an envelope",
        },
        {
          text: "Before answering sat, the final check posts the leaf's length values, assumptions and exponents to the SMT core; nseq answers done only when the core holds all of them, and a refused one goes back into the search.",
          visual: "code-listing of the pinning step; live: the viewer raises the refusal rate and counts rounds and returned letters before the round closes (notes: rates are illustrative)",
        },
        {
          text: "A new arithmetic fact that reaches the sequence side discards a pending snapshot unless it is one of the pending assumptions; without that guard a model could come from a leaf that never saw the fact.",
          visual: "code-listing of the discard; a late letter voids the sealed envelope",
        },
        {
          text: "Why it matters: on the release both traced sat formulas give models the command line validates, yet on 2026-12-22 a gap remains: a token whose length only the arithmetic fixed can receive a string of another length.",
          visual: "notes: 4 of 4 and 6 of 7 assertions true, 1 left unevaluated by the API (it holds by hand); the gap is paraphrased with its date, without issue titles",
        },
      ],
      intro: [
        ["Layout", "Scenario console: the refusal-rate lever and the post counter beside the sat leaf"],
        ["World", "registered post"],
      ],
      limits: [
        "Illustrative: the registered-post animation models the hand-off; its refusal rates are invented and never shown as figures.",
        "The traced models come from the public 5.5.0 wheel; through the API, model validation runs only the theories' hooks, not an evaluation of every assertion.",
        "The open model gap is paraphrased with its date; recheck its state before publishing and rewrite it if the fix merges. No issue title or reporter is shown.",
      ],
      chips: [
        {
          label: "theory_nseq::mk_value: tokens from the snapshot",
          badge: "C++",
          tip: "mk_value builds a string from the snapshot of the satisfying leaf: when the leaf's equation facet eliminated the variable, its substitution gives the tokens, otherwise the term's own concatenation units do; seq_model_value_proc then assembles the value from literal tokens and the model values of…",
          lit: "1",
          ev: "ms-snapshot",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1176-L1184",
        },
        {
          label: "theory_nseq::final_check_eh: pinning lengths",
          badge: "C++",
          tip: "Before answering sat, final_check_eh pins the leaf: for each relevant sequence term of the theory whose length has a value in the leaf's arithmetic model, a length literal is proposed to the SMT core, together with the assumption facet's assumptions and the exponent values.",
          lit: "2",
          ev: "ms-pin",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1562-L1571",
        },
        {
          label: "theory_nseq::flush_assigned_literals: snapshot discard",
          badge: "C++",
          tip: "A pending snapshot is discarded when a new arithmetic fact reaches the sequence backend, unless the fact is one of the pending assumptions; otherwise a model could be built from a leaf that never saw the fact, as happened after a push before #11987.",
          lit: "3",
          ev: "ms-guard",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L996-L1000",
        },
        {
          label: "Model checks",
          badge: "Measured",
          tip: "On the 5.5.0 release both traced sat formulas give models whose assertions evaluate to true, except one word equation over power terms that the API evaluator leaves unevaluated (it holds: both sides are powers of \"ab\"); the command line with model_validate=true accepts both models.",
          lit: "4",
          ev: "ms-trace",
        },
        {
          label: "theory_nseq::mk_value: length-correct fresh values",
          badge: "C++",
          tip: "Tokens the leaf leaves unconstrained get a fresh value of the right length: the length comes from the leaf's solver facet, and a fresh string of another length is replaced by a distinct marker character followed by repeated a's, so two such tokens never coincide by accident.",
          lit: "4",
          ev: "ms-fresh",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1189-L1198",
        },
        {
          label: "PR #12163",
          badge: "PR",
          tip: "Open gap on 2026-12-22: a token with no length in the leaf's solver facet, although arithmetic fixed one (for example a substring at a fixed offset), gets a string of a different length and the model is invalid.",
          lit: "4",
          ev: "ms-gap",
          href: "https://github.com/Z3Prover/z3/pull/12163",
        },
      ],
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0: the winning branch",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: the winning branch",
            file: "RELEASE_NOTES.md",
            first: 46,
            lines: [
              "  substitutions pay only for constraints they change.",
              "- Preserve the winning branch after `sat` for model extraction. Return",
              "  to the base level when the next `solve()` call begins.",
            ],
            mark: [47, 48],
            note: "The search keeps the winning branch after sat for model extraction.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L46-L48",
          }),
        },
      ],
    });
    return { group: "into-nseq", notes: "What: Storyboard stub for Models from snapshots: Scenario console: the refusal-rate lever and the post counter beside the sat leaf. The planned visual is illustrative.\nWhy: A model comes from the snapshot of the sat leaf; nseq answers sat only after the SMT core accepts every proposal pinned to it, and a new arithmetic fact discards a pending snapshot.\nWhen: Live: a refusal-rate slider (illustrative rates); predict: what happens to the rounds when the core refuses more proposals?", el: sb.el, ...sb.hooks };
  },
});
