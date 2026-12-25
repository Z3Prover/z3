window.CracktroDeck.slide({
  id: "open-problems",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("finale", {
      cls: "ck-stub",
      kick: "Finale · Story-driven graph explorer",
      heading: "Open branches, each named",
      status: "Illustrative",
      live: {
        lever: "filter the dashed branches by kind",
        observable: "the named gaps per kind on the opening tree",
        prediction: "which kind has the most branches?",
      },
      thesis: "The tree is not closed yet, but every open branch is named: post-release issues, fixed limits that end in unknown, proofs that stop before an outside checker, and C++ the Lean model does not cover yet.",
      beats: [
        {
          text: "Eight of the eleven issues filed after the release are open: two invalid models, a crash, two unknown answers and three timeouts or slowdowns; two have a fix waiting and one is partly addressed.",
          visual: "notes: issue numbers by kind, no titles, no reporters; no public performance comparison with the legacy solver exists yet; eight dashed branches hang from the tree, two with a fix tag",
        },
        {
          text: "Where nseq answers unknown: the final check gives up on operators it cannot model, on unmet higher-order constraints and on an undecided search, and its search limits are fixed in code, none of them a parameter.",
          visual: "code-listing of the empirical node budget with its pinned link; notes: search depth 100, fixed-length enumeration up to length 20, a second search with the first search's nodes plus 256, 100 conflicts for the arithmetic sub-solver",
        },
        {
          text: "With precise proofs on master, the remaining proof work is named: cache hits and the shortcuts proof mode switches off have no proof yet, the proof terms lack split exhaustiveness, rule parameters and skolem definitions, and no export reaches an outside checker.",
          visual: "notes: the list the precise-proofs change (#12199) leaves out, and the exporter's missing string case; a dashed branch runs from the proof node to an outside checker",
        },
        {
          text: "The Lean model does not cover everything yet: powers, regex equations and disequations, containment disequations, word templates and model construction are listed as not modelled, and the higher-order, lexicographic and replace-all facets are not mentioned.",
          visual: "panel “lean/README.md: not modelled yet”; the uncovered facet tiles stay grey on the tree",
        },
        {
          text: "Why it matters: none of the open branches is vague: each issue has a number, each limit a place in the code, each proof gap a named missing piece, and each Lean gap a named facet or construction.",
          visual: "the opening tree returns (callback to the title) with every named gap as a dashed branch on the node it concerns; the reader filters the branches by kind, issues, limits, proofs or Lean, and first guesses which kind has the most; notes: the progress-report link, which closes the deck",
        },
      ],
      intro: [
        ["Layout", "Story-driven graph explorer: the opening tree returns with its open branches dashed"],
        ["World", "facet-tile search tree"],
        [
          "Rendering",
          "one Markdown panel (lean/README.md: not modelled yet, used only here); the node budget appears as a code-listing; issue numbers go to notes without titles or reporters.",
        ],
      ],
      limits: [
        "Illustrative: no measured effect is claimed; issue states as read at the snapshot; the slide promises no dates.",
        "Held for the maintainer gate: the configuration findings found in the code but not yet filed carry no beat, and the slide works without them.",
        "No speed claim: no public comparison with the legacy solver exists, and the timeouts are user reports.",
        "Reopen when a cache hit gets a proof, a sequence fragment reaches the exporter, a fixed limit becomes a parameter, or an open issue closes.",
      ],
      chips: [
        {
          label: "Open correctness issues",
          badge: "Measured",
          tip: "Correctness: 8 of the 11 post-release issues are open: 2 invalid models (#12135, with the proposed fix #12163, and #12170), 1 crash after pop (#12159, proposed fix #12164), 2 unknown answers (#12040, partly addressed by #12049, and #12145) and 3 timeouts or slowdowns (#11977, #12175, #12200).",
          lit: "1 5",
          ev: "op-correctness",
        },
        {
          label: "lean/README.md: SplitAlgebra",
          badge: "Markdown",
          tip: "Performance: there is no public comparison of nseq with the legacy solver yet.",
          lit: "1",
          ev: "op-performance",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L399-L403",
        },
        {
          label: "theory_nseq::search_equal_lengths: an empirical node budget",
          badge: "C++",
          tip: "Completeness: theory_nseq's final check gives up (FC_GIVEUP, reported as unknown) when the search finds a solution but an unhandled operator occurs (replace_re, replace_re_all, or replace_all whose pattern is not a non-empty string literal) or a higher-order constraint is not satisfied, when it…",
          lit: "2 5",
          ev: "op-completeness",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1723-L1730",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "Proofs and certification: #12199 (merged 2026-12-21) made nseq's proofs precise (covered premises, core closures) and lists what stays open: the unsat cache and the other features nseq turns off with proofs, split exhaustiveness, rule parameters and skolem definitions in the proof terms, and…",
          lit: "3 5",
          ev: "op-proofs",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
        {
          label: "lean/README.md: not modelled yet",
          badge: "Markdown",
          tip: "Lean model coverage: lean/README.md lists what the NSeq model does not cover yet: powers (seq.power) and their merging, the reductions of reduce_eq that only its contract covers, regex equations and disequations (req_facet), str.contains disequations (ncontains_facet), word_template_propagation and…",
          lit: "4 5",
          ev: "op-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "4",
          title: "lean/README.md: not modelled yet",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: not modelled yet",
            file: "lean/README.md",
            first: 377,
            lines: [
              "The model of the engine assumes that a plugin raises at most one conflict",
              "per call and that the iterators raise none. Not modelled yet: powers",
              "(`seq.power`) and their merging (`merge_adjacent`), the reductions of",
              "`reduce_eq` that only its contract covers, regex equations and",
              "disequations (`req_facet`), `str.contains` disequations",
              "(`ncontains_facet`), `word_template_propagation`, and model construction.",
            ],
            mark: [378, 379, 381, 382],
            note: "The README's own list of what the NSeq model leaves out.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382",
          }),
        },
      ],
      dense: true,
    });
    return { group: "finale", notes: "What: Storyboard stub for Open branches, each named: Story-driven graph explorer: the opening tree returns with its open branches dashed. The planned visual is illustrative.\nWhy: The tree is not closed yet, but every open branch is named: post-release issues, fixed limits that end in unknown, proofs that stop before an outside checker, and C++ the Lean model does not cover yet.\nWhen: Live: filter the dashed branches by kind; predict: which kind has the most branches?", el: sb.el, ...sb.hooks };
  },
});
