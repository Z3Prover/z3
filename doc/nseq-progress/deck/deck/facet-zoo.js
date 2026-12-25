window.CracktroDeck.slide({
  id: "facet-zoo",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("facets", {
      cls: "ck-stub",
      kick: "Word facets · Release · Dense canvas grid",
      heading: "Seven more facets and three gaps",
      status: "Measured",
      quiet: "a roster to scan; the next band opens live",
      thesis: "Seven more facets and one opt-in engine cover the rest of the theory; three operator forms have no facet, and a sat answer that meets one of them becomes unknown.",
      beats: [
        {
          text: "Seven facets handle what is left: negated containment, replace-all, side assumptions, regex equations, lexicographic order, string-to-integer and higher-order sequences; five of them block a sat answer while an obligation is pending.",
          visual: "panel “Release notes 5.5.0: negated containment and higher-order sequences”; a grid of seven facet tiles with their lineup positions",
        },
        {
          text: "Three operator forms have no facet, a replace-all with a non-literal pattern and both regex replacements: when the search finds a satisfying node with one of them relevant, nseq gives up with unknown, while an unsat answer stands.",
          visual: "code-listing of the counting step; three empty tiles in the grid; notes: the count is not reported as a statistic",
        },
        {
          text: "Tiny formulas show both sides: replace-all finds x = \"aca\" after 4 splits over 10 nodes, the lexicographic facet refutes x < y and y < x at the root, and a regex replacement answers unknown although its search found a satisfying node.",
          visual: "notes: z2, z4 and z3 on the 5.5.0 release; each tile flips to its answer",
        },
        {
          text: "Negated containment carries the latest fixes: one pull request reports 5 invalid sat answers before its pruning fix and 1 unsat and 4 unknown after it, and a completion step added after the release decided 252 checks in 225 of 5448 inputs.",
          visual: "notes: the two pull requests and their dates (#11788, #12080); the z6 tile shows its answer at the snapshot",
        },
        {
          text: "Why it matters: the zoo is where the Lean model ends: one of the eight is modelled directly, two in part, and five have no model.",
          visual: "notes: lean/README.md lists the regex-equation and negated-containment facets as not modelled; the grid greys five tiles",
        },
      ],
      intro: [
        ["Layout", "Dense canvas grid: one tile per facet, with its tiny formula and answer"],
        ["World", "facet-tile search tree"],
        ["Rendering", "one release-notes panel; the Lean coverage is cited in notes."],
      ],
      limits: [
        "The z6 tile shows the answer at the snapshot (sat, after a fix that came after 5.5.0); the release answered unknown.",
        "z1 and z5 show only the simplifier bypass: they never reach their facet.",
        "The equation-approximation engine is opt-in and off by default; its 294 calls checked nothing.",
        "The give-up counter is not a statistic; the slide shows its effect, not a count.",
      ],
      chips: [
        {
          label: "theory_nseq: the seven facets beside words, memberships and powers",
          badge: "C++",
          tip: "Seven facets and one engine handle what is left beside word equations, memberships and powers.",
          lit: "1",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L195-L201",
        },
        {
          label: "theory_nseq::relevant_eh: the replacements without a facet",
          badge: "C++",
          tip: "Three operator forms have no facet: str.replace_all whose pattern is not a non-empty literal, str.replace_re and str.replace_re_all; the rewriter leaves the two regex replacements unchanged. theory_nseq::relevant_eh counts each relevant occurrence in m_num_unhandled, a counter that backtracking…",
          lit: "2",
          ev: "ev-giveup",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L789-L792",
        },
        {
          label: "Two replace runs",
          badge: "Measured",
          tip: "Three tiny formulas show both sides on the 5.5.0 release. z2, replace_all(x, \"a\", \"bb\") = \"bbcbb\" with |x| = 3, is sat with x = \"aca\": replace_all_facet splits 4 times on how x starts against the pattern, over 10 search nodes. z3, replace_re(x, a+, \"b\") = \"bc\", has no facet: the single search finds…",
          lit: "3",
          ev: "ev-outcome",
        },
        {
          label: "Other facet runs",
          badge: "Measured",
          tip: "The other facets decide their tiny formulas on the 5.5.0 release. z4, x < y and y < x, is unsat at the root after one call of lex_propagation, whose cycle detection turns the strict cycle into a conflict. z7, not contains(x, y) with |x| = |y| + 1 and x, y ∈ a*, is unsat at the root after one call…",
          lit: "3",
          ev: "ev-activity",
        },
        {
          label: "seq_ncontains_facet.h: ncontains_equal_split",
          badge: "C++",
          tip: "Negated containment is the facet with the latest fixes.",
          lit: "4",
          ev: "ev-ncontains",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ncontains_facet.h?plain=1#L28-L32",
        },
        {
          label: "lean/README.md: req_facet and ncontains_facet not modelled",
          badge: "Markdown",
          tip: "One of the eight is modelled directly: EqApprox.lean proves the refutations of eq_approx_split sound. Two are covered in part.",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382",
        },
      ],
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0: negated containment and higher-order sequences",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: negated containment and higher-order sequences",
            file: "RELEASE_NOTES.md",
            first: 64,
            lines: [
              "- **Negated containment:** `ncontains_facet` combines arithmetic length",
              "  gates with deterministic prefix unrolling. Re-derive constraints after",
              "  substitutions and correct pruning across variable-width tokens.",
              "  https://github.com/Z3Prover/z3/pull/11788",
              "- **Higher-order sequences:** summarize symbolic higher-order operations,",
              "  add an inductive length law for folds, propagate map-result lengths",
              "  before model unfolding, and add structural rewrites addressing the",
              "  remaining sequence higher-order timeouts.",
              "  https://github.com/Z3Prover/z3/pull/11855, https://github.com/Z3Prover/z3/pull/11911,",
              "  https://github.com/Z3Prover/z3/pull/11850, https://github.com/Z3Prover/z3/pull/11853",
            ],
            mark: [64, 68],
            note: "Release notes for 5.5.0: the items on negated containment and on higher-order sequences, two of the seven facets.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L64-L73",
          }),
        },
      ],
      dense: true,
    });
    return { group: "facets", notes: "What: Storyboard stub for Seven more facets and three gaps: Dense canvas grid: one tile per facet, with its tiny formula and answer.\nWhy: Seven more facets and one opt-in engine cover the rest of the theory; three operator forms have no facet, and a sat answer that meets one of them becomes unknown.\nWhen: Quiet: a roster to scan; the next band opens live", el: sb.el, ...sb.hooks };
  },
});
