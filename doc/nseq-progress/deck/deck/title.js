window.CracktroDeck.slide({
  id: "title",
  scope: true,
  build: ({ storyboard, TITLE }) => {
    const sb = storyboard("title", {
      cls: "ck-stub",
      kick: "Title · custom",
      heading: TITLE,
      status: "Composite",
      live: {
        lever: "step the search of a tiny public unsat formula, a word equation with a membership, node by node",
        observable: "the tree grows, closes red, and the red closure names the assumptions it rests on",
        prediction: "sat or unsat?",
      },
      thesis: "nseq solves strings as one search over facets whose facts carry their dependencies: refutations become conflict clauses, the cache reuses refuted cores, proof steps become checkable obligations, and a Lean model proves the walk sound under stated assumptions.",
      beats: [
        { text: "One root node: a word equation and a membership sit as two tiles on the same card." },
        { text: "Each step propagates or splits; the tree grows node by node until every branch is refuted." },
        { text: "The closure turns red and names the SMT literals it rests on; that set becomes one conflict clause." },
      ],
      intro: [["Layout", "custom: live title tree"]],
      limits: ["Node counts are for tiny formulas only and stay in notes.", "The title shows the walk, not its proof."],
      chips: [
        {
          label: "Two search traces",
          badge: "Measured",
          tip: "Two tiny public formulas show the size of a search: the unsat one closes with three nodes and one conflict clause, the sat one needs six nodes and two final checks.",
          lit: "1 2",
          ev: "st-trace",
        },
        {
          label: "theory_nseq::report_conflict: leaves to literals",
          badge: "C++",
          tip: "After an unsat search, final_check_eh passes the root's conflict dependency to report_conflict, which linearizes it: an odd leaf adds the negation of its SMT assumption (the negated literal; for an e-graph equality the negated equality, for a disequality the equality), an even leaf adds its negated…",
          lit: "3",
          ev: "dc-report-conflict",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1095-L1104",
        },
      ],
      panels: [],
      title: true,
      sub: "One search for strings",
    });
    return { group: "title", notes: "What: Storyboard stub for nseq: Z3's sequence solver: custom: live title tree.\nWhy: nseq solves strings as one search over facets whose facts carry their dependencies: refutations become conflict clauses, the cache reuses refuted cores, proof steps become checkable obligations, and a Lean model proves the walk sound under stated assumptions.\nWhen: Live: step the search of a tiny public unsat formula, a word equation with a membership, node by node; predict: sat or unsat?", el: sb.el, ...sb.hooks };
  },
});
