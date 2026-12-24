window.CracktroDeck.slide({
  id: "inspiration-one-search",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("inspiration", {
      cls: "ck-stub",
      kick: "Inspiration · Concept manifesto",
      heading: "From a cascade to one search",
      status: "Composite",
      live: {
        lever: "add constraints of three kinds to one node",
        observable: "all of them land as tiles on one node and a refutation closes it with one core",
        prediction: "one solver per kind, or one search for all?",
      },
      thesis: "The problem is a cascading sequence of solvers; the answer is one search with every facet on the same node and every fact keeping its dependencies.",
      beats: [
        { text: "The classic solver's own outline describes “A cascading sequence of solvers”." },
        { text: "nseq answers with one tree: every facet works on the same node, round after round." },
        { text: "Every fact keeps its dependencies, so a refuted node closes with one core of the assumptions it used." },
      ],
      intro: [["Layout", "Concept manifesto: the problem and the answer, with the facet-tile tree as the live answer"]],
      limits: [
        "Architecture, not performance: no speed comparison with the classic solver.",
        "The quote is the classic solver's own description at its last release.",
      ],
      chips: [
        {
          label: "theory_seq.cpp outline at z3-5.4.2",
          badge: "C++",
          lit: "1",
          href: "https://github.com/Z3Prover/z3/blob/5ee7c01cfb9cf7d8e9015f68ea8f2562741c14e7/src/smt/theory_seq.cpp?plain=1#L16-L18",
          tip: "The classic solver's source file, at its last release, outlines the solver as a cascading sequence of solvers.",
        },
        {
          label: "stx::search_tree::propagate_to_fixpoint",
          badge: "C++",
          tip: "Each visit first runs the propagation plugins in registration order, round after round, until a round changes nothing, a plugin reports a conflict, or a round cap is reached; the cap grows with the number of propagators and facets.",
          lit: "2",
          ev: "st-propagate",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1096-L1105",
        },
        {
          label: "stx::search_tree::dfs: joining the conflicts",
          badge: "C++",
          tip: "Every leaf conflict, a cache hit included, pushes its dependency onto the root node's m_conflict_deps; when all branches of a node fail, dfs joins that whole vector into the node's conflict dependency.",
          lit: "3",
          ev: "dc-aggregation",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1332-L1340",
        },
      ],
      panels: [],
    });
    return { group: "inspiration", notes: "What: Storyboard stub for From a cascade to one search: Concept manifesto: the problem and the answer, with the facet-tile tree as the live answer.\nWhy: The problem is a cascading sequence of solvers; the answer is one search with every facet on the same node and every fact keeping its dependencies.\nWhen: Live: add constraints of three kinds to one node; predict: one solver per kind, or one search for all?", el: sb.el, ...sb.hooks };
  },
});
