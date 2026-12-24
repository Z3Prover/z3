window.CracktroDeck.slide({
  id: "feature-one-tree",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("features", {
      cls: "ck-stub",
      kick: "Features · Build · Story-driven graph explorer",
      heading: "One tree, many facets",
      status: "Composite",
      live: {
        lever: "add a constraint of another kind to a tiny formula (a membership or a length bound)",
        observable: "a new tile appears on the same node card; a split then tries each branch in turn and undoes it afterwards",
        prediction: "does a new kind of constraint get a solver of its own or a tile on the same node?",
      },
      thesis: "Every constraint kind is a facet tile on the same node; propagation runs all plugins to a fixpoint, and a split explores branches by recursion, undoing each.",
      beats: [
        { text: "A node is a card with one tile per facet: word equations, memberships, powers and the rest." },
        {
          text: "Plugins run in registration order, round after round, until nothing changes, a conflict appears or a round cap is reached.",
        },
        { text: "When propagation stops, one split commits; each branch recurses and its scope is popped afterwards." },
        {
          text: "Edges that eliminate a variable or decide arithmetic stay at the same depth; only edges that introduce fresh variables go one level deeper.",
        },
      ],
      intro: [["Layout", "Story-driven graph explorer: one node card with its facet tiles, split into children"]],
      limits: [
        "No plugin counts: the later bands name them.",
        "No claim that the search always answers: a depth bound and give-up exist.",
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
          label: "stx::search_tree::propagate_to_fixpoint",
          badge: "C++",
          tip: "Each visit first runs the propagation plugins in registration order, round after round, until a round changes nothing, a plugin reports a conflict, or a round cap is reached; the cap grows with the number of propagators and facets.",
          lit: "2",
          ev: "st-propagate",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1096-L1105",
        },
        {
          label: "stx::search_tree::dfs: progress edges are free",
          badge: "C++",
          tip: "dfs explores each branch of the committed split by recursion: at the same depth if its edge is a progress edge (a variable eliminated, an arithmetic decision), at depth + 1 otherwise, and pops the branch's trail scope afterwards.",
          lit: "3 4",
          ev: "st-progress-edges",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1306-L1313",
        },
      ],
      panels: [],
    });
    return { group: "features", notes: "What: Storyboard stub for One tree, many facets: Story-driven graph explorer: one node card with its facet tiles, split into children.\nWhy: Every constraint kind is a facet tile on the same node; propagation runs all plugins to a fixpoint, and a split explores branches by recursion, undoing each.\nWhen: Live: add a constraint of another kind to a tiny formula (a membership or a length bound); predict: does a new kind of constraint get a solver of its own or a tile on the same node?", el: sb.el, ...sb.hooks };
  },
});
