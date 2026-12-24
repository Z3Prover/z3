window.CracktroDeck.slide({
  id: "search-tree",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("search-core", {
      cls: "ck-stub",
      kick: "Search core · Establisher · Story-driven graph explorer",
      heading: "Propagate, split, recurse",
      status: "Illustrative",
      live: {
        lever: "step the unsat and the sat tiny formula node by node and expand any card",
        observable: "node count, conflict clauses and final checks per formula",
        prediction: "which formula needs more nodes, the unsat or the sat one?",
      },
      thesis: "nseq searches one tree: each node propagates its facets to a fixpoint, commits one split and recurses; depth counts only edges that add fresh variables, and the bound deepens on cutoffs.",
      beats: [
        {
          text: "Each visit runs the propagation plugins in order, round after round, until nothing changes, a plugin finds a conflict, or a round cap is reached.",
          visual: "code-listing of the propagation loop; the node card's facet tiles update round by round; the cap is shown without its value",
        },
        {
          text: "Branches of a committed split are explored by recursion: an edge that eliminates a variable or decides arithmetic stays at the same depth, and only edges that introduce fresh variables go one level deeper.",
          visual: "code-listing of the recursion; progress edges are drawn flat, fresh-variable edges step down",
        },
        {
          text: "The depth bound starts at a floor and doubles up to 100 while the result is a cutoff; a node is unsat only if every branch is, and a split that gave up with branches left makes it unknown.",
          visual: "code-listing of the deepening loop; the bound line moves down on a cutoff, and the propagated root stays in place",
        },
        {
          text: "Why it matters: every later slide is a step of this walk; on two tiny public formulas it takes 3 nodes and one conflict clause to refute, and 6 nodes and two final checks to satisfy.",
          visual: "notes: the trace setup; live: step through t1 and t2 node by node and expand any card",
        },
      ],
      intro: [
        ["Layout", "Story-driven graph explorer: the facet-tile search tree of a tiny formula"],
        ["World", "facet-tile search tree"],
      ],
      limits: [
        "Illustrative: the tree is drawn from two tiny traced formulas; it shows structure, not cost.",
        "Deepening rounds do not restart from the input state (root propagation is not scoped), so they are drawn as one growing tree, not as clean restarts; the round cap is shown without its value.",
        "The substitution broadcast is told on word-equations only.",
      ],
      chips: [
        {
          label: "stx::search_tree::propagate_to_fixpoint",
          badge: "C++",
          tip: "Each visit first runs the propagation plugins in registration order, round after round, until a round changes nothing, a plugin reports a conflict, or a round cap is reached; the cap grows with the number of propagators and facets.",
          lit: "1",
          ev: "st-propagate",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1096-L1105",
        },
        {
          label: "stx::search_tree::dfs: progress edges are free",
          badge: "C++",
          tip: "dfs explores each branch of the committed split by recursion: at the same depth if its edge is a progress edge (a variable eliminated, an arithmetic decision), at depth + 1 otherwise, and pops the branch's trail scope afterwards.",
          lit: "2",
          ev: "st-progress-edges",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1306-L1313",
        },
        {
          label: "stx::search_tree::solve: iterative deepening",
          badge: "C++",
          tip: "solve() calls dfs from the root with a depth bound that starts at a floor and doubles, clamped to the maximum, while the result is a depth cutoff; unknown stops the loop. theory_nseq sets the maximum to 100 and, before each search, the floor to the number of assigned SMT literals it has scanned…",
          lit: "3",
          ev: "st-deepening",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1556-L1563",
        },
        {
          label: "stx::search_tree::dfs: no unsat from a partial search",
          badge: "C++",
          tip: "A node is unsat only if every branch is: a child at the depth bound makes it a cutoff (retried deeper), an unknown child or a split iterator that gave up with branches left makes it unknown.",
          lit: "3",
          ev: "st-gave-up",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1319-L1325",
        },
        {
          label: "Two search traces",
          badge: "Measured",
          tip: "Two tiny public formulas show the size of a search: the unsat one closes with three nodes and one conflict clause, the sat one needs six nodes and two final checks.",
          lit: "4",
          ev: "st-trace",
        },
      ],
      more: 1,
      panels: [],
    });
    return { group: "search-core", notes: "What: Storyboard stub for Propagate, split, recurse: Story-driven graph explorer: the facet-tile search tree of a tiny formula. The planned visual is illustrative.\nWhy: nseq searches one tree: each node propagates its facets to a fixpoint, commits one split and recurses; depth counts only edges that add fresh variables, and the bound deepens on cutoffs.\nWhen: Live: step the unsat and the sat tiny formula node by node and expand any card; predict: which formula needs more nodes, the unsat or the sat one?", el: sb.el, ...sb.hooks };
  },
});
