window.CracktroDeck.slide({
  id: "feature-sound-conflicts",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("features", {
      cls: "ck-stub",
      kick: "Features · Peak · Transform pipeline",
      heading: "Refutations become clauses",
      status: "Composite",
      live: {
        lever: "refute a node, then walk to a later node that contains its core",
        observable: "the later node closes at once by a cache hit, with no new split",
        prediction: "does the hit need the whole earlier state, or only the core?",
      },
      thesis: "Refuted leaves carry dependencies; the root joins them into one conflict clause; the cache reuses a refuted core whenever a later node contains it.",
      beats: [
        {
          text: "Each refuted leaf passes its dependency up; when every branch of a node fails, the node joins them, so the root's dependency is a sound core, not a minimal one.",
        },
        {
          text: "After an unsat search, the root's dependency becomes one clause of negated SMT assumptions; choices local to an exhausted split drop out.",
        },
        {
          text: "A refuted node also leaves a cache entry: an over-approximate core of its active facts, with the node's dependency.",
        },
        {
          text: "A later node whose active facts contain a stored core closes at once; its dependency joins the core's with those of the matching facts.",
        },
      ],
      intro: [["Layout", "Transform pipeline: leaf tags → root join → conflict clause → cache entry"]],
      limits: [
        "No minimality claim: the reported core is sound, not minimal.",
        "No cache under proofs: with proofs on the cache is off, since a hit has no proof step yet.",
      ],
      chips: [
        {
          label: "stx::search_tree::dfs: joining the conflicts",
          badge: "C++",
          tip: "Every leaf conflict, a cache hit included, pushes its dependency onto the root node's m_conflict_deps; when all branches of a node fail, dfs joins that whole vector into the node's conflict dependency.",
          lit: "1",
          ev: "dc-aggregation",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1332-L1340",
        },
        {
          label: "theory_nseq::report_conflict: leaves to literals",
          badge: "C++",
          tip: "After an unsat search, final_check_eh passes the root's conflict dependency to report_conflict, which linearizes it: an odd leaf adds the negation of its SMT assumption (the negated literal; for an e-graph equality the negated equality, for a disequality the equality), an even leaf adds its negated…",
          lit: "2",
          ev: "dc-report-conflict",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1095-L1104",
        },
        {
          label: "stx::search_tree: the unsat cache",
          badge: "C++",
          tip: "Each entry is an over-approximate unsat core, the store ids of the active, signature-contributing constraints of a node that just closed unsat, narrowed to the facts that could have contributed, plus that node's conflict dependency.",
          lit: "3",
          ev: "uc-what",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L610-L618",
        },
        {
          label: "stx::search_tree::core_dependency",
          badge: "C++",
          tip: "A hit closes the node with the core's stored dependency joined with the dependencies of the node's facts that match the core (cores match by content, so those facts may rest on other leaves).",
          lit: "4",
          ev: "uc-hit-dep",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L953-L960",
        },
      ],
      panels: [],
    });
    return { group: "features", notes: "What: Storyboard stub for Refutations become clauses: Transform pipeline: leaf tags → root join → conflict clause → cache entry.\nWhy: Refuted leaves carry dependencies; the root joins them into one conflict clause; the cache reuses a refuted core whenever a later node contains it.\nWhen: Live: refute a node, then walk to a later node that contains its core; predict: does the hit need the whole earlier state, or only the core?", el: sb.el, ...sb.hooks };
  },
});
