window.CracktroDeck.slide({
  id: "solver-lineup",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("search-core", {
      cls: "ck-stub",
      kick: "Search core · Build · Measured chart that animates into evidence",
      heading: "Registration order decides the split",
      status: "Measured",
      live: {
        lever: "play the measured call counts into the bars in registration order",
        observable: "calls per split plugin, down the lineup",
        prediction: "how far down the lineup does a tiny sat equation reach?",
      },
      thesis: "The split plugins form a priority list: the search sweeps cost levels, but no plugin varies its answer with cost, so registration order alone decides which split a node gets.",
      beats: [
        {
          text: "The constructor registers 12 facets, 12 propagators, 20 split plugins and 2 completion plugins; a third completion plugin joins on first use, for a second search over negative containments.",
          visual: "panel “Release notes 5.5.0”; the lineup chart draws 20 split bars in registration order",
        },
        {
          text: "To extend a node, the search sweeps cost levels; at each level it asks the split plugins in registration order and stops at the first that commits or finds a conflict, and otherwise hands the node to the completion plugins.",
          visual: "code-listing of the sweep; a cursor walks the bars top to bottom at each level",
        },
        {
          text: "No split plugin varies its answer with cost: the parameter is unnamed or only labels an edge, and the cost sweep reduces to registration order.",
          visual: "code-listing of an unused cost parameter; the cost axis collapses and the bars keep their order",
        },
        {
          text: "Why it matters: on a tiny sat word equation the call counters follow the lineup: early plugins are called at every extension, later ones only when every earlier one declined, and the last seven are never reached.",
          visual: "notes: the trace setup; live: the chart fills the 20 bars with the measured calls (4×, 2×, once, never), the Nielsen split being the 13th",
        },
      ],
      intro: [["Layout", "Measured chart that animates into evidence: per-plugin call counts in registration order"]],
      limits: [
        "The release notes and the constructor comment describe a choice by cost; the code makes registration order the priority, and the slide never claims a choice by cost.",
        "Completion plugins: 2 registered in the constructor and 1 on first use, 3 in all.",
        "The trace is one tiny public formula; its call counts describe that run, not a workload.",
      ],
      chips: [
        {
          label: "theory_nseq constructor: end of the lineup",
          badge: "C++",
          tip: "The theory_nseq constructor registers, in order, 12 facets, 12 propagation plugins, 20 split plugins and 2 completion plugins, then sets the search-depth limit to 100; search_equal_lengths registers a third completion plugin on first use.",
          lit: "1",
          ev: "sl-registrations",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L280-L288",
        },
        {
          label: "theory_nseq::search_equal_lengths: lazy registration",
          badge: "C++",
          tip: "The third completion step, ncontains_equal_split, is registered on first use by search_equal_lengths as the last completion plugin and is enabled only for a second search, which final_check_eh runs only when the first search answered unknown, was not canceled and a non-guard negative containment…",
          lit: "1",
          ev: "sl-lazy-completion",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1715-L1722",
        },
        {
          label: "stx::search_tree::extend_node: first commit wins",
          badge: "C++",
          tip: "extend_node sweeps cost levels 0..m_max_cost (1000).",
          lit: "2",
          ev: "sl-extend-node",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1180-L1189",
        },
        {
          label: "seq::mem_leaf_split::split: the periodic root ask",
          badge: "C++",
          tip: "No split plugin varies its answer with cost: five split definitions leave the parameter unnamed, and in the others its only read is the cost label of the mem-leaf edge, which only the dot trace prints; min_cost() is 0 for every plugin.",
          lit: "3",
          ev: "sl-cost-unused",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L1920-L1929",
        },
        {
          label: "Plugin call counters",
          badge: "Measured",
          tip: "On a tiny satisfiable word equation, the per-plugin call counters follow the registration order: plugins early in the lineup are called at every extension, later ones only when every earlier one declined, and the last seven are never reached.",
          lit: "4",
          ev: "sl-trace-calls",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0",
            file: "RELEASE_NOTES.md",
            first: 6,
            lines: [
              "This release makes `theory_nseq` the default sequence and string solver and",
              "removes the legacy `theory_seq`. The new solver uses a generic, plugin-based",
              "search-tree engine, with separate constraint modules called facets. This",
            ],
            mark: [7, 8],
            note: "The release notes name the plugin-based engine and its facets, but carry neither the counts nor the order.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L6-L8",
          }),
        },
      ],
    });
    return { group: "search-core", notes: "What: Storyboard stub for Registration order decides the split: Measured chart that animates into evidence: per-plugin call counts in registration order.\nWhy: The split plugins form a priority list: the search sweeps cost levels, but no plugin varies its answer with cost, so registration order alone decides which split a node gets.\nWhen: Live: play the measured call counts into the bars in registration order; predict: how far down the lineup does a tiny sat equation reach?", el: sb.el, ...sb.hooks };
  },
});
