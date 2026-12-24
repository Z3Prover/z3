window.CracktroDeck.slide({
  id: "query-flow",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Establisher · Swimlane hand-off loop",
      heading: "One query, end to end",
      status: "Composite",
      live: {
        lever: "pick the unsat or the sat tiny formula and step the travelling token one stage at a time",
        observable: "the token ends as a conflict clause back in the SMT core, or as a snapshot whose proposals the core must accept",
        prediction: "conflict clause or model?",
      },
      thesis: "One query crosses the lanes; intake makes facet constraints; the final check runs the search; the answer returns as a conflict clause or a snapshot whose proposals the core must accept.",
      beats: [
        {
          text: "Intake: each literal becomes a constraint of one facet; an equality is tokenized into a word equation whose dependency is the SMT equality.",
        },
        {
          text: "The final check runs the search: plugins propagate to a fixpoint, a split commits, and each branch recurses and is undone.",
        },
        {
          text: "Facets and plugins reach the enclosing SMT context through a single bridge, and a bound read across it carries the literal that justifies it.",
        },
        { text: "Unsat: the root's dependency returns to the SMT core as one conflict clause of negated assumptions." },
        {
          text: "Sat: the leaf's lengths are proposed to the core; once it accepts them, the final check answers done and string values come from the leaf's snapshot.",
        },
      ],
      intro: [
        [
          "Layout",
          "Swimlane hand-off loop: lanes for the SMT core, theory_nseq, the search tree, facets and plugins, and the arithmetic sub-solver",
        ],
      ],
      limits: [
        "No incremental claim: one check-sat is shown; push, pop and later checks are not.",
        "No unknown path: give-up answers are named, not traced.",
      ],
      chips: [
        {
          label: "theory_nseq::new_eq_eh: a word equation enters",
          badge: "C++",
          tip: "An equality between two sequence terms is tokenized on both sides, with the root substitutions applied, and added to the equation facet as one word equation whose dependency is the SMT equality; if only one side has a length term in the e-graph, the other side gets one too.",
          lit: "1",
          ev: "ti-eq",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L435-L444",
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
          lit: "2",
          ev: "st-progress-edges",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1306-L1313",
        },
        {
          label: "seq::ambient_context_i: the bridge",
          badge: "C++",
          tip: "seq::ambient_context_i is the single bridge from facets and plugins to the enclosing context: stx::ambient_context_base is its engine-level base, theory_nseq_ambient_context its implementation over smt::context, and null_ambient_context a stand-alone stub without an SMT context.",
          lit: "3",
          ev: "aa-bridge",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ambient_context.h?plain=1#L52-L60",
        },
        {
          label: "theory_nseq_ambient_context::lower_bound",
          badge: "C++",
          tip: "A bound read from the SMT context comes with the literal that justifies it: lower_bound asks the arithmetic theory for a bound on the term and registers the bound literal as a conditional dependency, so a conflict that uses the bound is guarded by that literal in the SMT core.",
          lit: "3",
          ev: "aa-bounds",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/seq_nseq_ambient_context.h?plain=1#L48-L52",
        },
        {
          label: "theory_nseq::report_conflict: leaves to literals",
          badge: "C++",
          tip: "After an unsat search, final_check_eh passes the root's conflict dependency to report_conflict, which linearizes it: an odd leaf adds the negation of its SMT assumption (the negated literal; for an e-graph equality the negated equality, for a disequality the equality), an even leaf adds its negated…",
          lit: "4",
          ev: "dc-report-conflict",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1095-L1104",
        },
        {
          label: "theory_nseq::final_check_eh: pinning lengths",
          badge: "C++",
          tip: "Before answering sat, final_check_eh pins the leaf: for each relevant sequence term of the theory whose length has a value in the leaf's arithmetic model, a length literal is proposed to the SMT core, together with the assumption facet's assumptions and the exponent values.",
          lit: "5",
          ev: "ms-pin",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1562-L1571",
        },
        {
          label: "theory_nseq::mk_value: tokens from the snapshot",
          badge: "C++",
          tip: "mk_value builds a string from the snapshot of the satisfying leaf: when the leaf's equation facet eliminated the variable, its substitution gives the tokens, otherwise the term's own concatenation units do; seq_model_value_proc then assembles the value from literal tokens and the model values of…",
          lit: "5",
          ev: "ms-snapshot",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1176-L1184",
        },
        {
          label: "theory_nseq::final_check_eh: the answers",
          badge: "C++",
          tip: "final_check_eh has three answers.",
          lit: "5",
          ev: "ti-final",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1623-L1632",
        },
      ],
      panels: [],
    });
    return { group: "into-nseq", notes: "What: Storyboard stub for One query, end to end: Swimlane hand-off loop: lanes for the SMT core, theory_nseq, the search tree, facets and plugins, and the arithmetic sub-solver.\nWhy: One query crosses the lanes; intake makes facet constraints; the final check runs the search; the answer returns as a conflict clause or a snapshot whose proposals the core must accept.\nWhen: Live: pick the unsat or the sat tiny formula and step the travelling token one stage at a time; predict: conflict clause or model?", el: sb.el, ...sb.hooks };
  },
});
