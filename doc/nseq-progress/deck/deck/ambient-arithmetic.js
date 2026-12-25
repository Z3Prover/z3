window.CracktroDeck.slide({
  id: "ambient-arithmetic",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Build · Boundary map with travelling packets",
      heading: "Lengths in two solvers",
      status: "Illustrative",
      quiet: "a boundary map whose packets show the crossing; no lever, so not counted live",
      thesis: "Lengths live in two solvers, the SMT context's arithmetic and a capped sub-solver for the search; bounds cross with their justifying literals, and choices both must make cross back as assumptions.",
      beats: [
        {
          text: "One bridge connects the facets to the enclosing context, and a bound read across it carries the literal that justifies it, so a conflict that uses the bound is guarded by that literal.",
          visual: "code-listing of the bound read; a bound packet crosses the boundary with its literal tag attached",
        },
        {
          text: "The search keeps its own arithmetic: a separate solver without strings, held to 100 conflicts per check, leaves hard subproblems unresolved instead of stalling the search.",
          visual: "panel “Release notes 5.5.0: length arithmetic”; the sub-solver box shows a conflict meter capped at 100",
        },
        {
          text: "Entailment questions leave the sub-solver unchanged: push, assert the negation, check, take the core, pop; every proven entailment is counted, as the sub-solver's facts are outside the cache signature.",
          visual: "code-listing of the entailment check; a question packet enters the box and returns without changing it",
        },
        {
          text: "Why it matters: a choice both solvers must make, such as an exponent branch, travels back as an assumption that the SMT core accepts, rejects or has yet to decide at a sat leaf.",
          visual: "code-listing of the assumption hand-off; assumption packets cross back to the SMT side at the sat leaf",
        },
      ],
      intro: [
        ["Layout", "Boundary map with travelling packets: SMT arithmetic | search sub-solver"],
        [
          "Rendering",
          "the release-notes excerpt is the only panel; the bridge and sub-solver code appear as code-listing lines.",
        ],
      ],
      limits: [
        "Illustrative: no counter was traced; the packet flows are schematic and carry no measured rate.",
        "The entailment counter came after 5.5.0; it is told on unsat-cache, not here.",
      ],
      chips: [
        {
          label: "seq::ambient_context_i: the bridge",
          badge: "C++",
          tip: "seq::ambient_context_i is the single bridge from facets and plugins to the enclosing context: stx::ambient_context_base is its engine-level base, theory_nseq_ambient_context its implementation over smt::context, and null_ambient_context a stand-alone stub without an SMT context.",
          lit: "1",
          ev: "aa-bridge",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ambient_context.h?plain=1#L52-L60",
        },
        {
          label: "theory_nseq_ambient_context::lower_bound",
          badge: "C++",
          tip: "A bound read from the SMT context comes with the literal that justifies it: lower_bound asks the arithmetic theory for a bound on the term and registers the bound literal as a conditional dependency, so a conflict that uses the bound is guarded by that literal in the SMT core.",
          lit: "1",
          ev: "aa-bounds",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/seq_nseq_ambient_context.h?plain=1#L48-L52",
        },
        {
          label: "seq::sub_solver: configuration",
          badge: "C++",
          tip: "The sub-solver is a separate incremental SMT solver for the ALL logic with no string solver and seq.regular off (string-derived integer terms are abstract there), limited to 100 conflicts per check so that hard arithmetic subproblems are left unresolved instead of stalling the search.",
          lit: "2",
          ev: "aa-subsolver",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/seq_solver_facet.cpp?plain=1#L45-L50",
        },
        {
          label: "seq::solver_facet::implies",
          badge: "C++",
          tip: "implies() answers whether the node's arithmetic entails a constraint without changing it: push, assert the negation, check, take the core, pop. Every proven entailment is counted, because the sub-solver's facts are not part of the unsat-cache signature.",
          lit: "3",
          ev: "aa-implies",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/seq_solver_facet.cpp?plain=1#L349-L358",
        },
        {
          label: "seq::sub_solver_i: the two constraint sets",
          badge: "C++",
          tip: "The sub-solver interface states why lengths need both solvers: the sub-solver holds the main solver's length constraints plus the search's own; its model should prefer the main solver's lengths, and when the search finds a satisfying leaf, the main solver must adopt the search's constraints unless…",
          lit: "4",
          ev: "aa-why-both",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_sub_solver.h?plain=1#L10-L18",
        },
        {
          label: "seq::ambient_ref::add_assumption",
          badge: "C++",
          tip: "A choice the main solver must make as well (an exponent branch, a forced character equality) goes through ambient_ref::add_assumption, which records it as a sub-solver constraint and in the assumption facet; at a sat leaf final_check_eh proposes these assumptions to the SMT core, which accepts…",
          lit: "4",
          ev: "aa-adopt",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ambient_context.h?plain=1#L269-L275",
        },
      ],
      panels: [
        {
          lit: "2",
          title: "Release notes 5.5.0: length arithmetic",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: length arithmetic",
            file: "RELEASE_NOTES.md",
            first: 56,
            lines: [
              "- **Length arithmetic:** connect the length-arithmetic facet",
              "  (`solver_facet`) to an incremental SMT solver, synchronizing push/pop",
              "  with trail backtracking. Its `implies()` queries leave permanent",
              "  constraints unchanged. Run the arithmetic subsolver under `ALL` logic.",
              "  https://github.com/Z3Prover/z3/pull/11812",
            ],
            mark: [57, 58, 59],
            note: "The solver facet is connected to an incremental SMT solver, synchronized with trail backtracking, under the ALL logic.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L56-L60",
          }),
        },
      ],
    });
    return { group: "into-nseq", notes: "What: Storyboard stub for Lengths in two solvers: Boundary map with travelling packets: SMT arithmetic | search sub-solver. The planned visual is illustrative.\nWhy: Lengths live in two solvers, the SMT context's arithmetic and a capped sub-solver for the search; bounds cross with their justifying literals, and choices both must make cross back as assumptions.\nWhen: Quiet: a boundary map whose packets show the crossing; no lever, so not counted live", el: sb.el, ...sb.hooks };
  },
});
