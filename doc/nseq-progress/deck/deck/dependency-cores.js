window.CracktroDeck.slide({
  id: "dependency-cores",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("search-core", {
      cls: "ck-stub",
      kick: "Search core · Peak · Trace across panels",
      heading: "From refuted leaves to one clause",
      status: "Illustrative",
      quiet: "a trace read backwards from the clause; the cache slide after it carries the lever",
      thesis: "A refutation leaves a conflict clause: every fact carries the SMT assumptions it rests on, failures join them up the tree, and the root's join, a sound core, becomes one theory axiom.",
      beats: [
        {
          text: "Start from the end: after an unsat search, the root's dependency becomes a clause of negated assumptions, added as a theory axiom.",
          visual: "code-listing of the conflict report; the clause appears first, then the trace rewinds into the tree",
        },
        {
          text: "Facts enter with odd leaves, one per SMT assumption, and guesses get even leaves; only guesses the SMT core can see reach the clause, and the exhausted split discharges its local choices.",
          visual: "panel “lean/README.md: the NSeq model”; leaf tags on each tile, odd and even in two colours",
        },
        {
          text: "Every leaf conflict, a cache hit included, joins the root's record, and the root's dependency is the join of every conflict in that solve: a sound core, not a minimal one.",
          visual: "code-listing of the aggregation; red closures pass their tags up to the root",
        },
        {
          text: "Why it matters: the Lean model proves the clause valid, and with precise premises a proof step keeps only the facts its rule used, so the clause with proofs on is meant to match the one without.",
          visual: "panel “lean/README.md: WalkInv and solve_valid”; notes: proof mode is told on the proofs band, without the pre-merge timing figures",
        },
      ],
      intro: [["Layout", "Trace across panels: clause ← root join ← leaf tags"], ["World", "facet-tile search tree"]],
      limits: [
        "Illustrative: the core is sound, not minimal; no measured core sizes are shown.",
        "The validity proof covers the Lean model's walk; it is not a claim that every C++ rule is formally covered.",
        "The proof-mode wording describes the precise proofs merged on 2026-12-21; the ledger's pre-merge timing figures are not used.",
      ],
      chips: [
        {
          label: "theory_nseq::report_conflict: leaves to literals",
          badge: "C++",
          tip: "After an unsat search, final_check_eh passes the root's conflict dependency to report_conflict, which linearizes it: an odd leaf adds the negation of its SMT assumption (the negated literal; for an e-graph equality the negated equality, for a disequality the equality), an even leaf adds its negated…",
          lit: "1 2",
          ev: "dc-report-conflict",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1095-L1104",
        },
        {
          label: "theory_nseq::mk_dep: odd leaves",
          badge: "C++",
          tip: "Facts enter the search with a dependency on SMT assumptions: theory_nseq::mk_dep records an assumption (an assigned literal, or an e-graph equality or disequality) and returns the odd leaf 2j+1.",
          lit: "2",
          ev: "dc-odd-leaves",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L946-L955",
        },
        {
          label: "seq::ambient_context_i::add_conditional_dep: even leaves",
          badge: "C++",
          tip: "Guesses get even leaves 2j from add_conditional_dep. A flag separates split-local choices from external guesses the SMT core can see (arithmetic bounds, literals that are false in the context, model-guess lengths), which are created with external = true.",
          lit: "2",
          ev: "dc-even-leaves",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ambient_context.h?plain=1#L114-L120",
        },
        {
          label: "stx::search_tree::dfs: joining the conflicts",
          badge: "C++",
          tip: "Every leaf conflict, a cache hit included, pushes its dependency onto the root node's m_conflict_deps; when all branches of a node fail, dfs joins that whole vector into the node's conflict dependency.",
          lit: "3",
          ev: "dc-aggregation",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1332-L1340",
        },
        {
          label: "Soundness.lean: solve_valid",
          badge: "Lean",
          tip: "The Lean model proves the clause valid: WalkInv says every fact whose dependency lies in D holds, sound rules keep it and make a conflict impossible, and solve_valid concludes that when solve reports unsat from an empty cache at an entailed root, no valuation satisfies the root dependency.",
          lit: "4",
          ev: "dc-lean-validity",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Soundness.lean?plain=1#L456-L461",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "With proofs on, the published conflict lemma used to list every assumption, and the search was slower.",
          lit: "4",
          ev: "dc-proofs-next",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
      ],
      panels: [
        {
          lit: "2",
          cfg: {
            kind: "markdown",
            title: "lean/README.md: the NSeq model",
            file: "lean/README.md",
            first: 300,
            lines: [
              "`Z3SeqProofs/NSeq/` models the search of the nseq solver (`theory_nseq`;",
              "`src/ast/seq/seq_eq_facet.*`, `seq_mem_facet.*`, `seq_monadic.*`). A search",
              "node holds word equations, memberships of words in views, and arithmetic",
              "and character facts, each with a dependency on input literals. A rule",
              "propagates facts, splits the node, or refutes it. `Constraint.lean` states",
            ],
            mark: [302, 303, 304],
            note: "A search node's facts each carry a dependency on input literals; a rule propagates, splits or refutes.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L300-L304",
          },
        },
        {
          lit: "4",
          cfg: {
            kind: "markdown",
            title: "lean/README.md: WalkInv and solve_valid",
            file: "lean/README.md",
            first: 304,
            lines: [
              "propagates facts, splits the node, or refutes it. `Constraint.lean` states",
              "the invariant of the walk down the search tree, `WalkInv`: under a",
              "valuation that satisfies the final dependency `D`, every fact whose",
              "dependency lies in `D` holds. A rule is sound when it keeps the invariant,",
              "so a conflict on facts with dependencies in `D` is impossible",
              "(`WalkInv.conflict`). `Search.lean` and `Soundness.lean` lift the rules",
              "to the whole search: when `solve` reports unsat, the conflict clause that",
              "`theory_nseq` builds from its dependency is valid (`solve_valid`).",
              "`Guard.lean` proves the same for the engine with the purity guards of its",
              "unsat cache (`gsolve_valid`).",
            ],
            mark: [305, 306, 307, 311],
            note: "Plain-language summary of the invariant and the two soundness theorems.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L304-L313",
          },
        },
      ],
    });
    return { group: "search-core", notes: "What: Storyboard stub for From refuted leaves to one clause: Trace across panels: clause ← root join ← leaf tags. The planned visual is illustrative.\nWhy: A refutation leaves a conflict clause: every fact carries the SMT assumptions it rests on, failures join them up the tree, and the root's join, a sound core, becomes one theory axiom.\nWhen: Quiet: a trace read backwards from the clause; the cache slide after it carries the lever", el: sb.el, ...sb.hooks };
  },
});
