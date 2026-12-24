window.CracktroDeck.slide({
  id: "handoffs",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("closing", {
      cls: "ck-stub",
      kick: "The whole · Establisher · Trace across panels",
      heading: "A fact's path to a theorem",
      status: "Composite",
      live: {
        lever: "pick a fact and follow it panel by panel",
        observable: "the fact keeps one dependency across the panels; the trail stops where the cache is switched off under proofs, and before a checker outside Z3",
        prediction: "where does the trail stop?",
      },
      thesis: "One fact's dependency travels from conflict clause to proof step to audited obligation to Lean rule obligation; the trail stops at named places.",
      beats: [
        {
          text: "A fact's dependency reaches the conflict clause; with proofs on, the clause is now built as without them, unless the root falls back to its full state.",
        },
        {
          text: "With proofs on, the step that derived the fact names its rule and premises; the refuted node's closure cites the facts its refutation used.",
        },
        {
          text: "The checker turns that step into a side condition; in the audit, an independent solver judged such obligations and found none invalid.",
        },
        {
          text: "In Lean, the same obligation is a rule obligation of the walk invariant: a derived fact must follow from its premises.",
        },
        {
          text: "The trail stops at two named places: with proofs on the cache stays off, since a hit has no proof step yet, and no checker outside Z3 reads the proof.",
        },
      ],
      intro: [["Layout", "Trace across panels: dependency → conflict clause → proof step → audit obligation → Lean rule"]],
      limits: [
        "The audit is a sample judged by an older Z3, not a certificate.",
        "The Lean link is a correspondence of obligations, not a mechanical bridge.",
      ],
      chips: [
        {
          label: "theory_nseq::report_conflict: leaves to literals",
          badge: "C++",
          tip: "After an unsat search, final_check_eh passes the root's conflict dependency to report_conflict, which linearizes it: an odd leaf adds the negation of its SMT assumption (the negated literal; for an e-graph equality the negated equality, for a disequality the equality), an even leaf adds its negated…",
          lit: "1",
          ev: "dc-report-conflict",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1095-L1104",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "With proofs on, the published conflict lemma used to list every assumption, and the search was slower.",
          lit: "1",
          ev: "dc-proofs-next",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
        {
          label: "seq_util::mk_proof: one seq.proof step",
          badge: "C++",
          tip: "A proof step is an application of the seq.proof operator: its parameter is the rule name, its arguments are the premise proofs and, last, the fact, and a checker reads it as 'the premises imply the fact'. theory_nseq::mk_facet_proof creates steps with an input hypothesis and the proofs of the…",
          lit: "2",
          ev: "pd-step",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq_decl_plugin.cpp?plain=1#L738-L745",
        },
        {
          label: "seq::proof_tracker::project: the core closure",
          badge: "C++",
          tip: "seq::proof_tracker frames every search node.",
          lit: "2",
          ev: "pd-closure",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_proof.cpp?plain=1#L527-L536",
        },
        {
          label: "proof_checker::check1_seq: one side condition per step",
          badge: "C++",
          tip: "proof_checker::check1 sends every seq.proof step to check1_seq, which collects the premises' facts and emits one side condition per step.",
          lit: "3",
          ev: "pa-check1",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/proofs/proof_checker.cpp?plain=1#L164-L173",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "PR #12199, merged 2026-12-21, reports a certificate audit: 86 nseq proofs (every fourth of the 341 proofs its commit 4 changes) were checked step by step as SMT obligations by an independent engine, pip z3-solver 5.4.1 with the old string solver, after its commits 4, 6 and 7.",
          lit: "3",
          ev: "pa-audit",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
        {
          label: "Constraint.lean: WalkInv.split (O2)",
          badge: "Lean",
          tip: "Constraint.lean makes the invariant concrete as WalkInv: under a valuation that satisfies the final dependency D, every fact whose dependency lies in D holds.",
          lit: "4",
          ev: "lw-walkinv",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Constraint.lean?plain=1#L384-L392",
        },
        {
          label: "stx::search_tree::cache_lookup: the guard",
          badge: "C++",
          tip: "Lookup and insert both refuse when the cache is disabled, when a proof tracker is attached, or when the node is not eligible. theory_nseq attaches the proof tracker exactly when proofs are enabled, so the cache is off under proof=true; otherwise it is on, since the NSEQ_UNSAT_CACHE switch in the…",
          lit: "5",
          ev: "uc-guard",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L784-L793",
        },
        {
          label: "lean/README.md: not yet wired into the exporter",
          badge: "Markdown",
          tip: "No checker tree consumes nseq proofs.",
          lit: "5",
          ev: "cg-not-wired",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L242-L247",
        },
      ],
      panels: [],
    });
    return { group: "closing", notes: "What: Storyboard stub for A fact's path to a theorem: Trace across panels: dependency → conflict clause → proof step → audit obligation → Lean rule.\nWhy: One fact's dependency travels from conflict clause to proof step to audited obligation to Lean rule obligation; the trail stops at named places.\nWhen: Live: pick a fact and follow it panel by panel; predict: where does the trail stop?", el: sb.el, ...sb.hooks };
  },
});
