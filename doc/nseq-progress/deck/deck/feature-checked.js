window.CracktroDeck.slide({
  id: "feature-checked",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("features", {
      cls: "ck-stub",
      kick: "Features · Release · Code ↔ consequence split",
      heading: "Checked steps, proved walk",
      status: "Composite",
      quiet: "two excerpts side by side; the proofs and Lean bands make them live",
      thesis: "With proofs on, each step names its rule, premises and fact and becomes a side condition an independent solver can judge; in Lean the same obligation keeps the walk invariant, so a refuted walk gives a valid conflict clause.",
      beats: [
        {
          text: "A proof step names a rule, takes the proofs of its premises and concludes one fact: the premises imply the fact.",
        },
        {
          text: "The proof checker turns each step into a side condition, and a closure must state on its own that the node's assumptions imply false.",
        },
        {
          text: "An audit judged 86 nseq proofs step by step with an older Z3 release and its classic string solver: no obligation was invalid, and a few stayed unknown at the time limit.",
        },
        {
          text: "In Lean, a walk invariant holds every fact whose dependency lies in the final one; a derived fact must follow from its premises, the Lean counterpart of the side condition.",
        },
        {
          text: "The walk argument is stated once for any engine: a refuted node violates every invariant the rules keep, so an unsat answer gives a valid conflict clause, under stated assumptions.",
        },
      ],
      intro: [["Layout", "Code ↔ consequence split: a proof step's side condition beside the Lean obligation it mirrors"]],
      limits: [
        "The audit is a sample, not every proof.",
        "No outside checker reads nseq proofs yet.",
        "The Lean model covers a minority of rule labels, under stated assumptions.",
      ],
      chips: [
        {
          label: "seq_util::mk_proof: one seq.proof step",
          badge: "C++",
          tip: "A proof step is an application of the seq.proof operator: its parameter is the rule name, its arguments are the premise proofs and, last, the fact, and a checker reads it as 'the premises imply the fact'. theory_nseq::mk_facet_proof creates steps with an input hypothesis and the proofs of the…",
          lit: "1",
          ev: "pd-step",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq_decl_plugin.cpp?plain=1#L738-L745",
        },
        {
          label: "proof_checker::check1_seq: one side condition per step",
          badge: "C++",
          tip: "proof_checker::check1 sends every seq.proof step to check1_seq, which collects the premises' facts and emits one side condition per step.",
          lit: "2",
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
          label: "Search.lean: Sound and Refuted.sound",
          badge: "Lean",
          tip: "Search.lean states the walk argument once, for any engine. Sound bundles three properties of the rules for a set of leaves D: a step keeps an invariant, a split keeps it in some branch, and a conflict whose leaves lie in D excludes it.",
          lit: "5",
          ev: "lw-sound",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Search.lean?plain=1#L186-L195",
        },
      ],
      panels: [],
    });
    return { group: "features", notes: "What: Storyboard stub for Checked steps, proved walk: Code ↔ consequence split: a proof step's side condition beside the Lean obligation it mirrors.\nWhy: With proofs on, each step names its rule, premises and fact and becomes a side condition an independent solver can judge; in Lean the same obligation keeps the walk invariant, so a refuted walk gives a valid conflict clause.\nWhen: Quiet: two excerpts side by side; the proofs and Lean bands make them live", el: sb.el, ...sb.hooks };
  },
});
