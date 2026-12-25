window.CracktroDeck.slide({
  id: "proof-dag",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("proofs", {
      cls: "ck-stub",
      kick: "Proofs · Establisher · Story-driven graph explorer",
      heading: "A refutation as a step DAG",
      status: "Measured",
      quiet: "a graph explorer read by stepping; the vault after it is live",
      thesis: "With proofs on, a refuted search becomes a DAG of steps: each names a rule, lists the facts it used and concludes one fact, and every refuted node closes as an implication of false.",
      beats: [
        {
          text: "A proof step names a rule, takes the proofs of its premises and concludes one fact; a checker reads it as: the premises imply the fact.",
          visual: "code-listing of the step constructor with its pinned link; a step card grows on a node of the tree: the rule name on top, premise arrows below, the fact as its caption",
        },
        {
          text: "The sources name 195 rule labels in ten families; power and membership rules are the largest, and each label tells a reader which rule a step claims to apply.",
          visual: "notes: power 48, membership 27, replace-all 27, lex 22, other 21, ncontains 14, equations 13, disequations 13, higher-order 6, regex 4; the labels drop as tags onto the step cards",
        },
        {
          text: "A refuted node ends in a closure, a step concluding that the facts its refutation used imply false; an inner closure becomes a premise of its parent through a branch step named after the edge into it.",
          visual: "code-listing of the tracker's closing step with its pinned link; red closures climb from the refuted leaves to the root, each wrapped in a branch step labelled with its edge",
        },
        {
          text: "At the root, the closure becomes the proof of the theory conflict clause: an input step links the clause's literals to the facts the closure assumes, and a conflict step concludes the clause, which enters the SAT core with that proof.",
          visual: "panel “Release notes 5.5.0: Proofs and preprocessing” beside a code-listing of the conflict report; the root closure and the input step join into one clause card that drops to the SAT core",
        },
        {
          text: "Why it matters: a proof covers only what nseq can justify today: with proofs on, the unsat cache and the root shortcuts stay off, and the proof tracker leaves out the facets that track coherence and axiom instantiation rather than branch obligations.",
          visual: "code-listing of the final check's proofs guard with its pinned link; the cache and the shortcuts grey out on the tree; notes: a cache hit has no proof yet",
        },
      ],
      intro: [
        ["Layout", "Story-driven graph explorer: a refutation's proof DAG grown over its search tree"],
        ["World", "facet-tile search tree"],
        [
          "Rendering",
          "steps, closures and the clause proof appear as code-listing lines with pinned links; the only panel is the release-notes paragraph on proofs (pd-bridge).",
        ],
      ],
      limits: [
        "No per-formula step or closure counts on the slide yet: the four tiny traces, rerun at the snapshot after the precise proofs reached master, give the counts in pd-trace; whether a slide shows them is settled at the gate.",
        "The census counts rule literals in the code; names built at run time and plugin names used as rules are not counted; recount after rule changes.",
        "Proof mode changes the search: the unsat cache and the root shortcuts are off, so a run with proofs is not the same search as one without.",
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
          label: "Rule-label census",
          badge: "Measured",
          tip: "The nseq sources name 195 distinct rule labels for proof steps, in ten families; power and membership rules are the largest.",
          lit: "2",
          ev: "pd-census",
        },
        {
          label: "seq::proof_tracker::project: the core closure",
          badge: "C++",
          tip: "seq::proof_tracker frames every search node.",
          lit: "3",
          ev: "pd-closure",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_proof.cpp?plain=1#L527-L536",
        },
        {
          label: "theory_nseq::report_conflict: the clause proof",
          badge: "C++",
          tip: "report_conflict turns the root closure into the proof of the theory conflict clause: a seq-input step proves the bridge (the negated clause literals imply what the root closure assumes), citing the input proofs the tracker collected after a full-state closure and none after a core closure, whose…",
          lit: "4",
          ev: "pd-bridge",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1130-L1139",
        },
        {
          label: "theory_nseq::final_check_eh: shortcuts off under proofs",
          badge: "C++",
          tip: "Proof mode switches off what cannot be proved yet. final_check_eh skips the letter-conflict pre-check and the root membership refutation when proofs are enabled, and the unsat cache refuses lookups and inserts while a proof tracker is attached, which theory_nseq does exactly when proofs are enabled.",
          lit: "5",
          ev: "pd-off",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1442-L1451",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "4",
          title: "Release notes 5.5.0: Proofs and preprocessing",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: Proofs and preprocessing",
            file: "RELEASE_NOTES.md",
            first: 100,
            lines: [
              "### Proofs and preprocessing",
              "",
              "- Expose `theory_nseq` search derivations as sequence proof objects and",
              "  correct conflict-proof premises.",
              "  https://github.com/Z3Prover/z3/pull/11816, https://github.com/Z3Prover/z3/pull/11914",
            ],
            mark: [102, 103, 104],
            note: "The release notes name the feature and its two PRs, but not the rule names or the bridge.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L100-L104",
          }),
        },
      ],
      dense: true,
    });
    return { group: "proofs", notes: "What: Storyboard stub for A refutation as a step DAG: Story-driven graph explorer: a refutation's proof DAG grown over its search tree.\nWhy: With proofs on, a refuted search becomes a DAG of steps: each names a rule, lists the facts it used and concludes one fact, and every refuted node closes as an implication of false.\nWhen: Quiet: a graph explorer read by stepping; the vault after it is live", el: sb.el, ...sb.hooks };
  },
});
