window.CracktroDeck.slide({
  id: "theory-intake",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Peak · Transform pipeline",
      heading: "From literals to facet constraints",
      status: "Measured",
      live: {
        lever: "pick one of three tiny formulas",
        observable: "the final-check counter runs to its answer",
        prediction: "which formula ends as unknown?",
      },
      thesis: "nseq turns SMT literals into facet constraints at intake, yet a query it cannot model ends as unknown: the final check gives up rather than claim sat.",
      beats: [
        {
          text: "Intake turns each literal into a constraint of one facet: an equality becomes a word equation, a regex membership a membership (complemented when false), and prefix, suffix and containment literals become witnesses with equations, axioms or a negative-containment constraint.",
          visual: "panel “Release notes 5.5.0: regex membership”; literals enter the pipeline on the left and drop into facet bins",
        },
        {
          text: "Eleven of the 12 facets are fed by intake handlers; the twelfth, the assumption facet, is filled through the ambient context, and 13 term kinds get axioms when they become relevant.",
          visual: "notes: the counts are regex counts over the intake handlers; the 12 bins light up, 11 from the pipeline and the twelfth from the side",
        },
        {
          text: "The final check has three answers: done after a sat leaf the core accepts, continue after a reported conflict, and give up when an unhandled term was counted, a higher-order constraint fails, or the search ends without a core.",
          visual: "code-listing of the final check's exits; the pipeline's output gate shows done, continue and give up",
        },
        {
          text: "Why it matters: str.replace_re gets no axiom and no facet, so a formula that x = \"ad\" satisfies still answers unknown, with the reason 'incomplete (theory nseq)', after 3 final checks.",
          visual: "notes: the trace setup on the 5.5.0 release; live: pick one of three tiny formulas and the final-check counter stops at 3, 2 or 3 with unknown, sat or sat",
        },
      ],
      intro: [
        ["Layout", "Transform pipeline: literals → facet constraints → final-check answers"],
        [
          "Rendering",
          "the intake handlers appear as code-listing lines; the panel is the release-notes membership excerpt (ti-mem).",
        ],
      ],
      limits: [
        "Counts are regex counts over the handlers; reopen when an operator gets axioms or a facet, or when the unhandled test changes.",
        "The trace is from the public 5.5.0 wheel; a rerun on a build of the snapshot's source gives the same answers and final-check counts.",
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
          label: "theory_nseq::assign_eh: a membership enters",
          badge: "C++",
          tip: "A str.in_re literal becomes a membership in the membership facet, with the complemented regex when the literal is false.",
          lit: "1",
          ev: "ti-mem",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L540-L549",
        },
        {
          label: "theory_nseq constructor: the facets",
          badge: "C++",
          tip: "theory_nseq registers 12 facets; its intake handlers (new_eq_eh to dequeue_axiom) feed 11 of them, the twelfth, assumption_facet, being filled through the ambient context. relevant_eh enqueues axioms for 13 term kinds, which dequeue_axiom serves with 14 calls to 13 distinct builders, and it counts…",
          lit: "2",
          ev: "ti-counts",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L190-L199",
        },
        {
          label: "theory_nseq::final_check_eh: the answers",
          badge: "C++",
          tip: "final_check_eh has three answers.",
          lit: "3",
          ev: "ti-final",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L1623-L1632",
        },
        {
          label: "theory_nseq::relevant_eh: unhandled operators",
          badge: "C++",
          tip: "relevant_eh counts str.replace_re, str.replace_re_all and a str.replace_all whose pattern is not a nonempty string constant as unhandled: nseq adds no axiom or facet for them, so a final check that saw one answers FC_GIVEUP instead of sat, and the user gets unknown with 'incomplete (theory nseq)'.",
          lit: "4",
          ev: "ti-unhandled",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L789-L792",
        },
        {
          label: "Three intake traces",
          badge: "Measured",
          tip: "Three tiny public formulas on the 5.5.0 release: a str.replace_re constraint answers unknown with reason 'incomplete (theory nseq)' after 3 final checks, although x = \"ad\" satisfies it; a word equation with a digit membership answers sat after 2 final checks; a formula with one atom of each intake…",
          lit: "4",
          ev: "ti-trace",
        },
      ],
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0: regex membership",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: regex membership",
            file: "RELEASE_NOTES.md",
            first: 61,
            lines: [
              "- **Regex membership:** `mem_facet` propagates dead states and splits",
              "  positive memberships through monadic decompositions implemented by",
              "  `seq_view`, `seq_monadic`, and `seq_regex_live`.",
            ],
            mark: [61, 62],
            note: "The membership facet propagates dead states and splits positive memberships through monadic decompositions.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L61-L63",
          }),
        },
      ],
    });
    return { group: "into-nseq", key: "theory-intake", notes: "What: Storyboard stub for From literals to facet constraints: Transform pipeline: literals → facet constraints → final-check answers.\nWhy: nseq turns SMT literals into facet constraints at intake, yet a query it cannot model ends as unknown: the final check gives up rather than claim sat.\nWhen: Live: pick one of three tiny formulas; predict: which formula ends as unknown?", el: sb.el, ...sb.hooks };
  },
});
