window.CracktroDeck.slide({
  id: "what-is-nseq",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("features", {
      cls: "ck-stub",
      kick: "Features · Establisher · Router / hub fan-out",
      heading: "Where strings go inside Z3",
      status: "Composite",
      quiet: "an orienting picture; the next slide carries the lever",
      thesis: "SMT-LIB files and API calls reach Z3's SMT core, which hands string, sequence and regex literals to nseq, the default string solver since release 5.5.0, which removed the classic one.",
      beats: [
        {
          text: "SMT-LIB files and API calls reach Z3's SMT core, which hands string, sequence and regex literals to a theory solver.",
        },
        { text: "One switch, smt.string_solver, picks that solver: seq, nseq and auto all register nseq." },
        { text: "Intake turns an equality into a word equation and a regex membership into a membership constraint." },
        { text: "5.5.0 is the first release with nseq as the default; it no longer has the classic solver." },
      ],
      intro: [["Layout", "Router / hub fan-out: front ends → SMT core → nseq, with spokes for strings, sequences and regexes"]],
      limits: ["No internals or numbers: an orienting picture.", "No comparison with the classic solver."],
      chips: [
        {
          label: "smt::setup::setup_seq_str: which theory",
          badge: "C++",
          tip: "setup_seq_str is the single switch for the string theory: seq, nseq and auto register theory_nseq, empty registers theory_seq_empty and none registers nothing.",
          lit: "1 2",
          ev: "ss-route",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/smt_setup.cpp?plain=1#L781-L789",
        },
        {
          label: "theory_nseq::new_eq_eh: a word equation enters",
          badge: "C++",
          tip: "An equality between two sequence terms is tokenized on both sides, with the root substitutions applied, and added to the equation facet as one word equation whose dependency is the SMT equality; if only one side has a length term in the e-graph, the other side gets one too.",
          lit: "3",
          ev: "ti-eq",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L435-L444",
        },
        {
          label: "theory_nseq::assign_eh: a membership enters",
          badge: "C++",
          tip: "A str.in_re literal becomes a membership in the membership facet, with the complemented regex when the literal is false.",
          lit: "3",
          ev: "ti-mem",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L540-L549",
        },
        {
          label: "RELEASE_NOTES.md: Version 5.5.0",
          badge: "Markdown",
          tip: "z3-5.5.0, published 2026-12-05 00:32 UTC, is the first release that contains #11966: its tree has theory_nseq and no theory_seq, and smt.string_solver defaults to nseq. z3-5.4.2, published 2026-12-03, was the last with theory_seq and the default seq. At the snapshot the default is still nseq.",
          lit: "4",
          ev: "te-release",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L6-L8",
        },
      ],
      panels: [],
    });
    return { group: "features", notes: "What: Storyboard stub for Where strings go inside Z3: Router / hub fan-out: front ends → SMT core → nseq, with spokes for strings, sequences and regexes.\nWhy: SMT-LIB files and API calls reach Z3's SMT core, which hands string, sequence and regex literals to nseq, the default string solver since release 5.5.0, which removed the classic one.\nWhen: Quiet: an orienting picture; the next slide carries the lever", el: sb.el, ...sb.hooks };
  },
});
