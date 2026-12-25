window.CracktroDeck.slide({
  id: "string-solver-selection",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Build · Router / hub fan-out",
      heading: "One switch, two pre-pass paths",
      status: "Measured",
      quiet: "one switch and two entry lanes, read at a glance",
      thesis: "One switch sends string queries to nseq, and a rewriting pass first turns string observations into regular constraints; the pass reaches the solver on two paths, a tactic and a kernel pass.",
      beats: [
        {
          text: "One switch decides the string theory: the values seq, nseq and auto all register nseq, empty registers a stub, none registers nothing, and any other value fails when it is set.",
          visual: "panel “Release notes 5.5.0: legacy solver removal” beside a code-listing of the switch; the values fan out from the hub and three spokes merge into one nseq box",
        },
        {
          text: "Before general rewriting, the seq-regular pass rewrites the original assertions: comparisons with decimal constants are lowered, and a membership of x ++ \"b\" becomes a regular constraint on x itself.",
          visual: "code-listing of the simplifier's header comment; the x ++ \"b\" membership animates into a constraint on x",
        },
        {
          text: "Two entry paths carry the pass: one-shot checks run the default tactic, while push, later assertions or assumptions switch to a plain SMT kernel where the kernel's own copy of the pass runs.",
          visual: "code-listing of the combined solver's switch; a query token takes the tactic lane or the kernel lane at the hub",
        },
        {
          text: "Why it matters: whichever lane a query takes, it reaches the same solver: on one tiny public formula, all 13 entry-path runs of the release answer sat.",
          visual: "notes: the formula and the list of entry paths; 13 run chips turn green one by one, with no per-path counter split",
        },
      ],
      intro: [
        ["Layout", "Router / hub fan-out: one switch, its values as spokes, two entry lanes"],
        [
          "Rendering",
          "the switch and the pass appear as code-listing lines with pinned links; the only panel is the release-notes excerpt carried by ss-route.",
        ],
      ],
      limits: [
        "Two entry-path edges recorded in the ledger (one for the solver aliases, one for kernels built before the first string operator) are held for the maintainer gate; the slide shows neither, and no per-path counter split.",
        "The trace ran on the public 5.5.0 wheel; the deciding files are identical at the snapshot and a rerun on a build of the snapshot's source gives the same counters.",
      ],
      chips: [
        {
          label: "smt::setup::setup_seq_str: which theory",
          badge: "C++",
          tip: "setup_seq_str is the single switch for the string theory: seq, nseq and auto register theory_nseq, empty registers theory_seq_empty and none registers nothing.",
          lit: "1 4",
          ev: "ss-route",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/smt_setup.cpp?plain=1#L781-L789",
        },
        {
          label: "seq_regular_simplifier.h: what the pass does",
          badge: "C++",
          tip: "seq-regular is a preprocessing pass on the original assertions, before general sequence rewriting: it lowers comparisons with decimal constants and replaces string observations by bounded regular preimages, so that, for example, a membership of x ++ \"b\" becomes a regular constraint on x itself.",
          lit: "2",
          ev: "ss-what",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/simplifiers/seq_regular_simplifier.h?plain=1#L8-L11",
        },
        {
          label: "combined_solver.cpp header: which solver runs",
          badge: "C++",
          tip: "The SMT-LIB front end and the API's default solver use a combined solver: non-incremental checks go to solver 1, the logic's tactic (here the default tactic), while push, assertions after a check, assumptions or combined_solver.ignore_solver1 switch to solver 2, a plain SMT kernel without that…",
          lit: "3",
          ev: "ss-incremental",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/solver/combined_solver.cpp?plain=1#L36-L45",
        },
        {
          label: "asserted_formulas constructor: the kernel pass",
          badge: "C++",
          tip: "The SMT kernel's asserted_formulas registers the same simplifier whenever the AST manager has already created a sequence operator when the kernel is built; that pass checks only seq.regular (and skips proofs and quantifiers), not the string_solver value.",
          lit: "3",
          ev: "ss-kernel-pass",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/solver/assertions/asserted_formulas.cpp?plain=1#L72-L76",
        },
        {
          label: "Entry-path runs",
          badge: "Measured",
          tip: "On one tiny public formula (a concatenation membership plus a length bound), 13 entry-path runs of the 5.5.0 release all answer sat, and the seq-regular counters show which passes ran.",
          lit: "4",
          ev: "ss-trace",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0: legacy solver removal",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: legacy solver removal",
            file: "RELEASE_NOTES.md",
            first: 111,
            lines: [
              "- **Legacy solver removal:** remove `theory_seq`, its private equation,",
              "  disequality, regex, and offset solvers, and legacy-only parameters,",
              "  axiom entry points, and Skolem helpers. `smt.string_solver=seq` remains",
              "  an alias for `nseq`; `smt.string_solver=empty` continues to select",
              "  `theory_seq_empty`.",
              "  https://github.com/Z3Prover/z3/pull/11908",
            ],
            mark: [113, 114],
            note: "The release notes state that 'seq' remains an alias for nseq and 'empty' still selects theory_seq_empty.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L111-L116",
          }),
        },
      ],
    });
    return { group: "into-nseq", notes: "What: Storyboard stub for One switch, two pre-pass paths: Router / hub fan-out: one switch, its values as spokes, two entry lanes.\nWhy: One switch sends string queries to nseq, and a rewriting pass first turns string observations into regular constraints; the pass reaches the solver on two paths, a tactic and a kernel pass.\nWhen: Quiet: one switch and two entry lanes, read at a glance", el: sb.el, ...sb.hooks };
  },
});
