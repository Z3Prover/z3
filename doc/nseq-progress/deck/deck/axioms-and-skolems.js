window.CracktroDeck.slide({
  id: "axioms-and-skolems",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("into-nseq", {
      cls: "ck-stub",
      kick: "Into nseq · Column · Code ↔ consequence split",
      heading: "Lazy axioms and their skolems",
      status: "Measured",
      quiet: "code beside its consequence; a column readers may skip",
      thesis: "nseq adds axioms lazily, as terms become relevant; every clause passes through one adapter and names its rule, but proof terms do not yet define the skolems the clauses introduce.",
      beats: [
        {
          text: "Axioms arrive lazily: a term of one of 13 kinds queues a request when it becomes relevant, and propagation drains the queue.",
          visual: "panel “Release notes 5.5.0: shared axiom builders”; a relevant term pins a request card above the tape and propagation tears it off",
        },
        {
          text: "A false prefix literal shows what a checker must accept: skolems for the common prefix, the two tails and two differing characters, with clauses saying the first string is longer or the two part at a differing character.",
          visual: "code-listing of the prefix axiom; stamped cells x, c, y appear under s and x, d, z under t",
        },
        {
          text: "Fresh variables are memoized per rule and arguments, so backtracking meets the same constant again; every clause passes through one adapter that adds it whole and, with proofs on, attaches a rule proof named after the clause.",
          visual: "code-listing of the adapter's clause method; a stamped cell keeps its stamp when the tape rewinds",
        },
        {
          text: "Why it matters: proof terms carry neither the skolem definitions nor the rule parameters, no export to Lean exists yet, and the Lean soundness theorem assumes a well-ordered skolem table instead of modelling the axiom builders.",
          visual: "panel “lean/README.md: what solve_valid assumes”; the stamped cells turn grey: defined in code, not in the proof term",
        },
      ],
      intro: [
        ["Layout", "Code ↔ consequence split: an axiom builder beside the tape cells it stamps"],
        ["World", "token tape"],
        [
          "Rendering",
          "the axiom builders appear as code-listing lines; panels carry only the release-notes and lean/README.md excerpts.",
        ],
      ],
      limits: [
        "Counts are regex counts; reopen if the axiom headers, the skolem vocabulary or the relevance test change.",
        "The proof gap is the one the precise-proofs change (merged 2026-12-21) lists as not done; reopen it when a later change puts skolem definitions or rule parameters into the proof terms.",
      ],
      chips: [
        {
          label: "theory_nseq::propagate: draining the axiom queue",
          badge: "C++",
          tip: "Axioms are added lazily: relevant_eh enqueues one request per relevant term of the 13 kinds and propagate drains the queue through dequeue_axiom; assign_eh adds the prefix or suffix axiom for a false prefix or suffix literal, and a higher-order axiom when a false prefix, suffix or containment…",
          lit: "1",
          ev: "as-lazy",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L919-L925",
        },
        {
          label: "seq::axioms::prefix_axiom",
          badge: "C++",
          tip: "prefix_axiom shows what a certifier must accept: for a false s ⊑ t it introduces skolems x, y, z for the common prefix and the two tails and skolem characters c, d, with clauses saying that s is longer than t, or s = x·c·y and t = x·d·z with c ≠ d.",
          lit: "2",
          ev: "as-skolem",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_axioms.cpp?plain=1#L1385-L1392",
        },
        {
          label: "seq::ambient_context_i::mk_fresh_var",
          badge: "C++",
          tip: "Fresh variables of the search are memoized: the key is a seq.fresh skolem term over the caller's name and the arguments, so the same rule on the same arguments gets the same constant for the whole solve, across backtracking.",
          lit: "3",
          ev: "as-fresh",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_ambient_context.h?plain=1#L151-L160",
        },
        {
          label: "smt::seq_axioms::add_clause",
          badge: "C++",
          tip: "Clauses from the builders, the facets and theory_nseq's own rules go through one adapter method, smt::seq_axioms::add_clause: each literal is internalized (arithmetic ones rewritten first) with the resource limit suspended, so a published axiom is never half done, and with proofs on the clause is…",
          lit: "3",
          ev: "as-clause",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/seq_axioms.cpp?plain=1#L70-L79",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "What a certifier still lacks: the precise-proofs PR #12199 (merged 2026-12-21) lists split exhaustiveness, rule parameters and skolem definitions in the proof terms, and an export of nseq proofs to Lean, as not in it; the Lean model's soundness theorem assumes a well-ordered skolem table and…",
          lit: "4",
          ev: "as-proof-gap",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "1",
          title: "Release notes 5.5.0: shared axiom builders",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "Release notes 5.5.0: shared axiom builders",
            file: "RELEASE_NOTES.md",
            first: 120,
            lines: [
              "- Share nseq axiom builders through `seq::axioms`. Disable sequence",
              "  character coalescing unconditionally and remove nseq-specific",
              "  normalization of arithmetic equalities.",
              "  https://github.com/Z3Prover/z3/pull/11903, https://github.com/Z3Prover/z3/pull/11821,",
              "  https://github.com/Z3Prover/z3/pull/11817",
            ],
            mark: [120, 123],
            note: "nseq's axiom builders are shared through seq::axioms.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L120-L124",
          }),
        },
        {
          lit: "4",
          title: "lean/README.md: what solve_valid assumes",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: what solve_valid assumes",
            file: "lean/README.md",
            first: 365,
            lines: [
              "literal as its dependency (`WalkInv.assume_lens`). The soundness of the",
              "search (`solve_valid`) assumes that the facts and log entries of the root",
              "are entailed by their dependencies (`RootOK`), that the skolem table is",
              "well-ordered and the literals of the dependency read no skolem, and the",
              "contract of the engine (`NContract`): its steps, splits and conflicts are",
            ],
            mark: [366, 367, 368],
            note: "The Lean soundness theorem assumes well-ordered skolems and literals that read none.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L365-L369",
          }),
        },
      ],
    });
    return { group: "into-nseq", under: "theory-intake", notes: "What: Storyboard stub for Lazy axioms and their skolems: Code ↔ consequence split: an axiom builder beside the tape cells it stamps.\nWhy: nseq adds axioms lazily, as terms become relevant; every clause passes through one adapter and names its rule, but proof terms do not yet define the skolems the clauses introduce.\nWhen: Quiet: code beside its consequence; a column readers may skip", el: sb.el, ...sb.hooks };
  },
});
