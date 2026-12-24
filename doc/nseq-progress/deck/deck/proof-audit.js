window.CracktroDeck.slide({
  id: "proof-audit",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("proofs", {
      cls: "ck-stub",
      kick: "Proofs · Peak · Physical metaphor on canvas",
      heading: "Side conditions and their judges",
      status: "Measured",
      live: {
        lever: "choose who turns the judge's key",
        observable: "the breach counter of an illustrative vault simulation",
        prediction: "which judge lets more bad steps through?",
      },
      thesis: "Every nseq proof step becomes one side condition, yet Z3 never discharges them while solving: unit tests let nseq judge its own proofs, and an audit with an older, independent solver found no invalid obligation.",
      beats: [
        {
          text: "The checker turns each step into one side condition: a step's premises must imply its fact, and a closure must read 'the node's assumptions imply false' and hold on its own. The rule name is not interpreted.",
          visual: "code-listing of the checker's sequence case with its pinned link; the first key: each step card is pressed into a side-condition slip",
        },
        {
          text: "While solving, Z3 never runs the checker: no code path or parameter switches it on, and even then its verdict would be thrown away.",
          visual: "code-listing of the guarded check with its pinned link; notes: 0 code paths set the flag, 3 references in all; the judge's keyhole stays empty during solving",
        },
        {
          text: "The side conditions are discharged only in unit tests, and there the judge is nseq itself: the tests negate their conjunction and hand it to a solver whose string theory is nseq.",
          visual: "code-listing of the test helper with its pinned link; live vault: the reader picks who turns the judge's key, the solver that made the proof or an independent one, first predicts which lets more bad steps through, then watches the breach counter; an illustrative simulation, not nseq data",
        },
        {
          text: "Why it matters: the second key can come from outside nseq: an audit with an older Z3 release and its classic string solver checked 86 nseq proofs step by step and found no invalid obligation.",
          visual: "notes, with the pull-request link: 86 proofs, every fourth of the 341 the change touched; after its commits 4, 6 and 7, obligations checked 2,858, 2,906 and 1,817, invalid 0, 0 and 0, unknown at the check's time limit 2, 8 and 5; steps whose premises are consistent and entail the fact 33.3%, 73.5% and 75.5%; the second key turns",
        },
      ],
      intro: [
        ["Layout", "Physical metaphor on canvas: the two-key vault, where a step passes only with a side condition and a judge"],
        ["World", "two-key vault"],
        [
          "Rendering",
          "no panel; the checker, the test helper and the guarded check appear as code-listing lines with pinned links; the audit table goes to notes with its pull-request link, since a person wrote it and a generated-item panel would mislabel it.",
        ],
      ],
      limits: [
        "'Checked' means turned into side conditions: they are discharged only in unit tests, where the judge is nseq itself, and in the audit reported with the precise-proofs change; never while solving.",
        "The audit was run by the change's author and not re-run here; obligations that hit the check's time limit count as unknown, not as valid.",
        "The vault simulation is an illustration with catalog rates, not nseq data; its numbers stay on the canvas and out of the beats.",
        "The tiny-trace mini audit (pa-mini) is not on the slide: rerun at the snapshot, after the precise proofs reached master, it checks 79 steps instead of 106; settle at the gate how it relates to the audit. Its one non-valid step is told in certificate-gap.",
      ],
      chips: [
        {
          label: "proof_checker::check1_seq: one side condition per step",
          badge: "C++",
          tip: "proof_checker::check1 sends every seq.proof step to check1_seq, which collects the premises' facts and emits one side condition per step.",
          lit: "1",
          ev: "pa-check1",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/proofs/proof_checker.cpp?plain=1#L164-L173",
        },
        {
          label: "context::check_proof: off unless m_check_proof",
          badge: "C++",
          tip: "Inside the solver the checker never runs: context::check_proof calls it only when proofs are enabled and the internal flag m_check_proof is set, no code sets that flag and no parameter exposes it, and even then the verdict and the side conditions are thrown away; a step the checker rejects would…",
          lit: "2",
          ev: "pa-off",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/smt_context.cpp?plain=1#L4554-L4560",
        },
        {
          label: "check_complete_seq_proof: discharging the side conditions",
          badge: "C++",
          tip: "The side conditions are discharged only in unit tests. check_complete_seq_proof runs the checker over a whole refutation, translates the conjunction of the side conditions into a fresh ast_manager and asserts its negation, under a resource limit, into an SMT solver with string_solver=seq, which…",
          lit: "3",
          ev: "pa-tests",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/test/seq_eq_facet.cpp?plain=1#L311-L319",
        },
        {
          label: "PR #12199",
          badge: "PR",
          tip: "PR #12199, merged 2026-12-21, reports a certificate audit: 86 nseq proofs (every fourth of the 341 proofs its commit 4 changes) were checked step by step as SMT obligations by an independent engine, pip z3-solver 5.4.1 with the old string solver, after its commits 4, 6 and 7.",
          lit: "4",
          ev: "pa-audit",
          href: "https://github.com/Z3Prover/z3/pull/12199",
        },
      ],
      more: 1,
      panels: [],
    });
    return { group: "proofs", notes: "What: Storyboard stub for Side conditions and their judges: Physical metaphor on canvas: the two-key vault, where a step passes only with a side condition and a judge.\nWhy: Every nseq proof step becomes one side condition, yet Z3 never discharges them while solving: unit tests let nseq judge its own proofs, and an audit with an older, independent solver found no invalid obligation.\nWhen: Live: choose who turns the judge's key; predict: which judge lets more bad steps through?", el: sb.el, ...sb.hooks };
  },
});
