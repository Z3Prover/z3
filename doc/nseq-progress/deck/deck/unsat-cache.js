window.CracktroDeck.slide({
  id: "unsat-cache",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("search-core", {
      cls: "ck-stub",
      kick: "Search core · Release · Drillable unit chart by question",
      heading: "Reusing refuted cores",
      status: "Measured",
      live: {
        lever: "drill the audited hits by outcome; a proofs toggle",
        observable: "hits by re-solve outcome; the hit counter greys out with proofs on",
        prediction: "what share of the audited hits re-solve unsat?",
      },
      thesis: "nseq caches refuted cores and reuses them by content; a hit is sound only if the verdict depends on the stored signature alone, and with proofs on the cache stays off.",
      beats: [
        {
          text: "A refuted node leaves an over-approximate core of its active facts; a later node whose active facts contain a core closes at once, with the core's stored dependency joined to its own matching facts.",
          visual: "code-listing of the lookup; a red closure stamps a core card, and a later card that contains it closes on contact",
        },
        {
          text: "Only verdicts that are a function of the signature are cached: facets outside it must hold no live state, and the node's steps must use no hidden entailment.",
          visual: "code-listing of the eligibility test; impure nodes keep their closure but stamp no card",
        },
        {
          text: "An audit build re-solved every cache hit with the cache off: of 17,075 hits on 107 files, 17,044 re-solved unsat, 30 hit the depth bound and 1 re-solved sat, its core resting on a model-guess length.",
          visual: "drillable unit chart of the 17,075 hits by outcome; notes: reported by the pull request that added the guards, not re-run, no file named",
        },
        {
          text: "Why it matters: the Lean model proves the search with the guarded cache valid, yet with proofs on the cache stays off, as a hit has no proof step yet.",
          visual: "panel “lean/README.md: the cache obligation”; live: a proofs toggle switches the cache off and the hit counter greys out (notes: the toggle mirrors the guard, not a measured run)",
        },
      ],
      intro: [["Layout", "Drillable unit chart by question: audited cache hits by outcome"], ["World", "facet-tile search tree"]],
      limits: [
        "The audit numbers are reported by the pull request that added the guards; they were not re-run for the deck, and no benchmark file is named.",
        "The 1 hit that re-solved sat is a sound conflict under a model guess; z3 still answered sat.",
        "Cache hits still have no proof step at the snapshot, after the precise proofs merged on 2026-12-21; reopen the thesis and the last beat when a hit gets one.",
      ],
      chips: [
        {
          label: "stx::search_tree: the unsat cache",
          badge: "C++",
          tip: "Each entry is an over-approximate unsat core, the store ids of the active, signature-contributing constraints of a node that just closed unsat, narrowed to the facts that could have contributed, plus that node's conflict dependency.",
          lit: "1",
          ev: "uc-what",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L610-L618",
        },
        {
          label: "stx::search_tree::core_dependency",
          badge: "C++",
          tip: "A hit closes the node with the core's stored dependency joined with the dependencies of the node's facts that match the core (cores match by content, so those facts may rest on other leaves).",
          lit: "1",
          ev: "uc-hit-dep",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L953-L960",
        },
        {
          label: "stx::search_tree::cache_eligible: the soundness gate",
          badge: "C++",
          tip: "A verdict is cached only if it is a function of the signature: every facet outside the signature must hold no live state (cache_eligible), the node's own steps must have used no hidden entailment (state outside the signature, such as positive implies() answers of the arithmetic facet), and an…",
          lit: "2",
          ev: "uc-purity",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L707-L716",
        },
        {
          label: "PR #12087",
          badge: "PR",
          tip: "An audit build that re-solves every cache hit with the cache off, run for #12087 on 107 files, found 17,075 hits: 17,044 re-solved unsat, 30 were cut off at the depth bound and 1 re-solved sat because its core rested on a model-guess length (a sound conflict under that guess; z3 still answered sat).",
          lit: "3",
          ev: "uc-audit",
          href: "https://github.com/Z3Prover/z3/pull/12087",
        },
        {
          label: "Guard.lean module doc: the guarded engine",
          badge: "Markdown",
          tip: "The Lean model covers the guarded cache. solve_valid needs every node the engine caches to be refuted relative to its own log; by the model's audit of what the rules read, the C++ before #12087 met that only in runs without three latent hazards (reads of the base log, consumed facts, stale views).",
          lit: "4",
          ev: "uc-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Guard.lean?plain=1#L6-L13",
        },
        {
          label: "stx::search_tree::cache_lookup: the guard",
          badge: "C++",
          tip: "Lookup and insert both refuse when the cache is disabled, when a proof tracker is attached, or when the node is not eligible. theory_nseq attaches the proof tracker exactly when proofs are enabled, so the cache is off under proof=true; otherwise it is on, since the NSEQ_UNSAT_CACHE switch in the…",
          lit: "4",
          ev: "uc-guard",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L784-L793",
        },
      ],
      panels: [
        {
          lit: "4",
          title: "lean/README.md: the cache obligation",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: the cache obligation",
            file: "lean/README.md",
            first: 370,
            lines: [
              "rules of the node invariant, a lookup returns a hit, and every entry it",
              "caches covers the node it is taken at and is refuted relative to that",
              "node's log. By the audit of what the rules read, the C++ before #12087 met",
              "the last only in runs without the latent cache hazards K3, K4 and K5",
              "(`Soundness.lean`). The guards of #12087 discharge it (`Guard.lean`):",
              "`gsolve_valid` replaces it by the purity obligations of `NGContract`,",
              "under which an entry only needs to cover its node.",
            ],
            mark: [372, 373, 374, 375],
            note: "The engine contract, the hazards K3-K5 before #12087, and the purity obligations that replace them.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L370-L376",
          }),
        },
      ],
    });
    return { group: "search-core", notes: "What: Storyboard stub for Reusing refuted cores: Drillable unit chart by question: audited cache hits by outcome.\nWhy: nseq caches refuted cores and reuses them by content; a hit is sound only if the verdict depends on the stored signature alone, and with proofs on the cache stays off.\nWhen: Live: drill the audited hits by outcome; a proofs toggle; predict: what share of the audited hits re-solve unsat?", el: sb.el, ...sb.hooks };
  },
});
