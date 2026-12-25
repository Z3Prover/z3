window.CracktroDeck.slide({
  id: "lean-growth",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("lean", {
      cls: "ck-stub",
      kick: "Lean · Release · Measured chart that animates into evidence",
      heading: "How the library grew",
      status: "Measured",
      live: {
        lever: "a date scrubber",
        observable: "both theorem curves step up commit by commit",
        prediction: "where does the search-model curve start?",
      },
      thesis: "The Lean library went from 888 to 2,469 theorems between 2026-12-04 and 2026-12-13, its search model from 0 to 783, with no sorry, admit or axiom declaration at any commit: a measure of effort, not of coverage.",
      beats: [
        {
          text: "The whole library went from 888 theorems in 52 modules at the integration to 2,469 in 96 modules on 2026-12-13, and is unchanged at the snapshot; the search model appeared on 2026-12-08 and reached 783 on 2026-12-12.",
          visual: "live date scrubber: the reader drags from 2026-12-04 to the snapshot, after guessing where the search-model curve starts, and both curves step up commit by commit (214 on 2026-12-08, 729 on 2026-12-10, 783 on 2026-12-12); notes: 25 commits changed the library in the window, 17 of them the search model",
        },
        {
          text: "The search model is 22 modules with 783 theorems in 16,178 lines, built on 30 modules outside it.",
          visual: "panel “lean/README.md: The word-equation solver (NSeq)”; notes: 364 definitions and 73 inductive types, structures and classes; 448 theorems in the 30 modules it builds on",
        },
        {
          text: "Its modules fall into five topics with none left over: search and cache, word equations, memberships and views, letter counting, and length.",
          visual: "the search-model bar splits by topic; notes: 5, 5, 6, 2 and 4 modules with 209, 160, 178, 107 and 129 theorems",
        },
        {
          text: "Why it matters: none of these proofs takes a shortcut: no sorry, admit or axiom declaration at any commit of the series, and the library is built and checked in CI, green in all four Lean jobs of the 2026-12-18 nightly.",
          visual: "panel “lean-proofs.yml: the Lean check step”; notes: run 50206751011, whose Lean inputs equal the snapshot's; 4 of 4 logs print 'Lean checks passed.'",
        },
      ],
      intro: [
        ["Layout", "Measured chart that animates into evidence: theorem counts by date, with a date scrubber"],
        [
          "Rendering",
          "two panels, lean/README.md and lean-proofs.yml; every count is the helper's comment-aware declaration count.",
        ],
      ],
      limits: [
        "No derived figures: no growth factor and no theorems per day.",
        "The count is not coverage of the C++; the finale names what the model does not cover yet.",
        "'Built and checked in CI' rests on the 2026-12-18 nightly, whose Lean inputs equal the snapshot's; switch to a later green nightly at the snapshot when there is one.",
      ],
      chips: [
        {
          label: "Library growth",
          badge: "Measured",
          tip: "The whole library (every module under lean/Z3SeqProofs) grew from 888 theorems in 52 modules at the integration commit (2026-12-04) to 2,469 in 96 modules on 2026-12-13 and has not changed since. NSeq went from 0 to 214 theorems on 2026-12-08, 729 on 2026-12-10 and 783 on 2026-12-12.",
          lit: "1",
          ev: "lg-library",
        },
        {
          label: "lean/README.md: The word-equation solver (NSeq)",
          badge: "Markdown",
          tip: "At the snapshot the NSeq part of the library has 22 modules with 783 theorems (16,178 lines, 364 definitions, 73 inductive types, structures and classes); it builds on 30 modules outside NSeq (448 theorems). lean/README.md describes it as a model of the nseq search: nodes with word equations…",
          lit: "2",
          ev: "lg-nseq",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L300-L304",
        },
        {
          label: "NSeq by topic",
          badge: "Measured",
          tip: "By topic, the 22 NSeq modules group into search and cache (5 modules, 209 theorems), word equations (5, 160), memberships and views (6, 178), letter counting (2, 107) and length (4, 129); no module is left over.",
          lit: "3",
          ev: "lg-groups",
        },
        {
          label: "No sorry, admit or axiom declaration",
          badge: "Measured",
          tip: "No proof in the library uses sorry or admit, and the library declares no axiom of its own, at the snapshot or at any of the 25 commits of the series; native_decide is not used at the snapshot.",
          lit: "4",
          ev: "lg-nosorry",
        },
        {
          label: "lean-proofs.yml: the Lean check step",
          badge: "YAML",
          tip: "The library is built and checked in CI: the nightly workflow calls lean-proofs.yml, whose four shards each run scripts/ci_lean_proofs.sh.",
          lit: "4",
          ev: "lg-ci",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/.github/workflows/lean-proofs.yml?plain=1#L170-L177",
        },
      ],
      panels: [
        {
          lit: "2",
          title: "lean/README.md: The word-equation solver (NSeq)",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: The word-equation solver (NSeq)",
            file: "lean/README.md",
            first: 300,
            lines: [
              "`Z3SeqProofs/NSeq/` models the search of the nseq solver (`theory_nseq`;",
              "`src/ast/seq/seq_eq_facet.*`, `seq_mem_facet.*`, `seq_monadic.*`). A search",
              "node holds word equations, memberships of words in views, and arithmetic",
              "and character facts, each with a dependency on input literals. A rule",
              "propagates facts, splits the node, or refutes it. `Constraint.lean` states",
            ],
            mark: [300, 301, 302],
            note: "The README's own description of what the NSeq library models.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L300-L304",
          }),
        },
        {
          lit: "4",
          title: "lean-proofs.yml: the Lean check step",
          button: window.CracktroDeck.evidence({
            kind: "yaml",
            title: "lean-proofs.yml: the Lean check step",
            file: ".github/workflows/lean-proofs.yml",
            first: 170,
            lines: [
              "      # Two processes at once: the runner's 16 GB holds two Lean checks at their 8 GB cap.",
              "      - name: Check native proofs in Lean",
              "        env:",
              "          TIMEOUT: ${{ inputs.timeout }}",
              "          SHARD: ${{ matrix.shard }}",
              "        run: |",
              "          scripts/ci_lean_proofs.sh --install-lean --z3 build/z3 --z3test z3test --out \"$RUNNER_TEMP/out\" \\",
              "            --timeout \"$TIMEOUT\" --shard \"$SHARD/$SHARDS\" --jobs 2",
            ],
            mark: [171, 176, 177],
            note: "Each of the four shards runs scripts/ci_lean_proofs.sh with two Lean processes at a time; nightly.yml calls this workflow, which is not a deployment prerequisite.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/.github/workflows/lean-proofs.yml?plain=1#L170-L177",
          }),
        },
      ],
    });
    return { group: "lean", notes: "What: Storyboard stub for How the library grew: Measured chart that animates into evidence: theorem counts by date, with a date scrubber.\nWhy: The Lean library went from 888 to 2,469 theorems between 2026-12-04 and 2026-12-13, its search model from 0 to 783, with no sorry, admit or axiom declaration at any commit: a measure of effort, not of coverage.\nWhen: Live: a date scrubber; predict: where does the search-model curve start?", el: sb.el, ...sb.hooks };
  },
});
