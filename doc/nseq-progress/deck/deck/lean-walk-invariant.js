window.CracktroDeck.slide({
  id: "lean-walk-invariant",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("lean", {
      cls: "ck-stub",
      kick: "Lean · Establisher · Code ↔ consequence split",
      heading: "A sound walk, rule by rule",
      status: "Measured",
      live: {
        lever: "break one obligation",
        observable: "the walk refutes a root that has a solution (an illustration, not a run of Lean)",
        prediction: "what will the walk conclude?",
      },
      thesis: "A Lean model proves the walk sound: if every rule keeps one invariant, an unsat answer's conflict clause is valid, under stated assumptions, and Lean's kernel checks this with no trusted shortcuts.",
      beats: [
        {
          text: "The walk argument is stated once, for any engine: if steps keep an invariant, a split keeps it in some branch and a conflict excludes it, then a refuted node violates the invariant, and an unsat answer lifts this to the root.",
          visual: "panel “lean/README.md: the search modules and their results”; locks appear on the tree, one per property",
        },
        {
          text: "The invariant is concrete: under any valuation that satisfies the final dependency, every fact whose dependency lies in it holds. Its obligations keep it: a derived fact follows from its premises, some branch of a split holds, and a conflict cannot occur.",
          visual: "code-listing of the split obligation with its pinned link; live: the reader breaks one obligation, a split that drops a branch or a step whose premises do not imply its fact, predicts what the walk will conclude, and watches it refute a root that has a solution; an illustration, not a run of Lean; notes: O1, O2, O3 and the exhaustiveness lemmas for the Nielsen, block, disequation and membership splits",
        },
        {
          text: "Lean's kernel checks the library without trusted shortcuts: trust level zero, warnings as errors so that a sorry fails the build, no axiom declarations, and every module reachable from the root that the build checks.",
          visual: "panel “lean/README.md: how the checks run”; notes: 2,469 theorem and lemma declarations in 96 files, 783 of them in the 22 files of the search model, 50 about the walk invariant; 97 of 97 modules reachable; an 8 GB memory cap per Lean process",
        },
        {
          text: "Why it matters: soundness becomes per-rule obligations, and the step obligation is the Lean counterpart of the side condition the proof checker writes; the model names 33 of nseq's 195 rule labels so far.",
          visual: "notes: naming is not modelling, and a rule can be covered under another name; rule labels named by family (disequations 11 of 13, equations 9 of 13, memberships 12 of 27, other 1 of 21; power, lex, replace-all, ncontains, higher-order and regex 0); 5 of 12 facet classes never named under lean/; the Lean checks passed in all four shards of the 2026-12-19 nightly, and the run failed afterwards in a Lean Arena test set-up",
        },
      ],
      intro: [
        ["Layout", "Code ↔ consequence split: a Lean obligation beside the tree walk it protects"],
        ["World", "facet-tile search tree"],
        [
          "Rendering",
          "two Markdown panels from lean/README.md; Lean statements appear as code-listing lines with pinned links (a module doc inside a .lean file is shown as code, not as a panel).",
        ],
      ],
      limits: [
        "Not claimed: full formal coverage. The main theorem assumes an empty cache at the start, entailed root facts, a well-ordered skolem table and clause literals that read no skolem; the model names 33 of the 195 rule labels.",
        "No Lean build was run for this story. CI wording: the Lean checks passed in all four shards of the 2026-12-19 nightly; the run failed afterwards in a Lean Arena test set-up.",
        "Counts are comment-aware declaration counts (2,469 in the library, 783 in the search model), not coverage.",
        "The live broken-obligation walk is an illustration on a tiny tree, not a run of nseq or of Lean.",
      ],
      chips: [
        {
          label: "Search.lean: Sound and Refuted.sound",
          badge: "Lean",
          tip: "Search.lean states the walk argument once, for any engine. Sound bundles three properties of the rules for a set of leaves D: a step keeps an invariant, a split keeps it in some branch, and a conflict whose leaves lie in D excludes it.",
          lit: "1",
          ev: "lw-sound",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Search.lean?plain=1#L186-L195",
        },
        {
          label: "Constraint.lean: WalkInv.split (O2)",
          badge: "Lean",
          tip: "Constraint.lean makes the invariant concrete as WalkInv: under a valuation that satisfies the final dependency D, every fact whose dependency lies in D holds.",
          lit: "2 4",
          ev: "lw-walkinv",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Constraint.lean?plain=1#L384-L392",
        },
        {
          label: "lean/lakefile.toml: how every Lean process runs",
          badge: "TOML",
          tip: "The library is checked by Lean's kernel without trusted shortcuts: the lakefile passes --trust=0, warnings as errors (so sorry and admit fail) and an 8 GB memory cap to every Lean process; the sources contain no sorry and no axiom declaration; and every module under lean/Z3SeqProofs is reachable…",
          lit: "3",
          ev: "lw-trust",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/lakefile.toml?plain=1#L1-L4",
        },
        {
          label: "lean/README.md: not modelled yet",
          badge: "Markdown",
          tip: "The model names about a sixth of nseq's proof-rule labels, almost all from the equation, disequation and membership families; no power, lex, replace-all, ncontains, ho or regex rule is named, and five of the twelve facet classes never appear under lean/.",
          lit: "4",
          ev: "lw-coverage",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382",
        },
        {
          label: "lean-proofs.yml: nightly and on-demand Lean checks",
          badge: "YAML",
          tip: "CI builds and checks the library: the nightly build calls the Lean proofs workflow, whose script builds the Lean project once and checks the modules with lean --trust=0 and warnings as errors.",
          lit: "4",
          ev: "lw-ci",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/.github/workflows/lean-proofs.yml?plain=1#L1-L10",
        },
      ],
      panels: [
        {
          lit: "1",
          title: "lean/README.md: the search modules and their results",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: the search modules and their results",
            file: "lean/README.md",
            first: 335,
            lines: [
              "| `Search.lean` | `stx::search_tree`: `dfs`, `solve` and its rounds, the unsat cache (`cache_lookup`, `cache_insert`), the aggregate dependency | `Refuted.sound`, `Dfs.post`, `Children.post`, `Solve.unsat`, `Solve.refutes` |",
              "| `Soundness.lean` | the nseq instance of the search: nodes with the substitution log, cache entries (`unsat_core_entry`, `filter_by_conflict_dep`, `core_dependency`), the conflict clause of `theory_nseq`; the cache hazards K3 and K4 | `refuted_iff`, `hit_conflict`, `valid_of_rel`, `NContract.contract`, `RootOK.steps`, `solve_valid`, `K3.naive_unsound`, `K4.reached_unsound` |",
              "| `SoundnessRules.lean` | the rules that discharge `NContract`: the writes and reads of a rule, the full and the relative invariant, `contributes_to_signature` | `split_of_exhaustive`, `split_fiveWay`, `split_memSplit`, `relInv_stable`, `rel_step_elimEq`, `rel_split_fiveWay`, `refuted_full_of_rel`, `K3.read_excluded` |",
            ],
            mark: [335, 336],
            note: "Markdown table rows: Search.lean, Soundness.lean and SoundnessRules.lean with the C++ they model and their main results (Refuted.sound, Solve.refutes, solve_valid).",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L335-L337",
          }),
        },
        {
          lit: "3",
          title: "lean/README.md: how the checks run",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: how the checks run",
            file: "lean/README.md",
            first: 561,
            lines: [
              "Checks use `--trust=0`, so the kernel checks every declaration of the file a",
              "`lean` process elaborates (a module it imports is read from its `.olean` and",
              "not checked again; for a chain that is the paragraph above), and",
              "`-DwarningAsError=true` to treat warnings, including ordinary `sorry`/`admit`",
              "placeholders, as errors. Every `lean` process, including the library build, runs",
              "with `--memory=8192`, so a proof that needs more than 8 GB fails with",
              "`excessive memory consumption detected` instead of exhausting the machine. A",
              "successful run prints `Lean checks passed.` and exits with status 0; build or",
              "checking failures return a nonzero status.",
            ],
            mark: [561, 564, 565, 568],
            note: "--trust=0, warnings (sorry and admit) as errors, --memory=8192, 'Lean checks passed.'",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L561-L569",
          }),
        },
      ],
    });
    return { group: "lean", notes: "What: Storyboard stub for A sound walk, rule by rule: Code ↔ consequence split: a Lean obligation beside the tree walk it protects.\nWhy: A Lean model proves the walk sound: if every rule keeps one invariant, an unsat answer's conflict clause is valid, under stated assumptions, and Lean's kernel checks this with no trusted shortcuts.\nWhen: Live: break one obligation; predict: what will the walk conclude?", el: sb.el, ...sb.hooks };
  },
});
