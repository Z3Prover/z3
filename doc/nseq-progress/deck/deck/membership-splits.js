window.CracktroDeck.slide({
  id: "membership-splits",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("regex-engine", {
      cls: "ck-stub",
      kick: "Regex engine · Column · Side-by-side race / strike-out",
      heading: "Four membership splits in order",
      status: "Measured",
      live: {
        lever: "toggle the pending disequation",
        observable: "the two runs race side by side: nodes, splits and calls",
        prediction: "does an unrelated disequation change which plugin decides?",
      },
      thesis: "Four split plugins handle memberships in lineup order: with nothing pending, the leaf split decides every plain membership at once; a pending disequation hands the work to decomposition.",
      beats: [
        {
          text: "Four split plugins handle memberships, at positions 3 to 6 of the twenty: a length gate that is off by default, the leaf split that decides all plain memberships at once, a split on derivative cofactors, and a decomposition into memberships of single variables.",
          visual: "panel “lean/README.md: module table rows for the membership splits”; the four plugins as lanes in lineup order",
        },
        {
          text: "The leaf split feeds every plain membership of the node to one engine instance; a refutation closes the node, but a satisfiable answer counts only after equations and disequations are settled.",
          visual: "code-listing of the leaf split; while equations are pending its lane only tries to refute, on every 64th visit with a smaller budget",
        },
        {
          text: "One unrelated disequation changes who does the work: m2 is sat in 2 search nodes with the leaf split, and adding z ≠ \"c\" (m4) gives the same answer after 20 nodes and 7 decomposition splits.",
          visual: "notes: m2 and m4 on the 5.5.0 release; live race: toggle the disequation and the two lanes run side by side; the disabled length gate is still called 14 times in m4",
        },
        {
          text: "In 5.5.0, a decomposition that ran out of its budget of 200000 units was read as exhausted and refuted a satisfiable formula; after the fix, split iterators report giving up and the search records unknown.",
          visual: "notes: the reproducer sits just past the budget boundary, 1 + 256 × 782 = 200193 units; release behaviour, fixed after the release",
        },
        {
          text: "Why it matters: the Lean model proves the membership split rules sound for its walk, and its module for the decomposition, added on 2026-12-07, states that a run that gives up says nothing about the branches it did not return.",
          visual: "code-listing of the Lean note on cut-short runs with its pinned link (a Markdown excerpt inside a .lean file, shown as code); notes: the driver check came with the fix that followed",
        },
      ],
      intro: [
        ["Layout", "Side-by-side race / strike-out: m2 and m4, without and with the disequation"],
        ["World", "derivative board"],
        ["Rendering", "one lean/README.md panel; the .lean excerpts are code-listing or notes."],
      ],
      limits: [
        "The budget failure is release behaviour, fixed after the release; the slide dates it and never presents it as current.",
        "The split parameters are not tuning knobs; the slide shows no parameter sweep.",
        "The disabled length gate is still called 14 times in m4; it returns at once, and the race shows it as a grey lane.",
      ],
      chips: [
        {
          label: "theory_nseq: the membership split plugins",
          badge: "C++",
          tip: "Four split plugins handle memberships, at positions 3 to 6 of the twenty that the search tree asks, after the first power plugin and eq_approx_split and before word-equation splitting: mem_parikh_split, a length refutation gate that is off by default; mem_leaf_split, which decides all plain…",
          lit: "1",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/smt/theory_nseq.cpp?plain=1#L252-L260",
        },
        {
          label: "mem_leaf_split::split: when the rule may ask",
          badge: "C++",
          tip: "mem_leaf_split decides the whole conjunction: it feeds every active plain membership of the node into one seq::monadic instance, configured for retry orientation and 10 split rounds. A refutation closes the node with the core of the memberships it used.",
          lit: "2",
          ev: "ev-leaf",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L1886-L1892",
        },
        {
          label: "Membership-split runs",
          badge: "Measured",
          tip: "A pending disequation decides which membership plugin does the work. On a satisfiable concatenation membership, x·c·y in (ab)*c(ba)* with x in (ab)+ and a length bound on y (m2), mem_leaf_split decides the whole conjunction in the first search node and pins x and y to witnesses.",
          lit: "3",
          ev: "ev-outcome",
        },
        {
          label: "split_iterator_i: exhausted or gave up",
          badge: "C++",
          tip: "mem_monadic_split enumerates the live states of a membership lazily through mem_split, under a work budget of 200000 units. In z3 5.5.0 that budget covered the whole enumeration, and the search driver took the end of an enumeration that ran out of budget for exhaustion, so it refuted the node.",
          lit: "4",
          ev: "ev-gave-up",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L263-L267",
        },
        {
          label: "MemSplit.lean module doc: runs that give up",
          badge: "Markdown",
          tip: "The Lean model proves the membership split rules sound for its walk: MemSplit.lean covers mem_monadic_split and mem_char_split, Monadic.lean covers seq::monadic and mem_leaf_split, and Reach.lean holds the language lemmas of mem_split and mem_char_split.",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/MemSplit.lean?plain=1#L28-L34",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "1",
          title: "lean/README.md: module table rows for the membership splits",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: module table rows for the membership splits",
            file: "lean/README.md",
            first: 322,
            lines: [
              "| `MemSplit.lean` | `mem_monadic_split`, `mem_char_split`, the `is_dead` conflict | `memSplit_sound`, `run_exhaustive`, `WalkInv.memSplit`, `WalkInv.memSplit_conflict`, `WalkInv.charSplit` |",
              "| `Monadic.lean` | `seq::monadic`, `mem_leaf_split` | `monSearch_refutes`, `refuted_sound`, `CoreRun.spec`, `WalkInv.leaf_conflict`, `WalkInv.decline` |",
              "| `ProfileAbs.lean` | `seq::profile_abs`, the residues of `#σ(w) mod m` over the words of a regex | `run_sound`, `residuesIn_sound`, `memoOK_init` |",
              "| `LetterCount.lean` | `check_letter_conflict`, the letter-count refutation of the mem facet | `search_iff`, `check_sound`, `WalkInv.letter_conflict` |",
              "| `LenAbs.lean` | `len_abs`, the length abstraction of a regex: bounds, period and residues | `residuesMod_sound`, `gcdA_dvd`, `concat_sound`, `meet_sound`, `star_sound`, `loop_sound`, `wf_loop` |",
              "| `LengthAbs.lean` | `rex::info` (nullability and `len_abs`), the min- and max-length lemmas, `can_be_member`, `mem_parikh_split` | `nl_sound`, `infoLen_sound`, `canBeMember_sound`, `WalkInv.mem_min_length`, `WalkInv.mem_max_length`, `WalkInv.parikh_conflict` |",
            ],
            mark: [322, 323, 327],
            note: "The Lean module table maps mem_monadic_split and mem_char_split to MemSplit.lean, seq::monadic and mem_leaf_split to Monadic.lean, and mem_parikh_split to LengthAbs.lean.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L322-L327",
          }),
        },
      ],
      dense: true,
    });
    return { group: "regex-engine", under: "monadic-decomposition", notes: "What: Storyboard stub for Four membership splits in order: Side-by-side race / strike-out: m2 and m4, without and with the disequation.\nWhy: Four split plugins handle memberships in lineup order: with nothing pending, the leaf split decides every plain membership at once; a pending disequation hands the work to decomposition.\nWhen: Live: toggle the pending disequation; predict: does an unrelated disequation change which plugin decides?", el: sb.el, ...sb.hooks };
  },
});
