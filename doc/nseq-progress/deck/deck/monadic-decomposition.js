window.CracktroDeck.slide({
  id: "monadic-decomposition",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("regex-engine", {
      cls: "ck-stub",
      kick: "Regex engine · Release · Transform pipeline",
      heading: "One engine for shared variables",
      status: "Measured",
      live: {
        lever: "scrub the cut point along the word",
        observable: "the board splits into a reach view and a membership view",
        prediction: "where must the views meet?",
      },
      thesis: "A shared engine decides conjunctions of memberships over shared variables without writing the decomposition out; it walks live states depth-first, and the Lean model proves it sound while completeness stays open.",
      beats: [
        {
          text: "The engine reads each word left to right: a letter steps the regex, a variable takes one live state at a time and the word continues from there, and the views collected for one variable must share a word.",
          visual: "code-listing of the depth-first search; live: scrub the cut point along x·a·x and the board splits into a reach view and a membership view",
        },
        {
          text: "Three shared pieces carry it: views that constrain a value by the state its run reaches, a lazy enumeration of live states capped at 4096 per traversal, and a witness builder that also serves the membership facet.",
          visual: "code-listing of the view and live-state headers; a traversal that stops short is drawn as undecided, never as a refutation",
        },
        {
          text: "Only one instance runs by default: the leaf split asks it with retry orientation, 10 split rounds and 300000 work units, or 50000 for refutation-only asks; the end-game instance is off.",
          visual: "panel “lean/README.md: module table rows for the engine and its clients”; notes: the budget steps of each ask",
        },
        {
          text: "It decides both small problems: m1 is refuted at the root before any search node, and m2 is sat with x = \"ab\" and y = \"baba\" after 2 nodes and 2 asks.",
          visual: "notes: m1 and m2 on the 5.5.0 release; the engine's own counters are not shown, as no caller forwards them",
        },
        {
          text: "Why it matters: the Lean model proves the engine's refutations and cores sound and shows that one oriented run refines a generic decision procedure; completeness needs a finite closure that is still open.",
          visual: "panel “lean/README.md: what MonSearch.lean proves and assumes”; notes: 142 declarations in five modules, added after the 5.5.0 release",
        },
      ],
      intro: [
        ["Layout", "Transform pipeline: word → views per variable → shared witness"],
        ["World", "derivative board"],
        ["Rendering", "code-listing for the C++; panels are the lean/README.md excerpts."],
      ],
      limits: [
        "Never 'proved complete': completeness needs every state to have finitely many live states, an open question for the derivative Z3 uses.",
        "No caller forwards the engine's statistics, so bails and state counts are not shown.",
        "The end-game instance is optional and off by default.",
      ],
      chips: [
        {
          label: "seq_monadic.h: what the engine never builds",
          badge: "C++",
          tip: "seq::monadic decides a conjunction of memberships whose words are concatenations of variables and constants, such as x·a·x in R, with variables shared across words. It never writes the decomposition out as a disjunction and never builds the regex of a reachable state.",
          lit: "1",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_monadic.h?plain=1#L10-L16",
        },
        {
          label: "seq_view.h: reach views and membership views",
          badge: "C++",
          tip: "Three shared pieces carry the search.",
          lit: "2",
          ev: "ev-views",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_view.h?plain=1#L10-L19",
        },
        {
          label: "mem_propagation: the optional end-game solver",
          badge: "C++",
          tip: "nseq holds two seq::monadic instances, and only one runs by default. mem_leaf_split sets retry orientation and 10 split rounds and gives each ask 300000 work units, or 50000 for the refutation-only asks at the root and while equations are pending.",
          lit: "3",
          ev: "ev-clients",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.h?plain=1#L216-L223",
        },
        {
          label: "monadic::decide: probe, decomposition, full budget",
          badge: "C++",
          tip: "Each ask is held to a work budget, and decide spends it in up to three steps.",
          lit: "3",
          ev: "ev-policy",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_monadic.cpp?plain=1#L855-L864",
        },
        {
          label: "Two monadic runs",
          badge: "Measured",
          tip: "seq::monadic decides both small membership problems, but its own counters stay invisible. On x in (ab)* and x in a(ba)* (m1), the refutation-only ask that final_check_eh makes through mem_leaf_split refutes the pair with a budget of 50000 before any search node exists.",
          lit: "4",
          ev: "ev-outcome",
        },
        {
          label: "lean/README.md: what MonSearch.lean proves and assumes",
          badge: "Markdown",
          tip: "The Lean model treats seq::monadic at two levels. NSeq/Monadic.lean and NSeq/ViewProduct.lean prove its refutations and minimized cores, and those of view_witness, sound for the walk of the search tree.",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L438-L444",
        },
      ],
      panels: [
        {
          lit: "3",
          title: "lean/README.md: module table rows for the engine and its clients",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: module table rows for the engine and its clients",
            file: "lean/README.md",
            first: 321,
            lines: [
              "| `ViewProduct.lean` | `view_witness::check`, `product_nonempty`, `minimize_core` | `productCheck_sound`, `product_refutes`, `WalkInv.product_conflict` |",
              "| `MemSplit.lean` | `mem_monadic_split`, `mem_char_split`, the `is_dead` conflict | `memSplit_sound`, `run_exhaustive`, `WalkInv.memSplit`, `WalkInv.memSplit_conflict`, `WalkInv.charSplit` |",
              "| `Monadic.lean` | `seq::monadic`, `mem_leaf_split` | `monSearch_refutes`, `refuted_sound`, `CoreRun.spec`, `WalkInv.leaf_conflict`, `WalkInv.decline` |",
            ],
            mark: [322, 323],
            note: "The Lean module table pairs seq::monadic with mem_leaf_split and models mem_monadic_split and mem_char_split separately, in MemSplit.lean.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L321-L323",
          }),
        },
        {
          lit: "5",
          title: "lean/README.md: what MonSearch.lean proves and assumes",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: what MonSearch.lean proves and assumes",
            file: "lean/README.md",
            first: 438,
            lines: [
              "memberships (`monSearch_decides`). Such a live search exists only when",
              "every state has finitely many live states, the closure question above.",
              "With a sound oracle only, `l_false` stays sound (`refuted_of_unsat`), and",
              "so does a read-off of a solution that answers for every variable",
              "(`monSearch_sat`, `monWord_groupsSat`), also under the reversed attempts",
              "and the relaxations of `decide` (`Solved.sound`). A run that gives up",
              "answers as the whole search does, or `l_undef` (`cutResult_cases`).",
            ],
            mark: [438, 439, 440, 443],
            note: "A complete live search needs finitely many live states per state, while a sound oracle alone keeps l_false and complete read-offs sound.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L438-L444",
          }),
        },
      ],
      dense: true,
    });
    return { group: "regex-engine", key: "monadic-decomposition", notes: "What: Storyboard stub for One engine for shared variables: Transform pipeline: word → views per variable → shared witness.\nWhy: A shared engine decides conjunctions of memberships over shared variables without writing the decomposition out; it walks live states depth-first, and the Lean model proves it sound while completeness stays open.\nWhen: Live: scrub the cut point along the word; predict: where must the views meet?", el: sb.el, ...sb.hooks };
  },
});
