window.CracktroDeck.slide({
  id: "test-and-tooling",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("closing", {
      cls: "ck-stub",
      kick: "The whole · Peak · Animated dashboard",
      heading: "Guardrails that keep it in step",
      status: "Measured",
      live: {
        lever: "step the refutation of a tiny formula",
        observable: "the dashboard counters tick: nodes, split plugins, propagators, depth bound",
        prediction: "how many split plugins does a two-node refutation call?",
      },
      thesis: "nseq's guardrails: 24 sequence test modules, a check that every C++ name the Lean model cites still resolves, and search counters that show which plugins a refutation called.",
      beats: [
        {
          text: "The unit-test binary has 24 test modules for nseq and the pieces it is built from: 20 are in the all-tests set, among them the proof-checker tests, and 4 longer ones run only when named.",
          visual: "code-listing of the two test registries with the pinned link; gauge: 24 modules, 20 in the /a set, 4 named-only",
        },
        {
          text: "The Lean modules cite the C++ they model by name, and a check resolves every cited file, qualified name and rule name: all 1,517 references resolve, though a change of the C++ alone does not trigger the check.",
          visual: "panel “lean-cpp-refs.yml: what the reference check does”; gauge: 1,517 resolved, 0 failed; notes: 823 references when the workflow was added (PR #12119); caption, a callback to the two-key vault: a Lean theorem and the C++ it cites are two keys, and the check confirms they still name the same lock",
        },
        {
          text: "The search reports its work under one prefix: solve calls, nodes, answers, the depth bound, cache and store sizes, and one counter per plugin, counted just before each call; a counter that never moved is not printed.",
          visual: "code-listing of the statistics collector with its pinned link; the dashboard tiles take the counter names",
        },
        {
          text: "Why it matters: the counters make the architecture observable: a tiny formula is refuted in two nodes, each split plugin called once up to the Nielsen split, the 13th in the lineup, and the depth bound reaches 6.",
          visual: "live counters: the reader first guesses how many split plugins a two-node refutation calls, then steps the refutation of f2 while the dashboard ticks: 2 dfs nodes, 13 split plugins once each, 12 propagators, depth bound 6; notes: the counter values of f2 without proofs",
        },
      ],
      intro: [
        ["Layout", "Animated dashboard: test, reference-check and search counters around one tiny refutation"],
        [
          "Rendering",
          "one YAML panel (lean-cpp-refs.yml); the test registry and the statistics collector appear as code-listing lines with pinned links.",
        ],
      ],
      limits: [
        "The reference check runs when lean/, the checker or the workflow change; a change of the C++ alone does not run it.",
        "The counter trace is one tiny formula of the 5.5.0 release; a rerun on a build of the snapshot's source keeps the counters except the unsat-cache size (2 in the release, 1 at the snapshot).",
        "Not on the slide: the compiled-out monadic benchmark harness (tt-bench), which carries a finding held for the maintainer gate.",
      ],
      chips: [
        {
          label: "src/test/main.cpp: the /a set and the named-only set",
          badge: "C++",
          tip: "test-z3 has 24 test modules for nseq and the pieces it is built from. 20 are in FOR_EACH_ALL_TEST, the set that the /a flag runs, among them 8 facet modules and seq_proof, which runs the proof-checker tests of proof-audit (pa-tests); 4 longer ones run only when named.",
          lit: "1",
          ev: "tt-modules",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/test/main.cpp?plain=1#L43-L52",
        },
        {
          label: "lean-cpp-refs.yml: what the reference check does",
          badge: "YAML",
          tip: "The Lean modules cite the C++ they model by name, never by line number, and scripts/check_lean_cpp_refs.py resolves every cited file, qualified name and rule name against src/. lean-cpp-refs.yml runs it on pull requests and pushes to master that change lean/, the checker or the workflow; a change…",
          lit: "2",
          ev: "tt-refs",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/.github/workflows/lean-cpp-refs.yml?plain=1#L1-L7",
        },
        {
          label: "stx::search_tree::collect_statistics: the seq-stx counters",
          badge: "C++",
          tip: "stx::search_tree::collect_statistics reports the search under the prefix seq-stx: solve calls, dfs nodes, sat, unsat and unknown answers, depth cutoffs, the largest iterative-deepening bound reached ('max depth'), the unsat-cache size and hits, the constraint-store size, and one counter per plugin…",
          lit: "3",
          ev: "tt-stats",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1426-L1435",
        },
        {
          label: "Counter traces",
          badge: "Measured",
          tip: "On the tiny formulas the counters show how little of the lineup a refutation needs and how proof mode changes the bookkeeping. f2 is refuted in two dfs nodes: the propagators run at both nodes, the split plugins are called once each in registration order up to nielsen-split, the 13th in the lineup…",
          lit: "4",
          ev: "tt-stats-trace",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "2",
          title: "lean-cpp-refs.yml: what the reference check does",
          button: window.CracktroDeck.evidence({
            kind: "yaml",
            title: "lean-cpp-refs.yml: what the reference check does",
            file: ".github/workflows/lean-cpp-refs.yml",
            first: 1,
            lines: [
              "name: Lean C++ references",
              "",
              "# The Lean modules under lean/ cite the C++ they model by name, never by line number (see",
              "# \"Citing the C++\" in lean/README.md). This check runs scripts/check_lean_cpp_refs.py, which",
              "# resolves every file, qualified name and rule name they cite against the C++ below src/. It",
              "# runs only when the Lean sources or the checker change, so that a change of the C++ alone never",
              "# fails it; a renamed function that a module cites is reported when the Lean sources next change.",
            ],
            mark: [3, 4, 5, 6],
            note: "Names, never line numbers; resolved against src/; runs only when the Lean sources or the checker change.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/.github/workflows/lean-cpp-refs.yml?plain=1#L1-L7",
          }),
        },
      ],
    });
    return { group: "closing", notes: "What: Storyboard stub for Guardrails that keep it in step: Animated dashboard: test, reference-check and search counters around one tiny refutation.\nWhy: nseq's guardrails: 24 sequence test modules, a check that every C++ name the Lean model cites still resolves, and search counters that show which plugins a refutation called.\nWhen: Live: step the refutation of a tiny formula; predict: how many split plugins does a two-node refutation call?", el: sb.el, ...sb.hooks };
  },
});
