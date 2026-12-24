window.CracktroDeck.slide({
  id: "powers",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("facets", {
      cls: "ck-stub",
      kick: "Word facets · Peak · Transform pipeline",
      heading: "Powers stay one token",
      status: "Measured",
      quiet: "a pipeline of one power term; the word-equation slide before it is live",
      thesis: "nseq keeps a power such as (ab)^100 as one token with length facts; eight of the 20 split plugins work on powers, yet the Lean model does not cover them.",
      beats: [
        {
          text: "Start from the answer: x·ab = ab·x with |x| = 200 is sat with x = (ab)^100 after 3 search nodes: x becomes a power of ab, and the length facts let arithmetic fix the exponent at 100.",
          visual: "notes: p1 on the 5.5.0 release; the tape shows one power cell where 200 letters would be",
        },
        {
          text: "A power stays a token: numeral exponents up to 1024 are unfolded, larger ones kept, and every other power gets four length facts, asserted a single time, such as |e| = n·|s| when n ≥ 1.",
          visual: "code-listing of the power propagator, the 5th of 12; a power cell carries a ruler with four length marks",
        },
        {
          text: "Eight of the 20 split plugins work on powers, each for its own shape: the exponent split tries n ≤ 0, n = 1 to 5 and n > 5, and the trichotomy compares two powers with different bases in ten branch labels.",
          visual: "code-listing of the power family list; the pipeline lights the 8 lineup positions (1, 7 to 10, 12, 14, 15)",
        },
        {
          text: "Why it matters: a membership with no power in the input still turns into one, and there 8 of the 9 committed splits are power splits; yet the Lean model leaves powers out.",
          visual: "notes: w2 on the 5.5.0 release, 18 nodes; the lean/README.md paragraph on what the model leaves out is cited in notes",
        },
      ],
      intro: [["Layout", "Transform pipeline: power term → token with length facts → power splits"], ["World", "token tape"]],
      limits: [
        "No panel on this slide: the C++ rules appear as code-listing lines and the Lean gap is cited in notes; the not-modelled paragraph is shown once, on open-problems.",
        "The exponent bound 5 is a field whose setter has no caller; the slide shows it as fixed, not tunable.",
        "The family list in the power header omits the membership-peeling rule; the slide counts the 8 plugins from the lineup.",
      ],
      chips: [
        {
          label: "Three power runs",
          badge: "Measured",
          tip: "On three tiny formulas the 5.5.0 release decides with power rules. p1, x·ab = ab·x with |x| = 200, is sat with x = (ab)^100 after 3 search nodes and two committed splits, power_gpower_intro and power_fixed_exp: x becomes a power of ab, and the length facts let arithmetic fix its exponent at 100.…",
          lit: "1 4",
          ev: "ev-outcome",
        },
        {
          label: "seq_power_facet.h: the facet and its propagation",
          badge: "C++",
          tip: "power_facet keeps one obligation e = s^n per power term, with its dependency. theory_nseq::relevant_eh registers each seq.power term of the input with its exponent clamped at 0; word_template_propagation, which rewrites a membership x ∈ u0·w^{l,h}·u1 into x = u0·w^l·w^k·u1 with 0 ≤ k ≤ h − l…",
          lit: "2",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_power_facet.h?plain=1#L10-L17",
        },
        {
          label: "seq_power_facet.h: the family of power splits",
          badge: "C++",
          tip: "Eight of the 20 split plugins handle powers, each for its own trigger shape. power_fixed_exp, first in the lineup, unfolds an exponent that arithmetic has fixed.",
          lit: "3",
          ev: "ev-family",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_power_facet.h?plain=1#L19-L22",
        },
        {
          label: "seq_power_facet.h: power_fixed_exp and power_split",
          badge: "C++",
          tip: "Two splits fix exponents. power_split takes a power that still occurs in an equation and whose exponent is not a numeral: its first, committed branch sets n ≤ 0 and replaces the power by the empty word; its iterator then tries n = 1 to 5, each unfolded into copies of the base, and a residual branch…",
          lit: "3",
          ev: "ev-split",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_power_facet.h?plain=1#L23-L31",
        },
        {
          label: "seq_power_facet.h: power_trichotomy",
          badge: "C++",
          tip: "When two powers with different bases lead the two sides of an equation, X^M·V = Y^N·Z, power_trichotomy splits on how the shorter power fits into the longer: five forms, empty and f1 to f4, for one side and their mirror images for the other, ten branch labels in all, with the empty branch first.",
          lit: "3",
          ev: "ev-trichotomy",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_power_facet.h?plain=1#L262-L266",
        },
        {
          label: "lean/README.md: what the model leaves out",
          badge: "Markdown",
          tip: "No Lean module models seq.power or a power rule.",
          lit: "4",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L377-L382",
        },
      ],
      panels: [],
    });
    return { group: "facets", notes: "What: Storyboard stub for Powers stay one token: Transform pipeline: power term → token with length facts → power splits.\nWhy: nseq keeps a power such as (ab)^100 as one token with length facts; eight of the 20 split plugins work on powers, yet the Lean model does not cover them.\nWhen: Quiet: a pipeline of one power term; the word-equation slide before it is live", el: sb.el, ...sb.hooks };
  },
});
