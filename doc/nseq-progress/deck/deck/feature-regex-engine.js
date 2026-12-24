window.CracktroDeck.slide({
  id: "feature-regex-engine",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("features", {
      cls: "ck-stub",
      kick: "Features · Build · Trace across panels",
      heading: "Regexes as walks and views",
      status: "Composite",
      quiet: "a trace read left to right; the regex band makes it live",
      thesis: "A membership steps by symbolic derivatives, views follow each variable, monadic decomposition searches for a shared witness, and letter counts refute without building a word.",
      beats: [
        {
          text: "A derivative is the regex that remains after reading a letter; one symbolic engine computes them as a tree over character classes.",
        },
        {
          text: "A view constrains a variable by the state its run reaches: a reach view ends at a target state, a membership view in an accepting one; views on one variable must all hold.",
        },
        {
          text: "When memberships share variables, monadic decomposition reads each word left to right, takes one live state at a time for each variable, and asks whether the views on each variable share a word; it never writes the decomposition out.",
        },
        {
          text: "Letter counts can refute without building a word: up to six frequent letters are counted modulo 2 to 5, and a conflict follows when no choice of residues meets every membership and equation.",
        },
      ],
      intro: [["Layout", "Trace across panels: membership → derivative → views → decomposition"]],
      limits: [
        "No completeness claim: a traversal that stops short is undecided, never a refutation.",
        "No timings: the slide shows mechanisms, not speed.",
      ],
      chips: [
        {
          label: "seq::derive: the symbolic derivative engine",
          badge: "C++",
          tip: "The membership checks take their derivatives from seq::derive, the symbolic derivative engine that the rewriter owns. It represents δ(r) as an ITE-tree over character predicates; the leaves are the Brzozowski derivatives for each class of characters the regex cannot tell apart.",
          lit: "1",
          ev: "ev-derive",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/rewriter/seq_derive.h?plain=1#L45-L53",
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
          label: "seq_monadic.h: what the engine never builds",
          badge: "C++",
          tip: "seq::monadic decides a conjunction of memberships whose words are concatenations of variables and constants, such as x·a·x in R, with variables shared across words. It never writes the decomposition out as a disjunction and never builds the regex of a reachable state.",
          lit: "3",
          ev: "ev-mechanism",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_monadic.h?plain=1#L10-L16",
        },
        {
          label: "seq_mem_facet.cpp: the letter-count refutation",
          badge: "C++",
          tip: "check_letter_conflict counts letters modulo m.",
          lit: "4",
          ev: "ev-letter",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L120-L129",
        },
      ],
      panels: [],
    });
    return { group: "features", notes: "What: Storyboard stub for Regexes as walks and views: Trace across panels: membership → derivative → views → decomposition.\nWhy: A membership steps by symbolic derivatives, views follow each variable, monadic decomposition searches for a shared witness, and letter counts refute without building a word.\nWhen: Quiet: a trace read left to right; the regex band makes it live", el: sb.el, ...sb.hooks };
  },
});
