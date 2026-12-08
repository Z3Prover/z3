// Proof: a toolchain of chips, and the rule that PR code is never built.
window.CracktroDeck.slide({
  id: "sea-mlir-nfv-audit",
  css: `
    .z3-chain { display: flex; align-items: center; gap: 18px; flex-wrap: wrap; }
    .z3-chain span { padding: 22px 30px; border-radius: 16px; font: 500 30px var(--mono); color: #f0f6fc;
      background: color-mix(in srgb, var(--ac) 16%, #151b23); border: 1px solid color-mix(in srgb, var(--ac) 50%, transparent); }
    .z3-chain i { color: var(--ac); font-style: normal; font-size: 34px; }
  `,
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const chain = ["C/C++ extract", "Clang 18", "SeaHorn", "sea-mlir", "verdict"];
    const el = h("section", { class: "slide ct proof" },
      head("sea-mlir-nfv-audit", ["Compile an extract, ", em("never the PR")], "Property checks with replayed counterexamples on changed C/C++."),
      h("div", { class: "z3-chain", role: "img", "aria-label": "Toolchain: C/C++ extract, Clang 18, SeaHorn, sea-mlir, verdict." },
        chain.map((c, i) => [i ? h("i", {}, "→") : null, h("span", {}, c)])),
      at(1, h("div", { class: "ct-grid3" },
        card("Rule", "Isolated extracts only", h("p", {}, "Never the whole PR file, its build flags or its preprocessor code.")),
        card("Rule", "Trusted solver", h("p", {}, "The bundled release solver, never a Z3 built from the PR.")),
        card("Verdict", "proved · counterexample · inconclusive", h("p", {}, "Plus how the model was made: compiled source or hand-written."))))
    );
    const st = steps(el, 1);
    return {
      id: "sea-mlir-nfv-audit", group: "proof", el,
      notes: "What: On PRs that change src/**/*.cpp, .h or .c, the agent takes small reviewed extracts of the changed code through Clang 18, SeaHorn and sea-mlir, checks properties and replays counterexamples. It never compiles the full PR file or uses its build flags, and checks run on the bundled release solver, not a Z3 built from the PR. Verdicts are proved, counterexample or inconclusive, labelled with whether the model was compiled from source or hand-written.\nWhy: Verifying a solver with that same, possibly modified, solver would prove little; the rules keep the evidence honest.\nWhen: Press → for the rules.",
      ...stepped(st),
    };
  },
});
