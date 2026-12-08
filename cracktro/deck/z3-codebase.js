// Intro: the size of what the agents look after, counted from the checkout.
window.CracktroDeck.slide({
  id: "z3-codebase",
  css: `
    .z3-kpi { display: grid; gap: 8px; padding: 30px; border-radius: 20px; background: #151b23e0; border: 1px solid #30363d; }
    .z3-kpi b { font: 800 88px/1 var(--display); color: var(--ac); }
    .z3-kpi span { font-size: 26px; color: #c9d1d9; }
  `,
  build: ({ h, head, em }) => {
    const K = [["~796k", "lines of C++ in src/"], ["2,262", ".cpp and .h files"], ["209", "unit test sources in src/test"], ["39", "plain GitHub Actions workflows"]];
    return {
      id: "z3-codebase", group: "agents",
      notes: "What: Counts from the checkout on 8 Dec 2026 (commit 477eea1): about 796,000 lines across 2,262 .cpp and .h files under src/, 209 unit-test sources in src/test, and 39 conventional Actions workflows for builds, sanitizers and releases.\nWhy: This is the scale a small team of maintainers keeps sound; the numbers explain why repetitive review work is worth handing to agents.\nWhen: Read the four numbers and move on to the pain points.",
      el: h("section", { class: "slide ct agents" },
        head("The repository", ["A big prover, ", em("a small team")], "Counted from the checkout on 8 Dec 2026."),
        h("div", { class: "ct-grid4" }, K.map(([n, t]) => h("div", { class: "z3-kpi" }, h("b", {}, n), h("span", {}, t)))),
        h("p", { class: "ct-src" }, "Source: find src -name '*.cpp' -o -name '*.h' | wc -l, and line counts at commit 477eea1.")
      ),
    };
  },
});
