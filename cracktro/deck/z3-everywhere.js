// Product: bindings shipped from src/api, and the kinds of tools built on them.
window.CracktroDeck.slide({
  id: "z3-everywhere",
  css: `
    .z3-langs { display: flex; flex-wrap: wrap; gap: 16px; }
    .z3-langs span { padding: 14px 26px; border-radius: 14px; border: 1px solid #3d444d; background: #0d1117e8; font: 600 30px/1 var(--mono); color: #f0f6fc; }
    .z3-langs span.c { border-color: var(--ac); color: var(--ac); }
  `,
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const langs = ["C", "C++", "Python", ".NET", "Java", "JavaScript", "OCaml", "Go", "Julia"];
    const el = h("section", { class: "slide ct product" },
      head("Bindings", ["One C API, ", em("many languages")], "Every binding in src/api wraps the same C API, so a fix in the core reaches every caller."),
      h("div", { class: "ct-body" },
        h("div", { class: "z3-langs" }, langs.map((l, i) => h("span", { class: i === 0 ? "c" : "" }, l))),
        at(1, h("div", { class: "ct-cols" },
          card("Built on Z3", "Verifiers and analysers", h("p", {}, "Program verifiers, symbolic execution engines, test generators and type checkers send their questions to Z3.")),
          card("The consequence", "Bugs travel far", h("p", {}, "A wrong answer in the core shows up as a wrong verdict in every tool and language above it."))
        ))
      )
    );
    const st = steps(el, 1);
    return {
      id: "z3-everywhere", group: "product", el,
      notes: "What: src/api holds the C API plus bindings for C++, Python, .NET, Java, JavaScript, OCaml (ml), Go and Julia; the C API is listed first because every binding wraps it. Program verifiers, symbolic executors and test generators sit on top.\nWhy: The reach is the point: one regression in the core becomes a wrong verdict in many downstream tools, which is why the repository invests in checks.\nWhen: Press → for the consequence, then continue to the payoff slide.",
      ...stepped(st),
    };
  },
});
