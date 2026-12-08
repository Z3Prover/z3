// Quality: the API coherence checker compares the same feature across bindings.
window.CracktroDeck.slide({
  id: "api-coherence-checker",
  css: `
    .z3-mx { display: grid; grid-template-columns: 330px repeat(8, 1fr); gap: 8px; font: 500 22px/1 var(--mono); }
    .z3-mx > * { display: grid; place-items: center; height: 64px; border-radius: 10px; background: #151b23e0; color: #c9d1d9; }
    .z3-mx .hd { background: none; color: #9198a1; font-size: 19px; }
    .z3-mx .api { justify-items: start; padding-left: 18px; color: #f0f6fc; }
    .z3-mx .y { color: var(--ac); }
    .z3-mx .n { background: none; border: 2px dashed #e3b341; color: #e3b341; }
  `,
  build: ({ h, head, em }) => {
    const L = ["Java", ".NET", "C++", "Python", "JS", "OCaml", "Go", "Rust"];
    const rows = [["Feature A", "yyyyyyyy"], ["Feature B", "yyyynyyn"], ["Feature C", "yyyyyyny"], ["Feature D", "ynyyyyyy"]];
    return {
      id: "api-coherence-checker", group: "quality",
      notes: "What: Daily, the agent picks a few APIs, finds their implementations in Java, .NET, C++, Python, TypeScript/JavaScript, OCaml, Go and the external Rust crate (prove-rs/z3.rs), and posts a discussion listing gaps with a suggested fix for each. The grid is illustrative: the features and gaps are not from a real report.\nWhy: Nine bindings drift silently; a grid of gaps is the natural shape of the agent's report.\nWhen: Point at a dashed cell: that's a gap the discussion would propose to close.",
      el: h("section", { class: "slide ct quality" },
        head("api-coherence-checker", ["Same feature, ", em("eight bindings")], "A daily discussion of what one language exposes and another lacks."),
        h("div", { class: "ct-illus" }, "Illustrative · not real report data"),
        h("div", { class: "z3-mx", role: "table", "aria-label": "Illustrative coherence grid: four features across eight bindings; dashed cells are gaps." },
          h("div", { class: "hd" }, "API"), L.map(l => h("div", { class: "hd" }, l)),
          rows.map(([n, s]) => [h("div", { class: "api" }, n), [...s].map(c => h("div", { class: c, "aria-label": c === "y" ? "present" : "missing" }, c === "y" ? "✓" : "gap"))])
        )
      ),
    };
  },
});
