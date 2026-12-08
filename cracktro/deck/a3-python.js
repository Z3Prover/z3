// Bugs: a3-python output is triaged; only likely true positives become an issue.
window.CracktroDeck.slide({
  id: "a3-python",
  css: `
    .z3-fun { display: grid; gap: 14px; justify-items: center; }
    .z3-fun > div { display: grid; place-items: center; height: 88px; border-radius: 16px; font-size: 28px; color: #f0f6fc;
      background: color-mix(in srgb, var(--ac) 18%, #151b23); border: 1px solid color-mix(in srgb, var(--ac) 45%, transparent); }
  `,
  build: ({ h, head, em, at, steps, stepped }) => {
    const rows = [["100%", "a3 scans src/api/python/z3"], ["72%", "the agent reads each finding"], ["44%", "keeps likely true positives"], ["26%", "one [a3-python] issue, only if several"]];
    const el = h("section", { class: "slide ct bugs" },
      head("a3-python", ["Tool output in, ", em("triage out")], "Weekly on Sunday: run the analyzer on Z3's Python bindings, then judge it."),
      h("div", { class: "z3-fun", role: "list", "aria-label": "Narrowing funnel: tool scan, agent review, keep likely true positives, one issue." },
        rows.map(([w, t], i) => at(i, h("div", { role: "listitem", style: { width: w } }, t))))
    );
    const st = steps(el, 3);
    return {
      id: "a3-python", group: "bugs", el,
      notes: "What: Weekly on Sunday, the agent installs a3-python from PyPI, runs it over src/api/python/z3, separates likely true positives from noise and files an [a3-python] issue only when several are found. Funnel widths are illustrative: shape only, not measured ratios.\nWhy: The agent's value is the judgement between raw tool output and the issue tracker.\nWhen: Press → to narrow the funnel.",
      ...stepped(st),
    };
  },
});
