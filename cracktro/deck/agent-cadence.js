// Community: all 18 agentic workflows by what wakes them, from every PR to once a month.
window.CracktroDeck.slide({
  id: "agent-cadence",
  css: `
    .z3-cad { display: grid; gap: 12px; }
    .z3-cad .row { display: grid; grid-template-columns: 250px 1fr; gap: 20px; align-items: center; }
    .z3-cad .k { font: 600 22px var(--mono); color: #9198a1; text-align: right; }
    .z3-cad .v { display: flex; gap: 10px; flex-wrap: wrap; }
    .z3-cad .v span { padding: 8px 16px; border-radius: 10px; font: 500 21px var(--mono); color: #f0f6fc; background: #151b23e0; border: 1px solid #30363d; }
    .z3-cad .v span.hi { border-color: var(--ac); color: var(--ac); }
  `,
  build: ({ h, head, em, at, steps, stepped }) => {
    const R = [
      ["every PR", ["fstar-nfv-audit", "nfv-pr-review", "sea-mlir-nfv-audit"]],
      ["after CI", ["memory-safety-report", "pulse-checker-repair"]],
      ["when called", ["nfv-source-context"]],
      ["every 12 h", ["compare-stats-anomaly-reporter"]],
      ["daily", ["code-simplifier", "code-conventions-analyzer", "api-coherence-checker"]],
      ["every 2 days", ["issue-backlog-processor"]],
      ["weekly", ["csa-analysis", "a3-python", "tactic-to-simplifier", "release-notes-updater", "workflow-suggestion-agent"]],
      ["monthly", ["smtlib-benchmark-finder", "academic-citation-tracker"]],
    ];
    const hi = new Set(["workflow-suggestion-agent", "academic-citation-tracker"]);
    const el = h("section", { class: "slide ct community" },
      head("When they run", ["18 agents, ", em("eight rhythms")], "From every pull request to once a month."),
      h("div", { class: "z3-cad", role: "table", "aria-label": "The 18 agentic workflows grouped by trigger or schedule." },
        R.map(([k, v], i) => at(i < 3 ? 0 : 1, h("div", { class: "row", role: "row" }, h("div", { class: "k" }, k), h("div", { class: "v" }, v.map(n => h("span", { class: hi.has(n) ? "hi" : "" }, n)))))))
    );
    const st = steps(el, 1);
    return {
      id: "agent-cadence", group: "community", el,
      notes: "What: All 18 .md workflows in .github/workflows by trigger: three on pull requests, two chained after CI, one called by another, then schedules from every 12 hours to monthly. Highlighted: academic-citation-tracker (1st of the month, papers and projects using Z3 and which features they use) and workflow-suggestion-agent (weekly, proposes new agents for this repo).\nWhy: Cadence is a design choice: proof checks gate PRs; research and suggestions can wait a month or a week.\nWhen: Press → to add the scheduled rows.",
      ...stepped(st),
    };
  },
});
