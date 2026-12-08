// Intro: every agentic workflow in .github/workflows, grouped by job and labelled with its trigger.
window.CracktroDeck.slide({
  id: "agent-inventory",
  css: `
    .z3-inv { display: grid; grid-template-columns: repeat(4, 1fr); gap: 22px; align-items: start; }
    .z3-inv h3 { margin: 0 0 6px; font: 700 30px/1.2 var(--display); }
    .z3-inv .q h3 { color: #d2a8ff; } .z3-inv .b h3 { color: #e3b341; } .z3-inv .p h3 { color: #56d4dd; } .z3-inv .c h3 { color: #ffa657; }
    .z3-inv .col { display: grid; gap: 12px; }
    .z3-inv .ct-wf { padding: 12px 16px; }
    .z3-inv .ct-wf b { font-size: 21px; } .z3-inv .ct-wf span { font-size: 18px; }
  `,
  build: ({ h, head, em }) => {
    const G = [
      ["q", "Code quality · 4", [["code-simplifier", "daily → pull request"], ["code-conventions-analyzer", "daily → issue, discussion"], ["tactic-to-simplifier", "weekly → issue"], ["api-coherence-checker", "daily → discussion"]]],
      ["b", "Bug hunting · 5", [["memory-safety-report", "after sanitizer run → issue"], ["csa-analysis", "weekly → discussion"], ["a3-python", "weekly → issue"], ["compare-stats-anomaly-reporter", "every 12 h → discussion"], ["smtlib-benchmark-finder", "monthly → discussion"]]],
      ["p", "Proof checks · 5", [["fstar-nfv-audit", "pull request → comment"], ["sea-mlir-nfv-audit", "pull request → evidence"], ["nfv-pr-review", "pull request → comment"], ["nfv-source-context", "called by NFV runs"], ["pulse-checker-repair", "after Pulse run → issue"]]],
      ["c", "Community · 4", [["issue-backlog-processor", "every 2 days → discussion"], ["release-notes-updater", "weekly → discussion"], ["academic-citation-tracker", "monthly → discussion"], ["workflow-suggestion-agent", "weekly → discussion"]]],
    ];
    return {
      id: "agent-inventory", group: "agents",
      notes: "What: All 18 agentic workflows in .github/workflows/*.md on 8 Dec 2026, grouped into four jobs, each with its trigger and the output it may write. All declare the Copilot engine.\nWhy: The inventory shows the shape of the factory before we zoom in: most agents report through discussions and issues, and only code-simplifier proposes code.\nWhen: Let the audience scan the four columns, then go to the interlude.",
      el: h("section", { class: "slide ct agents" },
        head("Inventory", ["18 agentic workflows, ", em("four jobs")], "Every .github/workflows/*.md file, with its trigger and what it may write."),
        h("div", { class: "z3-inv" }, G.map(([c, t, ws]) => h("div", { class: `col ${c}` }, h("h3", {}, t), ws.map(([n, s]) => h("div", { class: "ct-wf" }, h("b", {}, n), h("span", {}, s))))))
      ),
    };
  },
});
