// Bugs: CI produces sanitizer logs; an agent reads them; one issue comes out.
window.CracktroDeck.slide({
  id: "memory-safety-report",
  build: ({ h, head, em, steps, stepped, pipe, blob }) => {
    const F = ".github/workflows/memory-safety-report.md";
    const trig = ["on:", "  workflow_run:", "    workflows: [\"Memory Safety Analysis\"]", "    types: [completed]", "    branches:", "      - master"];
    const out = ["safe-outputs:", "  report-failure-as-issue: false", "  mentions: false", "  allowed-github-references: []", "  max-bot-mentions: 1", "  create-issue:", "    title-prefix: \"[Memory Safety] \"", "    labels: [bug, memory-safety, automated-analysis]", "    max: 1"];
    const svg = pipe("ms", [
      { kicker: "PLAIN CI", icon: "tasklist", label: "Memory Safety Analysis", sub: ["ASan + UBSan builds", "run the test suite"] },
      { kicker: "TRIGGER", icon: "stopwatch", label: "workflow_run", sub: ["when it completes", "on master"], evidence: { kind: "yaml", title: "Chained trigger", file: F, lines: trig, first: 6, mark: [8, 9, 11], note: "The agent starts only after the sanitizer workflow finishes on master.", href: blob(F, 6, 11) } },
      { kicker: "AGENT", engine: "copilot", label: "Copilot", sub: ["reads the sanitizer logs", "remembers past runs"] },
      { kicker: "SAFE OUTPUT", icon: "issue", label: "One issue", sub: ["[Memory Safety] prefix", "at most one per run"], evidence: { kind: "yaml", title: "Bounded output", file: F, lines: out, first: 40, mark: [46, 47, 48], note: "At most one labelled issue per run, with no @-mentions.", href: blob(F, 40, 48) } },
    ], "memory-safety-report: the Memory Safety Analysis CI workflow completes; workflow_run starts a Copilot agent that reads sanitizer logs; it may file one labelled issue.");
    const el = h("section", { class: "slide ct bugs" },
      head("memory-safety-report", ["CI finds it, ", em("an agent explains it")], "Sanitizers already run; the agent turns their logs into one readable issue."),
      h("div", { class: "ct-body" }, svg, h("p", { class: "ct-src" }, "Click the trigger or the issue for lines in .github/workflows/memory-safety-report.md."))
    );
    const st = steps(el, 3);
    return {
      id: "memory-safety-report", group: "bugs", el,
      notes: "What: A plain CI workflow, Memory Safety Analysis, builds Z3 with AddressSanitizer and UndefinedBehaviorSanitizer. When it completes on master, workflow_run starts this agent, which reads the logs (with cache-memory to recall earlier runs) and may file at most one [Memory Safety] issue.\nWhy: Chaining onto existing CI means no new build: the agent spends its time reading, not compiling.\nWhen: Press → per stage; click the trigger or issue node for the YAML.",
      ...stepped(st),
    };
  },
});
