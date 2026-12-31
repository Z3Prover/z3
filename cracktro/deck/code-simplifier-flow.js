// Quality: the one agent that proposes code, end to end, from schedule to a maintainer's merge.
window.CracktroDeck.slide({
  id: "code-simplifier-flow",
  build: ({ h, head, em, steps, stepped, pipe, blob }) => {
    const F = ".github/workflows/code-simplifier.md";
    const src = [
      "---", "name: Code Simplifier", "description: Analyzes recently modified code and creates pull requests with simplifications that improve clarity, consistency, and maintainability while preserving functionality", "on:", "  schedule: daily", "  skip-if-match: 'is:pr is:open in:title \"[code-simplifier]\"'", "",
      "engine:", "  id: copilot", "  model-routing:", "    goal: cost", "    mode: auto", "",
      "permissions:", "  contents: read", "  issues: read", "  pull-requests: read", "  copilot-requests: write", "", "tracker-id: code-simplifier", "", "",
      "safe-outputs:", "  report-failure-as-issue: false", "  create-pull-request:", "    title-prefix: \"[code-simplifier] \"", "    labels: [refactoring, code-quality, automation]", "    reviewers: [copilot]", "    expires: 1d",
    ];
    const ev = (title, a, b, mark, note) => ({ kind: "yaml", title, file: F, lines: src.slice(a - 1, b), first: a, mark, note, href: blob(F, a, b) });
    const svg = pipe("cs", [
      { kicker: "TRIGGER", icon: "calendar", label: "Daily schedule", sub: ["skipped while a", "its last PR is open"], evidence: ev("Trigger", 4, 6, [5, 6], "Runs daily, but not while its previous pull request is still open.") },
      { kicker: "AGENT · READ-ONLY", engine: "copilot", label: "Copilot", sub: ["reads yesterday's commits", "simplifies, same behaviour"], evidence: ev("Read-only agent", 8, 18, [15, 16, 17], "The agent job can read contents, issues and pull requests; it cannot write to the repository.") },
      { kicker: "CHECK", icon: "shieldCheck", label: "Threat detection", sub: ["scans the proposed patch", "before anything is written"] },
      { kicker: "SAFE OUTPUT", icon: "pr", label: "Pull request", sub: ["[code-simplifier] prefix", "expires after one day"], evidence: ev("Write-scoped safe output", 23, 29, [25, 26, 29], "The only write it may request is one labelled pull request that expires after a day.") },
      { kicker: "HUMAN GATE", person: true, label: "Maintainer", sub: ["reviews, merges", "or lets it expire"] },
    ], "code-simplifier: a daily schedule starts a read-only Copilot agent; threat detection scans its patch; a safe output opens a labelled pull request; a maintainer decides.");
    const el = h("section", { class: "slide ct quality" },
      head("code-simplifier", ["The agent proposes, ", em("a maintainer merges")], "The only workflow here that writes code, and it can only open a pull request."),
      h("div", { class: "ct-body" }, svg, h("p", { class: "ct-src" }, "Click the trigger, agent or pull request for the lines in .github/workflows/code-simplifier.md."))
    );
    const st = steps(el, 4);
    return {
      id: "code-simplifier-flow", group: "quality", el,
      notes: "What: code-simplifier runs daily unless its last pull request is still open; a Copilot agent with read-only permissions simplifies code touched yesterday; gh-aw threat detection scans the patch; the create-pull-request safe output opens one labelled PR that expires after a day; a maintainer reviews it.\nWhy: It is the gh-aw security model in one picture: the agent never holds write access, and every change lands through a person.\nWhen: Press → for each stage; click a node to show its YAML lines.",
      ...stepped(st),
    };
  },
});
