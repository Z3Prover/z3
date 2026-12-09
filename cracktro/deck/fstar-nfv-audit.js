// Proof: on every PR touching src/, F* checks the changed semantics; publishing waits for two gates.
window.CracktroDeck.slide({
  id: "fstar-nfv-audit",
  build: ({ h, head, em, steps, stepped, pipe, blob }) => {
    const F = ".github/workflows/fstar-nfv-audit.md";
    const svg = pipe("fs", [
      { kicker: "TRIGGER", icon: "pr", label: "Pull request", sub: ["to master, touching", "src/** or fstar/**"], evidence: { kind: "yaml", title: "pull_request_target", file: F, lines: ["on:", "  pull_request_target:", "    branches: [master]", "    types: [opened, synchronize, reopened, ready_for_review]", "    paths:", "      - \"src/**\"", "      - \"fstar/**\"", "      - \"!fstar/audits/**\"", "  roles: all"], first: 5, mark: [6, 10, 11], note: "Runs on PRs to master that change Z3 sources or F* models; the job does not check out the PR.", href: blob(F, 5, 13) } },
      { kicker: "AGENT · NO CHECKOUT", engine: "copilot", label: "Copilot + F*", sub: ["models the changed behaviour", "states coverage limits"] },
      { kicker: "GATE 1", icon: "check", label: "Agent succeeded", sub: ["the audit finished", "within 60 minutes"] },
      { kicker: "GATE 2", icon: "shieldCheck", label: "Threat detection", sub: ["the bundle is scanned", "before publishing"] },
      { kicker: "CUSTOM SAFE OUTPUT", icon: "comment", label: "publish-fstar-audit", sub: ["artifacts + one PR comment", "never touches the branch"], evidence: { kind: "yaml", title: "Two-gate publish job", file: F, lines: ["  jobs:", "    publish-fstar-audit:", "      description: Publish one bounded F* audit bundle as run artifacts and a comment for the triggering PR, without modifying its branch.", "      runs-on: ubuntu-latest", "      if: needs.agent.result == 'success' && needs.detection.result == 'success' && needs.detection.outputs.detection_success == 'true'"], first: 34, mark: [35, 38], note: "The publish job runs only if both the agent and detection jobs succeeded.", href: blob(F, 34, 38) } },
    ], "fstar-nfv-audit: a pull request starts a Copilot agent with F*; publishing needs the agent to succeed and threat detection to pass; a custom safe-output job posts artifacts and a comment.");
    const el = h("section", { class: "slide ct proof" },
      head("fstar-nfv-audit", ["Formal evidence ", em("on every PR")], "F* models what changed, and says what it did not cover."),
      h("div", { class: "ct-body" }, svg, h("p", { class: "ct-src" }, "Click the trigger or publish job for lines in .github/workflows/fstar-nfv-audit.md."))
    );
    const st = steps(el, 4);
    return {
      id: "fstar-nfv-audit", group: "proof", el,
      notes: "What: On pull requests to master that touch src/** or fstar/**, a Copilot agent (with checkout: false, so the PR is data, not code to run) writes F* models of the changed semantics. A custom safe-output job, publish-fstar-audit, uploads the proof sources and posts one revision-specific comment, but only if the agent job and threat detection both succeeded.\nWhy: Reviewers get reproducible formal evidence plus explicit coverage limits, and the branch is never modified.\nWhen: Press → per stage; click the first and last nodes for YAML.",
      ...stepped(st),
    };
  },
});
