// Agents: 18 unnamed units drop onto a write-power ladder: 17 only report, 1 may propose code, 0 may push.
window.CracktroDeck.slide({
  id: "agent-inventory",
  css: `
    .z3-ai { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-ai .u { transform: translate(var(--x0), var(--y0)); transition: transform .9s cubic-bezier(.65, 0, .35, 1) var(--d); }
    .ct:not([data-step="0"]) .z3-ai .u { transform: translate(var(--x1), var(--y1)); }
    .ct:is([data-step="2"], [data-step="3"]) .z3-ai .u.pr { transform: translate(var(--x2), var(--y2)); }
    .z3-ai .u rect { fill: #2a313c; stroke: #6e7681; stroke-width: 2; transition: fill .5s, stroke .5s; }
    .ct[data-step="1"] .z3-ai .u.pr rect { fill: transparent; stroke: #c9d1d9; stroke-dasharray: 6 5; }
    .ct:is([data-step="2"], [data-step="3"]) .z3-ai .u:not(.pr) rect { fill: #1c2128; stroke: #484f58; }
    .ct:is([data-step="2"], [data-step="3"]) .z3-ai .u.pr rect { fill: var(--ac); stroke: var(--ac); }
    .z3-ai .lane { fill: none; stroke: #30363d; stroke-width: 2; stroke-dasharray: 4 8; }
    .z3-ai .ll { fill: #f0f6fc; font: 600 28px var(--sans); }
    .z3-ai .ls { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-ai .cl { fill: #c9d1d9; font: 500 22px var(--mono); }
    .z3-ai .cl tspan { fill: #f0f6fc; font-weight: 700; }
    .z3-ai .intro { fill: #c9d1d9; font: 500 28px var(--sans); }
    .z3-ai .q { fill: #f0f6fc; font: 700 40px var(--display); text-anchor: middle; }
    .z3-ai .big { fill: var(--ac); font: 800 64px var(--display); }
    .z3-ai .nm { fill: #f0f6fc; font: 600 26px var(--mono); }
    .z3-ai .zero { fill: none; stroke: #8b949e; stroke-width: 2; stroke-dasharray: 6 5; }
    .z3-ai .zn { fill: #f0f6fc; font: 800 64px var(--display); }
    .z3-ai .zt { fill: #c9d1d9; font: 400 26px var(--sans); }
    .z3-ai .lay { opacity: 0; transition: opacity .5s; }
    .ct[data-step="0"] .z3-ai .lay.s0,
    .ct:not([data-step="0"]) .z3-ai .lay.s1,
    .ct[data-step="1"] .z3-ai .lay.only1,
    .ct:is([data-step="2"], [data-step="3"]) .z3-ai .lay.s2,
    .ct[data-step="3"] .z3-ai .lay.s3 { opacity: 1; }
    @media (prefers-reduced-motion: reduce) { .z3-ai .u, .z3-ai .u rect, .z3-ai .lay { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // safe-outputs of every .github/workflows/*.md at commit 477eea1; channel = the first output each declares.
    const WF = [
      ["a3-python", "issue"], ["academic-citation-tracker", "discussion"], ["api-coherence-checker", "discussion"],
      ["code-conventions-analyzer", "issue"], ["code-simplifier", "pr"], ["compare-stats-anomaly-reporter", "discussion"],
      ["csa-analysis", "discussion"], ["fstar-nfv-audit", "comment"], ["issue-backlog-processor", "discussion"],
      ["memory-safety-report", "issue"], ["nfv-pr-review", "comment"], ["nfv-source-context", "artifact"],
      ["pulse-checker-repair", "issue"], ["release-notes-updater", "discussion"], ["sea-mlir-nfv-audit", "comment"],
      ["smtlib-benchmark-finder", "discussion"], ["tactic-to-simplifier", "issue"], ["workflow-suggestion-agent", "discussion"],
    ];
    const CH = [["discussion", "discussion"], ["issue", "issue"], ["comment", "PR comment"], ["artifact", "artifact"]];
    const U = 46, P = 56, GAP = 30, X0 = 420;
    const LY = { push: 30, pr: 180, rep: 330 }, LH = 110, uy = k => LY[k] + (LH - U) / 2;
    let x = X0;
    const cl = [];
    const pos = {};
    for (const [c, label] of CH) {
      const ws = WF.filter(w => w[1] === c);
      cl.push(s("text", { class: "cl", x, y: LY.rep + LH + 34 }, s("tspan", {}, String(ws.length)), ` ${label}`));
      ws.forEach(w => { pos[w[0]] = x; x += P; });
      x += GAP;
    }
    const prX1 = x;
    const units = WF.map(([n, c], i) => {
      const x0 = X0 + i * P, y0 = uy("rep");
      const x1 = c === "pr" ? prX1 : pos[n], y1 = uy("rep");
      return s("g", {
        class: `u${c === "pr" ? " pr" : ""}`,
        style: `--x0:${x0}px;--y0:${y0}px;--x1:${x1}px;--y1:${y1}px;--x2:${X0}px;--y2:${uy("pr")}px;--d:${i * 25}ms`,
      }, s("title", {}, n), s("rect", { width: U, height: U, rx: 10 }));
    });
    const lane = (k, title, sub) => [
      s("rect", { class: "lane", x: X0 - 24, y: LY[k], width: 1640 - X0 + 24, height: LH, rx: 16 }),
      s("text", { class: "ll", x: 0, y: LY[k] + 50 }, title),
      s("text", { class: "ls", x: 0, y: LY[k] + 82 }, sub),
    ];
    const g = [
      s("g", { class: "lay s0" },
        s("text", { class: "intro", x: X0, y: LY.rep - 30 }, "18 agentic workflows in .github/workflows"),
        s("text", { class: "q", x: 820, y: LY.pr + 40 }, "How many may change Z3's code?")),
      s("g", { class: "lay s1" },
        ...lane("push", "Push to a branch", "rewrites code"),
        ...lane("pr", "Open a pull request", "proposes code"),
        ...lane("rep", "Report only", "writes about code"), ...cl),
      s("g", { class: "lay only1" },
        s("text", { class: "cl", x: prX1 + U / 2, y: LY.rep - 14, "text-anchor": "middle" }, s("tspan", {}, "? 1 left"))),
      ...units,
      s("g", { class: "lay s2" },
        s("text", { class: "nm", x: X0 + U + 24, y: uy("pr") + 36 }, "code-simplifier"),
        s("text", { class: "big", x: 1640, y: uy("pr") + 50, "text-anchor": "end" }, "1 of 18")),
      s("g", { class: "lay s3" },
        s("rect", { class: "zero", x: X0, y: uy("push"), width: U, height: U, rx: 10 }),
        s("text", { class: "zn", x: X0 + U + 24, y: uy("push") + 50 }, "0"),
        s("text", { class: "zt", x: X0 + U + 84, y: uy("push") + 38 }, "none may push to an existing branch")),
    ];
    const labels = [
      "Unit chart, step 1 of 4: 18 identical squares, one per agentic workflow in .github/workflows, ask how many may change Z3's code.",
      "Step 2 of 4: a ladder of write power appears: push to a branch, open a pull request, report only. 17 squares settle on report only: 8 discussions, 5 issues, 3 PR comments, 1 artifact. One square is left over.",
      "Step 3 of 4: the last square rises to open a pull request: code-simplifier, 1 of 18. The other 17 dim.",
      "Step 4 of 4: the push rung stays empty: 0 workflows may push to an existing branch. Code changes reach Z3 only as one agent's pull request; 17 agents only report.",
    ];
    const svg = aw.svg({ cls: "z3-ai", viewBox: "0 0 1640 520", label: labels[0] }, ...g);
    const F = ".github/workflows/code-simplifier.md";
    const ev = evidence({
      kind: "markdown", title: "The only create-pull-request", file: F, first: 23, mark: [25, 29], href: blob(F, 23, 29),
      lines: [
        "safe-outputs:",
        "  report-failure-as-issue: false",
        "  create-pull-request:",
        "    title-prefix: \"[code-simplifier] \"",
        "    labels: [refactoring, code-quality, automation]",
        "    reviewers: [copilot]",
        "    expires: 1d",
      ],
      note: "No other workflow's safe-outputs declares create-pull-request or push-to-pull-request-branch.",
    });
    const el = h("section", { class: "slide ct agents" },
      head("Inventory", ["17 agents report, ", em("one may propose code")]),
      h("div", { class: "ct-body" }, svg,
        h("p", { class: "ct-src" }, "MEASURED · safe-outputs of 18 .github/workflows/*.md at 477eea1 · reports counted by first channel"),
        ev)
    );
    const st = steps(el, 3);
    const sync = fn => (...a) => {
      const r = fn(...a);
      svg.setAttribute("aria-label", labels[Number(el.dataset.step) || 0]);
      return r;
    };
    const ctl = { enter: sync(st.enter), steps: st.steps, onNext: sync(st.onNext), onPrev: sync(st.onPrev) };
    return {
      id: "agent-inventory", group: "agents", el,
      notes: "What: All 18 agentic workflows in .github/workflows/*.md at commit 477eea1, placed by the strongest write their safe-outputs block allows. 17 only report: 8 discussions, 5 issues, 3 PR comments and 1 run artifact (counted under the first channel each declares; some also write a second kind). Only code-simplifier declares create-pull-request, with Copilot as reviewer; none may push to an existing branch.\nWhy: Many eyes, one tightly gated pen: agents mostly write about the code, and code itself arrives only as a pull request someone must review.\nWhen: Press → three times: the ladder and the 17 reporters, the one pull-request writer, then the empty push rung. Show evidence opens code-simplifier's safe-outputs.",
      ...stepped(ctl),
    };
  },
});
