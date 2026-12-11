// Finale: a callback recap. The four agent jobs from #inspire send what they produce (callbacks to their bands);
// the direct push is struck (#agent-inventory: 0 of 18 may push), and every proposal converges on one maintainer gate.
window.CracktroDeck.slide({
  id: "finale",
  css: `
    .fin-h h2 { display: grid; }
    .fin-h h2 > span { grid-area: 1 / 1; transition: opacity .45s, transform .45s cubic-bezier(.3,1.4,.4,1); }
    .fin-h h2 > .a { opacity: 0; transform: translateY(18px); }
    .ct.finale:is([data-step="3"], [data-step="4"]) .fin-h h2 > .q { opacity: 0; transform: translateY(-18px); }
    .ct.finale:is([data-step="3"], [data-step="4"]) .fin-h h2 > .a { opacity: 1; transform: none; }
    .z3-fin { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-fin .zn { fill: #9198a1; font: 600 18px var(--mono); letter-spacing: .1em; }
    .z3-fin .card { fill: #0d1117; stroke: #3d444d; stroke-width: 2; }
    .z3-fin .tk { fill: #9198a1; font: 500 17px var(--mono); letter-spacing: .1em; }
    .z3-fin .tn { fill: #f0f6fc; font: 700 32px var(--display); }
    .z3-fin .cn { fill: #f0f6fc; font: 600 27px var(--sans); }
    .z3-fin .cs { fill: #9198a1; font: 400 19px var(--mono); }
    .z3-fin .ln { fill: none; stroke: #6e7681; stroke-width: 3; }
    .z3-fin .z3-wire { stroke: #6e7681; stroke-width: 3; stroke-dasharray: 8 7; }
    .slide.active .z3-fin .z3-wire { animation: z3-dash 1.2s linear infinite; }
    @media (prefers-reduced-motion: reduce) { .slide.active .z3-fin .z3-wire { animation: none; } }
    .z3-fin .node { fill: #0d1117; stroke: #4493f8; stroke-width: 4; }
    .z3-fin .z3 { fill: #f0f6fc; font: 800 46px var(--display); }
    .fin-foot.cr-reveal-item { outline: none; }
    .z3-fin .byp { fill: none; stroke: #6e7681; stroke-width: 3; stroke-dasharray: 10 9; }
    .z3-fin .x { stroke: #f85149; stroke-width: 7; stroke-linecap: round; }
    .z3-fin .bl { fill: #f0f6fc; font: 600 24px var(--sans); }
    .z3-fin .bs { fill: #9198a1; font: 400 19px var(--mono); }
    .z3-fin .gl { fill: #f0f6fc; font: 700 30px var(--display); }
    .z3-fin .gs { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-fin .gate { fill: none; stroke: #6e7681; stroke-width: 3; stroke-dasharray: 4 7; }
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin .conv .z3-wire,
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin .merge { stroke: var(--ac); }
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin .gate { stroke: var(--ac); stroke-dasharray: none; }
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin .gs { fill: var(--ac); }
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin .node { stroke: var(--ac); }
    .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin :is(.byp, .bl, .bs) { opacity: .45; }
    .ct.finale[data-step="2"] .z3-fin .s1, .ct.finale:is([data-step="3"], [data-step="4"]) .z3-fin :is(.s0, .s1) { opacity: .55; }
    .fin-foot { display: flex; align-items: center; gap: 28px; }
    .fin-foot a { color: var(--ac); font: 500 28px var(--mono); }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // Jobs and agent counts from #inspire (the 18 .md workflows in .github/workflows); each output is a callback
    // to that band: code-simplifier's one-day PR, the #memory-safety-report issue, #pulse-checker-repair's PARTIAL,
    // #issue-backlog-processor's create-discussion or noop.
    const JOBS = [
      { job: "Code quality", n: 4, icon: "pr", out: "Pull request", sub: "expires after a day" },
      { job: "Bug hunting", n: 5, icon: "issue", out: "Issue #10704", sub: "two crashes, one root cause" },
      { job: "Proof checks", n: 5, icon: "comment", out: "PR comment", sub: "PARTIAL stays PARTIAL" },
      { job: "Community", n: 4, icon: "discussion", out: "Discussion", sub: "or a declared noop" },
    ];
    const TW = 290, TH = 104, CX = 360, CW = 420, Y0 = 50, DY = 124;
    const GX = 1130, GY = Y0 + (4 * DY - (DY - TH)) / 2, MX = 1510;
    const g = [s("defs", {}, aw.arrow("finA", "#8b949e"))];
    // Step 0: the four jobs.
    g.push(s("g", { "data-step": "0" }, s("g", { class: "s0" },
      s("text", { class: "zn", x: 0, y: 22 }, "WHO CHECKS Z3 · 18 AGENTS"),
      ...JOBS.flatMap((j, i) => {
        const y = Y0 + i * DY;
        return [
          s("rect", { class: "card", x: 0, y, width: TW, height: TH, rx: 20 }),
          s("text", { class: "tk", x: 24, y: y + 38 }, `${j.n} AGENTS`),
          s("text", { class: "tn", x: 24, y: y + 80 }, j.job),
        ];
      }))));
    // Step 1: what each job hands over.
    g.push(s("g", { "data-step": "1" }, s("g", { class: "s1" },
      s("text", { class: "zn", x: CX, y: 22 }, "WHAT THEY PROPOSE"),
      ...JOBS.flatMap((j, i) => {
        const y = Y0 + i * DY, cy = y + TH / 2;
        return [
          s("path", { class: "ln", d: `M${TW + 8} ${cy} H${CX - 10}`, "marker-end": "url(#finA)" }),
          s("rect", { class: "card", x: CX, y, width: CW, height: TH, rx: 20 }),
          aw.icon(j.icon, CX + 42, cy, 34, "#9198a1"),
          s("text", { class: "cn", x: CX + 82, y: y + 46 }, j.out),
          s("text", { class: "cs", x: CX + 82, y: y + 80 }, j.sub),
        ];
      }))));
    // Step 2: the shortcut that does not exist.
    const ax = (CX + CW + MX) / 2 - 40;
    g.push(s("g", { "data-step": "2" },
      s("path", { class: "byp", d: `M${CX + CW + 10} ${Y0 + TH / 2} C${ax - 160} ${Y0 - 40}, ${ax + 200} ${Y0 - 40}, ${MX} ${GY - 62}` }),
      s("g", { transform: `translate(${ax} ${Y0 + 4})` },
        s("line", { class: "x", x1: -16, y1: -16, x2: 16, y2: 16 }),
        s("line", { class: "x", x1: 16, y1: -16, x2: -16, y2: 16 })),
      s("text", { class: "bl", x: ax, y: Y0 + 66, "text-anchor": "middle" }, "Push to a branch: 0 of 18"),
      s("text", { class: "bs", x: ax, y: Y0 + 96, "text-anchor": "middle" }, "17 report · 1 may open a PR")));
    // Step 3, the Peak: every proposal converges on one maintainer gate, the only way into master.
    g.push(s("g", { "data-step": "3" },
      s("g", { class: "conv" }, ...JOBS.map((_, i) => {
        const cy = Y0 + i * DY + TH / 2;
        return s("path", { class: "z3-wire", fill: "none", d: `M${CX + CW + 10} ${cy} C${CX + CW + 160} ${cy}, ${GX - 200} ${GY}, ${GX - 78} ${GY}`, "marker-end": "url(#finA)" });
      })),
      s("circle", { class: "gate", cx: GX, cy: GY, r: 70 }),
      aw.maintainer({ x: GX, y: GY, w: 0, cls: "on" }),
      s("text", { class: "gl", x: GX, y: GY + 116, "text-anchor": "middle" }, "Maintainer"),
      s("text", { class: "gs", x: GX, y: GY + 148, "text-anchor": "middle" }, "reviews · merges · or not"),
      s("path", { class: "ln merge", d: `M${GX + 80} ${GY} H${MX - 58}`, "marker-end": "url(#finA)" })));
    // Z3 (the #inspire disc) is on stage from the start: the destination every arrow is heading for.
    g.push(s("g", {},
      s("circle", { class: "node", cx: MX, cy: GY, r: 56 }),
      s("text", { class: "z3", x: MX, y: GY + 16, "text-anchor": "middle" }, "Z3"),
      s("text", { class: "gs", x: MX, y: GY + 96, "text-anchor": "middle" }, "master branch")));
    const label = "Callback recap. Left: the four agent jobs, code quality 4 agents, bug hunting 5, proof checks 5, community 4, 18 in all. " +
      "Middle: what each hands over: a pull request that expires after a day, issue #10704 (two crashes, one root cause), a PR comment where PARTIAL stays PARTIAL, a discussion or a declared noop. " +
      "A direct push to Z3's branch is struck out: 0 of 18 agents may push; 17 only report and 1 may open a pull request. " +
      "Peak: every proposal converges on one maintainer, who reviews and merges or not; only that arrow reaches Z3 master.";
    const svg = aw.svg({ cls: "z3-fin", viewBox: `0 0 1640 ${Y0 + 4 * DY}`, label }, ...g);
    const F = ".github/workflows/code-simplifier.md";
    const ev = evidence({
      kind: "yaml", title: "The only write that touches code", file: F, first: 23, mark: [25, 29], href: blob(F, 23, 29),
      lines: [
        "safe-outputs:",
        "  report-failure-as-issue: false",
        "  create-pull-request:",
        "    title-prefix: \"[code-simplifier] \"",
        "    labels: [refactoring, code-quality, automation]",
        "    reviewers: [copilot]",
        "    expires: 1d",
      ],
      note: "Of the 18 agentic workflows, only code-simplifier may request a pull request, and it expires after a day unless a maintainer acts. None may push to a branch.",
    });
    const title = h("span", { class: "a" }, em("Agents propose."), " Maintainers decide.");
    const hd = head("Finale", [h("span", { class: "q" }, "Who checks Z3?"), title], "Every agent in this talk, and the one way its work gets into Z3.");
    hd.classList.add("fin-h");
    const el = h("section", { class: "slide ct finale" },
      hd,
      h("div", { class: "ct-body" }, svg,
        h("div", { class: "fin-foot", "data-step": "4" }, ev,
          h("a", { href: "https://github.com/Z3Prover/z3/tree/master/.github/workflows", target: "_blank", rel: "noopener" }, "github.com/Z3Prover/z3 · .github/workflows")))
    );
    const st = steps(el, 4);
    return {
      id: "finale", group: "finale", el,
      notes: "What: The recap, built from pictures the audience has already seen. The four agent jobs from the role-reversal (18 agents). Press: what each hands over, one callback per band: code-simplifier's pull request that expires after a day, the memory-safety issue #10704, a proof comment where PARTIAL stays PARTIAL, the backlog's discussion or declared noop. Press: the shortcut, pushing straight to Z3's branch, is struck: 0 of 18 may push, 17 only report, 1 may open a PR. Press, the Peak: every proposal converges on one maintainer, the only arrow into master. Agents propose. Maintainers decide. Last press: the workflows folder.\nWhy: The talk's one line, shown as the shape every workflow shares rather than a slogan.\nWhen: End here; pause on the Peak, then leave the repo link up for questions. Counts are the safe-outputs of the 18 .md workflows in .github/workflows.",
      ...stepped(st),
    };
  },
});
