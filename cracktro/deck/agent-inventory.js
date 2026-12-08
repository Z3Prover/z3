// Agents: the 18 agentic workflows as a unit chart that regroups by job, then by what each may write.
window.CracktroDeck.slide({
  id: "agent-inventory",
  css: `
    .z3-ai { display: block; width: 100%; height: 620px; overflow: visible; }
    .z3-ai .t { transform: translate(var(--x0), var(--y0)); transition: transform .9s cubic-bezier(.65, 0, .35, 1) var(--d); }
    .ct:not([data-step="0"]) .z3-ai .t { transform: translate(var(--x1), var(--y1)); }
    .z3-ai .t rect { fill: #151b23; stroke: #3d444d; stroke-width: 2; transition: fill .5s, stroke .5s; }
    .z3-ai .t .n { fill: #e6edf3; font: 500 18px var(--mono); transition: fill .5s; }
    .z3-ai .t .o { fill: #9198a1; font: 400 18px var(--mono); opacity: 0; transition: opacity .5s, fill .5s; }
    .ct:is([data-step="1"], [data-step="2"]) .z3-ai .t.q rect { stroke: #d2a8ff; }
    .ct:is([data-step="1"], [data-step="2"]) .z3-ai .t.b rect { stroke: #e3b341; }
    .ct:is([data-step="1"], [data-step="2"]) .z3-ai .t.p rect { stroke: #56d4dd; }
    .ct:is([data-step="1"], [data-step="2"]) .z3-ai .t.c rect { stroke: #ffa657; }
    .ct:is([data-step="2"], [data-step="3"]) .z3-ai .t .o { opacity: 1; }
    .ct[data-step="3"] .z3-ai .t .n { fill: #8b949e; }
    .ct[data-step="3"] .z3-ai .t.pr rect { fill: #5fed8326; stroke: var(--ac); stroke-width: 3; }
    .ct[data-step="3"] .z3-ai .t.pr .n { fill: #f0f6fc; font-weight: 700; }
    .ct[data-step="3"] .z3-ai .t.pr .o { fill: var(--ac); font-weight: 700; }
    .z3-ai .lay { opacity: 0; transition: opacity .5s; }
    .ct[data-step="0"] .z3-ai .lay.s0, .ct:not([data-step="0"]) .z3-ai .lay.s1, .ct[data-step="3"] .z3-ai .lay.s3 { opacity: 1; }
    .ct[data-step="3"] .z3-ai .lay.s1 { opacity: .55; }
    .z3-ai .hd { font: 700 28px var(--display); }
    .z3-ai .hd.q { fill: #d2a8ff; } .z3-ai .hd.b { fill: #e3b341; } .z3-ai .hd.p { fill: #56d4dd; } .z3-ai .hd.c { fill: #ffa657; }
    .z3-ai .intro { fill: #9198a1; font: 400 24px var(--mono); }
    .z3-ai .call { fill: var(--ac); font: 700 30px var(--display); }
    .z3-ai .rest { fill: #c9d1d9; font: 400 24px var(--sans); }
    .z3-ai .tick { fill: none; stroke: var(--ac); stroke-width: 3; }
    @media (prefers-reduced-motion: reduce) { .z3-ai .t, .z3-ai .t rect, .z3-ai .t .n, .z3-ai .t .o, .z3-ai .lay { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped }) => {
    const { aw } = window.CracktroDeck;
    // safe-outputs of every .github/workflows/*.md at commit 477eea1 (8 Dec 2026); "artifact" = a custom job uploading a run artifact.
    const JOBS = [
      ["q", "Code quality", [["code-conventions-analyzer", "issue, discussion"], ["tactic-to-simplifier", "issue"], ["api-coherence-checker", "discussion"], ["code-simplifier", "pull request"]]],
      ["b", "Bug hunting", [["memory-safety-report", "issue"], ["csa-analysis", "discussion"], ["a3-python", "issue"], ["compare-stats-anomaly-reporter", "discussion"], ["smtlib-benchmark-finder", "discussion"]]],
      ["p", "Proof checks", [["fstar-nfv-audit", "PR comment, artifact"], ["sea-mlir-nfv-audit", "PR comment, artifact"], ["nfv-pr-review", "PR comment"], ["nfv-source-context", "artifact only"], ["pulse-checker-repair", "issue, artifact"]]],
      ["c", "Community", [["issue-backlog-processor", "discussion, comment"], ["release-notes-updater", "discussion"], ["academic-citation-tracker", "discussion"], ["workflow-suggestion-agent", "discussion"]]],
    ];
    const TW = 380, TH = 72, GX = 40, GY = 14, Y0 = 64, col = i => i * (TW + GX), row = r => Y0 + r * (TH + GY);
    const all = JOBS.flatMap(([c], j) => JOBS[j][2].map(([n, o], r) => ({ c, n, o, x1: col(j), y1: row(r) })));
    const az = [...all].sort((a, b) => a.n.localeCompare(b.n));
    az.forEach((t, i) => Object.assign(t, { x0: col(i % 4), y0: row(Math.floor(i / 4)), d: i * 30 }));
    const tiles = all.map(t => `<g class="t ${t.c}${t.o === "pull request" ? " pr" : ""}" style="--x0:${t.x0}px;--y0:${t.y0}px;--x1:${t.x1}px;--y1:${t.y1}px;--d:${t.d}ms">` +
      `<rect width="${TW}" height="${TH}" rx="12"/><text class="n" x="16" y="30">${aw.esc(t.n)}</text><text class="o" x="16" y="58">→ ${aw.esc(t.o)}</text></g>`).join("");
    const heads = JOBS.map(([c, name, ws], j) => `<text class="hd ${c}" x="${col(j)}" y="40">${aw.esc(name)} · ${ws.length}</text>`).join("");
    const prY = row(3) + TH, cx = col(0) + TW / 2;
    const labels = [
      "Unit chart, step 1 of 4: 18 tiles, one per agentic workflow in .github/workflows, in alphabetical order.",
      "Step 2 of 4: the tiles regroup into four jobs: code quality 4, bug hunting 5, proof checks 5, community 4.",
      "Step 3 of 4: each tile shows what its safe outputs may write: 9 discussions, 5 issues, 4 comments, 4 run artifacts and 1 pull request.",
      "Step 4 of 4: every tile greys out except code-simplifier. Only 1 of 18 workflows may open a pull request; the other 17 report through issues, discussions, comments or artifacts and never touch a branch.",
    ];
    const svg = aw.svg({ cls: "z3-ai", viewBox: "0 0 1640 620", label: labels[0] },
      `<text class="lay s0 intro" x="0" y="40">18 agentic workflows in .github/workflows, A–Z</text>` +
      `<g class="lay s1">${heads}</g>${tiles}` +
      `<g class="lay s3"><path class="tick" d="M${cx} ${prY + 8} V${prY + 36}"/>` +
      `<text class="call" x="${cx}" y="${prY + 72}" text-anchor="middle">1 of 18 opens a pull request</text>` +
      `<text class="rest" x="0" y="${prY + 136}">The other 17 report through issues, discussions, comments or artifacts. None may push to a branch.</text></g>`);
    const el = h("section", { class: "slide ct agents" },
      head("Inventory", ["18 agents, only one ", em("may open a PR")]),
      h("div", { class: "ct-body" }, svg,
        h("p", { class: "ct-src" }, "Source: the safe-outputs block of every .github/workflows/*.md at commit 477eea1."))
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
      notes: "What: All 18 agentic workflows in .github/workflows/*.md at commit 477eea1 (8 Dec 2026), grouped into the four jobs the next bands cover, then labelled with what their safe-outputs block lets them write. Only code-simplifier declares create-pull-request; no workflow declares push-to-pull-request-branch. Custom safe-output jobs (the F*, SEA-MLIR, NFV source-context and Pulse workflows) upload run artifacts and post comments or issues, and say explicitly that they never modify branches.\nWhy: This is the shape of the factory before we zoom in: lots of reporting, one tightly gated code writer.\nWhen: Press → three times: group by job, show outputs, then spotlight the single pull request.",
      ...stepped(ctl),
    };
  },
});
