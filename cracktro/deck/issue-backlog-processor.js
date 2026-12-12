// Community: one batch of 30 issues, at most 20 notes, one discussion, and a run may never end in silence.
window.CracktroDeck.slide({
  id: "issue-backlog-processor",
  css: `
    .z3-bl { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-bl .t { fill: #151b23; stroke: #3d444d; stroke-width: 2; transition: opacity .5s; }
    .z3-bl .ti { fill: none; stroke: #8b949e; stroke-width: 3; }
    .z3-bl .td { fill: #8b949e; }
    .z3-bl .tb { fill: #30363d; }
    .z3-bl .lbl { fill: #9198a1; font: 500 19px var(--mono); letter-spacing: 1.5px; }
    .z3-bl .il { fill: #e3b341; font: 500 19px var(--mono); letter-spacing: 1.5px; }
    .z3-bl .bub { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-bl .cap { fill: #f0f6fc; font: 600 30px var(--sans); }
    .z3-bl .cap .a { fill: var(--ac); }
    .z3-bl .sub { fill: #9198a1; font: 400 21px var(--mono); }
    .z3-bl .wire { fill: none; stroke: #8b949e; stroke-width: 2.5; stroke-dasharray: 7 7; }
    .z3-bl .card { fill: #151b23; stroke: var(--ac); stroke-width: 3; }
    .z3-bl .ghost { fill: #0d1117; stroke: #3d444d; stroke-width: 2; stroke-dasharray: 6 6; }
    .z3-bl .ck { fill: var(--ac); font: 500 18px var(--mono); letter-spacing: 1.5px; }
    .z3-bl .ct1 { fill: #f0f6fc; font: 600 27px var(--sans); }
    .z3-bl .row { fill: #c9d1d9; font: 400 21px var(--mono); }
    .z3-bl .dot { fill: var(--ac); }
    .z3-bl .door { fill: color-mix(in srgb, var(--ac) 18%, #151b23); stroke: var(--ac); stroke-width: 3; }
    .z3-bl .dl { fill: #f0f6fc; font: 600 25px var(--mono); text-anchor: middle; }
    .z3-bl .ds { fill: #c9d1d9; font: 400 18px var(--mono); text-anchor: middle; }
    .z3-bl .no { fill: none; stroke: #6e7681; stroke-width: 2; stroke-dasharray: 6 6; }
    .z3-bl .nol { fill: #6e7681; font: 500 20px var(--mono); text-anchor: middle; }
    .z3-bl .x { stroke: #6e7681; stroke-width: 4; stroke-linecap: round; }
    .z3-bl .q { fill: #f0f6fc; font: 600 23px var(--sans); }
    .ct[data-step="1"] .z3-bl .quiet, .ct[data-step="2"] .z3-bl .quiet { opacity: .32; }
    .ct[data-step="3"] .z3-bl .past { opacity: .35; transition: opacity .5s; }
    .z3-bl .cr-reveal-future, .z3-bl-ev .cr-reveal-future { opacity: 0; }
    .z3-bl-ev { display: flex; gap: 36px; align-items: center; }
    .z3-bl-ev > span { display: inline-flex; gap: 12px; align-items: center; }
  `,
  build: ({ h, head, em, at, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    const N = 30, CAP = 20, COLS = 6, TW = 108, TH = 62, GAP = 12, TOP = 44;
    const tx = i => (i % COLS) * (TW + GAP), ty = i => TOP + Math.floor(i / COLS) * (TH + GAP);
    const tiles = [], bubbles = [];
    for (let i = 0; i < N; i++) {
      const x = tx(i), y = ty(i);
      tiles.push(s("g", { class: i < CAP ? "" : "quiet" },
        s("rect", { class: "t", x, y, width: TW, height: TH, rx: 10 }),
        s("circle", { class: "ti", cx: x + 24, cy: y + 31, r: 10 }),
        s("circle", { class: "td", cx: x + 24, cy: y + 31, r: 3.5 }),
        s("rect", { class: "tb", x: x + 44, y: y + 22, width: 50, height: 7, rx: 3.5 }),
        s("rect", { class: "tb", x: x + 44, y: y + 35, width: 34, height: 7, rx: 3.5 })));
      if (i < CAP) bubbles.push(s("path", { class: "bub", d: `M${x + TW - 30} ${y - 10} h30 a6 6 0 0 1 6 6 v16 a6 6 0 0 1 -6 6 h-18 l-8 8 v-8 h-4 a6 6 0 0 1 -6 -6 v-16 a6 6 0 0 1 6 -6 z` }));
    }
    const gridR = COLS * TW + (COLS - 1) * GAP, gridB = ty(N - 1) + TH;
    const g = [s("g", { class: "past" },
      s("text", { class: "lbl", x: 0, y: 24 }, `ONE RUN · UP TO ${N} OPEN ISSUES · EVERY 2 DAYS`),
      ...tiles),
    s("g", { "data-step": 1 }, s("g", { class: "past" },
      ...bubbles,
      s("text", { class: "cap", x: 0, y: gridB + 50 },
        s("tspan", { class: "a" }, `≤ ${CAP} notes`), ` · at least ${N - CAP} of every ${N} get none`),
      s("text", { class: "il", x: 0, y: gridB + 82 }, "CONFIG LIMITS, NOT A RECORDED RUN")))];
    // Step 2: the whole batch rolls up into one discussion; the previous one is closed.
    const CX = 836, CY = 44, CW = 780, CH = 240;
    const rows = ["Recommended for closure", "Duplicates / merge candidates", "Suggested fixes", "Needs more information", "Notable issues"];
    const wires = [];
    for (let r = 0; r < 5; r++) { const y = TOP + r * (TH + GAP) + TH / 2; wires.push(s("path", { class: "wire", d: `M${gridR + 12} ${y} C ${gridR + 70} ${y}, ${CX - 60} ${CY + CH / 2}, ${CX - 6} ${CY + CH / 2}` })); }
    g.push(s("g", { "data-step": 2 }, s("g", { class: "past" },
      ...wires,
      s("rect", { class: "ghost", x: CX + 20, y: CY - 22, width: CW - 20, height: CH, rx: 16 }),
      s("rect", { class: "card", x: CX, y: CY, width: CW, height: CH, rx: 16 }),
      s("text", { class: "ck", x: CX + 30, y: CY + 38 }, "ONE DISCUSSION · FOR MAINTAINERS"),
      s("text", { class: "ct1", x: CX + 30, y: CY + 78 }, "[Issue Backlog] Backlog Analysis - [Date]"),
      ...rows.flatMap((t, j) => [
        s("circle", { class: "dot", cx: CX + 38, cy: CY + 112 + j * 26, r: 4 }),
        s("text", { class: "row", x: CX + 54, y: CY + 119 + j * 26 }, t)]),
      s("text", { class: "sub", x: CX, y: CY + CH + 36 }, "close-older-discussions: the previous report closes"))));
    // Step 3 (Peak): only two ways out of a run.
    const DY = 346, DH = 74;
    g.push(s("g", { "data-step": 3 },
      s("rect", { class: "door", x: CX, y: DY, width: 300, height: DH, rx: 14 }),
      s("text", { class: "dl", x: CX + 150, y: DY + 34 }, "create-discussion"),
      s("text", { class: "ds", x: CX + 150, y: DY + 60 }, "findings posted"),
      s("rect", { class: "door", x: CX + 320, y: DY, width: 250, height: DH, rx: 14 }),
      s("text", { class: "dl", x: CX + 445, y: DY + 34 }, "noop"),
      s("text", { class: "ds", x: CX + 445, y: DY + 60 }, '"nothing to report"'),
      s("rect", { class: "no", x: CX + 590, y: DY, width: 190, height: DH, rx: 14 }),
      s("text", { class: "nol", x: CX + 685, y: DY + 46 }, "exit silently"),
      s("line", { class: "x", x1: CX + 604, y1: DY + 12, x2: CX + 764, y2: DY + DH - 12 }),
      s("text", { class: "q", x: CX, y: DY + DH + 46 }, "\u201cYou MUST call either create-discussion or noop before finishing.\u201d")));
    const label = `A batch of ${N} open issue tiles, read every two days. Step 1: speech bubbles on ${CAP} of them, the add-comment cap, so at least ${N - CAP} of every ${N} get no note; config limits, not a recorded run. Step 2: the batch rolls into one [Issue Backlog] discussion with five sections, and the previous one closes. Step 3: a run has two exits, create-discussion or noop; exiting silently is crossed out.`;
    const svg = aw.svg({ cls: "z3-bl", viewBox: "0 0 1640 470", label }, ...g);
    const F = ".github/workflows/issue-backlog-processor.md";
    const src = [
      "safe-outputs:", "  report-failure-as-issue: false", "  create-discussion:", "    title-prefix: \"[Issue Backlog] \"", "    category: \"Agentic Workflows\"", "    close-older-discussions: true", "  add-comment:", "    max: 20", "  noop:", "    report-as-issue: false",
    ];
    const evBatch = evidence({ kind: "markdown", title: "30 issues per run", file: F, first: 69, mark: [69], href: blob(F, 69, 69),
      lines: ["Use the GitHub API to list open issues in the repository. **Process at most 30 issues per run** to stay within context limits (this limit is based on the average size of Z3 issues including body text and inline code snippets; larger issues may require processing fewer):"],
      note: "Each run reads one page of at most 30 issues and resumes from a cursor kept in cache memory." });
    const evCaps = evidence({ kind: "yaml", title: "Safe outputs", file: F, first: 26, mark: [29, 31, 33, 34], href: blob(F, 26, 35), lines: src,
      note: "The only writes: one prefixed discussion that closes older ones, at most 20 comments, or a noop." });
    const evRule = evidence({ kind: "markdown", title: "The rule", file: F, first: 47, mark: [47], href: blob(F, 47, 47),
      lines: ["> **CRITICAL**: You MUST call either `create-discussion` or `noop` before finishing, under all circumstances. Even if you only analyzed a small number of issues, always produce output. Never exit without calling one of these tools."],
      note: "Repeated at step 4 and in the guidelines: a run that finds nothing still records that it ran." });
    const el = h("section", { class: "slide ct community" },
      head("issue-backlog-processor", ["Twenty notes at most, and ", em("silence must be declared")]),
      h("div", { class: "ct-body" }, svg,
        h("div", { class: "z3-bl-ev ct-src" },
          h("span", {}, evBatch, "batch, line 69"),
          at(1, h("span", {}, evCaps, "safe outputs, lines 26–35")),
          at(3, h("span", {}, evRule, "the rule, line 47"))))
    );
    const st = steps(el, 3);
    return {
      id: "issue-backlog-processor", group: "community", el,
      notes: "What: Every two days the agent reads one page of at most 30 open issues (a cursor in cache memory moves through the backlog). It may add at most 20 comments (add-comment max: 20), so at least 10 of every batch get no note; the tiles and bubbles show these config limits, not a recorded run. Everything rolls up into one [Issue Backlog] discussion with closure, duplicate, fix, needs-info and notable sections, and close-older-discussions closes the previous one. The prompt's CRITICAL rule: every run ends with create-discussion or noop.\nWhy: Triage is the most human-facing agent: the comment cap protects contributors' inboxes, and the noop rule means even an empty run leaves a trace.\nWhen: Press → for the comment cap, the discussion, then the two exits. Show evidence opens the prompt and safe-output lines.",
      ...stepped(st),
    };
  },
});
