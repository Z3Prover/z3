// Bugs: two real ASan crash traces share five frames; the agent's one issue names the line; a fix lands the same day.
window.CracktroDeck.slide({
  id: "memory-safety-report",
  css: `
    .z3-ms { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-ms .ctx { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-ms .ctx tspan.a { fill: var(--ac); font-weight: 500; }
    .z3-ms .pn { fill: #0d1117; stroke: #30363d; stroke-width: 2; }
    .z3-ms .ph { fill: #f0f6fc; font: 600 22px var(--mono); }
    .z3-ms .pe { fill: #ff7b72; font: 500 19px var(--mono); text-anchor: end; }
    .z3-ms .pt { fill: #8b949e; font-weight: 400; }
    .z3-ms .fr { fill: #c9d1d9; font: 400 19px var(--mono); }
    .z3-ms .fn { fill: #8b949e; }
    .z3-ms .fl { fill: #9198a1; font: 400 19px var(--mono); }
    .z3-ms .rb { fill: transparent; transition: fill .4s; }
    .ct:not([data-step="0"]) .z3-ms .rb.m { fill: color-mix(in srgb, var(--ac) 9%, transparent); }
    .ct:not([data-step="0"]) .z3-ms .rb.k { fill: color-mix(in srgb, var(--ac) 30%, transparent); stroke: var(--ac); stroke-width: 2; }
    .ct:not([data-step="0"]) .z3-ms .k .fr { fill: #f0f6fc; font-weight: 600; } .ct:not([data-step="0"]) .z3-ms .k .fl { fill: #f0f6fc; }
    .z3-ms .br { fill: none; stroke: var(--ac); stroke-width: 3; }
    .z3-ms .an { fill: var(--ac); font: 600 21px var(--mono); }
    .z3-ms .wire { fill: none; stroke: var(--ac); stroke-width: 3; stroke-dasharray: 8 7; }
    .slide.active .z3-ms .wire { animation: z3-dash 1.2s linear infinite; }
    .z3-ms .card { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-ms .ck { fill: var(--ac); font: 500 18px var(--mono); letter-spacing: 1.5px; }
    .z3-ms .ct1 { fill: #f0f6fc; font: 700 24px var(--sans); }
    .z3-ms .chip { fill: none; stroke: #6e7681; stroke-width: 2; }
    .z3-ms .cl { fill: #c9d1d9; font: 500 17px var(--mono); }
    .z3-ms .sep { stroke: #30363d; stroke-width: 2; }
    .z3-ms .rc { fill: #c9d1d9; font: 400 22px var(--sans); }
    .z3-ms .rc tspan.c { font-family: var(--mono); font-size: 20px; }
    .z3-ms .big { fill: var(--ac); font: 700 30px var(--mono); }
    .z3-ms .ax { stroke: #6e7681; stroke-width: 3; }
    .z3-ms .tk { fill: var(--ac); }
    .z3-ms .tl { fill: #c9d1d9; font: 400 18px var(--mono); }
    .z3-ms .tl.r { text-anchor: end; }
    .z3-ms .span { fill: #f0f6fc; font: 600 24px var(--sans); text-anchor: middle; }
    .z3-ms .src { fill: #8b949e; font: 400 17px var(--mono); }
    .z3-ms .src tspan.m { fill: #e3b341; font-weight: 500; letter-spacing: .08em; }
    .z3-ms-ev { display: flex; gap: 14px; align-items: center; }
    .z3-ms-ev span { font: 400 20px/1.3 var(--mono); color: #8b949e; }
    @media (prefers-reduced-motion: reduce) { .slide.active .z3-ms .wire { animation: none; } .z3-ms .rb { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // Measured: issue #10704 (filed 2026-08-31 01:11 UTC by this workflow), its two ASan findings and fix PR #10707.
    const FRAMES = [
      ["ast::get_kind() const", "ast.h:509:62"],
      ["is_app(ast const*)", "ast.h:973:54"],
      ["has_quantifiers(expr const*)", "ast.h:1465:12"],
      ["asserted_formulas::assert_expr(expr*, app*)", "asserted_formulas.cpp:176:26"],
      ["asserted_formulas::assert_expr(expr*)", "asserted_formulas.cpp:183:5"],
    ];
    const KEY = 3;
    const TRACES = [
      { pid: 5482, test: "tst_seq_rewriter()", at: "src/test/seq_rewriter.cpp:230" },
      { pid: 5494, test: "seq_monadic_test::run()", at: "src/test/seq_monadic.cpp:999" },
    ];
    const PW = 930, PH = 196, PY = [44, 288], RY = 68, RH = 28;
    const rowY = (p, i) => PY[p] + RY + i * RH;
    const g = [s("text", { class: "ctx", x: 0, y: 24 },
      s("tspan", { class: "a" }, "WEEKLY CI"), " builds Z3 with ASan + UBSan and runs the tests  →  ",
      s("tspan", { class: "a" }, "workflow_run"), " on master starts the agent  →  at most one issue")];
    TRACES.forEach((t, p) => {
      const y = PY[p];
      const rows = [];
      FRAMES.forEach(([fn, loc], i) => {
        const ry = rowY(p, i);
        rows.push(s("g", { class: i === KEY ? "k" : "" },
          s("rect", { class: `rb ${i === KEY ? "k" : "m"}`, x: 10, y: ry - 22, width: PW - 20, height: RH - 2, rx: 6 }),
          s("text", { class: "fr", x: 26, y: ry }, s("tspan", { class: "fn" }, `#${i}`), `  ${fn}`),
          s("text", { class: "fl", x: PW - 26, y: ry, "text-anchor": "end" }, loc)));
      });
      g.push(s("g", {},
        s("rect", { class: "pn", x: 0, y, width: PW, height: PH, rx: 14 }),
        s("text", { class: "ph", x: 26, y: y + 34 }, `PID ${t.pid} `, s("tspan", { class: "pt" }, `· ${t.test}`)),
        s("text", { class: "pe", x: PW - 26, y: y + 34 }, "heap-use-after-free · READ 4 B"), ...rows));
    });
    // Step 1: the same five frames in both traces; frame #3 is the line both crashes pass through.
    const ky0 = rowY(0, KEY) - 8, ky1 = rowY(1, KEY) - 8, bx = PW + 14;
    g.push(s("g", { "data-step": 1 },
      s("path", { class: "br", d: `M${PW - 6} ${ky0} H${bx + 16} V${ky1} H${PW - 6}` }),
      s("text", { class: "an", x: 26, y: PY[0] + PH + 31 }, "same 5 frames in both traces: two tests, one path through line 176")));
    // Step 2: the agent's one issue names the root cause.
    const CX = 1010, CW = 630, CY = 44, CH = 310, my = (ky0 + ky1) / 2;
    const chips = [["bug", 64], ["memory-safety", 164], ["automated-analysis", 220]];
    let cx = CX + 28;
    const chipSvg = [];
    for (const [c, w] of chips) {
      chipSvg.push(
        s("rect", { class: "chip", x: cx, y: CY + 114, width: w, height: 34, rx: 17 }),
        s("text", { class: "cl", x: cx + w / 2, y: CY + 137, "text-anchor": "middle" }, c));
      cx += w + 12;
    }
    g.push(s("g", { "data-step": 2 },
      s("path", { class: "wire", d: `M${bx + 16} ${my} H${CX - 8}`, "marker-end": "url(#msA)" }),
      s("rect", { class: "card", x: CX, y: CY, width: CW, height: CH, rx: 18 }),
      s("text", { class: "ck", x: CX + 28, y: CY + 38 }, "ISSUE #10704 · FILED BY THE AGENT"),
      s("text", { class: "ct1", x: CX + 28, y: CY + 68 }, "[Memory Safety] 2 heap-use-after-free"),
      s("text", { class: "ct1", x: CX + 28, y: CY + 98 }, "in seq rewriter/monadic tests"),
      ...chipSvg,
      s("line", { class: "sep", x1: CX + 28, y1: CY + 162, x2: CX + CW - 28, y2: CY + 162 }),
      s("text", { class: "ck", x: CX + 28, y: CY + 192 }, "ONE ROOT CAUSE"),
      s("text", { class: "big", x: CX + 28, y: CY + 228 }, "asserted_formulas.cpp:176"),
      s("text", { class: "rc", x: CX + 28, y: CY + 260 }, s("tspan", { class: "c" }, "has_quantifiers(e)"), " reads ", s("tspan", { class: "c" }, "e"), " after the"),
      s("text", { class: "rc", x: CX + 28, y: CY + 290 }, "rewriter freed it · fix: hold ", s("tspan", { class: "c" }, "e"), " in an ", s("tspan", { class: "c" }, "expr_ref"))));
    // Step 3: the fix, to scale on a 2026-08-31 UTC clock.
    const T0 = 1 + 11 / 60, T1 = 19 + 34 / 60, TP = 18 + 53 / 60, AX = 412, X0 = CX + 20, X1 = CX + CW - 20;
    const tx = t => X0 + (t - T0) / (T1 - T0) * (X1 - X0);
    g.push(s("g", { "data-step": 3 },
      s("text", { class: "span", x: (X0 + X1) / 2, y: AX - 22 }, "18 h 23 m from issue to merged fix"),
      s("line", { class: "ax", x1: X0, y1: AX, x2: X1, y2: AX }),
      s("circle", { class: "tk", cx: tx(T0), cy: AX, r: 10 }),
      s("circle", { class: "tk", cx: tx(TP), cy: AX, r: 7 }),
      s("circle", { class: "tk", cx: tx(T1), cy: AX, r: 10 }),
      s("text", { class: "tl", x: X0, y: AX + 32 }, "01:11 UTC issue filed"),
      s("text", { class: "tl r", x: X1, y: AX + 32 }, "18:53 Copilot opens PR #10707"),
      s("text", { class: "tl r", x: X1, y: AX + 56 }, "19:34 merged (+4 −3), issue closed"),
      s("text", { class: "src", x: X0, y: AX + 86 }, s("tspan", { class: "m" }, "MEASURED"), " · 2026-08-31, issue #10704, PR #10707")));
    const label = "Two real AddressSanitizer traces from the weekly Memory Safety Analysis run, PID 5482 in tst_seq_rewriter and PID 5494 in seq_monadic_test, both heap-use-after-free with the same five frames; frame 3 is asserted_formulas.cpp line 176. The agent's issue 10704 names that line as the one root cause: has_quantifiers reads e after the rewriter freed it. Copilot opened PR 10707 at 18:53 UTC and it merged at 19:34 UTC, 18 hours 23 minutes after the issue was filed.";
    const svg = aw.svg({ cls: "z3-ms", viewBox: "0 0 1640 504", label },
      s("defs", {}, s("marker", { id: "msA", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto" },
        s("path", { d: "M0 0L10 5L0 10z", fill: "#e3b341" }))), ...g);
    const F = ".github/workflows/memory-safety-report.md";
    const evIssue = evidence({
      kind: "issue", title: "The agent's issue: one root cause", file: "Issue #10704 body", first: 22, mark: [24],
      href: "https://github.com/Z3Prover/z3/issues/10704", outcome: "Closed as completed; fixed by PR #10707",
      lines: [
        "## Critical Findings (Immediate Action Needed)",
        "",
        "Both findings are **heap-use-after-free** errors — the most critical class of memory safety bugs. They share a common root cause in `asserted_formulas::assert_expr` when processing the result of `th_rewriter`: after the rewriter returns a simplified expression, the original expression's reference count is decremented (freeing it), but then `has_quantifiers()` is called on the freed pointer at `asserted_formulas.cpp:176`.",
      ],
      note: "Two crash traces from two tests, reported as one cause with the line to fix.",
      source: {
        file: F, first: 119, mark: [120, 121, 122, 123], href: blob(F, 119, 123),
        lines: [
          "For each sanitizer finding, extract:",
          "- **Error type** (heap-buffer-overflow, heap-use-after-free, stack-buffer-overflow, signed-integer-overflow, null-pointer-dereference, etc.)",
          "- **Source location** (file, line, column)",
          "- **Stack trace** (first 5 frames)",
          "- **Allocation/deallocation site** (for memory errors)",
        ],
      },
    });
    const evOut = evidence({
      kind: "yaml", title: "Bounded output", file: F, first: 40, mark: [46, 47, 48], href: blob(F, 40, 48),
      lines: ["safe-outputs:", "  report-failure-as-issue: false", "  mentions: false", "  allowed-github-references: []", "  max-bot-mentions: 1", "  create-issue:", "    title-prefix: \"[Memory Safety] \"", "    labels: [bug, memory-safety, automated-analysis]", "    max: 1"],
      note: "At most one labelled issue per run; a clean run calls noop instead.",
    });
    const el = h("section", { class: "slide ct bugs" },
      head("memory-safety-report", ["Two crashes, ", em("one root cause"), ", one fix"], "The agent read both sanitizer traces, filed one issue naming the line, and a fix merged the same day."),
      h("div", { class: "ct-body" }, svg, h("div", { class: "z3-ms-ev" }, evIssue, h("span", {}, "the issue and the prompt"), evOut, h("span", {}, "the one-issue limit")))
    );
    const st = steps(el, 3);
    return {
      id: "memory-safety-report", group: "bugs", el,
      notes: "What: Memory Safety Analysis is plain weekly CI that builds Z3 with AddressSanitizer and UndefinedBehaviorSanitizer and runs the tests; when it completes on master, workflow_run starts this agent. On 2026-08-31 ASan reported two heap-use-after-free crashes from two different tests (PID 5482, tst_seq_rewriter; PID 5494, seq_monadic_test). The traces shown are the five access frames quoted in issue #10704, which the agent filed at 01:11 UTC: both pass through asserted_formulas.cpp:176, where has_quantifiers(e) reads e after the rewriter dropped its last reference. Copilot opened PR #10707 at 18:53 UTC; a maintainer merged it at 19:34 UTC (+4 −3, an expr_ref guard) and the issue closed.\nWhy: Raw sanitizer output is per crash; the value the agent adds is grouping crashes by cause and naming the line, so the fix is one small change.\nWhen: Press → to match the frames, show the issue, then the fix timeline. Show evidence opens the issue body (with the prompt lines that ask for error type, location, five frames and the free site) and the one-issue safe output.",
      ...stepped(st),
    };
  },
});
