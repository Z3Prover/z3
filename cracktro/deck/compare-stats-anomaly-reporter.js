// Bugs: runs every 12 hours, looks back 30, so windows overlap and nothing falls between runs.
window.CracktroDeck.slide({
  id: "compare-stats-anomaly-reporter",
  css: `
    .z3-tl { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-tl .ax { stroke: #6e7681; stroke-width: 3; }
    .z3-tl .gl { stroke: #30363d; stroke-width: 2; stroke-dasharray: 4 8; }
    .z3-tl .tk { fill: #9198a1; font: 500 24px var(--mono); text-anchor: middle; }
    .z3-tl .cap { fill: #9198a1; font: 400 21px var(--mono); }
    .z3-tl .cap b, .z3-tl .cap .il { fill: #e3b341; font-weight: 500; letter-spacing: .08em; }
    .z3-tl .w { fill: #151b23; stroke: var(--ac); stroke-width: 3; }
    .z3-tl .wl { fill: #f0f6fc; font: 600 25px var(--sans); }
    .z3-tl .drop { stroke: var(--ac); stroke-width: 2; stroke-dasharray: 3 6; }
    .z3-tl .r { fill: var(--ac); }
    .z3-tl .ov { fill: color-mix(in srgb, var(--ac) 16%, transparent); stroke: var(--ac); stroke-width: 2; stroke-dasharray: 8 6; }
    .z3-tl .ovl { fill: var(--ac); font: 600 23px var(--mono); }
    .z3-tl .chip { fill: #0d1117; stroke: var(--ac); stroke-width: 2; }
    .z3-tl .ct-o, .z3-tl .ct-c { font: 500 22px var(--mono); }
    .z3-tl .ct-o { fill: #f0f6fc; }
    .z3-tl .ct-c { fill: #8b949e; display: none; }
    .z3-tl .cell { fill: #151b23; stroke: #30363d; stroke-width: 2; }
    .z3-tl .cell.x3 { fill: color-mix(in srgb, var(--ac) 30%, #151b23); stroke: var(--ac); }
    .z3-tl .cn { fill: #f0f6fc; font: 600 24px var(--mono); text-anchor: middle; }
    .z3-tl .peak { fill: #f0f6fc; font: 600 26px var(--sans); }
    .ct[data-step="1"] .z3-tl .d0, .ct[data-step="2"] .z3-tl .d0, .ct[data-step="3"] .z3-tl .d0,
    .ct[data-step="2"] .z3-tl .d1, .ct[data-step="3"] .z3-tl .d1 { stroke: #30363d; stroke-dasharray: 6 6; }
    .ct[data-step="1"] .z3-tl .d0 ~ .ct-o, .ct[data-step="2"] .z3-tl .d0 ~ .ct-o, .ct[data-step="3"] .z3-tl .d0 ~ .ct-o,
    .ct[data-step="2"] .z3-tl .d1 ~ .ct-o, .ct[data-step="3"] .z3-tl .d1 ~ .ct-o { display: none; }
    .ct[data-step="1"] .z3-tl .d0 ~ .ct-c, .ct[data-step="2"] .z3-tl .d0 ~ .ct-c, .ct[data-step="3"] .z3-tl .d0 ~ .ct-c,
    .ct[data-step="2"] .z3-tl .d1 ~ .ct-c, .ct[data-step="3"] .z3-tl .d1 ~ .ct-c { display: inline; }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    const LOOK = 30, EVERY = 12, RUNS = [30, 42, 54];
    const x = t => 110 + t * 20;
    const rowY = i => 60 + i * 82;
    const g = [];
    for (let t = 0; t <= 60; t += EVERY) g.push(
      s("line", { class: "gl", x1: x(t), y1: 50, x2: x(t), y2: 340 }),
      s("text", { class: "tk", x: x(t), y: 378 }, `${t} h`)
    );
    g.push(s("line", { class: "ax", x1: x(0), y1: 340, x2: x(60), y2: 340 }));
    g.push(s("text", { class: "cap", x: x(0), y: 418 },
      s("tspan", { class: "il" }, "SCHEDULE, NOT DATA"),
      ` · runs every ${EVERY} h (cron 0 */12 * * *), each reads the last ${LOOK} h`
    ));
    // Overlap between the first two windows: drawn with the second run.
    g.push(s("g", { "data-step": 1 },
      s("rect", { class: "ov", x: x(RUNS[1] - LOOK), y: rowY(0) - 8, width: x(RUNS[0]) - x(RUNS[1] - LOOK), height: rowY(1) + 68 - rowY(0) + 8, rx: 10 }),
      s("text", { class: "ovl", x: x(RUNS[1] - LOOK) + 12, y: rowY(0) - 18 }, `${RUNS[0] - (RUNS[1] - LOOK)} h, read twice`)
    ));
    RUNS.forEach((t, i) => {
      const y = rowY(i), a = x(t - LOOK), b = x(t);
      g.push(s("g", { "data-step": i },
        s("rect", { class: "w", x: a, y, width: b - a, height: 60, rx: 12 }),
        s("text", { class: "wl", x: a + 18, y: y + 39 }, `run at ${t} h reads ${t - LOOK}–${t} h`),
        s("line", { class: "drop", x1: b, y1: y + 60, x2: b, y2: 340 }),
        s("circle", { class: "r", cx: b, cy: 340, r: 11 }),
        s("rect", { class: `chip d${i}`, x: b + 18, y: y + 6, width: 270, height: 48, rx: 24 }),
        s("text", { class: "ct-o", x: b + 40, y: y + 38 }, "discussion · open"),
        s("text", { class: "ct-c", x: b + 40, y: y + 38 }, "discussion · closed")
      ));
    });
    // Peak: hours read per 6 h segment if the schedule runs forever, computed from LOOK and EVERY.
    const reads = t => { let n = 0; for (let r = RUNS[0] - 5 * EVERY; r <= 60 + LOOK + EVERY; r += EVERY) if (t < r && r <= t + LOOK) n++; return n; };
    const cells = [];
    let lo = Infinity, hi = 0;
    for (let s = 0; s < 60; s += 6) {
      const n = reads(s + 3); lo = Math.min(lo, n); hi = Math.max(hi, n);
      cells.push(
        window.CracktroDeck.s("rect", { class: `cell x${n}`, x: x(s) + 3, y: 480, width: x(6) - x(0) - 6, height: 52, rx: 8 }),
        window.CracktroDeck.s("text", { class: "cn", x: x(s + 3), y: 515 }, `×${n}`)
      );
    }
    g.push(s("g", { "data-step": 3 },
      s("text", { class: "peak", x: x(0), y: 464 }, `On this schedule, every hour is read by ${lo} or ${hi} runs, so a transient failure between runs is still seen`),
      ...cells
    ));
    const label = `Schedule timeline, not measured data: runs at ${RUNS.join(", ")} hours each read the previous ${LOOK} hours, so windows overlap by ${LOOK - EVERY} hours; each run opens a discussion and closes the older one. Every hour is read by ${lo} or ${hi} runs.`;
    const svg = aw.svg({ cls: "z3-tl", viewBox: "0 0 1640 540", label }, ...g);
    const F = ".github/workflows/compare-stats-anomaly-reporter.md";
    const ev = evidence({
      kind: "markdown", title: "Why 30 hours every 12", file: F, first: 56, mark: [56, 57], href: blob(F, 56, 57),
      lines: [
        "Note: the workflow runs every 12 hours but analyzes 30 hours intentionally to provide overlap and avoid missing transient failures between runs.",
        "Overlapping windows are expected; `close-older-discussions: true` keeps only the latest report thread active.",
      ],
      note: "The overlap is deliberate, and closing older discussions keeps one report open.",
    });
    const el = h("section", { class: "slide ct bugs" },
      head("compare-stats-anomaly-reporter", ["Each 30-hour look-back ", em("overlaps the last")], "It runs every 12 hours but reads 30, so nothing slips between runs."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 3);
    return {
      id: "compare-stats-anomaly-reporter", group: "bugs", el,
      notes: "What: The cron is every 12 hours, but the prompt asks for the last 30 hours of benchmark statistics, on purpose, so windows overlap. Each run posts a discussion of bugs, crashes and anomalies, and close-older-discussions leaves only the latest open. The timeline is the schedule, not measured data; the ×2/×3 strip is computed from it.\nWhy: Scheduled agents can miss events between runs; overlap is the cheap fix, and closing old threads stops the duplicates piling up.\nWhen: Press → to add each run's window; the last step shows how many runs read every hour. Show evidence opens the prompt lines.",
      ...stepped(st),
    };
  },
});
