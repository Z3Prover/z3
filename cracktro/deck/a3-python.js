// Bugs: a3 findings fall through a sieve of agent judgement; only 2+ likely bugs open one issue.
window.CracktroDeck.slide({
  id: "a3-python",
  css: `
    .z3-a3 { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-a3 .fn { fill: color-mix(in srgb, #6e7681 8%, transparent); stroke: #6e7681; stroke-width: 3; stroke-linejoin: round; }
    .z3-a3 .sv { stroke: #6e7681; stroke-width: 3; stroke-dasharray: 10 9; }
    .z3-a3 .u { transform: translate(var(--x0), var(--y0)); transition: transform .9s cubic-bezier(.5, 0, .2, 1); }
    .ct[data-step="1"] .z3-a3 .u { transform: translate(var(--x1), var(--y1)); }
    .ct[data-step="2"] .z3-a3 .u { transform: translate(var(--x2), var(--y2)); }
    .ct[data-step="3"] .z3-a3 .u { transform: translate(var(--x3), var(--y3)); }
    .z3-a3 .u circle { fill: #c9d1d9; stroke: #f0f6fc; stroke-width: 2; transition: fill .4s, stroke .4s; }
    .ct:not([data-step="0"]) .z3-a3 .u.fp circle { fill: #30363d; stroke: #6e7681; }
    .ct:not([data-step="0"]) .z3-a3 .u.tp circle { fill: var(--ac); stroke: var(--ac); }
    .z3-a3 .sc { fill: #f0f6fc; font: 600 27px var(--sans); display: none; }
    .z3-a3 .sc tspan { fill: var(--ac); font: 500 22px var(--mono); letter-spacing: 1.5px; }
    .ct[data-step="0"] .z3-a3 .s0, .ct[data-step="1"] .z3-a3 .s1, .ct[data-step="2"] .z3-a3 .s2, .ct[data-step="3"] .z3-a3 .s3 { display: inline; }
    .z3-a3 .lb { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-a3 .lb.ac { fill: var(--ac); font-weight: 600; }
    .ct[data-step="2"] .z3-a3 .k1, .ct[data-step="3"] .z3-a3 .k1 { display: none; }
    .z3-a3 .gate { stroke: var(--ac); stroke-width: 6; stroke-linecap: round; }
    .z3-a3 .gk { fill: var(--ac); font: 600 22px var(--mono); letter-spacing: 1.5px; }
    .z3-a3 .gy { fill: #f0f6fc; font: 600 22px var(--mono); }
    .z3-a3 .gn { fill: #8b949e; font: 400 20px var(--mono); }
    .z3-a3 .wire { fill: none; stroke: #8b949e; stroke-width: 3; stroke-dasharray: 8 7; }
    .z3-a3 .card { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-a3 .ck { fill: var(--ac); font: 500 18px var(--mono); letter-spacing: 1.5px; }
    .z3-a3 .ctt { fill: #f0f6fc; font: 700 30px var(--sans); }
    .z3-a3 .chip { fill: none; stroke: #6e7681; stroke-width: 2; }
    .z3-a3 .cl { fill: #c9d1d9; font: 500 18px var(--mono); }
    .z3-a3 .sep { stroke: #30363d; stroke-width: 2; }
    .z3-a3 .cr { fill: #c9d1d9; font: 400 21px var(--mono); }
    .z3-a3 .cr.hl { fill: #f0f6fc; font-weight: 600; }
    .z3-a3 .cr.dim { fill: #8b949e; }
    .z3-a3 .il { fill: #e3b341; font: 500 18px var(--mono); letter-spacing: .08em; }
    @media (prefers-reduced-motion: reduce) { .z3-a3 .u, .z3-a3 .u circle { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // Illustrative: 32 findings, 3 of them kept. The dismissal reasons, the 2+ rule and the issue layout come from the prompt.
    const N = 32, KEEP = [3, 14, 25], MIN = 2;
    const field = i => [100 + (i % 8) * 58, 120 + Math.floor(i / 8) * 56];
    const heap = k => [100 + (k % 15) * 34, 404 + Math.floor(k / 15) * 34];
    const cone = j => [620 + j * 50, 220], neck = j => [790 + j * 30, 220], bullet = j => [1078, 274 + j * 36];
    const units = [];
    let fp = 0;
    for (let i = 0; i < N; i++) {
      const j = KEEP.indexOf(i), p = [field(i)];
      if (j < 0) { const q = heap(fp++); p.push(q, q, q); } else p.push(cone(j), neck(j), bullet(j));
      const vars = p.map(([x, y], s) => `--x${s}:${x}px;--y${s}:${y}px`).join(";");
      units.push(s("g", { class: `u ${j < 0 ? "fp" : "tp"}`, style: vars }, s("circle", { r: j < 0 ? 13 : 14 })));
    }
    const sc = (i, k, t) => s("text", { class: `sc s${i}`, x: 60, y: 40 }, s("tspan", {}, `${k}  `), t);
    const g = [
      sc(0, "A3 SCAN", "every finding a3 reports on src/api/python/z3"),
      sc(1, "AGENT", "reads each finding; most are dismissed with a reason"),
      sc(2, "THRESHOLD", "an issue only if two or more look real"),
      sc(3, "SAFE OUTPUT", "one [a3-python] issue; the noise stays folded away"),
    ];
    // Hopper with a sieve floor, a cone, and a neck that ends at the gate.
    g.push(
      s("path", { class: "fn", d: "M60 70 H560 L770 190 H870 V250 H770 L560 340 H60 Z" }),
      s("line", { class: "sv", x1: 60, y1: 340, x2: 560, y2: 340 }),
      s("g", { "data-step": 1 },
        s("text", { class: "lb", x: 60, y: 490 }, `${N - KEEP.length} dismissed as false positives: style only · intentional design · test or generated code · overly strict`),
        s("text", { class: "lb ac k1", x: 604, y: 270 }, `${KEEP.length} kept`)),
      s("g", { "data-step": 2 },
        s("line", { class: "gate", x1: 884, y1: 176, x2: 884, y2: 264 }),
        s("text", { class: "gk", x: 770, y: 160 }, `${MIN} OR MORE?`),
        s("text", { class: "gy", x: 770, y: 298 }, `${KEEP.length} → create-issue`),
        s("text", { class: "gn", x: 770, y: 328 }, "0 or 1 → noop"))
    );
    const chips = [["bug", 1072], ["automated-analysis", 1146], ["a3-python", 1376]];
    g.push(s("g", { "data-step": 3 },
      s("path", { class: "wire", d: "M896 220 H1018", "marker-end": "url(#a3A)" }),
      s("rect", { class: "card", x: 1040, y: 60, width: 580, height: 400, rx: 20 }),
      s("text", { class: "ck", x: 1072, y: 100 }, "ISSUE · CREATE-ISSUE SAFE OUTPUT"),
      s("text", { class: "ctt", x: 1072, y: 142 }, "[a3-python] …"),
      ...chips.flatMap(([t, x]) => [
        s("rect", { class: "chip", x, y: 160, width: t.length * 11 + 26, height: 32, rx: 16 }),
        s("text", { class: "cl", x: x + 13, y: 182 }, t),
      ]),
      s("line", { class: "sep", x1: 1072, y1: 210, x2: 1588, y2: 210 }),
      s("text", { class: "cr", x: 1072, y: 244 }, "Summary: total, true, false positives"),
      ...KEEP.map((_, j) => s("text", { class: "cr hl", x: 1104, y: 281 + j * 36 }, "likely bug: file, line, severity, fix")),
      s("text", { class: "cr dim", x: 1072, y: 400 }, "▸ False positives, with reasons"),
      s("text", { class: "cr dim", x: 1072, y: 434 }, "▸ Raw a3 output")));
    g.push(...units);
    g.push(s("text", { class: "il", x: 60, y: 526 }, `ILLUSTRATIVE · ${N} findings and ${KEEP.length} kept are made up; the reasons, the ${MIN}+ rule and the issue layout are the prompt's`));
    const label = `Illustrative sieve, not measured data: a3 reports ${N} findings on the Python bindings; the agent dismisses ${N - KEEP.length} as false positives (style only, intentional design, test or generated code, overly strict) and keeps ${KEEP.length} likely true positives; a gate opens an issue only for ${MIN} or more, otherwise noop; the ${KEEP.length} become one [a3-python] issue labelled bug, automated-analysis and a3-python, with false positives and raw output collapsed.`;
    const svg = aw.svg({ cls: "z3-a3", viewBox: "0 0 1640 540", label }, s("defs", {}, aw.arrow("a3A", "#8b949e")), ...g);
    const F = ".github/workflows/a3-python.md";
    const ev = evidence({
      kind: "markdown", title: "Two or nothing", file: F, first: 280, mark: [281, 282], href: blob(F, 280, 283),
      lines: [
        "### Threshold for Issue Creation",
        "- **2+ true positives**: Create an issue with all findings",
        "- **1 true positive**: Do not create an issue (not enough to warrant it)",
        "- **0 true positives**: Exit gracefully without creating an issue",
      ],
      note: "The prompt sets the bar: one likely bug is not enough to open an issue.",
    });
    const el = h("section", { class: "slide ct bugs" },
      head("a3-python", ["The tracker gets one issue, ", em("not the analyzer's noise")], "Weekly, a3 scans the Python bindings; the agent files only if two or more look real."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 3);
    return {
      id: "a3-python", group: "bugs", el,
      notes: "What: Weekly on Sunday, the agent installs a3-python from PyPI and scans the Python bindings in src/api/python/z3. It reads each finding, dismisses false positives (style only, intentional design, test or generated code, overly strict warnings) and keeps likely true positives. Two or more open one [a3-python] issue labelled bug, automated-analysis and a3-python, with the false positives and raw output in collapsed sections; zero or one ends in noop. The 32 findings and 3 survivors are illustrative, not measured.\nWhy: Analyzers are noisy; the agent's judgement plus a threshold keeps the tracker to one actionable issue.\nWhen: Press → to sift the findings, apply the threshold, then show the issue. Show evidence opens the threshold rule.",
      ...stepped(st),
    };
  },
});
