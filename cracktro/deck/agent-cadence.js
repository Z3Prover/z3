// Community: all 18 agentic workflows on a log scale of time between runs, fast to slow; the Peak is the agent that proposes agents.
window.CracktroDeck.slide({
  id: "agent-cadence",
  css: `
    .z3-cad { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-cad .ax { stroke: #6e7681; stroke-width: 3; }
    .z3-cad .brk { stroke: #30363d; stroke-width: 2; stroke-dasharray: 6 8; }
    .z3-cad .zn { fill: #9198a1; font: 600 18px var(--mono); letter-spacing: .1em; }
    .z3-cad .k { fill: #f0f6fc; font: 600 23px var(--sans); text-anchor: end; }
    .z3-cad .ks { fill: #9198a1; font: 400 18px var(--mono); }
    .z3-cad .tk { stroke: #6e7681; stroke-width: 3; }
    .z3-cad .gl { stroke: #30363d; stroke-width: 2; }
    .z3-cad .d { fill: #9198a1; }
    .z3-cad .nm { fill: #f0f6fc; font: 500 19px var(--mono); }
    .z3-cad .cap { fill: #9198a1; font: 400 19px var(--mono); }
    .z3-cad .cap .il { fill: #e3b341; font-weight: 600; letter-spacing: .08em; }
    .z3-cad .sum { fill: #f0f6fc; font: 600 23px var(--sans); }
    .z3-cad .sum .m { fill: #9198a1; font-weight: 400; }
    .z3-cad .call { fill: none; stroke: var(--ac); stroke-width: 2.5; }
    .z3-cad .peak { fill: #f0f6fc; font: 600 25px var(--sans); }
    .z3-cad .peaks { fill: #9198a1; font: 400 20px var(--sans); }
    .ct[data-step="1"] .z3-cad .s0, .ct[data-step="2"] .z3-cad :is(.s0, .s1), .ct[data-step="3"] .z3-cad :is(.s0, .s1, .s2) { opacity: .45; }
    .ct[data-step="3"] .z3-cad .pk .d { fill: var(--ac); }
    .ct[data-step="3"] .z3-cad .pk .nm { fill: var(--ac); font-weight: 600; }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // Triggers from the on: block of each .github/workflows/*.md (schedule, not measured data).
    const EVENTS = [
      ["every PR", ["fstar-nfv-audit", "nfv-pr-review", "sea-mlir-nfv-audit"]],
      ["after CI", ["memory-safety-report", "pulse-checker-repair"]],
      ["when called", ["nfv-source-context"]],
    ];
    // [label, hours between runs, step, agents]; monthly crons run on the 1st, drawn at 30 days.
    const CLOCK = [
      ["every 12 h", 12, 1, ["compare-stats-anomaly-reporter"]],
      ["daily", 24, 1, ["code-simplifier", "code-conventions-analyzer", "api-coherence-checker"]],
      ["every 2 days", 48, 1, ["issue-backlog-processor"]],
      ["weekly", 168, 2, ["workflow-suggestion-agent", "csa-analysis", "a3-python", "tactic-to-simplifier", "release-notes-updater"]],
      ["monthly", 720, 2, ["smtlib-benchmark-finder", "academic-citation-tracker"]],
    ];
    const PEAK = "workflow-suggestion-agent";
    const AX = 330, X0 = 364, CH = 11.4;
    const y0 = 210, dec = 150, yOf = hrs => Math.round(y0 + dec * Math.log10(hrs / 12));
    const strip = (y, names, shape) => {
      let x = X0;
      const nodes = [];
      const dim = shape === "event" ? "s0" : `s${names.step}`;
      for (const n of names) {
        const mark = shape === "event"
          ? s("rect", { class: "d", x: x - 8, y: y - 8, width: 16, height: 16, transform: `rotate(45 ${x} ${y})` })
          : s("circle", { class: "d", cx: x, cy: y, r: 9 });
        nodes.push(s("g", { class: n === PEAK ? "pk" : dim },
          mark, s("text", { class: "nm", x: x + 18, y: y + 7 }, n)));
        x += 18 + n.length * CH + 40;
      }
      return nodes;
    };
    const g = [];
    // Step 0: event triggers, no clock.
    const events = s("g", { "data-step": 0 },
      s("text", { class: "zn s0", x: AX, y: 20, "text-anchor": "end" }, "ON EVENTS · NO CLOCK"));
    EVENTS.forEach(([k, names], i) => {
      const y = 58 + i * 40;
      events.append(s("text", { class: "k s0", x: AX - 20, y: y + 8 }, k), ...strip(y, names, "event"));
    });
    g.push(events,
      s("line", { class: "brk", x1: 40, y1: y0 - 56, x2: 1640, y2: y0 - 56 }),
      s("text", { class: "zn", x: AX, y: y0 - 28, "text-anchor": "end" }, "ON A CLOCK · LOG SCALE"),
      s("line", { class: "ax", x1: AX, y1: y0 - 14, x2: AX, y2: yOf(720) + 14 }));
    // Steps 1 and 2: rows placed by hours between runs on a log axis, fast to slow.
    for (const [k, hrs, step, names] of CLOCK) {
      const y = yOf(hrs), runs = Math.round((30 * 24) / hrs);
      names.step = step;
      g.push(s("g", { "data-step": step },
        s("g", { class: `s${step}` },
          s("line", { class: "tk", x1: AX - 10, y1: y, x2: AX, y2: y }),
          s("line", { class: "gl", x1: AX, y1: y, x2: X0 - 18, y2: y }),
          s("text", { class: "k", x: AX - 20, y: y + 8 }, k),
          s("text", { class: "ks", x: 20, y: y + 7 }, `≈${runs} run${runs > 1 ? "s" : ""}/30 d`)),
        ...strip(y, names, "clock")));
    }
    const yw = yOf(168), ym = yOf(720);
    g.push(s("g", { "data-step": 2 },
      s("text", { class: "sum s2", x: 1040, y: ym + 8 }, "= 18 agents ",
        s("tspan", { class: "m" }, "· 6 on events, 12 on a clock"))));
    // Step 3, the Peak: the weekly agent whose output is new agents.
    const px = X0;
    g.push(s("g", { "data-step": 3 },
      s("path", { class: "call", d: `M${px} ${yw + 12} V${yw + 36} H${px + 24}` }),
      s("text", { class: "peak", x: px + 36, y: yw + 44 }, "An agent that proposes new agents for Z3, every week"),
      s("text", { class: "peaks", x: px + 36, y: yw + 72 }, "it posts a [Workflow Suggestions] discussion; a maintainer decides what gets built")));
    g.push(s("text", { class: "cap", x: 20, y: ym + 54 },
      s("tspan", { class: "il" }, "SCHEDULE, NOT DATA"),
      " · triggers from the on: block of each .github/workflows/*.md; runs per 30 days computed from the period"));
    const label = "Strip plot of the 18 agentic workflows. On events, no clock: every pull request, fstar-nfv-audit, nfv-pr-review and sea-mlir-nfv-audit; after CI, memory-safety-report and pulse-checker-repair; when called, nfv-source-context. On a clock, on a log scale of time between runs: every 12 hours, compare-stats-anomaly-reporter; daily, code-simplifier, code-conventions-analyzer and api-coherence-checker; every 2 days, issue-backlog-processor; weekly, workflow-suggestion-agent, csa-analysis, a3-python, tactic-to-simplifier and release-notes-updater; monthly, smtlib-benchmark-finder and academic-citation-tracker. Highlighted: workflow-suggestion-agent, which proposes new agents every week. Schedule, not measured data.";
    const svg = aw.svg({ cls: "z3-cad", viewBox: `0 0 1640 ${ym + 64}`, label }, ...g);
    const F = ".github/workflows/workflow-suggestion-agent.md";
    const ev = evidence({
      kind: "markdown", title: "The agent that suggests agents", file: F, first: 2, mark: [2, 5], href: blob(F, 2, 5),
      lines: [
        "description: Weekly agent that suggests which agentic workflow agents should be added to the Z3 repository",
        "",
        "on:",
        "  schedule: weekly",
      ],
      note: "Its job is to propose new agentic workflows for this repository, once a week.",
    });
    const el = h("section", { class: "slide ct community" },
      head("When they run", ["Proofs on every PR, and ", em("an agent that proposes agents"), " weekly"], "All 18 workflows by what wakes them, fastest first."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 3);
    return {
      id: "agent-cadence", group: "community", el,
      notes: "What: All 18 .md workflows in .github/workflows placed by trigger. Six wake on events: three proof checks on pull requests, two chained after CI, one called by another workflow. Twelve run on a clock, drawn on a log scale of time between runs, from every 12 hours to monthly; runs per 30 days are computed from the schedule, not measured. The Peak is workflow-suggestion-agent: weekly, it proposes new agentic workflows for Z3 in a discussion.\nWhy: Cadence is a design choice: proof checks gate each PR, cleanup runs daily, and slow research and suggestions can wait a week or a month. The agent fleet even suggests its own growth, and a human still decides.\nWhen: Press → to add clock rows fast to slow, then the Peak. Show evidence opens the workflow's description and schedule.",
      ...stepped(st),
    };
  },
});
