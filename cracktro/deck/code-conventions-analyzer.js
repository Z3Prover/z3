// Quality: one rule sorts the analyzer's findings; array + size pairs become issues, the rest one discussion.
window.CracktroDeck.slide({
  id: "code-conventions-analyzer",
  css: `
    .z3-cca { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-cca .fd { transform: translate(var(--x0), var(--y0)); transition: transform .8s cubic-bezier(.5, 0, .2, 1); }
    .ct:not([data-step="0"]) .z3-cca .fd.is, .ct[data-step="2"] .z3-cca .fd, .ct[data-step="3"] .z3-cca .fd { transform: translate(var(--x1), var(--y1)); }
    .z3-cca .fd rect { fill: #151b23; stroke: #6e7681; stroke-width: 2; }
    .z3-cca .fd text { fill: #c9d1d9; font: 400 17px var(--mono); }
    .z3-cca .fd.is rect { stroke: var(--ac); stroke-width: 3; }
    .z3-cca .fd.is text { fill: var(--ac); font-weight: 600; }
    .z3-cca .fc { transition: opacity .3s .6s; }
    .ct:not([data-step="0"]) .z3-cca .fd.is .fc, .ct[data-step="2"] .z3-cca .fc, .ct[data-step="3"] .z3-cca .fc { opacity: 0; }
    .z3-cca .lnd { opacity: 0; transition: opacity .3s .7s; }
    .ct:not([data-step="0"]) .z3-cca .lnd.is, .ct[data-step="2"] .z3-cca .lnd, .ct[data-step="3"] .z3-cca .lnd { opacity: 1; }
    .z3-cca .sc { fill: #f0f6fc; font: 600 27px var(--sans); display: none; }
    .z3-cca .sc tspan { fill: var(--ac); font: 500 22px var(--mono); letter-spacing: 1.5px; }
    .ct[data-step="0"] .z3-cca .s0, .ct[data-step="1"] .z3-cca .s1, .ct[data-step="2"] .z3-cca .s2, .ct[data-step="3"] .z3-cca .s3 { display: inline; }
    .z3-cca .k { fill: #9198a1; font: 500 17px var(--mono); letter-spacing: 1.5px; }
    .z3-cca .ka { fill: var(--ac); font: 500 18px var(--mono); letter-spacing: 1.5px; }
    .z3-cca .gate { fill: #151b23; stroke: var(--ac); stroke-width: 3; }
    .z3-cca .gt { fill: #f0f6fc; font: 600 20px var(--mono); text-anchor: middle; }
    .z3-cca .wire { fill: none; stroke: #8b949e; stroke-width: 3; }
    .z3-cca .wire.dash { stroke-dasharray: 8 7; }
    .z3-cca .yn { fill: #9198a1; font: 500 19px var(--mono); }
    .z3-cca .tray { fill: none; stroke: #6e7681; stroke-width: 2; }
    .z3-cca .slot { fill: none; stroke: #9198a1; stroke-width: 2; stroke-dasharray: 6 5; }
    .z3-cca .icd { fill: #151b23; stroke: var(--ac); stroke-width: 3; }
    .z3-cca .ip { fill: #9198a1; font: 400 13px var(--mono); text-anchor: middle; }
    .z3-cca .nx { opacity: 0; transition: opacity .4s; }
    .ct[data-step="3"] .z3-cca .nx { opacity: 1; }
    .z3-cca .it { fill: var(--ac); font: 600 12px var(--mono); text-anchor: middle; }
    .z3-cca .doc { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-cca .dt { fill: #f0f6fc; font: 700 26px var(--sans); }
    .z3-cca .sep { stroke: #30363d; stroke-width: 2; }
    .z3-cca .sec { fill: #c9d1d9; font: 400 19px var(--mono); }
    .z3-cca .us { fill: #6e7681; }
    .z3-cca .old { fill: #8b949e; font: 400 19px var(--mono); text-decoration: line-through; }
    .z3-cca .cls { fill: #c9d1d9; font: 400 19px var(--mono); }
    .z3-cca .il { fill: #e3b341; font: 500 17px var(--mono); letter-spacing: .08em; }
    @media (prefers-reduced-motion: reduce) { .z3-cca .fd, .z3-cca .fc, .z3-cca .lnd, .z3-cca .nx { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // Areas, the issue rule, the five-issue cap and the single discussion come from the prompt;
    // the twelve findings themselves are illustrative.
    const SEC = ["1 Coding conventions", "2 Modern C++", "3 Standard library", "4 Z3-specific"];
    const FIND = [
      ["m_ prefix naming", 0], ["line over 120 columns", 0], ["missing override", 1], ["array + size pair", -1],
      ["#pragma once vs guard", 0], ["nullptr, not NULL", 1], ["std::clamp candidate", 2], ["empty destructor", 3],
      ["array + size pair", -1], ["std::span candidate", 1], ["missing noexcept", 3], ["++i vs i++", 3],
    ];
    const CW = 250, CH = 40, SW = 136, SH = 88, U = 20;
    const slotX = i => 870 + i * 148, secY = j => 370 + j * 30;
    const used = SEC.map(() => 0);
    const chips = [], lands = [];
    let issues = 0;
    FIND.forEach(([t, section], n) => {
      const x0 = 40 + (n % 2) * 270, y0 = 96 + Math.floor(n / 2) * 52;
      let x1, y1, land;
      if (section < 0) {
        const sx = slotX(issues++);
        [x1, y1] = [sx + SW / 2 - CW / 2, 108 + SH / 2 - CH / 2];
        land = s("g", { class: "lnd is" },
          s("rect", { class: "icd", x: sx, y: 108, width: SW, height: SH, rx: 10 }),
          s("text", { class: "ip", x: sx + SW / 2, y: 108 + 36 }, "[Conventions]"),
          s("text", { class: "it", x: sx + SW / 2, y: 108 + 62 }, "initializer_list"));
      } else {
        const ux = 1190 + used[section]++ * 32, uy = secY(section) - 16;
        [x1, y1] = [ux + U / 2 - CW / 2, uy + U / 2 - CH / 2];
        land = s("rect", { class: "lnd us", x: ux, y: uy, width: U, height: U, rx: 4 });
      }
      lands.push(land);
      chips.push(s("g", { class: `fd${section < 0 ? " is" : ""}`, style: `--x0:${x0}px;--y0:${y0}px;--x1:${x1}px;--y1:${y1}px` },
        s("g", { class: "fc" },
          s("rect", { width: CW, height: CH, rx: 8 }),
          s("text", { x: 16, y: 27 }, t))));
    });
    const sc = (i, k, t) => s("text", { class: `sc s${i}`, x: 40, y: 36 }, s("tspan", {}, `${k}  `), t);
    const g = [
      sc(0, "DAILY", "the agent checks the areas listed in its prompt"),
      sc(1, "ISSUE", "only array + size pairs, refactored to std::initializer_list"),
      sc(2, "DISCUSSION", "every other finding, in one report"),
      sc(3, "CACHE MEMORY", "the older report closes; what's unresolved carries over"),
      s("text", { class: "k", x: 40, y: 82 }, "FINDINGS · ILLUSTRATIVE"),
      s("path", { class: "wire", d: "M562 246 H588", "marker-end": "url(#ccaA)" }),
      s("polygon", { class: "gate", points: "690,154 782,246 690,338 598,246" }),
      s("text", { class: "ka", x: 690, y: 138, "text-anchor": "middle" }, "THE RULE"),
      s("text", { class: "gt", x: 690, y: 240 }, "array +"),
      s("text", { class: "gt", x: 690, y: 266 }, "size pair?"),
      s("path", { class: "wire", d: "M736 200 L842 140", "marker-end": "url(#ccaA)" }),
      s("text", { class: "yn", x: 792, y: 194 }, "yes"),
      s("path", { class: "wire", d: "M736 292 L842 360", "marker-end": "url(#ccaA)" }),
      s("text", { class: "yn", x: 756, y: 354 }, "no"),
      s("rect", { class: "tray", x: 850, y: 62, width: 760, height: 150, rx: 16 }),
      s("text", { class: "ka", x: 870, y: 92 }, "ISSUES · max: 5 per run"),
      ...[0, 1, 2, 3, 4].map(i => s("rect", { class: "slot", x: slotX(i), y: 108, width: SW, height: SH, rx: 10 })),
      s("rect", { class: "doc", x: 850, y: 250, width: 760, height: 236, rx: 16 }),
      s("text", { class: "ka", x: 870, y: 282 }, "DISCUSSION · ONE PER RUN"),
      s("text", { class: "dt", x: 870, y: 320 }, "Code Conventions Analysis"),
      s("line", { class: "sep", x1: 870, y1: 338, x2: 1590, y2: 338 }),
      ...SEC.map((t, j) => s("text", { class: "sec", x: 870, y: secY(j) }, t)),
      ...lands,
      s("g", { class: "nx" },
        s("text", { class: "old", x: 1490, y: 282, "text-anchor": "end" }, "yesterday's report"),
        s("text", { class: "cls", x: 1590, y: 282, "text-anchor": "end" }, "closed"),
        s("path", { class: "wire dash", d: "M846 470 H175 V414", "marker-end": "url(#ccaA)" }),
        s("text", { class: "k", x: 200, y: 456 }, "CACHE MEMORY · unresolved findings carry over")),
      ...chips,
      s("text", { class: "il", x: 40, y: 512 }, "ILLUSTRATIVE · the 12 findings are made up; the areas, the rule, the cap and the outputs come from the prompt"),
    ];
    const label = "Illustrative sorting diagram, not measured data: twelve made-up findings from the prompt's checklist areas meet one rule, array plus size parameter pair. Two that match become issues refactoring to std::initializer_list, in a tray capped at five per run. The other ten land in one discussion, Code Conventions Analysis, under four sections: coding conventions, modern C++, standard library and Z3-specific. Posting it closes the older report; unresolved findings carry over in cache memory.";
    const svg = aw.svg({ cls: "z3-cca", viewBox: "0 0 1640 522", label }, s("defs", {}, aw.arrow("ccaA", "#8b949e")), ...g);
    const F = ".github/workflows/code-conventions-analyzer.md";
    const ev = evidence({
      kind: "yaml", title: "Two outputs, two limits", file: F, first: 22, mark: [24, 27, 28, 31], href: blob(F, 22, 31),
      lines: [
        "safe-outputs:",
        "  report-failure-as-issue: false",
        "  create-issue:",
        "    title-prefix: \"[Conventions] \"",
        "    labels: [code-quality, automated]",
        "    max: 5",
        "  create-discussion:",
        "    title-prefix: \"Code Conventions Analysis\"",
        "    category: \"Agentic Workflows\"",
        "    close-older-discussions: true",
      ],
      note: "At most five issues per run; one discussion that closes the older ones. The prompt reserves issues for initializer_list refactorings.",
    });
    const el = h("section", { class: "slide ct quality" },
      head("code-conventions-analyzer", ["Only one pattern earns ", em("an issue")], "Daily, array + size pairs become issues (five a run at most); the rest share one report."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 3);
    return {
      id: "code-conventions-analyzer", group: "quality", el,
      notes: "What: code-conventions-analyzer runs daily. Its prompt lists the areas to check (naming, .clang-format formatting, includes, error handling, modern C++, standard library, Z3-specific patterns) but reserves issues for one pattern: functions taking an array pointer plus a size, refactored to std::initializer_list. create-issue is capped at five per run with a [Conventions] prefix; everything else goes into exactly one Code Conventions Analysis discussion, and close-older-discussions retires the previous one. Cache memory keeps unresolved findings, which are re-verified on the next run. The twelve findings on screen are illustrative, not measured.\nWhy: One narrow rule keeps the issue tracker actionable, while the broad review stays in a single report people can skim.\nWhen: Press → to route the matching findings to issues, fold the rest into the discussion, then show what carries over. Show evidence opens the safe-outputs lines.",
      ...stepped(st),
    };
  },
});
