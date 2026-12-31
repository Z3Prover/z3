// Bugs: scan-build leaves a page per finding; the agent sorts them by checker family and diffs the last run.
window.CracktroDeck.slide({
  id: "csa-analysis",
  css: `
    .z3-csa { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-csa .tl { transform: translate(var(--x0), var(--y0)); transition: transform .9s cubic-bezier(.5, 0, .2, 1); }
    .ct:not([data-step="0"]) .z3-csa .tl { transform: translate(var(--x1), var(--y1)); }
    .z3-csa .tl rect { fill: #151b23; stroke: #6e7681; stroke-width: 2; transition: fill .4s, stroke .4s; }
    .z3-csa .tl path { stroke: #6e7681; stroke-width: 2; }
    .ct[data-step="2"] .z3-csa .tl.nw rect, .ct[data-step="3"] .z3-csa .tl.nw rect { fill: var(--ac); stroke: var(--ac); }
    .ct[data-step="2"] .z3-csa .tl.nw path, .ct[data-step="3"] .z3-csa .tl.nw path { stroke: #0d1117; }
    .z3-csa .df { opacity: 0; transition: opacity .4s; }
    .ct[data-step="2"] .z3-csa .df, .ct[data-step="3"] .z3-csa .df { opacity: 1; }
    .z3-csa .gh rect { fill: none; stroke: #9198a1; stroke-width: 2; stroke-dasharray: 6 5; }
    .z3-csa .gh path { stroke: #9198a1; stroke-width: 2; }
    .z3-csa .sc { fill: #f0f6fc; font: 600 27px var(--sans); display: none; }
    .z3-csa .sc tspan { fill: var(--ac); font: 500 22px var(--mono); letter-spacing: 1.5px; }
    .ct[data-step="0"] .z3-csa .s0, .ct[data-step="1"] .z3-csa .s1, .ct[data-step="2"] .z3-csa .s2, .ct[data-step="3"] .z3-csa .s3 { display: inline; }
    .z3-csa .pl { fill: #9198a1; font: 400 21px var(--mono); }
    .z3-csa .bin { stroke: #6e7681; stroke-width: 3; }
    .z3-csa .fam { fill: #f0f6fc; font: 600 23px var(--mono); text-anchor: middle; }
    .z3-csa .sub { fill: #9198a1; font: 400 18px var(--mono); text-anchor: middle; }
    .z3-csa .lg { fill: #c9d1d9; font: 400 20px var(--mono); }
    .z3-csa .lgn { fill: var(--ac); stroke: var(--ac); stroke-width: 2; }
    .z3-csa .il { fill: #e3b341; font: 500 18px var(--mono); letter-spacing: .08em; }
    .z3-csa .card { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-csa .ck { fill: var(--ac); font: 500 18px var(--mono); letter-spacing: 1.5px; }
    .z3-csa .ctt { fill: #f0f6fc; font: 700 30px var(--sans); }
    .z3-csa .cr { fill: #c9d1d9; font: 400 21px var(--mono); }
    .z3-csa .cr.hl { fill: var(--ac); font-weight: 600; }
    .z3-csa .sep { stroke: #30363d; stroke-width: 2; }
    .z3-csa .old { fill: #8b949e; font: 400 20px var(--mono); text-decoration: line-through; }
    .z3-csa .wire { fill: none; stroke: #8b949e; stroke-width: 3; stroke-dasharray: 8 7; }
    @media (prefers-reduced-motion: reduce) { .z3-csa .tl, .z3-csa .tl rect, .z3-csa .df { transition: none; } }
  `,
  build: ({ h, s, head, em, steps, stepped, blob }) => {
    const { aw, evidence } = window.CracktroDeck;
    // Checker families and their meaning come from the prompt; the counts and new marks are illustrative.
    const FAM = [
      ["core.*", "null deref, ÷ 0", 5, [], [5]],
      ["cplusplus.*", "memory, lifetime", 6, [5], []],
      ["unix.*", "memory", 4, [3], []],
      ["deadcode.*", "dead code, logic", 7, [6], [7]],
      ["security.*", "security", 2, [], []],
    ];
    const TW = 60, TH = 42;
    const page = () => [
      s("rect", { width: TW, height: TH, rx: 6 }),
      s("path", { d: "M12 14 H48 M12 22 H48 M12 30 H36" }),
    ];
    const cx = i => 110 + i * 200, slot = (i, k) => [cx(i) - 66 + (k % 2) * 72, 344 - Math.floor(k / 2) * 52];
    const tiles = [], ghosts = [], bins = [];
    let n = 0;
    FAM.forEach(([fam, sub, count, nw, gone], i) => {
      for (let k = 0; k < count; k++, n++) {
        const [x1, y1] = slot(i, k), x0 = 70 + (n % 8) * 84, y0 = 120 + Math.floor(n / 8) * 62;
        tiles.push(s("g", { class: `tl${nw.includes(k) ? " nw" : ""}`, style: `--x0:${x0}px;--y0:${y0}px;--x1:${x1}px;--y1:${y1}px` }, ...page()));
      }
      gone.forEach(k => { const [x, y] = slot(i, k); ghosts.push(s("g", { transform: `translate(${x} ${y})`, class: "gh" }, ...page())); });
      bins.push(
        s("line", { class: "bin", x1: cx(i) - 80, y1: 398, x2: cx(i) + 80, y2: 398 }),
        s("text", { class: "fam", x: cx(i), y: 430 }, fam),
        s("text", { class: "sub", x: cx(i), y: 456 }, sub)
      );
    });
    const total = n;
    const sc = (i, k, t) => s("text", { class: `sc s${i}`, x: 70, y: 40 }, s("tspan", {}, `${k}  `), t);
    const g = [
      sc(0, "SCAN-BUILD", "one HTML page per finding, in /tmp/csa-report"),
      sc(1, "AGENT", "files every page under its checker family"),
      sc(2, "CACHE MEMORY", "compared with the last run: new and resolved"),
      sc(3, "SAFE OUTPUT", "one discussion; the older one is closed"),
      s("g", { "data-step": 1 }, ...bins),
      s("g", { class: "df" }, ...ghosts,
        s("rect", { class: "lgn", x: 70, y: 78, width: 28, height: 20, rx: 4 }),
        s("text", { class: "lg", x: 110, y: 96 }, "new since last run"),
        s("rect", { class: "gh", x: 380, y: 78, width: 28, height: 20, rx: 4, fill: "none", stroke: "#9198a1", "stroke-width": 2, "stroke-dasharray": "6 5" }),
        s("text", { class: "lg", x: 420, y: 96 }, "resolved since last run")
      ),
      ...tiles,
    ];
    const rows = ["Summary by checker family", "Changes since last run", "High-priority findings", "Top affected files", "Full report, collapsed", "Reproduce: scan-build …"];
    g.push(s("g", { "data-step": 3 },
      s("path", { class: "wire", d: "M1010 250 H1078", "marker-end": "url(#csaA)" }),
      s("rect", { class: "card", x: 1100, y: 64, width: 530, height: 360, rx: 20 }),
      s("text", { class: "ck", x: 1132, y: 104 }, "DISCUSSION · WEEKLY"),
      s("text", { class: "ctt", x: 1132, y: 146 }, "[CSA] Weekly Report"),
      s("line", { class: "sep", x1: 1132, y1: 166, x2: 1598, y2: 166 }),
      ...rows.map((t, j) => s("text", { class: `cr${j === 1 ? " hl" : ""}`, x: 1132, y: 202 + j * 36 }, t)),
      s("text", { class: "old", x: 1132, y: 460 }, "[CSA] last week's report"),
      s("text", { class: "lg", x: 1440, y: 460 }, "closed")
    ));
    g.push(s("text", { class: "il", x: 70, y: 494 }, `ILLUSTRATIVE · ${total} pages and the new/resolved marks are made up; families and steps come from the prompt`));
    const label = `Illustrative sorting diagram, not measured data: scan-build writes one HTML page per finding; the agent files ${total} pages under five checker families (core, cplusplus, unix, deadcode, security), marks findings new or resolved since the last run using cache memory, and posts one weekly discussion that closes the older one.`;
    const svg = aw.svg({ cls: "z3-csa", viewBox: "0 0 1640 504", label }, s("defs", {}, aw.arrow("csaA", "#8b949e")), ...g);
    const F = ".github/workflows/csa-analysis.md";
    const ev = evidence({
      kind: "markdown", title: "Sort, then diff", file: F, first: 192, mark: [192, 203, 208], href: blob(F, 192, 208),
      lines: [
        "- **Severity** (categorize by CSA checker family: `core.*`, `cplusplus.*`, `deadcode.*`, `security.*`, `unix.*`)",
        "- **Source file** (relative path within the Z3 source tree)",
        "",
        "Build a structured summary:",
        "",
        "1. Total number of findings",
        "2. Breakdown by checker/bug type",
        "3. Top affected files (files with the most findings)",
        "4. Any high-severity issues (null dereferences, memory safety issues)",
        "5. Any new findings compared to cached results from a previous run",
        "",
        "### 6. Compare with Cached Results",
        "",
        "Check cache memory for results from the previous run:",
        "- Number of findings from the last run",
        "- List of previously reported high-severity issues",
        "- Any issues that have been resolved since the last run",
      ],
      note: "The prompt asks for findings grouped by checker family and compared with the previous run kept in cache memory.",
    });
    const el = h("section", { class: "slide ct bugs" },
      head("csa-analysis", ["The analyzer's pages, sorted into ", em("what changed")], "Weekly, scan-build writes the pages; the agent sorts them and diffs last week."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 3);
    return {
      id: "csa-analysis", group: "bugs", el,
      notes: "What: Weekly, with a 180-minute timeout, the agent builds Z3 under scan-build (clang --analyze through CMake flags if scan-build is missing). scan-build writes one HTML page per finding; the agent groups them by checker family, compares with the previous run in cache memory, and posts one [CSA] discussion, closing the older one. It never opens pull requests or fixes code. The page count and new/resolved marks are illustrative, not measured.\nWhy: A static-analysis run produces a folder nobody opens; what a maintainer needs is what changed since last week.\nWhen: Press → to sort the pages, diff the last run, then show the discussion. Show evidence opens the prompt lines.",
      ...stepped(st),
    };
  },
});
