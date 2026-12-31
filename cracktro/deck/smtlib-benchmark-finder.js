// Bugs: monthly, sort GitHub's SMT-LIB benchmark repos against the official set and the cache; only new ones are reported.
window.CracktroDeck.slide({
  id: "smtlib-benchmark-finder",
  css: `
    .z3-bm { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-bm .known { fill: #151b23; stroke: #6e7681; stroke-width: 3; stroke-dasharray: 10 8; }
    .z3-bm .kk { fill: #9198a1; font: 500 21px var(--mono); letter-spacing: .1em; text-anchor: middle; }
    .z3-bm .kt { fill: #f0f6fc; font: 600 29px var(--sans); text-anchor: middle; }
    .z3-bm .ks { fill: #9198a1; font: 400 20px var(--mono); text-anchor: middle; }
    .z3-bm .src { fill: var(--ac); font: 500 21px var(--mono); letter-spacing: .08em; text-anchor: middle; }
    .z3-bm .srcs { fill: #9198a1; font: 400 20px var(--mono); text-anchor: middle; }
    .z3-bm .mem { fill: #0d1117; stroke: #6e7681; stroke-width: 2; stroke-dasharray: 6 6; }
    .z3-bm .disc { fill: #0d1117; stroke: var(--ac); stroke-width: 3; }
    .z3-bm .dk { fill: var(--ac); font: 500 20px var(--mono); letter-spacing: .08em; }
    .z3-bm .dt { fill: #f0f6fc; font: 600 26px var(--sans); }
    .z3-bm .ds { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-bm .note { fill: #c9d1d9; font: 400 21px var(--mono); }
    .z3-bm .il { fill: #e3b341; font-weight: 500; letter-spacing: .08em; }
    .z3-bm .lead { stroke: #8b949e; stroke-width: 2; stroke-dasharray: 3 6; fill: none; }
    .z3-bm .peak { fill: #f0f6fc; font: 600 26px var(--sans); }
    .z3-bm .dot { opacity: 0; transform: translate(var(--sx), var(--sy)); transition: transform .8s cubic-bezier(.3,.7,.2,1), opacity .5s; }
    .z3-bm .dot circle { stroke-width: 3; }
    .z3-bm .off circle { fill: #6e7681; stroke: #9198a1; }
    .z3-bm .seen circle { fill: #0d1117; stroke: #9198a1; stroke-dasharray: 4 4; }
    .z3-bm .junk circle { fill: #0d1117; stroke: #6e7681; }
    .z3-bm .junk path { stroke: #9198a1; stroke-width: 3; opacity: 0; transition: opacity .4s; }
    .z3-bm .new circle { fill: var(--ac); stroke: #f0f6fc; }
    .ct:is([data-step="1"], [data-step="2"], [data-step="3"], [data-step="4"]) .z3-bm .dot { opacity: 1; transform: translate(var(--fx), var(--fy)); }
    .ct:is([data-step="2"], [data-step="3"], [data-step="4"]) .z3-bm .off,
    .ct:is([data-step="3"], [data-step="4"]) .z3-bm .seen,
    .ct[data-step="4"] .z3-bm .new { transform: translate(var(--dx), var(--dy)); }
    .ct:is([data-step="3"], [data-step="4"]) .z3-bm .junk { opacity: .45; }
    .ct:is([data-step="3"], [data-step="4"]) .z3-bm .junk path { opacity: 1; }
    .z3-bm .q { fill: #0d1117; font: 700 22px var(--sans); text-anchor: middle; }
    .ct[data-step="4"] .z3-bm .unsure { visibility: hidden; }
    @media (prefers-reduced-motion: reduce) { .z3-bm .dot, .z3-bm .junk path { transition: none; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // ILLUSTRATIVE dots: the fates follow the workflow's rules; the counts are invented.
    const FATES = "nsoj nson jsnon osjn onsn".replace(/ /g, "").split("");
    const KIND = { o: "off", s: "seen", j: "junk", n: "new" };
    const S = [800, 96];
    const field = i => [620 + (i % 6) * 72 + ((i / 6 | 0) % 2) * 34, 186 + (i / 6 | 0) * 64];
    const count = { off: 0, seen: 0, new: 0 };
    const dest = (k, i) => {
      const n = count[k]++;
      if (k === "off") return [130 + (n % 4) * 50 + 22, 384 + (n / 4 | 0) * 50];
      if (k === "seen") return [620 + n * 64, 500];
      if (k === "new") return [1290 + (n % 4) * 64, 336 + (n / 4 | 0) * 60];
      return field(i);
    };
    // One unsure repo: sits on the border of the official set, and is kept.
    const BORDER = FATES.indexOf("n");
    const dots = FATES.map((f, i) => {
      const k = KIND[f];
      const [fx, fy] = i === BORDER ? [552, 254] : field(i);
      const [dx, dy] = dest(k, i);
      return s("g", { class: `dot ${k}`, style: `--sx:${S[0]}px;--sy:${S[1]}px;--fx:${fx}px;--fy:${fy}px;--dx:${dx}px;--dy:${dy}px` },
        s("circle", { r: "17" }),
        ...(k === "junk" ? [s("path", { d: "M-9 -9 L9 9 M9 -9 L-9 9" })] : []),
        ...(i === BORDER ? [s("text", { class: "q", y: "8" }, "?")] : [])
      );
    });
    const g = [];
    // Step 0: the known region.
    g.push(s("g", { "data-step": "0" },
      s("ellipse", { class: "known", cx: "270", cy: "300", rx: "250", ry: "215" }),
      s("text", { class: "kk", x: "270", y: "166" }, "ALREADY KNOWN · SKIPPED"),
      s("text", { class: "kt", x: "270", y: "206" }, "Official SMT-LIB set"),
      s("text", { class: "ks", x: "270", y: "238" }, "smtlib.org benchmark pages"),
      s("text", { class: "ks", x: "270", y: "266" }, "Zenodo smt-lib community"),
      s("text", { class: "ks", x: "270", y: "294" }, "SMT-LIB/* repositories"),
      s("text", { class: "ks", x: "270", y: "322" }, "Z3 and its forks")
    ));
    // Step 1: candidates arrive from search.
    g.push(s("g", { "data-step": "1" },
      s("text", { class: "src", x: S[0], y: "40" }, "GITHUB SEARCH · MONTHLY"),
      s("text", { class: "srcs", x: S[0], y: "70" }, "topic:smtlib · *.smt2 · benchmarks/ · up to 200 candidates"),
      s("text", { class: "note", x: "620", y: "590" },
        s("tspan", { class: "il" }, "ILLUSTRATIVE"), " · dots are not real repositories")
    ));
    // Step 2: official ones absorbed; the unsure one stays out.
    g.push(s("g", { "data-step": "2", class: "unsure" },
      s("path", { class: "lead", d: "M552 230 C 552 140, 600 120, 640 118" }),
      s("text", { class: "note", x: "648", y: "126" },
        s("tspan", { class: "il" }, "UNSURE?"), " keep it outside")
    ));
    // Step 3: cache memory and noise filter.
    g.push(s("g", { "data-step": "3" },
      s("rect", { class: "mem", x: "590", y: "462", width: "420", height: "76", rx: "18" }),
      s("text", { class: "ds", x: "1024", y: "494" }, "cache memory:"),
      s("text", { class: "ds", x: "1024", y: "522" }, "reported before"),
      s("text", { class: "ds", x: "1046", y: "420" }, "✕ homework,"),
      s("text", { class: "ds", x: "1046", y: "446" }, "empty or tiny")
    ));
    // Step 4: the discussion gets only what's new.
    g.push(s("g", { "data-step": "4" },
      s("rect", { class: "disc", x: "1240", y: "196", width: "380", height: "250", rx: "20" }),
      s("text", { class: "dk", x: "1266", y: "236" }, "DISCUSSION · MONTHLY"),
      s("text", { class: "dt", x: "1266", y: "276" }, "New this run"),
      s("text", { class: "ds", x: "1266", y: "470" }, "then added to cache memory"),
      s("text", { class: "peak", x: "1240", y: "160" }, "Only new repos reach the report")
    ));
    const label = "Illustrative boundary map, dots are not real repositories. A dashed region on the left is the official SMT-LIB set: smtlib.org pages, the Zenodo smt-lib community, SMT-LIB/* repositories, and Z3 and its forks. A monthly GitHub search drops candidate repositories into the middle. Official ones move into the region and are skipped; one unsure repository on the border, marked with a question mark, is kept and reaches the discussion. Repositories reported in earlier months move to cache memory, and homework, empty or tiny ones are crossed out. Only the new ones travel to the monthly discussion, then join cache memory.";
    const svg = aw.svg({ cls: "z3-bm", viewBox: "0 0 1640 600", label }, ...g, ...dots);
    const F = ".github/workflows/smtlib-benchmark-finder.md";
    const ev = evidence({
      kind: "markdown", title: "What the cache remembers", file: F, first: 321, mark: [325, 326], href: blob(F, 321, 326),
      lines: [
        "## Step 7: Update Cache Memory",
        "",
        "After posting the discussion, update cache memory with:",
        "- `official_repos`: updated exclusion set (union of previous + newly found)",
        "- `known_community_repos`: union of previous + repos listed in this report",
        "- `last_run_date`: today's ISO-8601 date",
      ],
      note: "Each run remembers the official set and every repository it has already reported, so next month's report lists only new ones.",
    });
    const el = h("section", { class: "slide ct bugs" },
      head("smtlib-benchmark-finder", ["New test inputs live ", em("outside the official set")], "Monthly, it skips the SMT-LIB benchmarks and anything already reported."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 4);
    return {
      id: "smtlib-benchmark-finder", group: "bugs", el,
      notes: "What: On the 1st of each month at 08:00 UTC the agent searches GitHub for repositories with .smt2 benchmarks, excludes the official SMT-LIB set (smtlib.org pages, the Zenodo smt-lib community, SMT-LIB/* repos, Z3 and its forks), drops homework and empty repos, skips what cache memory says it already reported, and posts a discussion of the rest. The dots are illustrative, not real repositories.\nWhy: Bugs are found by new inputs as well as new tools; the cache keeps the monthly report to what is actually new. When unsure whether a repo is official, the prompt says to keep it.\nWhen: Press → for each sorting step; Show evidence opens the cache-update lines.",
      ...stepped(st),
    };
  },
});
