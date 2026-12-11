// Agents: 796k lines of prover against who writes the commits, a rescaled big number on a unit chart.
window.CracktroDeck.slide({
  id: "z3-codebase",
  css: `
    .z3-cb { display: block; width: 100%; height: 600px; overflow: visible; }
    .z3-cb .big { fill: #f0f6fc; font: 800 112px var(--display); }
    .z3-cb .big.acc { fill: var(--ac); }
    .z3-cb .sub { fill: #9198a1; font: 400 24px var(--mono); }
    .z3-cb .lbl { fill: #c9d1d9; font: 500 24px var(--mono); }
    .z3-cb .lbl .acc { fill: var(--ac); font-weight: 700; }
    .z3-cb .brk { fill: none; stroke: #8b949e; stroke-width: 2; }
    .z3-cb .brk.core { stroke: var(--ac); stroke-width: 3; }
    .z3-cb .u { fill: #3d444d; stroke: #3d444d; stroke-width: 2; transition: fill .5s ease var(--d), stroke .5s ease var(--d); }
    .ct:is([data-step="2"], [data-step="3"]) .z3-cb .u.core { fill: var(--ac); stroke: var(--ac); }
    .ct:is([data-step="2"], [data-step="3"]) .z3-cb .u.rest { fill: none; stroke: #8b949e; }
    @media (prefers-reduced-motion: reduce) { .z3-cb .u { transition: none; } }
  `,
  build: ({ h, s, head, em, steps, stepped }) => {
    const { aw } = window.CracktroDeck;
    // Human-authored, non-merge commits on master in the 12 months to 8 Dec 2026 (commit 477eea1); 1 square = 10 commits.
    const CORE = 150, REST = 35, ROWS = 5, P = 44, S = 36, GY = 330;
    const cells = [];
    for (let i = 0; i < CORE + REST; i++) {
      const c = Math.floor(i / ROWS), r = i % ROWS, core = i < CORE;
      cells.push(s("rect", { class: `u ${core ? "core" : "rest"}`, "--d": `${core ? c * 18 : 0}ms`, x: c * P + 1, y: GY + r * P, width: S, height: S, rx: 6 }));
    }
    const xc = CORE / ROWS * P - (P - S), xr0 = CORE / ROWS * P, xr1 = (CORE + REST) / ROWS * P - (P - S);
    const brk = (x0, x1, cls) => s("path", { class: `brk ${cls}`, d: `M${x0 + 1} ${GY - 14} V${GY - 28} H${x1 + 1} V${GY - 14}` });
    const labels = [
      "Unit chart, step 1 of 4: Z3's src folder holds 795,945 lines of C++ in 2,262 files.",
      "Step 2 of 4: 185 grey squares, one per 10 human-authored commits to master in the 12 months to 8 December 2026; 68 people made 1,850 commits.",
      "Step 3 of 4: 150 squares fill with the accent: two core maintainers wrote 1,503 commits, 81%; the other 35 outlined squares are 347 commits from 66 people, 19%.",
      "Step 4 of 4: shared between two core maintainers, 796k lines is about 398k lines each. Two people carry most of a very large prover.",
    ];
    const svg = aw.svg({ cls: "z3-cb", viewBox: "0 0 1640 600", label: labels[0] },
      s("g", { "data-step": 0 },
        s("text", { class: "big", x: 0, y: 100 }, "795,945"),
        s("text", { class: "sub", x: 4, y: 150 }, "lines of C++ in src/, across 2,262 .cpp and .h files")),
      s("g", { "data-step": 3 },
        s("text", { class: "big acc", x: 1640, y: 100, "text-anchor": "end" }, "≈ 398k"),
        s("text", { class: "sub", x: 1636, y: 150, "text-anchor": "end" }, "lines per core maintainer (796k ÷ 2)")),
      s("g", { "data-step": 1 },
        s("text", { class: "lbl", x: 0, y: 214 }, "1,850 human commits in 12 months, from 68 people"),
        cells,
        s("text", { class: "sub", x: 0, y: GY + ROWS * P + 34 }, "■ = 10 commits · non-merge commits to master · bots and Copilot agents excluded")),
      s("g", { "data-step": 2 },
        brk(0, xc, "core"),
        s("text", { class: "lbl", x: 0, y: GY - 42 }, s("tspan", { class: "acc" }, "2 maintainers"), " · 1,503 commits · ", s("tspan", { class: "acc" }, "81%")),
        brk(xr0, xr1, ""),
        s("text", { class: "lbl", x: xr1 + 1, y: GY - 42, "text-anchor": "end" }, "66 others · 19%")));
    const el = h("section", { class: "slide ct agents" },
      head("The repository", ["Two maintainers carry ", em("796k lines")]),
      h("div", { class: "ct-body" }, svg,
        h("p", { class: "ct-src" }, "Source: git log origin/master --no-merges --since=2025-12-08, and wc -l over src/**/*.{cpp,h}, at commit 477eea1."))
    );
    const st = steps(el, 3);
    const sync = fn => (...a) => {
      const r = fn(...a), s = Number(el.dataset.step) || 0;
      svg.setAttribute("aria-label", labels[s]);
      return r;
    };
    const ctl = { enter: sync(st.enter), steps: st.steps, onNext: sync(st.onNext), onPrev: sync(st.onPrev) };
    return {
      id: "z3-codebase", group: "agents", el,
      notes: "What: Measured at commit 477eea1 (8 Dec 2026). src/ holds 795,945 lines of C++ in 2,262 .cpp and .h files. In the 12 months to that date, master received 1,850 non-merge commits from 68 human authors; the two most active authors, the core maintainers, wrote 1,503 of them (81%). Bot and Copilot-agent commits (1,299) are excluded. 796k ÷ 2 ≈ 398k is a perspective ratio, not a claim that each person owns half the code.\nWhy: The agents band starts here: a prover this size, kept sound mostly by two people, is why routine review work is worth handing to agents.\nWhen: Press → three times: commits appear, the core block lights up, then the ratio.",
      ...stepped(ctl),
    };
  },
});
