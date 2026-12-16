// Agents: issues opened (up) against issues closed (down) per year; the queue drains and refills.
window.CracktroDeck.slide({
  id: "z3-pain-points",
  css: `
    .z3-iq { display: block; width: 100%; height: 640px; overflow: visible; }
    .z3-iq .bl { stroke: #6e7681; stroke-width: 3; }
    .z3-iq .yr { fill: #c9d1d9; font: 600 26px var(--mono); text-anchor: middle; }
    .z3-iq .ax { fill: #9198a1; font: 500 22px var(--mono); }
    .z3-iq .in { fill: var(--ac); }
    .z3-iq .out { fill: #3d444d; stroke: #8b949e; stroke-width: 2; }
    .z3-iq .v { font: 500 22px var(--mono); text-anchor: middle; }
    .z3-iq .v.i { fill: #f0f6fc; }
    .z3-iq .v.o { fill: #9198a1; }
    .z3-iq .net { fill: #f0f6fc; font: 700 24px var(--mono); text-anchor: middle; }
    .z3-iq .chip { fill: #0d1117; stroke: var(--ac); stroke-width: 2; }
    .z3-iq .big { fill: #f0f6fc; font: 800 80px var(--display); }
    .z3-iq .big.dim { fill: #8b949e; }
    .z3-iq .big.acc { fill: var(--ac); }
    .z3-iq .sub { fill: #9198a1; font: 400 22px var(--mono); }
    .z3-iq .ghost { fill: none; stroke: #8b949e; stroke-width: 2; stroke-dasharray: 10 8; }
    .z3-iq .il { fill: #e3b341; font: 600 20px var(--mono); letter-spacing: .08em; }
    .z3-iq .gt { fill: #c9d1d9; font: 500 24px var(--sans); }
    .z3-iq .grow { transform-box: fill-box; transition: transform .7s cubic-bezier(.2,.7,.2,1) var(--d); }
    .z3-iq .grow.up { transform-origin: 50% 100%; }
    .z3-iq .grow.dn { transform-origin: 50% 0%; }
    .z3-iq .cr-reveal-future .grow { transform: scaleY(0); }
    .ct:is([data-step="2"], [data-step="3"]) .z3-iq .bars { opacity: .55; transition: opacity .5s ease; }
    @media (prefers-reduced-motion: reduce) { .z3-iq .grow, .z3-iq .bars { transition: none; } }
  `,
  build: ({ h, s, head, em, steps, stepped }) => {
    const { aw } = window.CracktroDeck;
    // GitHub issue search on Z3Prover/z3 (is:issue, pull requests excluded), run 8 Dec 2026: created:<year> and closed:<year>.
    const DATA = [[2019, 657, 666], [2020, 1857, 1778], [2021, 532, 595], [2022, 464, 464], [2023, 349, 337], [2024, 243, 217], [2025, 271, 275]];
    const IN = DATA.reduce((s, d) => s + d[1], 0), OUT = DATA.reduce((s, d) => s + d[2], 0), NET = IN - OUT;
    const fmt = n => n.toLocaleString("en-US"), sgn = n => (n > 0 ? "+" : n < 0 ? "−" : "±") + fmt(Math.abs(n));
    const UP = 290, DN = 372, K = 240 / 1857, COL = 162, BW = 96, X0 = 150;
    const cx = i => X0 + i * COL + COL / 2;
    const ins = [], outs = [], yrs = [], nets = [];
    DATA.forEach(([y, o, c], i) => {
      const x = cx(i), ho = o * K, hc = c * K;
      ins.push(
        s("rect", { class: "in grow up", style: `--d:${i * 70}ms`, x: x - BW / 2, y: UP - ho, width: BW, height: ho, rx: 4 }),
        s("text", { class: "v i", x, y: UP - ho - 12 }, fmt(o))
      );
      outs.push(
        s("rect", { class: "out grow dn", style: `--d:${i * 70}ms`, x: x - BW / 2 + 1, y: DN, width: BW - 2, height: hc, rx: 4 }),
        s("text", { class: "v o", x, y: DN + hc + 30 }, fmt(c))
      );
      yrs.push(s("text", { class: "yr", x, y: UP + 32 }, y));
      nets.push(
        s("rect", { class: "chip", x: x - 52, y: UP + 44, width: 104, height: 34, rx: 17 }),
        s("text", { class: "net", x, y: UP + 69 }, sgn(o - c))
      );
    });
    const R = 1290;
    const g = [
      s("g", { "data-step": 0 },
        s("line", { class: "bl", x1: X0, y1: UP, x2: X0 + DATA.length * COL, y2: UP }),
        ...yrs,
        s("text", { class: "ax", x: 0, y: UP - 8 }, "opened ↑"),
        s("g", { class: "bars" }, ...ins),
        s("text", { class: "big", x: R, y: 96 }, fmt(IN)),
        s("text", { class: "sub", x: R + 4, y: 136 }, "issues opened, 2019–2025")
      ),
      s("g", { "data-step": 1 },
        s("line", { class: "bl", x1: X0, y1: DN, x2: X0 + DATA.length * COL, y2: DN }),
        s("text", { class: "ax", x: 0, y: DN + 26 }, "closed ↓"),
        s("g", { class: "bars" }, ...outs),
        s("text", { class: "big dim", x: R, y: 246 }, fmt(OUT)),
        s("text", { class: "sub", x: R + 4, y: 286 }, "closed in the same years")
      ),
      s("g", { "data-step": 2 },
        ...nets,
        s("text", { class: "ax", x: 0, y: UP + 69 }, "net"),
        s("text", { class: "big acc", x: R, y: 396 }, sgn(NET)),
        s("text", { class: "sub", x: R + 4, y: 436 }, "net in seven years, under 1%"),
        s("text", { class: "sub", x: R + 4, y: 464 }, "of inflow: cleared, then refilled")
      ),
      s("g", { "data-step": 3 },
        s("rect", { class: "ghost", x: R - 10, y: 512, width: 370, height: 128, rx: 14 }),
        s("text", { class: "il", x: R + 10, y: 546 }, "NOT MEASURED · NEVER FILED"),
        s("text", { class: "gt", x: R + 10, y: 580 }, "Sanitizer logs, binding drift,"),
        s("text", { class: "gt", x: R + 10, y: 612 }, "proofs for each change")
      ),
    ];
    const labels = [
      `Mirrored bar chart, step 1 of 4: issues opened on Z3Prover/z3 per year, 2019 to 2025, drawn upward; ${fmt(IN)} in total, peaking at 1,857 in 2020 and about 250 to 650 in other years.`,
      `Step 2 of 4: issues closed per year drawn downward from a second baseline; ${fmt(OUT)} in total, close to the opened bar in every year.`,
      `Step 3 of 4: the net per year, opened minus closed, ranges from minus 63 to plus 79; over seven years the net is plus ${NET}. The queue is emptied every year and refills just as fast.`,
      "Step 4 of 4: an outlined box, not measured, lists work that never enters the issue queue: sanitizer logs, binding drift and proofs for each change.",
    ];
    const svg = aw.svg({ cls: "z3-iq", viewBox: "0 0 1640 640", label: labels[0] }, ...g);
    const el = h("section", { class: "slide ct agents" },
      head("The chores", ["The issue queue refills ", em("as fast as it drains")]),
      h("div", { class: "ct-body" }, svg,
        h("p", { class: "ct-src" }, "Source: GitHub issue search on Z3Prover/z3, is:issue created:<year> and closed:<year>, run 8 Dec 2026. Pull requests excluded; 24 of the issues were filed by bots."))
    );
    const st = steps(el, 3);
    const sync = fn => (...a) => {
      const r = fn(...a), s = Number(el.dataset.step) || 0;
      svg.setAttribute("aria-label", labels[s]);
      return r;
    };
    const ctl = { enter: sync(st.enter), steps: st.steps, onNext: sync(st.onNext), onPrev: sync(st.onPrev) };
    return {
      id: "z3-pain-points", group: "agents", el,
      notes: `What: Measured with GitHub issue search on Z3Prover/z3 (is:issue, so pull requests are excluded), run 8 Dec 2026. From 2019 to 2025, ${fmt(IN)} issues were opened and ${fmt(OUT)} closed; the yearly net never exceeds 79 either way and totals +${NET}. Only 26 issues filed before 2026 are still open. 2020's 1,857 is a spike of external bug reports. Closed counts are issues closed in that year, whenever they were opened. 24 issues in the window were filed by bots. The outlined box at the end is not measured: it names work that is never filed as an issue.\nWhy: The maintainers keep up, but only by spending the year on the queue; the unfiled chores (reading sanitizer and analyzer output, keeping bindings aligned, proving changes) wait. That is the work the next slide hands to agents.\nWhen: Press → three times: opened bars, closed bars, the net, then the unfiled work.`,
      ...stepped(ctl),
    };
  },
});
