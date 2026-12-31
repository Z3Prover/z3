// Product: Solver stops at any model; Optimize climbs to the best one and Z3 proves nothing scores higher.
(() => {
  // Plot geometry: one unit of x or y is S pixels; (0, 0) sits at (OX, OY).
  const S = 46, OX = 96, OY = 540;
  const X = u => +(OX + S * u).toFixed(1), Y = v => +(OY - S * v).toFixed(1);
  const pt = (u, v) => `${X(u)} ${Y(v)}`;
  // 3x + 2y = 30 moves the c = 0 level line by c/13 · (3, 2) units; SVG y points down.
  const SWEEP = `translate(${(S * 90 / 13).toFixed(1)}px, ${(-S * 60 / 13).toFixed(1)}px)`;
  // The level line is longer than the plot so it still spans it after the sweep; #bsClip trims it, which overflow.mjs cannot see.
  const on = [1, 2, 3].flatMap(k => [k, 2, 3].filter(s => s >= k).map(s => `.ct.bs[data-step="${s}"] [data-at="${k}"]`));
  const only = [0, 1, 2, 3].map(s => `.ct.bs[data-step="${s}"] [data-only="${s}"]`);
  window.CracktroDeck.slide({
    id: "z3-beyond-sat",
    css: `
      .bs .ct-body { grid-template-columns: 700px 1fr; gap: 40px; align-items: stretch; }
      .bs-left { display: grid; grid-template-rows: auto 1fr; gap: 26px; align-content: start; }
      .bs .ct-code { font-size: 23px; line-height: 1.55; padding: 22px 26px; }
      .bs .ct-code span { display: block; }
      .bs [data-at] { opacity: 0; transition: opacity .45s ease; }
      .bs [data-only] { opacity: 0; transition: opacity .35s ease; }
      ${on.join(", ")} { opacity: 1; }
      ${only.join(", ")} { opacity: 1; }
      .bs-say { display: grid; }
      .bs-say > p { grid-area: 1 / 1; margin: 0; padding: 20px 26px; border-left: 4px solid var(--ac); border-radius: 0 16px 16px 0; background: #151b23e0;
        font-size: 30px; line-height: 1.35; color: #e6edf3; align-self: start; }
      .bs-say .ct-lbl { display: block; margin-bottom: 6px; font: 500 20px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: var(--ac); }
      .bs-plot { display: block; width: 100%; height: 100%; max-height: 560px; overflow: visible; }
      .bs-plot .ax { stroke: #8b949e; stroke-width: 2.5; fill: none; }
      .bs-plot .tick { fill: #9198a1; font: 400 22px var(--mono); }
      .bs-plot .axl { fill: #c9d1d9; font: 500 26px var(--mono); }
      .bs-plot .feas { fill: var(--ac); fill-opacity: .13; stroke: var(--ac); stroke-width: 2.5; }
      .bs-plot .feas-l { fill: var(--ac); font: 500 24px var(--mono); }
      .bs-plot .lat { fill: #6e7681; }
      .bs-plot .lbl { font: 500 23px var(--mono); paint-order: stroke; stroke: #0d1117; stroke-width: 7px; stroke-linejoin: round; }
      .bs-plot .any { fill: #e6edf3; stroke: #0d1117; stroke-width: 3; }
      .bs-plot .any-l { fill: #e6edf3; }
      .bs-plot .best { fill: var(--ac); stroke: #0d1117; stroke-width: 3; }
      .bs-plot .best-l { fill: var(--ac); }
      .bs-plot .ring { fill: none; stroke: var(--ac); stroke-width: 3; }
      .bs-plot .grad { stroke: #e3b341; stroke-width: 3; fill: none; }
      .bs-plot .grad-l { fill: #e3b341; }
      .bs-plot .level { stroke: var(--ac); stroke-width: 3.5; stroke-dasharray: 12 8; fill: none; }
      .bs-plot .sweep { transform: none; transition: transform 1.6s cubic-bezier(.45, 0, .2, 1); }
      .ct.bs[data-step="2"] .bs-plot .sweep, .ct.bs[data-step="3"] .bs-plot .sweep { transform: ${SWEEP}; }
      .bs-plot .beyond { fill: url(#bsHatch); }
      .bs-plot .hatch { stroke: #8b949e; stroke-width: 2; stroke-opacity: .5; }
      .bs-plot .no-l { fill: #e6edf3; }
      @media (prefers-reduced-motion: reduce) { .bs-plot .sweep, .bs [data-at], .bs [data-only] { transition: none; } }
    `,
    build: ({ h, head, em, steps, stepped }) => {
      const { aw, s } = window.CracktroDeck;
      const lattice = [];
      for (let u = 0; u <= 10; u++) for (let v = 0; v + u <= 10; v++) lattice.push(s("circle", { class: "lat", cx: X(u), cy: Y(v), r: "3.5" }));
      const plot = aw.svg({ cls: "bs-plot", viewBox: "0 0 860 630", label: "Integer points with x + y ≤ 10, x, y ≥ 0 form a triangle. Solver returns (0, 0), where 3x + 2y = 0. The level line of 3x + 2y sweeps to the corner (10, 0), where Optimize finds 3x + 2y = 30. Asking for 3x + 2y > 30 is unsat." },
        s("defs", {},
          aw.arrow("bsAx", "#8b949e"), aw.arrow("bsGr", "#e3b341"),
          s("clipPath", { id: "bsClip" }, s("rect", { x: X(-0.8), y: Y(11.2), width: S * 13, height: S * 12.4 })),
          s("pattern", { id: "bsHatch", width: "14", height: "14", patternUnits: "userSpaceOnUse", patternTransform: "rotate(45)" },
            s("line", { class: "hatch", x1: "0", y1: "0", x2: "0", y2: "14" }))
        ),
        s("polygon", { class: "feas", points: `${pt(0, 0)} ${pt(10, 0)} ${pt(0, 10)}` }),
        ...lattice,
        s("path", { class: "ax", d: `M${pt(0, 0)} H${X(11.6)}`, "marker-end": "url(#bsAx)" }),
        s("path", { class: "ax", d: `M${pt(0, 0)} V${Y(11)}`, "marker-end": "url(#bsAx)" }),
        s("text", { class: "axl", x: X(11.8), y: Y(0) + 40, "text-anchor": "middle" }, "x"),
        s("text", { class: "axl", x: X(0) - 8, y: Y(11.3), "text-anchor": "middle" }, "y"),
        ...[5, 10].flatMap(n => [
          s("text", { class: "tick", x: X(n), y: Y(0) + 40, "text-anchor": "middle" }, String(n)),
          s("text", { class: "tick", x: X(0) - 16, y: Y(n) + 8, "text-anchor": "end" }, String(n))
        ]),
        s("text", { class: "tick", x: X(0) - 16, y: Y(0) + 40, "text-anchor": "end" }, "0"),
        s("text", { class: "feas-l", transform: `translate(${X(4.3)} ${Y(4.3)}) rotate(45)`, "text-anchor": "middle" }, "x + y ≤ 10"),
        s("g", { "data-at": "3", "clip-path": "url(#bsClip)" },
          s("polygon", { class: "beyond", points: `${pt(3, 10.5)} ${pt(12.2, 10.5)} ${pt(12.2, -0.8)} ${pt(10.53, -0.8)}` })),
        s("g", { "data-at": "3" },
          s("text", { class: "lbl no-l", x: X(9.4), y: Y(7.6), "text-anchor": "middle" }, "3x + 2y > 30"),
          s("text", { class: "lbl no-l", x: X(9.4), y: Y(7.6) + 32, "text-anchor": "middle" }, "unsat: no point here")),
        s("g", { "data-at": "1", "clip-path": "url(#bsClip)", "data-cracktro-overflow": "ignore" },
          s("g", { class: "sweep" }, s("line", { class: "level", x1: X(-4), y1: Y(6), x2: X(4), y2: Y(-6) }))),
        s("g", { "data-only": "1" },
          s("path", { class: "grad", d: `M${pt(0.25, 0.17)} L${pt(3.3, 2.2)}`, "marker-end": "url(#bsGr)" }),
          s("text", { class: "lbl grad-l", x: X(3.6), y: Y(2.5) }, "3x + 2y grows this way"),
          s("text", { class: "lbl any-l", x: X(-0.6), y: Y(0) + 80 }, "level line 3x + 2y = 0")),
        s("g", { "data-only": "0" },
          s("text", { class: "lbl any-l", x: X(0.35), y: Y(0.7) }, "Solver: (0, 0) · 3x + 2y = 0")),
        s("circle", { class: "any", cx: X(0), cy: Y(0), r: "11" }),
        s("g", { "data-at": "2" },
          s("circle", { class: "ring", cx: X(10), cy: Y(0), r: "22" }),
          s("circle", { class: "best", cx: X(10), cy: Y(0), r: "12" }),
          s("text", { class: "lbl best-l", x: X(10.4), y: Y(3.1) }, "Optimize"),
          s("text", { class: "lbl best-l", x: X(10.4), y: Y(3.1) + 30 }, "x = 10, y = 0"),
          s("text", { class: "lbl best-l", x: X(10.4), y: Y(3.1) + 60 }, "3x + 2y = 30"))
      );
      const line = (k, ...parts) => h("span", k ? { "data-at": String(k) } : {}, ...parts);
      const b = t => h("b", {}, t), i = t => h("i", {}, t);
      const code = h("pre", { class: "ct-code" },
        line(0, "F = [x + y <= 10, x >= 0, y >= 0]"),
        line(0, "s = Solver(); s.add(F)"),
        line(0, "s.check()   ", i("# "), b("sat: x = 0, y = 0")),
        line(1, "o = Optimize(); o.add(F)"),
        line(1, "o.maximize(3*x + 2*y)"),
        line(2, "o.check()   ", i("# "), b("sat: x = 10, y = 0")),
        line(3, "s.add(3*x + 2*y > 30)"),
        line(3, "s.check()   ", i("# "), b("unsat"))
      );
      const say = (n, lbl, ...t) => h("p", { "data-only": String(n) }, h("span", { class: "ct-lbl" }, lbl), ...t);
      const el = h("section", { class: "slide ct product bs" },
        head("Beyond yes or no", ["Optimize climbs from any answer ", em("to the best one")]),
        h("div", { class: "ct-body" },
          h("div", { class: "bs-left" },
            code,
            h("div", { class: "bs-say", "aria-live": "polite" },
              say(0, "Any answer", "Solver stops at the first model: (0, 0), worth 0."),
              say(1, "Predict", "Which point in the triangle makes 3x + 2y largest?"),
              say(2, "Best answer", "Optimize lands on the corner (10, 0), worth 30."),
              say(3, "Proof", "Asking for more than 30 is unsat: nothing beats it.")
            )
          ),
          plot
        )
      );
      const st = steps(el, 3);
      return {
        id: "z3-beyond-sat", group: "product", el,
        notes: "What: The same constraints, x + y ≤ 10 over non-negative integers, asked two ways with the z3-solver Python package (verified with 5.4.1). Solver returns the first model it finds, (0, 0), worth 0 under 3x + 2y; Optimize maximizes 3x + 2y and returns (10, 0), worth 30; adding 3x + 2y > 30 to the solver is unsat, so 30 is the optimum. The sweeping dashed level line is a geometric picture of the objective, not a trace of Z3's internal search.\nWhy: sat or unsat with a witness is only the start: schedulers and planners need the best witness, and Optimize (minimize, maximize, soft constraints) provides it. Z3 also lets users script how it solves with tactics, which a later workflow migrates to simplifiers.\nWhen: Ask the audience to guess at the Predict step before pressing →; closes the product band.",
        ...stepped(st),
      };
    },
  });
})();
