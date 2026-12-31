// Interlude: role reversal. Z3 stamps verdicts for the tools that ask it; then the tiles flip into agent jobs and the checks point back at Z3.
(() => {
  // Steps: 0 tools ask, Z3 sends verdicts out; 1 who checks Z3? (predict); 2 Peak: tiles flip to the four agent jobs, checks fly in; 3 release: first job up.
  const N = 4;
  // Tool families as named on #z3-everywhere; agent jobs and counts from the agentic workflows in .github/workflows (#agent-inventory).
  const TILES = [
    { tool: ["Program", "verifiers"], job: ["Code", "quality"], n: 4 },
    { tool: ["Symbolic", "execution"], job: ["Bug", "hunting"], n: 5 },
    { tool: ["Test", "generators"], job: ["Proof", "checks"], n: 5 },
    { tool: ["Type", "checkers"], job: ["Community", ""], n: 4 },
  ];
  const V = 770, C = V / 2, R = 112, TW = 250, TH = 150, M = 26;
  const POS = [[M, M], [V - M - TW, M], [M, V - M - TH], [V - M - TW, V - M - TH]];
  const at = k => `.ins[data-step="${k}"]`;
  const from = k => `:is(${Array.from({ length: N - k }, (_, i) => at(k + i)).join(", ")})`;
  window.CracktroDeck.slide({
    id: "inspire",
    css: `
      .ins .cn-vis { background: #161b22; }
      .ins-svg { display: block; width: 100%; height: 100%; }
      .ins-svg .wire { stroke: #6e7681; stroke-width: 3; stroke-dasharray: 2 9; stroke-linecap: round; transition: stroke .5s; }
      .ins-svg .chev path { fill: none; stroke: #8b949e; stroke-width: 4; stroke-linecap: round; stroke-linejoin: round; transition: stroke .5s; }
      .ins-svg .chev { transform: rotate(var(--a)); transition: transform .6s cubic-bezier(.3,1.4,.4,1) calc(var(--i) * .15s + .3s); }
      .ins-svg .card { fill: #0d1117; stroke: #3d444d; stroke-width: 2; transition: stroke .5s, fill .5s; }
      .ins-svg .k { fill: #8b949e; font: 500 17px var(--mono); letter-spacing: .1em; }
      .ins-svg .nm { fill: #f0f6fc; font: 700 32px var(--display); }
      .ins-svg .face { transform-box: fill-box; transform-origin: center; transition: transform .3s ease-in calc(var(--i) * .15s), opacity .5s; }
      .ins-svg .face.b { transform: scaleX(0); }
      .ins-svg .node { fill: #0d1117; stroke: #4493f8; stroke-width: 4; transition: stroke .5s, stroke-dasharray .5s; }
      .ins-svg .z3 { fill: #f0f6fc; font: 800 84px var(--display); }
      .ins-svg .sub { font: 500 20px var(--mono); letter-spacing: .06em; opacity: 0; transition: opacity .4s; }
      .ins-svg .sub.s0 { fill: #4493f8; } .ins-svg .sub.s1 { fill: #8b949e; } .ins-svg .sub.s2 { fill: #3fb950; }
      .ins-svg .badge { opacity: 0; transition: opacity .4s; }
      .ins-svg .badge circle { stroke-width: 3; fill: #0d1117; }
      .ins-svg .badge.q circle { stroke: #8b949e; } .ins-svg .badge.q text { fill: #f0f6fc; font: 800 34px var(--display); }
      .ins-svg .badge.ok circle { stroke: #3fb950; fill: #3fb950; }
      .ins-svg .tok { opacity: 0; transition: opacity .3s; }
      .ins-svg .tok.v rect { fill: #0d1117; stroke: #4493f8; stroke-width: 2.5; }
      .ins-svg .tok.v text { fill: #4493f8; font: 600 19px var(--mono); }
      .ins-svg .tok.c circle { fill: #3fb950; }
      .ins-svg .src { fill: #8b949e; font: 400 17px var(--mono); opacity: 0; transition: opacity .4s; }
      .ins .ins-ans { display: grid; margin-top: 44px; }
      .ins .ins-ans > h2 { grid-area: 1 / 1; margin: 0; transition: opacity .45s, transform .45s cubic-bezier(.3,1.4,.4,1); }
      .ins .ins-q { color: #8b949e; font-size: 100px; line-height: 1.02; }
      .ins .ins-q, .ins .ins-ans > .cn-go { opacity: 0; transform: translateY(18px); }
      .ins .ins-next { margin: 40px 0 0; font: 500 34px/1.3 var(--sans); color: #8b949e; opacity: 0; transition: opacity .45s; }
      .ins .ins-next b { color: #3fb950; font-weight: 600; }
      ${at(1)} .ins-q, ${from(2)} .ins-ans > .cn-go { opacity: 1; transform: none; }
      ${at(3)} .ins-next { opacity: 1; }
      ${at(0)} .tok.v, ${from(2)} .tok.c { opacity: 1; }
      ${at(0)} .sub.s0, ${at(1)} .sub.s1, ${from(2)} .sub.s2, ${at(1)} .badge.q, ${from(2)} .badge.ok, ${from(2)} .src { opacity: 1; }
      ${at(1)} .node { stroke: #8b949e; stroke-dasharray: 12 9; }
      ${at(1)} .face.a, ${at(1)} .wire, ${at(1)} .chev { opacity: .35; }
      ${from(2)} .node { stroke: #3fb950; }
      ${from(2)} .wire { stroke: #3fb950; }
      ${from(2)} .chev path { stroke: #3fb950; }
      ${from(2)} .chev { transform: rotate(calc(var(--a) + 180deg)); }
      ${from(2)} .face.a { transform: scaleX(0); }
      ${from(2)} .face.b { transform: scaleX(1); transition-delay: calc(var(--i) * .15s + .3s); transition-timing-function: cubic-bezier(.3,1.5,.4,1); }
      ${from(2)} .face.b .card { stroke: #3fb950; }
      ${at(3)} .tile:not(.first) .face.b { opacity: .4; }
      ${at(3)} .tile:not(.first) .tok.c, ${at(3)} .tile:not(.first) .wire, ${at(3)} .tile:not(.first) .chev { opacity: .4; }
      ${at(3)} .tile.first .face.b .card { stroke-width: 5; }
      body.light .ins .cn-vis { background: #f6f8fa; }
      body.light .ins-svg .card, body.light .ins-svg .node, body.light .ins-svg .badge circle, body.light .ins-svg .tok.v rect { fill: #ffffff; }
      body.light .ins-svg .card { stroke: #d0d7de; }
      body.light .ins-svg .wire { stroke: #8c959f; }
      body.light .ins-svg .chev path { stroke: #6e7781; }
      body.light .ins-svg :is(.k, .sub.s1, .src) { fill: #59636e; }
      body.light .ins-svg :is(.nm, .z3, .badge.q text) { fill: #1f2328; }
      body.light .ins-svg .node, body.light .ins-svg .tok.v rect { stroke: #0550ae; }
      body.light .ins-svg :is(.sub.s0, .tok.v text) { fill: #0550ae; }
      body.light .ins-svg .sub.s2 { fill: #116329; }
      body.light .ins-svg .badge.q circle { stroke: #59636e; }
      body.light .ins-svg .badge.ok circle, body.light .ins-svg .tok.c circle { fill: #1a7f37; stroke: #1a7f37; }
      body.light ${at(1)} .ins-svg .node { stroke: #59636e; }
      body.light ${from(2)} .ins-svg :is(.node, .face.b .card) { stroke: #1a7f37; }
      body.light ${from(2)} .ins-svg .wire, body.light ${from(2)} .ins-svg .chev path { stroke: #1a7f37; }
      body.light .ins .ins-q, body.light .ins .ins-next { color: #59636e; }
      body.light .ins .ins-next b { color: #116329; }
      @media (prefers-reduced-motion: reduce) { .ins-svg *, .ins .ins-ans > h2, .ins .ins-next { transition: none !important; } }
    `,
    build: ({ h, s }) => {
      const { aw } = window.CracktroDeck;
      const two = (cls, x, y, [a, b], dy) => [
        s("text", { class: cls, x, y }, a),
        b ? s("text", { class: cls, x, y: y + dy }, b) : null,
      ];
      const wires = TILES.map((_, i) => {
        const [x, y] = POS[i];
        // Wire from the tile's inner corner to the edge of the Z3 disc.
        const sx = i % 2 ? x : x + TW, sy = i < 2 ? y + TH : y;
        const dx = C - sx, dy = C - sy, len = Math.hypot(dx, dy), ux = dx / len, uy = dy / len;
        const ex = C - ux * (R + 10), ey = C - uy * (R + 10);
        const mx = (sx + ex) / 2, my = (sy + ey) / 2;
        // The chevron points outward (Z3 → tool) at first and turns inward (agent → Z3) at the Peak.
        const ang = Math.atan2(-uy, -ux) * 180 / Math.PI;
        return { i, sx, sy, ex, ey, mx, my, ang };
      });
      const tile = (t, i) => {
        const [x, y] = POS[i], w = wires[i];
        const face = (cls, kick, lines) => s("g", { class: `face ${cls}` },
          s("rect", { class: "card", x, y, width: TW, height: TH, rx: 22 }),
          s("text", { class: "k", x: x + 24, y: y + 40 }, kick),
          two("nm", x + 24, y + 84, lines, 38));
        return s("g", { class: `tile${i === 0 ? " first" : ""}`, style: `--i:${i}` },
          s("line", { class: "wire", x1: w.sx, y1: w.sy, x2: w.ex, y2: w.ey }),
          s("g", { transform: `translate(${w.mx.toFixed(1)} ${w.my.toFixed(1)})` },
            s("g", { class: "chev", style: `--a:${w.ang.toFixed(1)}deg` },
              s("path", { d: "M-8 -12 L6 0 L-8 12" }))),
          face("a", "ASKS Z3", t.tool), face("b", `${t.n} AGENTS`, t.job),
          s("g", { class: "tok v" },
            s("rect", { x: -38, y: -18, width: 76, height: 36, rx: 18 }),
            s("text", { "text-anchor": "middle", y: 7 }, i % 2 ? "sat" : "unsat")),
          s("g", { class: "tok c" },
            s("circle", { r: 21 }), aw.icon("check", 0, 0, 26, "#ffffff")));
      };
      const label = "Concept: four tool families (program verifiers, symbolic execution, test generators, type checkers) ask Z3 and receive sat or unsat verdicts. " +
        "Then the four tiles flip into the four agent jobs (code quality 4, bug hunting 5, proof checks 5, community 4: the 18 agentic workflows) and the checks now point at Z3 itself.";
      const svg = aw.svg({ cls: "ins-svg", viewBox: `0 0 ${V} ${V}`, label },
        TILES.map(tile),
        s("circle", { class: "node", cx: C, cy: C, r: R }),
        s("text", { class: "z3", x: C, y: C + 22, "text-anchor": "middle" }, "Z3"),
        s("text", { class: "sub s0", x: C, y: C + 62, "text-anchor": "middle" }, "CHECKS"),
        s("text", { class: "sub s1", x: C, y: C + 62, "text-anchor": "middle" }, "AND Z3?"),
        s("text", { class: "sub s2", x: C, y: C + 62, "text-anchor": "middle" }, "CHECKED"),
        s("g", { class: "badge q" },
          s("circle", { cx: C + 80, cy: C - 80, r: 28 }),
          s("text", { x: C + 80, y: C - 68, "text-anchor": "middle" }, "?")),
        s("g", { class: "badge ok" },
          s("circle", { cx: C + 80, cy: C - 80, r: 28 }),
          aw.icon("check", C + 80, C - 80, 34, "#ffffff")),
        s("text", { class: "src", x: C, y: V - 84, "text-anchor": "middle" }, "18 agentic workflows"),
        s("text", { class: "src", x: C, y: V - 60, "text-anchor": "middle" }, "in .github/workflows"));
      const box = h("div", {});
      box.append(svg);
      const toks = [...svg.querySelectorAll(".tile")].map(g => ({ v: g.querySelector(".tok.v"), c: g.querySelector(".tok.c") }));
      let step = 0, last = -1e9;
      const place = u => wires.forEach((w, i) => {
        const p = (u + i * .25) % 1;
        // Verdicts travel out from Z3 to the tools; checks travel in from the agents to Z3.
        const out = (w.ex + (w.sx - w.ex) * p).toFixed(1) + " " + (w.ey + (w.sy - w.ey) * p).toFixed(1);
        const inn = (w.sx + (w.ex - w.sx) * p).toFixed(1) + " " + (w.sy + (w.ey - w.sy) * p).toFixed(1);
        toks[i].v.setAttribute("transform", `translate(${out})`);
        toks[i].c.setAttribute("transform", `translate(${inn})`);
      });
      place(.5);
      const visual = {
        el: box,
        reset() { last = -1e9; place(.5); },
        tick(t) {
          if (window.CracktroDeck.reducedMotion() || t - last < 30) return;
          last = t;
          place((t % 2400) / 2400);
        },
      };
      const slide = aw.concept({
        id: "inspire",
        group: "inspire",
        cls: "ins",
        notes: "What: The turning point of the talk. First, tools that need sound answers (verifiers, symbolic executors, test generators, type checkers) send questions to Z3 and get verdicts back. Press → for the question: who checks Z3? Press again: the same tiles flip into the four agent jobs, 18 workflows in all, and the checks now point at Z3. Last press: the first job, code quality, is up next.\nWhy: It frames every workflow that follows as a checker for the checker rather than a code generator.\nWhen: Pause on the question before the flip; let the audience answer it. The motion is a metaphor; the counts are the agentic workflows in .github/workflows.",
        kicker: "Interlude",
        problem: "Z3 checks everyone's reasoning.",
        answer: ["Now agents check Z3."],
        visual,
        enter(dir) { set(dir < 0 ? N - 1 : 0); },
        onNext() { if (step >= N - 1) return false; set(step + 1); return true; },
        onPrev() { if (step <= 0) return false; set(step - 1); return true; },
        steps() { return [step + 1, N]; },
        still() { set(N - 1); place(.5); },
      });
      const copy = slide.el.querySelector(".cn-copy");
      const go = copy.querySelector(".cn-go");
      const ans = h("div", { class: "ins-ans" }, h("h2", { class: "ins-q" }, "Who checks Z3?"));
      copy.insertBefore(ans, go);
      ans.append(go);
      copy.append(h("p", { class: "ins-next" }, "First job up: ", h("b", {}, "code quality"), "."));
      function set(k) {
        step = k;
        slide.el.dataset.step = String(k);
      }
      set(0);
      return slide;
    },
  });
})();
