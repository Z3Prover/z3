// Talk content for the cracktro runtime (runtime.js): shared styles, band themes, skins, sound, typography and the slide
// kit. Each slide lives in its own deck/<id>.js file, loaded by index.html before this one in slide order.
// Written once by the cracktro skill's scaffold.mjs, then yours: rerunning the scaffold refreshes runtime.js and the
// fonts only. This starter is a cracktro about cracktro: it teaches the controls and the skill, then gets replaced.
// Keep the slide list (Id, Summary, Keywords, Captions) in step with every slide added, moved or reworded.
(() => {
  const TITLE = "z3";
  const W = 1920,
    H = 1080;

  // ---------- styles ----------
  // Prefix: ct- (starter). Families come from TYPE as var(--sans), var(--display) and var(--mono); never hard-code one.
  // Band accents read optional skin tokens (--skin-ac, --skin-ac2, --skin-ac3) so a single-hue skin can recolour every band.
  const css = `
    .ct { --ac: var(--skin-ac, #79c0ff); --ac2: var(--skin-ac2, #4493f8); color: #e6edf3; font: 400 32px/1.4 var(--sans); box-sizing: border-box;
      padding: 104px 140px 150px; display: grid; grid-template-rows: auto 1fr; gap: 44px; }
    .ct *, .ct *::before, .ct *::after { box-sizing: border-box; }
    .ct.nav { --ac: var(--skin-ac, #79c0ff); --ac2: var(--skin-ac2, #4493f8); }
    .ct.show { --ac: var(--skin-ac, #e3b341); --ac2: var(--skin-ac2, #d29922); }
    .ct.build { --ac: var(--skin-ac, #d2a8ff); --ac2: var(--skin-ac2, #ab7df8); }
    .ct.features { --ac: var(--skin-ac, #5fed83); --ac2: var(--skin-ac2, #0fbf3e); }
    .ct.home { --ac: var(--skin-ac, #5fed83); --ac2: var(--skin-ac2, #0fbf3e); }
    .ct.product { --ac: var(--skin-ac, #79c0ff); --ac2: var(--skin-ac2, #4493f8); }
    .ct.agents { --ac: var(--skin-ac, #5fed83); --ac2: var(--skin-ac2, #0fbf3e); }
    .ct.quality { --ac: var(--skin-ac, #d2a8ff); --ac2: var(--skin-ac2, #ab7df8); }
    .ct.bugs { --ac: var(--skin-ac, #e3b341); --ac2: var(--skin-ac2, #d29922); }
    .ct.finale { --ac: var(--skin-ac, #5fed83); --ac2: var(--skin-ac2, #0fbf3e); }
    .ct-list { margin: 0; padding-left: 1.1em; display: grid; gap: 10px; color: #c9d1d9; font-size: 27px; }
    .ct-list li::marker { color: var(--ac); }
    .ct.proof { --ac: var(--skin-ac, #56d4dd); --ac2: var(--skin-ac2, #39c5cf); }
    .ct.community { --ac: var(--skin-ac, #ffa657); --ac2: var(--skin-ac2, #db6d28); }
    .ct-tag { display: inline-block; padding: 4px 14px; border-radius: 999px; border: 1px solid var(--ac); color: var(--ac); font: 500 20px/1.3 var(--mono); letter-spacing: .04em; }
    .ct-illus { font: 500 19px/1.3 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: #e3b341; }
    .ct-grid3 { display: grid; grid-template-columns: repeat(3, 1fr); gap: 28px; align-items: stretch; }
    .ct-grid4 { display: grid; grid-template-columns: repeat(4, 1fr); gap: 24px; align-items: stretch; }
    .ct-wf { display: grid; gap: 6px; padding: 18px 22px; border-radius: 16px; background: #151b23e0; border: 1px solid #30363d; }
    .ct-wf b { font: 600 25px/1.2 var(--mono); color: #f0f6fc; }
    .ct-wf span { font: 400 21px/1.3 var(--mono); color: #9198a1; }
    .ct-src { font: 400 21px/1.4 var(--mono); color: #8b949e; }
    .z3-flow { display: block; width: 100%; height: 360px; overflow: visible; }
    .z3-flow .z3-wire { fill: none; stroke: #8b949e; stroke-width: 3; stroke-dasharray: 8 7; }
    .slide.active .z3-flow .z3-wire { animation: z3-dash 1.2s linear infinite; }
    .z3-flow .z3-l { fill: #f0f6fc; font: 600 26px var(--sans); }
    .z3-flow .z3-s { fill: #9198a1; font: 400 16px var(--mono); }
    .z3-flow .fm-out > rect:not(.fm-halo) { fill: #0d1117; }
    .z3-flow .z3-k { fill: var(--ac); font: 500 17px var(--mono); letter-spacing: 1.5px; }
    .z3-flow .z3-gate { fill: none; stroke: var(--ac); stroke-width: 2; stroke-dasharray: 4 6; }
    @keyframes z3-dash { to { stroke-dashoffset: -30; } }
    @media (prefers-reduced-motion: reduce) { .slide.active .z3-flow .z3-wire { animation: none; } }
    .ct-h { display: grid; gap: 18px; align-content: start; }
    .ct-h .kicker { color: #9198a1; }
    .ct h2 { margin: 0; font: 700 84px/1.04 var(--display); font-variation-settings: "wght" 700, "wdth" var(--wdth); color: #f0f6fc; }
    .ct h2 em, .ct-acc { font-style: normal; color: var(--ac); }
    .ct-lede { margin: 0; max-width: 1380px; font-size: 34px; color: #c9d1d9; }
    .ct-body { display: grid; gap: 28px; align-content: start; min-height: 0; }
    .ct-cols { display: grid; grid-template-columns: 1fr 1fr; gap: 32px; align-items: start; }
    .ct-cols.wide { grid-template-columns: 1.25fr 1fr; }
    .ct-card { background: #151b23e0; border: 1px solid #30363d; border-radius: 22px; padding: 28px 34px; display: grid; gap: 14px; align-content: start; }
    .ct-card h3 { margin: 0; font: 700 34px/1.2 var(--display); font-variation-settings: "wght" 700, "wdth" var(--wdth); color: #f0f6fc; }
    .ct-card p { margin: 0; color: #c9d1d9; font-size: 28px; line-height: 1.4; }
    .ct-card .ct-lbl { font: 500 20px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: var(--ac); }
    .ct-row { display: grid; grid-template-columns: 330px 1fr; gap: 24px; align-items: center; padding: 12px 0; border-top: 1px solid #30363d; font-size: 28px; color: #c9d1d9; }
    .ct-row:first-of-type { border-top: 0; }
    .ct-keys { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
    .ct kbd { display: inline-block; min-width: 1.6em; padding: 3px 12px 2px; border: 1px solid #3d444d; border-bottom-width: 4px; border-radius: 10px;
      background: #0d1117; color: #f0f6fc; font: 500 24px/1.3 var(--mono); text-align: center; }
    .ct code, .ct-code { font-family: var(--mono); color: var(--ac); }
    .ct-code { margin: 0; padding: 24px 28px; border-radius: 18px; background: #0d1117e8; border: 1px solid #30363d; color: #c9d1d9;
      font-size: 24px; line-height: 1.5; white-space: pre; overflow: hidden; }
    .ct-code b { color: var(--ac); font-weight: 500; }
    .ct-code i { color: #8b949e; font-style: normal; }
    .ct-note { margin: 0; font: 400 26px/1.4 var(--sans); color: #9198a1; }
    .ct-note b { color: #e6edf3; font-weight: 600; }
    /* SVG diagram parts must stay aligned while the surrounding items lift. */
    .ct svg .cr-reveal-item { outline: none; transform: none; }

    /* title and finale */
    .ct-title { display: grid; grid-template-rows: auto; place-content: center; justify-items: center; text-align: center; gap: 28px; padding: 0 120px 120px; overflow: hidden; }
    .ct-title h1 { position: relative; max-width: 1600px; margin: 0; font: 800 124px/1.08 var(--display); color: #f0f6fc; --lg: var(--skin-ac, #5fed83); }
    .ct-title .kicker { position: relative; color: var(--skin-ac3, #8cf2a6); }
    .ct-title p { position: relative; margin: 0; max-width: 1300px; font-size: 34px; color: #c9d1d9; }

    /* stacked tiers (Prompt the skill) */
    .ct-tiers { display: grid; gap: 18px; }
    .ct-tier { display: grid; grid-template-columns: 300px 1fr; gap: 28px; align-items: center; padding: 22px 30px; border-radius: 20px; background: #151b23e0; border: 1px solid #30363d; }
    .ct-tier .ct-lbl { font: 500 21px/1.3 var(--mono); letter-spacing: .08em; text-transform: uppercase; color: var(--ac); }
    .ct-tier b { display: block; font: 700 32px/1.2 var(--display); font-variation-settings: "wght" 700, "wdth" var(--wdth); color: #f0f6fc; margin-top: 6px; letter-spacing: 0; text-transform: none; }
    .ct-chips { display: flex; flex-wrap: wrap; gap: 10px; }
    .ct-chips span { padding: 6px 14px; border-radius: 999px; border: 1px solid #3d444d; background: #0d1117; font: 400 22px/1.3 var(--mono); color: #c9d1d9; }
    .ct-chips span b { display: inline; font: inherit; color: var(--ac); margin: 0; }

    /* live status rows (Kiosk, captions and voice; Design a theme) */
    .ct-live { display: grid; grid-template-columns: 250px 1fr; gap: 10px 22px; font-size: 26px; }
    .ct-live dt { font: 500 21px/1.6 var(--mono); color: #8b949e; text-transform: uppercase; letter-spacing: .06em; }
    .ct-live dd { margin: 0; color: #e6edf3; }
    .ct-steps { display: grid; gap: 18px; counter-reset: ct; }
    .ct-steps > div { display: grid; grid-template-columns: 64px 1fr; gap: 22px; align-items: start; }
    .ct-steps > div::before { counter-increment: ct; content: counter(ct); display: grid; place-items: center; width: 56px; height: 56px; border-radius: 50%;
      border: 2px solid var(--ac); color: var(--ac); font: 700 28px/1 var(--mono); }
    .ct-steps p { margin: 0; font-size: 28px; color: #c9d1d9; }
    .ct-steps p:first-child { color: #f0f6fc; font-weight: 600; }
    .ct-steps .ct-code { margin-top: 10px; font-size: 22px; padding: 14px 20px; }
    /* Showcase: layered checks, animated hand-off, stepped loop and synthetic data story. */
    .ct-demo { min-height: 0; border: 1px solid #3fb95055; border-radius: 24px; background: #0d1117e8; overflow: hidden; }
    .ct-demo-label { color: #8cf2a6; font: 500 20px/1.3 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    @keyframes ct-orbit-spin { to { transform: rotate(360deg); } }
    .ct-flow-board { padding: 26px 36px 30px; }
    .ct-flow-svg { display: block; width: 100%; height: 500px; }
    .ct-flow-svg .lane { fill: #151b23; stroke: #30363d; stroke-width: 2; }
    .ct-flow-svg .node { fill: #0d2118; stroke: #3fb950; stroke-width: 2; }
    .ct-flow-svg .wire { fill: none; stroke: #3fb95099; stroke-width: 3; }
    .ct-flow-svg .wire.peak { stroke: var(--ac); }
    .ct-flow-svg text { fill: #e6edf3; font: 600 26px var(--sans); }
    .ct-flow-svg .label { fill: #8cf2a6; font: 500 18px var(--mono); letter-spacing: 1px; }
    .ct-flow-svg .sub { fill: #9198a1; font: 400 19px var(--mono); }
    .ct-flow-svg .chip { fill: #0d1117; stroke: #3fb95099; stroke-width: 2; }
    .ct-flow-svg .chip-t { fill: #8cf2a6; font: 500 18px var(--mono); letter-spacing: 1px; }
    .ct-flow-svg .halo { fill: #5fed8322; stroke: var(--ac); stroke-width: 3; }
    .ct-flow-svg .who { fill: var(--ac); font: 600 18px var(--mono); letter-spacing: 1px; }
    .ct-flow-svg .decide { fill: #0f2f1c; stroke: var(--ac); stroke-width: 3; }
    .ct-flow-svg .decide.back { fill: #2a2110; stroke: #e3b341; }
    .ct-flow-svg .return { fill: none; stroke: #e3b341; stroke-width: 3; stroke-dasharray: 10 8; }
    .ct-flow-svg .return-t { fill: #e3b341; font: 500 19px var(--mono); }
    .ct-flow-svg .packet { fill: #bfffd1; opacity: 0; }
    .ct[data-step="1"] .ct-flow-svg .packet.out { animation: ct-packet-out 2.8s ease-in-out infinite; }
    .ct[data-step="2"] .ct-flow-svg .packet.in { animation: ct-packet-in 2.8s ease-in-out infinite; }
    .ct-flow-svg .packet:nth-child(3n+2) { animation-delay: -.9s; }
    .ct-flow-svg .packet:nth-child(3n) { animation-delay: -1.8s; }
    @keyframes ct-packet-out {
      0% { transform: translate(0, 0); opacity: 0; } 10% { opacity: 1; }
      25% { transform: translate(50px, 0); } 55% { transform: translate(50px, var(--dy)); }
      90% { transform: translate(110px, var(--dy)); opacity: 1; } 100% { transform: translate(110px, var(--dy)); opacity: 0; }
    }
    @keyframes ct-packet-in {
      0% { transform: translate(0, 0); opacity: 0; } 10% { opacity: 1; }
      25% { transform: translate(60px, 0); } 55% { transform: translate(60px, var(--dy)); }
      90% { transform: translate(196px, var(--dy)); opacity: 1; } 100% { transform: translate(196px, var(--dy)); opacity: 0; }
    }
    .ct-data-note { grid-column: 1 / -1; margin: 8px 0 0; color: #9198a1; font-size: 23px; }
    @media (prefers-reduced-motion: reduce) {
      .ct-flow-svg .packet, .slide.active .ct-chart-bar i { animation: none; }
      .ct-vz-u, .ct-vz-l { transition: none; }
      .ct-flow-svg .packet { display: none; }
    }
  `;

  // ---------- slide kit ----------
  // Each slide lives in deck/<id>.js and calls CracktroDeck.slide({ id, css, build }); index.html loads those files
  // before this one, in slide order. build() receives the runtime services ({ h, letters, resetIndex, ... }) plus
  // what kit() returns: the shared helpers below and this deck's data.
  const kit = ({ h, reveal }) => {
    const runDurations = [3, 4, 5, 5, 6, 7, 8, 14];
    const runTable = {
      type: "table",
      caption: "Illustrative workflow run durations",
      columns: ["Run", "Minutes"],
      rows: runDurations.map((minutes, i) => [i + 1, minutes]),
    };
    const kbd = k => h("kbd", {}, k);
    const keys = (...ks) => h("span", { class: "ct-keys" }, ks.map(kbd));
    const row = (ks, text) => h("div", { class: "ct-row" }, keys(...ks), h("span", {}, text));
    const head = (kicker, title, lede) => h("header", { class: "ct-h" }, h("div", { class: "kicker" }, kicker), h("h2", {}, ...[].concat(title)), lede ? h("p", { class: "ct-lede" }, ...[].concat(lede)) : null);
    const em = t => h("em", {}, t);
    const card = (label, title, ...body) => h("div", { class: "ct-card" }, label ? h("div", { class: "ct-lbl" }, label) : null, title ? h("h3", {}, title) : null, ...body);
    const at = (n, el) => (el.setAttribute("data-step", String(n)), el);
    // Keep the section's step in sync for slide-specific CSS and visualizations.
    const steps = (el, n) => {
      const st = reveal(el, n);
      const sync = fn => (...args) => {
        const result = fn(...args);
        el.dataset.step = String(st.steps()[0]);
        return result;
      };
      const enter = sync(st.enter);
      enter();
      return { enter, steps: st.steps, onNext: sync(st.onNext), onPrev: sync(st.onPrev) };
    };
    // A left-to-right workflow pipeline: one stage per step (stage 0 shows first). A stage is an agent (engine),
    // a maintainer (person) or an output box (icon); `evidence` makes the node open its source excerpt.
    const pipe = (id, stages, label) => {
      const { aw, s } = window.CracktroDeck;
      const w = 1640, gap = w / stages.length, y = 120;
      const body = stages.map((stage, i) => {
        const x = Math.round(gap * i + gap / 2);
        const node = stage.engine ? aw.agent({ x, y, engine: stage.engine, evidence: stage.evidence, cls: "on" })
          : stage.person ? aw.maintainer({ x, y, w: 0, cls: "on" })
          : aw.box({ x, y, icon: stage.icon, evidence: stage.evidence, cls: "on" });
        const wire = i ? s("path", { class: "z3-wire", d: `M${Math.round(x - gap + 66)} ${y} H${x - 62}`, "marker-end": `url(#${id}A)` }) : null;
        return s("g", { "data-step": i }, wire,
          s("text", { class: "z3-k", x, y: y - 74, "text-anchor": "middle" }, stage.kicker || ""),
          node,
          s("text", { class: "z3-l", x, y: y + 96, "text-anchor": "middle" }, stage.label),
          [].concat(stage.sub || []).map((text, j) => s("text", { class: "z3-s", x, y: y + 132 + j * 28, "text-anchor": "middle" }, text)));
      });
      return aw.svg({ cls: "z3-flow", viewBox: `0 0 ${w} 330`, label }, s("defs", {}, aw.arrow(id + "A", "#8b949e")), ...body);
    };
    // Shared stepped-slide hooks: enter, steps, onNext and onPrev from steps().
    const stepped = st => ({ enter: d => st.enter(d), steps: st.steps, onNext: st.onNext, onPrev: st.onPrev });
    // Evidence permalink at the commit the deck was written from.
    const SHA = "477eea18e090c28181b51c8cf6ef4c4ab10c34c8";
    const blob = (file, a, b) => `https://github.com/Z3Prover/z3/blob/${SHA}/${file}?plain=1#L${a}-L${b}`;
    return { pipe, stepped, blob, SHA, TITLE, W, H, SOUNDS, sound, THEME, BANDS, TOURS, SKINS, runDurations, runTable, kbd, keys, row, head, em, card, at, steps };
  };

  // ---------- sound: the runtime synth (M to mute; starts muted) ----------
  // Declarative: band music (THEME[*].music) and named in-slide sounds are lists of voice events; the runtime owns
  // the audio graph, mute, skin styling and the in-slide sound window. Fields: runtime.d.ts SynthDef and SynthEvent.
  const arp = (note, vol = 0.06) => [{ voice: "bell", note, every: 0.09, vol }];
  // Named in-slide sounds; the sound-is-data slide draws and lists these entries.
  const SOUNDS = {
    chime: [{ voice: "bell", note: 84, vol: 0.09 }],
    chord: [{ voice: "pad", note: [59, 62, 66], dur: 1.6, vol: 0.05 }],
    sweep: [{ voice: "osc", type: "triangle", hz: 220, to: 880, dur: 0.5, vol: 0.06, pan: 0.6 }],
  };
  const sound = window.CracktroDeck.synth({
    muted: true,
    music: {
      title: [...arp([60, 64, 67, 72]), { voice: "pad", note: [48, 55, 64], dur: 2.4, vol: 0.03 }],
      product: arp([62, 65, 69, 74]),
      agents: [...arp([60, 67, 72, 76], 0.045), { voice: "pad", note: [48, 55, 60, 67], dur: 2.2, vol: 0.025 }],
      inspire: [{ voice: "pad", note: [57, 64, 69], dur: 3, vol: 0.03 }],
      quality: arp([59, 62, 66, 71]),
      bugs: arp([57, 60, 64, 69]),
      proof: arp([55, 59, 62, 67]),
      community: arp([60, 64, 69, 72]),
      finale: [...arp([60, 64, 67, 76], 0.07), { voice: "pad", note: [48, 55, 64, 72], dur: 3, vol: 0.035 }],
    },
    sounds: SOUNDS,
  });

  // ---------- band themes ----------
  // Fields: runtime.d.ts Theme (base, pal, grid, ang, cell, accent, music, prog, pattern, glow, drift).
  // Keep body text #e6edf3 at 7:1 and muted #8b949e at 4:1 against every pal colour.
  const RADIANS_PER_DEGREE = Math.PI / 180;
  const green = { base: [9, 14, 12], pal: ["#0a3d1f", "#0a2e1a", "#06331a", "#0b3a24"], grid: [140, 242, 166, 0.03, 0.075], accent: ["#5fed83", "#0fbf3e", "#bfffd1", "#08872b"] };
  const blue = { base: [9, 13, 24], pal: ["#0c2d6b", "#0a2350", "#102a5c", "#0b1f45"], grid: [121, 192, 255, 0.03, 0.08], accent: ["#79c0ff", "#4493f8", "#cae8ff", "#0d419d"] };
  const purple = { base: [15, 11, 24], pal: ["#3c1e70", "#2e1660", "#251049", "#341a66"], grid: [210, 168, 255, 0.03, 0.08], accent: ["#d2a8ff", "#ab7df8", "#ecdcff", "#5a32a3"] };
  const amber = { base: [17, 14, 8], pal: ["#3d2a00", "#33240a", "#2e2006", "#40300a"], grid: [227, 179, 65, 0.03, 0.075], accent: ["#e3b341", "#d29922", "#f8e3a1", "#7d4e00"] };
  const teal = { base: [6, 16, 18], pal: ["#0b3036", "#08262b", "#0d3a40", "#06222a"], grid: [86, 212, 221, 0.03, 0.075], accent: ["#56d4dd", "#39c5cf", "#b3f0ff", "#0b6670"] };
  const orange = { base: [20, 13, 9], pal: ["#3a2214", "#2b1b12", "#40261a", "#241a13"], grid: [255, 166, 87, 0.03, 0.07], accent: ["#ffa657", "#db6d28", "#ffdfb6", "#9b4215"] };
  const D = RADIANS_PER_DEGREE;
  const THEME = {
    title: { ...green, ang: 15 * D, cell: 40, music: "title", prog: [0] },
    product: { ...blue, ang: 0, cell: 32, music: "product", prog: [0, 2, 5, 7] },
    agents: { ...green, ang: 15 * D, cell: 36, music: "agents", prog: [0, 2, 4, 7] },
    inspire: window.CracktroDeck.aw.conceptTheme({ ang: Math.PI / 10, accent: ["#56d364", "#2ea043", "#aff5b4", "#4493f8"], music: "inspire" }),
    quality: { ...purple, ang: 30 * D, cell: 28, music: "quality", prog: [0, 2, 4, 5, 7] },
    bugs: { ...amber, ang: -30 * D, cell: 44, music: "bugs", prog: [0, 3] },
    proof: { ...teal, ang: -15 * D, cell: 34, music: "proof", prog: [0, 4, 7] },
    community: { ...orange, ang: 20 * D, cell: 38, music: "community", prog: [0, 5] },
    finale: { ...green, ang: -15 * D, cell: 40, music: "finale", prog: [0] },
  };

  // ---------- bands ----------
  // group -> [header title, subtitle, pinned header id]; groups without an entry (title, inspire, finale) get no header slide.
  const BANDS = {
    product: ["The solver", "An SMT solver: formulas in, answers and models out", "z3"],
    agents: ["The agents", "A large C++ prover and 18 agentic workflows beside it", "the-agents"],
    quality: ["Code quality", "Agents that tidy, modernise and align the code", "code-quality"],
    bugs: ["Bug hunting", "Agents that read sanitizer logs, analyzers and benchmarks", "bug-hunting"],
    proof: ["Proof checks", "Agents that bring formal evidence to pull requests", "proof-checks"],
    community: ["Community", "Agents that triage, summarise and keep watch", "community"],
  };
  // name -> { title, summary, bands?, slides? }; open with #<id>&tour=<name>
  const TOURS = {
    short: { title: "Five-minute tour", summary: "The solver, the agents and one flow per band", slides: ["title", "z3-sat-or-unsat", "agent-inventory", "code-simplifier-flow", "memory-safety-report", "fstar-nfv-audit", "issue-backlog-processor", "finale"] },
    product: { title: "Just Z3", summary: "The solver itself, without the agents", bands: ["product"] },
  };

  // ---------- start ----------
  const TYPE = {
    sans: '"Mona Sans", -apple-system, "Segoe UI", sans-serif',
    mono: '"Monaspace Neon", ui-monospace, Menlo, monospace',
    width: 100,
    faces: [
      { family: "Mona Sans", src: 'url("fonts/MonaSansVF.woff2") format("woff2")', weight: "200 900", stretch: "100% 125%", display: "block" },
      { family: "Monaspace Neon", src: 'url("fonts/MonaspaceNeonVF.woff") format("woff")', weight: "200 800", display: "block" },
    ],
  };
  // Data-only looks: T / Shift+T cycle them, ?skin=<name> picks one. Design new ones with the /cracktro skill (theme.md).
  const SKINS = {
    // Matches the Online Z3 Guide (microsoft.github.io/z3guide): Docusaurus charcoal surfaces, its single teal
    // primary ramp (#25bac2) and its system-ui / SFMono type stacks.
    z3: {
      title: "Z3",
      summary: "Z3 Guide charcoal with teal logic-grid crosses and a quiet triangle synth",
      dark: {
        base: [27, 27, 29], pal: ["#0e3033", "#12282b", "#242526", "#0b2c30"],
        grid: [37, 186, 194, 0.03, 0.07], pattern: "cross", cell: 40, glow: 0.5, drift: 0.3,
        accent: ["#25bac2", "#1f9daa", "#4fd5e1", "#1a8092"],
      },
      light: {
        base: [255, 255, 255], pal: ["#e3f6f7", "#edf8f9", "#f2f2f2", "#dcf2f4"],
        grid: [26, 128, 146, 0.03, 0.06],
        accent: ["#1a8092", "#17707f", "#0f5a66", "#25bac2"],
      },
      tokens: {
        "--ui-accent": "#25bac2", "--ui-bg": "#242526cc", "--ui-line": "#444444",
        "--ui-fg": "#a8abb0", "--ui-hi": "#e3e3e3",
        "--skin-ac": "#25bac2", "--skin-ac2": "#1f9daa", "--skin-ac3": "#4fd5e1",
      },
      lightTokens: { "--ui-accent": "#1a8092", "--skin-ac": "#1a8092", "--skin-ac2": "#17707f", "--skin-ac3": "#0f5a66" },
      type: {
        sans: 'system-ui, -apple-system, "Segoe UI", Roboto, Ubuntu, Cantarell, "Noto Sans", Helvetica, Arial, sans-serif',
        display: 'system-ui, -apple-system, "Segoe UI", Roboto, Ubuntu, Cantarell, "Noto Sans", Helvetica, Arial, sans-serif',
        mono: 'SFMono-Regular, Menlo, Monaco, Consolas, "Liberation Mono", "Courier New", monospace',
      },
      sound: { wave: "triangle", echo: 0.6, volume: 0.8 },
    },
    night: { title: "Night", summary: "deep canvas, drifting glows and a grid" },
    projector: {
      title: "Projector",
      summary: "quiet dots and still glows for washed-out rooms",
      dark: { pattern: "dots", glow: 0.5, drift: 0, cell: 36 },
      tokens: { "--ui-accent": "#79c0ff" },
      type: { weight: 500 },
      sound: { wave: "sine", echo: 0.4 },
    },
    retro: {
      title: "Retro",
      summary: "scanlines, monospace titles and a square-wave chiptune",
      dark: { pattern: "lines", ang: 0, cell: 16, glow: 0.8 },
      type: { display: "var(--mono)" },
      sound: { wave: "square", volume: 0.6, echo: 1.3 },
    },
    blueprint: {
      title: "Blueprint",
      summary: "blue registration crosses and slow, quiet glows",
      dark: {
        base: [7, 15, 23], pal: ["#0b2133", "#102638", "#0b1c2b", "#142a3b"],
        grid: [121, 192, 255, 0.025, 0.045], pattern: "cross", ang: 0, cell: 44, glow: 0.45, drift: 0.25,
        accent: ["#79c0ff", "#4493f8", "#cae8ff", "#0d419d"],
      },
      tokens: { "--ui-accent": "#79c0ff" },
      sound: { wave: "triangle", echo: 0.5, volume: 0.8 },
    },
    ember: {
      title: "Ember",
      summary: "warm amber dots on a dark, softly glowing canvas",
      dark: {
        base: [20, 13, 9], pal: ["#302014", "#2b1b12", "#362316", "#241a13"],
        grid: [255, 166, 87, 0.025, 0.045], pattern: "dots", ang: 0, cell: 30, glow: 0.5, drift: 0.35,
        accent: ["#ffa657", "#db6d28", "#ffdfb6", "#9b4215"],
      },
      tokens: { "--ui-accent": "#ffa657" },
      sound: { wave: "sine", echo: 0.7, volume: 0.8 },
    },
    hatch: {
      title: "Hatch",
      summary: "diagonal graphite hatching with a still, neutral palette",
      dark: {
        base: [13, 16, 20], pal: ["#1d242c", "#202830", "#171e26", "#252d36"],
        grid: [145, 152, 161, 0.035, 0.075], pattern: "lines", ang: -45 * RADIANS_PER_DEGREE, cell: 22, glow: 0.2, drift: 0,
        accent: ["#c9d1d9", "#9198a1", "#f0f6fc", "#6e7681"],
      },
      tokens: { "--ui-accent": "#c9d1d9" },
      sound: { wave: "triangle", echo: 0.3, volume: 0.7 },
    },
    terminal: {
      title: "Terminal",
      summary: "vertical green stripes, monospace titles and dry tones",
      dark: {
        base: [5, 15, 10], pal: ["#10291b", "#0e2418", "#132e20", "#0a1e13"],
        grid: [140, 242, 166, 0.025, 0.065], pattern: "lines", ang: 90 * RADIANS_PER_DEGREE, cell: 52, glow: 0.35, drift: 0,
        accent: ["#5fed83", "#0fbf3e", "#bfffd1", "#08872b"],
      },
      tokens: { "--ui-accent": "#5fed83" },
      type: { display: "var(--mono)" },
      sound: { wave: "triangle", echo: 0, volume: 0.7 },
    },
    studio: {
      title: "Studio",
      summary: "plain charcoal with no pattern, glow or background music",
      dark: {
        base: [13, 17, 23], pattern: "none", glow: 0, drift: 0,
        accent: ["#79c0ff", "#4493f8", "#cae8ff", "#0d419d"],
      },
      tokens: { "--ui-accent": "#79c0ff" },
      sound: { music: false, echo: 0, volume: 0.7 },
    },
    graphite: {
      title: "Graphite",
      summary: "soft grey canvas with subtle dark dots and quiet sound",
      dark: {
        base: [44, 44, 44], pal: ["#252525", "#252525", "#252525", "#252525"],
        grid: [0, 0, 0, 0.04, 0.06], pattern: "dots", ang: 0, cell: 32, glow: 0, drift: 0,
        accent: ["#c9d1d9", "#b1bac4", "#f0f6fc", "#8b949e"],
      },
      tokens: { "--ui-accent": "#c9d1d9" },
      sound: { wave: "sine", echo: 0.3, volume: 0.7 },
    },
  };
  window.CracktroDeck.create({
  scheme: "auto",
    width: W,
    height: H,
    css,
    kit,
    themes: THEME,
    bands: BANDS,
    tours: TOURS,
    last: "finale",
    sound,
    type: TYPE,
    skins: SKINS,
    // The scaffold seeds captions.js; a docs build refreshes it. Recorded voice is optional (voice/index.js).
    // Load both integrations before deck.js.
    captions: window.CracktroCaptions,
    voice: window.CracktroVoice,
  });
})();
