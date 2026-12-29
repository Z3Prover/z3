// feature-one-tree: one search node of nseq drawn as a card of facet tiles, beside the search tree its visits make.
// The entry opens what-is-nseq's root-node card: the word equation X a b = b a X and the membership X ∈ a* sit on it
// as an equation-facet tile and a membership-facet tile. Then a tiny formula of the slide's own, X Y = a b, takes the
// equation tile, and a lever adds a length bound |X| ≥ k: it lands as a new arithmetic-facet tile on the same card,
// propagation runs to a fixpoint, and a split lays each branch it tries on the one live node as a transparent sheet
// and peels it off again (a trail scope pushed and popped). The rack beside the card keeps every peeled sheet, stamped
// undone and tethered to the card; all three are children of the root, and the rack's lanes say what each branch's edge
// adds to the depth count that the depth bound limits: "free: no depth cost" for this split's progress edges, "+1 toward
// depth bound" for the edge that brings in the fresh X′. A teaching model computed in the browser.
window.CracktroDeck.slide({
  id: "feature-one-tree",
  scope: true,
  css: `
    .ot { color: var(--ink); font: 400 21px/1.4 var(--sans);
      --ink: light-dark(#1f2328, #e6edf3); --ac: light-dark(#374bbb, #7b8ae0); --dim: light-dark(#afb8c1, #3d444d);
      --surf: light-dark(#ffffff, #151b23); --edge: light-dark(#d0d7de, #30363d); --halo: light-dark(#f6f8fa, #0b1024);
      --mut: light-dark(#59636e, #8b949e);
      --tint: color-mix(in srgb, var(--ac) 16%, light-dark(#ffffff, #151b23));
      --red: light-dark(#a40e26, #f85149); --ok: light-dark(#116329, #3fb950);
      --film: color-mix(in srgb, var(--ac) 7%, light-dark(#ffffff, #151b23)); --shade: light-dark(rgb(31 35 40 / .16), rgb(0 0 0 / .6)); }
    .ot .cr-head { position: absolute; left: 96px; top: 56px; width: 1560px; gap: 12px; }
    .ot .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .ot .cr-head h2 { font: 700 60px/1.1 var(--display); text-wrap: balance; }
    .ot .ot-fig { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; overflow: visible; }
    .ot .ot-card { fill: var(--surf); stroke: var(--ac); stroke-width: 3; transition: stroke .5s, stroke-width .5s; }
    .ot .ot-tabp { fill: var(--surf); }
    .ot .ot-tab { fill: none; stroke: var(--ac); stroke-width: 3; transition: stroke .5s, stroke-width .5s; }
    .ot .ot-tabt { fill: var(--ac); font: 700 24px/1 var(--mono); }
    .ot :is(.ot-tabt, .ot-tlab, .ot-ct, .ot-mt, .ot-ink, .ot-stabt) { paint-order: stroke; stroke: var(--halo); stroke-width: 6px; stroke-linejoin: round; }
    .ot .ot-tabt, .ot .ot-ct { stroke: var(--surf); }
    .ot .ot-ct.ot-var { stroke: var(--tint); }
    .ot .ot-ct.ot-eqs { stroke: var(--halo); }
    .ot .ot-title { fill: var(--ink); font: 700 30px/1 var(--display); }
    .ot .ot-def, .ot .ot-psub { fill: var(--ink); font: 400 21px/1 var(--sans); }
    .ot .ot-tile { fill: var(--halo); stroke: var(--edge); stroke-width: 2; }
    .ot .ot-tlab { fill: var(--ac); font: 700 20px/1 var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .ot .ot-cell { fill: var(--surf); stroke: var(--edge); stroke-width: 2; }
    .ot .ot-cell.ot-var { fill: var(--tint); stroke: var(--ac); }
    .ot .ot-ct, .ot .ot-mt { fill: var(--ink); font: 600 28px/1 var(--mono); }
    .ot .ot-ct.ot-var, .ot .ot-x { fill: var(--ac); font-weight: 700; }
    .ot .ot-rx { fill: var(--red); font: 700 24px/1 var(--sans); }
    .ot .ot-m { font-family: var(--mono); }
    .ot .ot-badge { fill: var(--tint); stroke: var(--ac); stroke-width: 2; }
    .ot .ot-badget { fill: var(--ink); font: 600 20px/1 var(--sans); }
    .ot .ot-drawer { fill: var(--surf); stroke: var(--dim); stroke-width: 2; stroke-dasharray: 8 6; }
    .ot .ot-drt { fill: var(--ink); font: 400 20px/1 var(--sans); }
    .ot .ot-chipr { fill: var(--halo); stroke: var(--dim); stroke-width: 2; stroke-dasharray: 6 5; }
    /* At rest on the last step the card's text drops to muted grey, so the rack holds the eye; nothing muted stays on tint. */
    .ot.ot-rest .ot-cardg :is(text, tspan) { fill: var(--mut); transition: fill .45s, stroke .45s; }
    .ot.ot-rest .ot-cardg .ot-ct.ot-var { stroke: var(--surf); }
    .ot.ot-rest .ot-cardg .ot-cell.ot-var { fill: var(--surf); stroke: var(--mut); transition: fill .45s, stroke .45s; }
    .ot .ot-prop { fill: none; stroke: var(--ac); stroke-width: 3; stroke-linecap: round; }
    .ot .ot-tg { transform-box: fill-box; transform-origin: 50% 100%; transition: transform .6s cubic-bezier(.3, .7, .2, 1), opacity .4s, visibility 0s; }
    .ot .ot-tg.ot-down { transform: translateY(70px) scaleY(.2); opacity: 0; visibility: hidden; transition: transform .55s ease-in, opacity .35s .2s, visibility 0s .55s; }
    .ot .ot-fd { transition: opacity .35s ease-out, visibility 0s; }
    .ot .ot-off { opacity: 0; visibility: hidden; }
    .ot .ot-fd.ot-off { transition: opacity .25s ease-in, visibility 0s .25s; }
    .ot .ot-lb.ot-fd:not(.ot-off), .ot .ot-chip.ot-fd:not(.ot-off) { transition: opacity .35s ease-out .55s, visibility 0s .55s; }
    .ot.ot-rest .ot-cardg .ot-lb.ot-fd:not(.ot-off) { transition: opacity .35s ease-out .55s, visibility 0s .55s, fill .45s, stroke .45s; }
    .ot.ot-k0 .ot-la { visibility: hidden; }
    .ot.ot-k0 .ot-lb { transform: translateY(-70px); }
    .ot .ot-sh { transform-box: view-box; transform-origin: 628px 565px; opacity: 0; visibility: hidden; transform: translate(var(--tx), var(--ty)) scale(.22) rotate(var(--r)); }
    .ot .ot-sh:is([data-st="on"], [data-st="ink"], [data-st="v"]) { opacity: 1; visibility: visible; transform: none; transition: transform .55s cubic-bezier(.2, .7, .3, 1), opacity .3s, visibility 0s; }
    .ot .ot-sh[data-st="up"] { transition: transform .6s cubic-bezier(.5, 0, .75, .5), opacity .3s .3s, visibility 0s .6s; }
    .ot .ot-shr { fill: none; stroke: var(--ac); stroke-width: 3; }
    .ot .ot-ear { fill: var(--ac); }
    .ot .ot-stab { fill: var(--tint); stroke: var(--ac); stroke-width: 3; }
    .ot .ot-ring { fill: none; stroke: var(--ac); stroke-width: 3; }
    .ot .ot-sheen { fill: none; stroke: var(--ac); stroke-width: 3; stroke-linecap: round; opacity: .5; }
    .ot .ot-stabt { fill: var(--ink); font: 700 22px/1 var(--mono); stroke: var(--tint); }
    .ot .ot-ink { fill: var(--ac); font: 600 28px/1 var(--mono); }
    .ot .ot-vd { font: 700 24px/1 var(--sans); }
    .ot .ot-sh[data-mk="x"] .ot-vd { fill: var(--red); }
    .ot .ot-sh[data-mk="ok"] .ot-vd { fill: var(--ok); }
    .ot.ot-k0 .ot-ia { transform: translateY(-56px); }
    .ot .ot-mka path { fill: var(--ac); }
    .ot .ot-panel { fill: var(--surf); stroke: var(--edge); stroke-width: 2; transition: stroke .5s, stroke-width .5s; }
    .ot.ot-end :is(.ot-card, .ot-tab) { stroke: var(--edge); stroke-width: 2; }
    .ot.ot-end .ot-panel { stroke: var(--ac); stroke-width: 3; }
    .ot .ot-lim { fill: var(--ink); font: 400 20px/1 var(--sans); }
    .ot .ot-lane { fill: var(--ac); font: 700 20px/1 var(--mono); letter-spacing: .06em; text-transform: uppercase; paint-order: stroke; stroke: var(--surf); stroke-width: 6px; stroke-linejoin: round; }
    .ot .ot-teth { fill: none; stroke: var(--dim); stroke-width: 3; stroke-dasharray: 6 7; stroke-linecap: round; transition: stroke .3s, opacity .35s, visibility 0s; }
    .ot .ot-teth.ot-on { stroke: var(--ac); }
    .ot .ot-knot { fill: var(--ac); stroke: var(--surf); stroke-width: 3; }
    .ot .ot-ghost { fill: var(--halo); stroke: var(--dim); stroke-width: 3; stroke-dasharray: 8 7; }
    .ot .ot-rule { fill: var(--halo); stroke: var(--ac); stroke-width: 2; }
    .ot .ot-rulebar { fill: var(--ac); }
    .ot .ot-rulet { fill: var(--ink); font: 600 20px/1 var(--sans); }
    .ot .ot-ruleq { fill: var(--ac); font-weight: 700; }
    .ot .ot-slot { transition: opacity .35s ease-out, visibility 0s; }
    .ot .ot-slot[data-s="off"] { opacity: 0; visibility: hidden; transition: opacity .25s ease-in, visibility 0s .25s; }
    .ot .ot-slsh { fill: none; stroke: var(--shade); stroke-width: 16; }
    .ot .ot-slb { fill: var(--film); stroke: var(--dim); stroke-width: 3; transition: stroke .3s, fill .3s; }
    .ot .ot-slot:is([data-s="out"], [data-s="nt"]) .ot-slb { fill: var(--halo); stroke-dasharray: 9 7; }
    .ot .ot-slot[data-s="out"] .ot-slb { stroke: var(--ac); }
    .ot .ot-slot[data-s="bx"] .ot-slb { stroke: var(--red); }
    .ot .ot-slot[data-s="bok"] .ot-slb { stroke: var(--ok); }
    .ot .ot-slr { fill: none; stroke: var(--ac); stroke-width: 3; opacity: 0; transition: opacity .3s; }
    .ot .ot-slot[data-s="out"] .ot-slr { opacity: 1; }
    .ot .ot-slear { fill: var(--ac); }
    .ot .ot-slt { fill: var(--ink); font: 600 24px/1 var(--mono); }
    .ot .ot-slv { font: 700 26px/1 var(--sans); }
    .ot .ot-slot[data-s="bx"] .ot-slv { fill: var(--red); }
    .ot .ot-slot[data-s="bok"] .ot-slv { fill: var(--ok); }
    .ot .ot-slnt { fill: var(--ink); font: 400 20px/1 var(--sans); }
    .ot :is(.ot-slt, .ot-slv, .ot-slnt, .ot-stt) { paint-order: stroke; stroke: var(--film); stroke-width: 6px; stroke-linejoin: round; transition: stroke .3s; }
    .ot .ot-slot:is([data-s="out"], [data-s="nt"]) :is(.ot-slt, .ot-slnt) { stroke: var(--halo); }
    .ot .ot-stt { stroke: var(--surf); }
    .ot .ot-stamp { visibility: hidden; transform-box: fill-box; transform-origin: center; transform: scale(1.3); }
    .ot .ot-slot:is([data-s="bx"], [data-s="bok"]) .ot-stamp { visibility: inherit; transform: none; transition: transform .3s cubic-bezier(.3, 1.6, .5, 1); }
    .ot .ot-stb { fill: var(--surf); stroke: var(--ac); stroke-width: 3; }
    .ot .ot-stt { fill: var(--ac); font: 700 18px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; }
    .ot .ot-cam { fill: none; stroke: var(--ok); stroke-width: 2.2; stroke-linejoin: round; visibility: hidden; }
    .ot .ot-slot[data-s="bok"] .ot-cam { visibility: inherit; }
    .ot .ot-bound { fill: none; stroke: var(--ac); stroke-width: 3; stroke-dasharray: 12 8; }
    .ot .ot-status { position: absolute; right: 848px; top: 316px; height: 42px; box-sizing: border-box; padding: 0 16px; border: 2px solid var(--ac); border-radius: 21px; background: var(--tint); color: var(--ink); font: 600 20px/38px var(--sans); white-space: nowrap; }
    .ot .ot-status[data-tone="x"] { border-color: var(--red); }
    .ot .ot-status[data-tone="ok"] { border-color: var(--ok); }
    .ot .ot-bench { position: absolute; left: 200px; top: 818px; width: 900px; }
    .ot .ot-blab { display: table; margin: 0 0 6px; padding: 5px 10px; border-radius: 8px; background: var(--surf); color: var(--ac); font: 600 20px/1 var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .ot .ot-row { display: flex; align-items: center; gap: 10px; }
    .ot .ot-lv { flex: none; height: 52px; padding: 0 16px; border: 2px solid var(--ac); border-radius: 12px; background: var(--surf); color: var(--ink); font: 500 26px/1 var(--mono); white-space: nowrap; cursor: pointer; }
    .ot .ot-lv:hover { background: var(--tint); }
    .ot .ot-lv[aria-pressed="true"] { background: var(--ac); color: var(--surf); font-weight: 700; }
    .ot .ot-lv:focus-visible { outline: 3px solid var(--ac); outline-offset: 3px; }
    .ot .ot-read { flex: none; display: flex; flex-direction: column; justify-content: center; gap: 2px; height: 52px; margin-left: 4px; padding: 0 14px; border-radius: 12px; background: var(--surf); white-space: nowrap; }
    .ot .ot-rv { color: var(--ink); font: 600 22px/1.1 var(--mono); }
    .ot .ot-rn { color: var(--ink); font: 400 20px/1.1 var(--sans); }
    .ot .ot-rcam { width: 22px; height: 22px; margin-right: 6px; vertical-align: -4px; fill: none; stroke: var(--ok); stroke-width: 2.2; stroke-linejoin: round; }
    /* At rest on the last step the lever bench is muted too; its buttons keep a --mut border, so they still read as controls. */
    .ot.ot-rest :is(.ot-blab, .ot-rv, .ot-rn) { color: var(--mut); transition: color .45s; }
    .ot.ot-rest .ot-rcam { stroke: var(--mut); }
    .ot.ot-rest .ot-lv { color: var(--mut); border-color: var(--mut); transition: color .45s, border-color .45s, background-color .45s; }
    .ot.ot-rest .ot-lv[aria-pressed="true"] { background: var(--mut); color: var(--surf); }
    .ot.ot-rest .ot-lv:not([aria-pressed="true"]):hover { color: var(--ink); }
    .ot .ot-cap { position: absolute; right: 760px; top: 916px; margin: 0; padding: 4px 12px; border-radius: 8px; background: var(--surf); color: var(--ink); font: 400 20px/1.3 var(--sans); text-align: right; }
    .ot .ot-prompt { position: absolute; left: 1216px; top: 864px; width: 608px; box-sizing: border-box; min-height: 112px; margin: 0; padding: 16px 22px; border: 2px solid var(--ac); border-radius: 14px; background: var(--surf); color: var(--ink); font: 500 24px/1.35 var(--sans); }
    .ot .ot-prompt b { color: var(--ac); font-weight: 700; }
    .ot .cr-evb.ot-ev { position: absolute; width: 52px; height: 52px; border-width: 2px; border-radius: 12px; opacity: 1; transition: opacity .35s, visibility 0s; }
    .ot .cr-evb.ot-ev svg { width: 30px; height: 30px; }
    .ot .cr-evb.ot-ev:not(:hover):not(:focus-visible):not(.cue) { color: var(--ac); background: var(--surf); border-color: var(--ac); }
    .ot .cr-evb.ot-ev.ot-off { opacity: 0; visibility: hidden; transition: opacity .25s, visibility 0s .25s; }
    .ot .ot-ev-facets { left: 1074px; top: 726px; }
    .ot .ot-ev-root { left: 1074px; top: 440px; }
    .ot .ot-ev-fix { left: 1074px; top: 562px; }
    .ot.ot-k0 .ot-ev-fix { top: 492px; }
    .ot .ot-ev-split { left: 1762px; top: 452px; }
    .ot .ot-ev-loop { left: 1762px; top: 626px; }
    .ot .ot-ev-solve { left: 1108px; top: 848px; }
    .ot .ot-ev-depth { left: 1762px; top: 690px; }
    .ot .ot-ev-double { left: 1762px; top: 752px; }
    .ot .ot-cardg { transform-box: view-box; transform-origin: 628px 550px; }
    @keyframes ot-zoom { from { transform: translate(984px, 150px) scale(.436); } }
    @keyframes ot-fade { from { opacity: 0; } }
    @keyframes ot-march { from { stroke-dashoffset: .075; } to { stroke-dashoffset: 0; } }
    @keyframes ot-pulse { 50% { stroke: var(--ac); } }
    .ot[data-anim="0"] .ot-cardg { animation: ot-zoom 1.1s cubic-bezier(.3, .7, .2, 1) .35s both; }
    .ot[data-anim="0"] .ot-in0 { animation: ot-fade .45s ease-out 1.35s both; }
    .ot.ot-sweeping .ot-prop { stroke-dasharray: .045 .03; animation: ot-march .55s linear 2; }
    .ot.ot-sweeping .ot-tile { animation: ot-pulse .55s ease-in-out 2; }
    .ot.ot-snap, .ot.ot-snap * { transition: none !important; }
    .ot.cr-still *, html.motion-off .ot * { animation: none !important; transition: none !important; }
    @media (prefers-reduced-motion: reduce) { .ot * { animation: none !important; transition: none !important; } }
  `,
  build: ({ h, s, stepper, head, uid, url }) => {
    const D = window.CracktroDeck;
    const MID = { "text-anchor": "middle" };
    const T = (x, y, cls, kids, extra = {}) => s("text", { x, y, class: cls, ...extra }, kids);
    const R = (x, y, w, ht, cls, rx = 0) => s("rect", { x, y, width: w, height: ht, rx, class: cls });
    const V = (t) => s("tspan", { class: "ot-x" }, t);
    const hide = (node, off) => node.classList.toggle("ot-off", !!off);
    const mark = (name, cls) => {
      const mk = D.aw.arrow(uid(name), "currentColor", 5);
      mk.setAttribute("class", cls);
      return mk;
    };

    // ---------- the node card: what-is-nseq's root node, opened ----------
    // Token cells of a word equation, [x, token, variable?]; "=" takes a narrow column.
    const tape = (spec) =>
      s(
        "g",
        { class: "ot-fd" },
        spec.map(([x, t, v]) =>
          t === "="
            ? T(x + 15, 520, "ot-ct ot-eqs", "=", MID)
            : s("g", {}, R(x, 486, 46, 46, v ? "ot-cell ot-var" : "ot-cell", 8), T(x + 23, 520, v ? "ot-ct ot-var" : "ot-ct", t, MID)),
        ),
      );
    const cbTape = tape([[144, "X", 1], [196, "a"], [248, "b"], [300, "="], [336, "b"], [388, "a"], [440, "X", 1]]);
    const myTape = tape([[144, "X", 1], [196, "Y", 1], [248, "="], [284, "a"], [336, "b"]]);
    const eqTile = s("g", {}, R(124, 432, 516, 268, "ot-tile", 12), T(144, 466, "ot-tlab", "equation facet"), cbTape, myTape);
    const memTile = s(
      "g",
      { class: "ot-tg" },
      R(664, 432, 468, 268, "ot-tile", 12),
      T(684, 466, "ot-tlab", "membership facet"),
      T(684, 520, "ot-mt", [V("X"), " ∈ a*"]),
    );
    const kText = s("tspan", {}, "1");
    const lineA = T(684, 520, "ot-mt ot-la", ["|", V("X"), "| ≥ ", kText]);
    const lineB = T(684, 590, "ot-mt ot-lb ot-fd", ["|", V("X"), "| + |", V("Y"), "| = 2"]);
    const rootX = T(684, 646, "ot-rx ot-fd", ["✗ clash: ", s("tspan", { class: "ot-m" }, "|Y|"), " would be negative"]);
    const badge = s("g", { class: "ot-fd" }, R(930, 496, 190, 34, "ot-badge", 17), T(1025, 520, "ot-badget", "new, same node", MID));
    const arTile = s("g", { class: "ot-tg" }, R(664, 432, 468, 268, "ot-tile", 12), T(684, 466, "ot-tlab", "arithmetic facet"), lineA, lineB, rootX, badge);
    // Once the membership tile has dropped into the drawer, a ghost chip there still names its facet: registered, empty.
    const memChip = s("g", { class: "ot-chip ot-fd ot-off" }, R(672, 732, 241, 40, "ot-chipr", 8), T(684, 759, "ot-tlab", "membership facet"));
    const card = s(
      "g",
      { class: "ot-cardg" },
      R(96, 300, 1064, 500, "ot-card", 18),
      R(121.5, 263.5, 193, 38, "ot-tabp"),
      s("path", { d: "M120,300 V274 Q120,262 132,262 H304 Q316,262 316,274 V300", class: "ot-tab" }),
      T(137, 290, "ot-tabt", "inside nseq"),
      T(124, 346, "ot-title", "Root node"),
      T(124, 382, "ot-def", "One search state; each facet holds one constraint kind."),
      eqTile,
      memTile,
      arTile,
      R(124, 720, 1008, 64, "ot-drawer", 10),
      T(148, 760, "ot-drt", "more facets, empty here"),
      memChip,
    );
    // Propagation: the equation tells the arithmetic tile what the lengths add up to.
    const prop = s("path", { d: "M392,540 C450,600 600,604 676,584", class: "ot-prop ot-fd", "marker-end": url("mka"), pathLength: 1 });

    // ---------- branch sheets: a split lays one on the live node, then peels it back into its place in the rack ----------
    const BR = ["e", "a", "f"];
    const SHEET = {
      e: { t: "X := ε", i1: "→ Y = a b", i2: "→ Y := a b", ia: "|X| = 0", tx: 732, ty: -83, r: -2.5 },
      a: { t: "X := a", i1: "→ Y = b", i2: "→ Y := b", ia: "|X| = 1", tx: 992, ty: -83, r: 2 },
      f: { t: "X := a b X′", i1: "→ X′ Y = ε", i2: "→ X′ := ε, Y := ε", ia: "|X| = 2 + |X′|", tx: 752, ty: 87, r: -1.5 },
    };
    // Sheet ink is written only while the sheet lies inked on the card, so a peeled sheet flies home blank.
    const ink = {};
    const sheets = {};
    for (const b of BR) {
      const c = SHEET[b];
      const w = Math.round(30 + 13.2 * (c.t.length + 7));
      ink[b] = {
        tab: T(1136 - w + 15, 424, "ot-stabt", ""),
        i1: T(144, 590, "ot-ink", ""),
        ia: s("tspan", {}, ""),
        vd: s("tspan", { class: "ot-vd", dx: 14 }, ""),
        i2: T(144, 646, "ot-ink", ""),
      };
      sheets[b] = s(
        "g",
        { class: "ot-sh", "data-st": "", "--tx": `${c.tx}px`, "--ty": `${c.ty}px`, "--r": `${c.r}deg` },
        s("path", { d: "M126,418 H1130 Q1144,418 1144,432 V698 Q1144,712 1130,712 H126 Q112,712 112,698 V432 Q112,418 126,418 Z", class: "ot-shr" }),
        s("path", { d: "M1144,682 L1144,712 L1114,712 Z", class: "ot-ear" }),
        s("path", { d: "M120,704 L150,674 M120,686 L138,668", class: "ot-sheen" }),
        s("path", { d: "M149,482 H185 Q194,482 194,491 V527 Q194,536 185,536 H149 Q140,536 140,527 V491 Q140,482 149,482 Z", class: "ot-ring" }),
        R(1136 - w, 400, w, 34, "ot-stab", 8),
        ink[b].tab,
        ink[b].i1,
        T(684, 646, "ot-ink ot-ia", [ink[b].ia, ink[b].vd]),
        ink[b].i2,
      );
    }

    // ---------- the search tree: a rack where every tried sheet lies, each tethered to the one card ----------
    const SLOT = {
      e: { cx: 1360, cy: 482, w: 224, r: -2.5, t: () => "X := ε" },
      a: { cx: 1620, cy: 482, w: 224, r: 2, t: () => "X := a" },
      f: { cx: 1380, cy: 652, w: 272, r: -1.5, t: () => ["X := a b ", V("X′")] },
    };
    const TETH = {
      e: "M1160,552 C1200,552 1214,487 1248,487",
      a: "M1160,552 C1300,566 1460,566 1507,504",
      f: "M1160,552 C1190,560 1205,656 1244,656",
    };
    const pose = ({ cx, cy, r }) => `translate(${cx},${cy}) rotate(${r})`;
    const tag = {};
    const slots = {};
    const teths = {};
    for (const b of BR) {
      const c = SLOT[b];
      const w = c.w;
      const l = -w / 2;
      tag[b] = { v: T(w / 2 - 16, -14, "ot-slv", "", { "text-anchor": "end" }), st: T(0, 6, "ot-stt", "", MID), nt: T(l + 40, 32, "ot-slnt", "") };
      slots[b] = s(
        "g",
        { class: "ot-slot", "data-s": "off", transform: pose(c) },
        // The drop shadow is one wide stroke whose outer edge is the offset sheet; the opaque body hides its inner half.
        s("path", { d: `M${l + w - 14},-35 H${l + w - 4} A2,2 0 0 1 ${l + w - 2},-33 V47 A2,2 0 0 1 ${l + w - 4},49 H${l + 16} A2,2 0 0 1 ${l + 14},47 V37`, class: "ot-slsh" }),
        s("path", { d: `M${l + 8},-56 H${l + w - 8} A14,14 0 0 1 ${l + w + 6},-42 V42 A14,14 0 0 1 ${l + w - 8},56 H${l + 8} A14,14 0 0 1 ${l - 6},42 V-42 A14,14 0 0 1 ${l + 8},-56 Z`, class: "ot-slr" }),
        R(l, -50, w, 100, "ot-slb", 10),
        s("path", { d: `M${w / 2},32 V50 H${w / 2 - 18} Z`, class: "ot-slear" }),
        s("path", { d: `M${l + 8},42 L${l + 26},24 M${l + 8},28 L${l + 16},20`, class: "ot-sheen" }),
        T(l + 18, -14, "ot-slt", c.t()),
        tag[b].v,
        s("g", { transform: `translate(${l + 92},24) rotate(-6)` }, s("g", { class: "ot-stamp" }, R(-52, -15, 104, 30, "ot-stb", 6), tag[b].st)),
        tag[b].nt,
        s("g", { class: "ot-cam", transform: `translate(${w / 2 - 60},10)` }, s("path", { d: "M3,7 H7 L9,4 H15 L17,7 H21 V19 H3 Z" }), s("circle", { cx: 12, cy: 13, r: 4 })),
      );
      teths[b] = s("path", { d: TETH[b], class: "ot-teth ot-fd" });
    }
    // Before any split: two faint outlines wait beside the card, as on what-is-nseq's root card.
    const ghosts = s(
      "g",
      { class: "ot-fd" },
      ["e", "a"].map((b) => s("path", { d: TETH[b], class: "ot-teth" })),
      ["e", "a"].map((b) => s("g", { transform: pose(SLOT[b]) }, R(-SLOT[b].w / 2, -50, SLOT[b].w, 100, "ot-ghost", 10))),
    );
    // The lanes label the rack's rows, so they come and go with its sheets; X′ first shows on an offered sheet.
    const lanes = s("g", { class: "ot-fd" }, T(1240, 414, "ot-lane", "free: no depth cost"), T(1240, 585, "ot-lane", ["+1 toward depth bound: fresh ", V("X′")]));
    // The depth bound's rule, not a visit of these runs: a plaque square to the page under the depth-bound line, with no tether.
    const PL = { x: 1236, y: 734, w: 514, h: 64, r: 6 };
    const limits = s(
      "g",
      { class: "ot-fd" },
      s("path", { d: "M1236,722 H1750", class: "ot-bound" }),
      T(1750, 712, "ot-lim", "depth bound", { "text-anchor": "end" }),
      R(PL.x, PL.y, PL.w, PL.h, "ot-rule", PL.r),
      s("path", { d: `M${PL.x + PL.r},${PL.y} H${PL.x + 8} V${PL.y + PL.h} H${PL.x + PL.r} A${PL.r},${PL.r} 0 0 1 ${PL.x},${PL.y + PL.h - PL.r} V${PL.y + PL.r} A${PL.r},${PL.r} 0 0 1 ${PL.x + PL.r},${PL.y} Z`, class: "ot-rulebar" }),
      T(PL.x + 24, PL.y + 25, "ot-rulet", "open at the depth bound: cut off, no verdict"),
      T(PL.x + 24, PL.y + 53, "ot-lim", [s("tspan", { class: "ot-ruleq" }, "no fit and a cutoff?"), " double the depth bound, rerun"]),
    );
    const tree = s(
      "g",
      { class: "ot-in0" },
      R(1216, 300, 608, 548, "ot-panel", 18),
      T(1240, 342, "ot-title", "Search tree"),
      T(1240, 371, "ot-psub", "each branch: a sheet laid on the node, then undone"),
      lanes,
      ghosts,
      BR.map((b) => teths[b]),
      s("circle", { cx: 1160, cy: 552, r: 8, class: "ot-knot" }),
      BR.map((b) => slots[b]),
      limits,
    );
    const fig = s(
      "svg",
      { class: "ot-fig", viewBox: "0 0 1920 1080", role: "img", "aria-label": "" },
      s("defs", {}, mark("mka", "ot-mka")),
      card,
      prop,
      tree,
      BR.map((b) => sheets[b]),
    );

    // ---------- HTML: status, lever bench, prompt ----------
    const status = h("div", { class: "ot-status ot-fd ot-off" });
    const live = h("p", { class: "cr-live", role: "status" });
    const LEVERS = ["none", "|X| ≥ 1", "|X| ≥ 2", "|X| ≥ 3"];
    const btns = LEVERS.map((t, k) => h("button", { type: "button", class: "ot-lv", "aria-pressed": "false", onclick: () => explore(k) }, t));
    const rv = h("span", { class: "ot-rv" });
    const rn = h("span", { class: "ot-rn" });
    const read = h("div", { class: "ot-read ot-fd ot-off" }, rv, rn);
    const bench = h(
      "div",
      { class: "ot-bench ot-fd ot-off", role: "group", "aria-label": "Lever: length bound" },
      h("p", { class: "ot-blab" }, "Lever: length bound"),
      h("div", { class: "ot-row" }, btns, read),
    );
    const prompt = h("p", { class: "ot-prompt ot-fd ot-off" });
    const cap = h("p", { class: "ot-cap ot-in0" }, "Computed in your browser, not a recorded run.");

    // ---------- evidence ----------
    const evFacets = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 191,
      lines: [
        "+        m_tree.register_facet_bound<seq::eq_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_eq_id(id); }, m, m_seq, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::deq_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_deq_id(id); }, m, m_seq, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::solver_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_arith_id(id); }, m, m_seq, m_solver);",
        "+        m_tree.register_facet_bound<seq::power_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_pow_id(id); }, m, m_seq, m_autil, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::mem_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_mem_id(id); }, m, m_seq, m_tree.dep_mgr(), m_rewriter, *m_ambient);",
        "+        m_tree.register_facet_bound<seq::ncontains_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_ncontains_id(id); }, m, m_seq, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::replace_all_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_replace_all_id(id); }, m, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::assumption_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_assumption_id(id); }, m, &m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::req_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_req_id(id); }, m, m_seq, m_tree.dep_mgr());",
        "+        m_tree.register_facet_bound<seq::lex_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_lex_id(id); }, m, m_seq, m_tree.dep_mgr());",
      ],
      mark: [191, 193, 195],
      note: "theory_nseq's constructor registers every facet on its one root node, m_root: word equations, disequations, the arithmetic solver facet, powers, memberships and more.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L191-L200",
    });
    const evRootLit = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #12080 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 957,
      lines: [
        "+        expr_ref e(lit.sign() ? m.mk_not(atom) : atom, m);",
        "+        unsigned idx = mk_dep(assumption(lit));",
        "+        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);",
        "+        proof_ref pr(m.proofs_enabled() ? m.mk_hypothesis(e) : nullptr, m);",
        "+        return m_ambient->solver_facet(*m_root).add_constraint(e, dep, pr, symbol(\"seq-arith-input\"));",
      ],
      mark: [961],
      note: "add_root_literal gives an arithmetic literal, such as a length bound, to the solver (arithmetic) facet of the same root node, with the literal as its dependency.",
      href: "https://github.com/Z3Prover/z3/pull/12080/files#diff-34e5669a4156bea1dfc4e1a1d537911bfc17f7e1e17ae868b920cf2d4ea8b2f2R957",
    });
    const evFix = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 990,
      lines: [
        "+        simplify_result propagate_to_fixpoint(node& n) {",
        "+            unsigned max_rounds = (m_prop_plugins.size() + n.num_facets() + 1) * 4 + 8;",
        "+            for (unsigned round = 0; round < max_rounds; ++round) {",
        "+                if (!m_limit.inc())",
        "+                    return simplify_result::proceed;",
        "+                bool any_change = false;",
        "+                for (auto* p : m_prop_plugins) {",
        "+                    if (!m_limit.inc())",
        "+                        return simplify_result::proceed;",
        "+                    m_stats.m_propagate_counts[p->name()]++;",
      ],
      mark: [991, 992],
      note: "propagate_to_fixpoint runs every propagation plugin, round after round, until a conflict or a round with no change, under a round cap that grows with the plugins and facets.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L990-L999",
    });
    const evSplit = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/seq/seq_eq_facet.cpp",
      file: "src/ast/seq/seq_eq_facet.cpp",
      first: 737,
      lines: [
        "+                    it->push_back(\"v:=block-prefix\", var, prefix_repl(k, nullptr), eq_dep);",
        "+                }",
        "+                it->push_back(fwd ? \"v:=c.v'\" : \"v:=v'.c\", var, prefix_repl(block.size(), var2), eq_dep, nullptr, false);",
        "+",
        "+                // Materialize the first branch now in the caller's scope.",
        "+                expr_ref_vector empty(m);",
        "+                broadcast_subst(n, var, empty, eq_dep, nullptr, symbol(\"v:=eps\"));",
        "+                out = eq_tree::edge(\"v:=eps\", eq_dep, true, 0);",
      ],
      mark: [739, 743],
      note: "A word-equation split on a variable lays X := ε first, then queues the prefixes of the letter block and X := block·X′ with a fresh X′, the one edge not marked as progress.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.cpp?plain=1#L737-L744",
    });
    const evLoop = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 1179,
      lines: [
        "+                    while (have_branch) {",
        "+                        search_result cr;",
        "+                        bool child_pure = false;",
        "+                        // progress edges (a variable eliminated, an arithmetic decision) are",
        "+                        // free; only edges introducing fresh variables count towards the bound",
        "+                        cr = dfs(depth + (cur_edge.is_progress() ? 0 : 1), &cur_edge, child_pure);",
        "+                        pop(); // matches the scope the split committed for this branch",
        "+                        if (cr == search_result::sat) {",
      ],
      mark: [1184, 1185],
      note: "dfs tries the branches one at a time on the live node: a progress edge keeps the depth, any other adds one, and pop() undoes the branch before the next.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1179-L1186",
    });
    const evSolve = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 1397,
      lines: [
        "+        // Iterative-deepening DFS over the single live node (m_root).",
        "+        // Trail scopes opened during the search are always fully popped",
        "+        // back to their level on entry before `solve()` returns,",
        "+        // regardless of verdict, so the node's facet state is restored to",
        "+        // what it was on entry. On sat, callers inspect the satisfying",
        "+        // state via `sat_snapshot()` (a cold-path clone taken where the",
        "+        // leaf was found) rather than the live node.",
        "+        search_result solve() {",
      ],
      mark: [1397, 1398],
      note: "solve() searches the single live node and pops every scope it opened, whatever the verdict; a sat answer is read from sat_snapshot(), a clone taken at the sat leaf.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1397-L1404",
    });
    const evDepth = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 1148,
      lines: [
        "+            else if (depth >= m_depth_bound) {",
        "+                result = search_result::depth_cutoff;",
        "+            }",
      ],
      mark: [1148],
      note: "Propagation and a cache lookup run first, and the conflict and sat tests come before this else if: only a visit left open at the depth bound ends as a depth cutoff, with no split and no verdict.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1148-L1150",
    });
    const evDouble = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 552,
      lines: [
        "+        // Iterative deepening doubles the bound, clamped so the maximum is",
        "+        // still tried.",
        "+        unsigned next_depth_bound(unsigned d) const { return d >= m_max_search_depth ? m_max_search_depth + 1 : std::min(2 * d, m_max_search_depth); }",
      ],
      mark: [554],
      note: "When the root ends as a depth cutoff, with no fit found, the depth bound doubles, up to a maximum, and the search starts again at the root.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L552-L554",
    });
    const place = (btn, cls) => {
      btn.classList.add("ot-ev", "ot-fd", ...cls.split(" "));
      return btn;
    };

    const el = h(
      "section",
      { class: "slide ot" },
      head("Features · one tree, many facets", "Every constraint kind is a tile on one node; a split tries branches on it and undoes each"),
      fig,
      status,
      bench,
      prompt,
      cap,
      live,
      place(evFacets, "ot-ev-facets ot-in0"),
      place(evRootLit, "ot-ev-root"),
      place(evFix, "ot-ev-fix"),
      place(evSplit, "ot-ev-split"),
      place(evLoop, "ot-ev-loop"),
      place(evSolve, "ot-ev-solve"),
      place(evDepth, "ot-ev-depth"),
      place(evDouble, "ot-ev-double"),
    );

    // ---------- the teaching model ----------
    // A state is one picture of the slide. sh: a sheet is "" (in its rack slot), on (laid on the card), ink (its rewrites
    // written), v (verdict shown) or up (being peeled off); mk: x (refuted), ok (sat) or nt (never tried); rack: the
    // split has offered its branch sheets, so the rack beside the card shows them.
    const NONE = { e: "", a: "", f: "" };
    const S0 = { eq: "cb", slot: "mem", k: 1, fresh: false, prop: 0, rootX: false, st: "", split: false, rack: false, sh: NONE, mk: NONE, ans: "", bench: false, lever: -1, prompt: "", limits: false };
    const upd = (S, p) => ({ ...S, ...p, sh: { ...S.sh, ...(p.sh || {}) }, mk: { ...S.mk, ...(p.mk || {}) } });
    const fold = (S, shots) => shots.reduce((acc, [, p]) => upd(acc, p), S);
    const laidOf = (S) => BR.find((b) => ["on", "ink", "v"].includes(S.sh[b]));
    // A rack slot is off (no split yet), out (its sheet is on the card or being peeled), bx / bok (peeled and undone after
    // a clash / a fit), nt (never tried) or offer (waiting its turn).
    const slotOf = (S, b) => (!S.rack ? "off" : S.sh[b] ? "out" : S.mk[b] === "x" ? "bx" : S.mk[b] === "ok" ? "bok" : S.mk[b] === "nt" ? "nt" : "offer");
    // |X| + |Y| = 2: X := ε gives |X| = 0, X := a gives |X| = 1, X := a b X′ gives |X| = 2 + |X′| with X′ := ε.
    const fits = (b, k) => (b === "e" ? k < 1 : b === "a" ? k < 2 : true);
    // One search for the bound |X| ≥ k (k = 0: no bound), from whatever the card shows; explore runs end rewound.
    const runShots = (k, from, explore) => {
      const out = [];
      const lay = laidOf(from);
      if (lay) out.push([0, { sh: { [lay]: "up" }, st: "rew" }]);
      out.push([
        lay ? 900 : 0,
        { eq: "my", slot: k > 0 || from.slot === "ar" ? "ar" : "none", k, lever: k, fresh: false, prop: from.prop > 0 ? 2 : 0, rootX: false, split: false, sh: NONE, mk: NONE, st: "rerun", ans: "run", bench: true },
      ]);
      out.push([600, { prop: 1, st: "prop", slot: "ar" }], [900, { prop: 2, st: "fix" }]);
      if (k >= 3) {
        out.push([600, { rootX: true, rack: false, st: "rootx", ans: "3" }]);
        return out;
      }
      out.push([600, { split: true, rack: true, st: "split" }]);
      let wait = 600;
      for (const b of BR) {
        out.push([wait, { sh: { [b]: "on" }, st: "br" }], [600, { sh: { [b]: "ink" } }]);
        if (fits(b, k)) {
          const mk = { [b]: "ok" };
          for (const c of BR.slice(BR.indexOf(b) + 1)) mk[c] = "nt";
          out.push([550, { sh: { [b]: "v" }, mk, st: "sat", ans: String(k) }]);
          if (explore) out.push([1500, { sh: { [b]: "up" }, st: "rew" }], [650, { sh: { [b]: "" } }]);
          return out;
        }
        out.push([550, { sh: { [b]: "v" }, mk: { [b]: "x" }, st: "ref" }], [650, { sh: { [b]: "up" }, st: "pop" }], [650, { sh: { [b]: "" } }]);
        wait = 300;
      }
      return out;
    };
    const STORY = [
      null,
      () => [[0, { eq: "my", slot: "none", bench: true, lever: -1, prompt: "predict" }]],
      () => [[0, { slot: "ar", k: 1, lever: 1, fresh: true, prompt: "answer" }]],
      () => [
        [0, { fresh: false, prop: 1, st: "prop" }],
        [1100, { prop: 2, st: "fix", prompt: "which" }],
      ],
      () => [
        [0, { split: true, rack: true, st: "split" }],
        [900, { sh: { e: "on" }, st: "br" }],
        [600, { sh: { e: "ink" } }],
        [700, { sh: { e: "v" }, mk: { e: "x" }, st: "ref" }],
      ],
      () => [
        [0, { sh: { e: "up" }, st: "pop" }],
        [650, { sh: { e: "" } }],
        [250, { sh: { a: "on" }, st: "br" }],
        [600, { sh: { a: "ink" } }],
        [700, { sh: { a: "v" }, mk: { a: "ok", f: "nt" }, st: "sat", ans: "1", prompt: "try" }],
      ],
      (S) => runShots(2, S, false),
      () => [
        [0, { sh: { f: "up" }, st: "rew" }],
        [650, { sh: { f: "" } }],
        [250, { st: "", limits: true, prompt: "next" }],
      ],
    ];
    const SS = [S0];
    for (let i = 1; i < STORY.length; i++) SS.push(fold(SS[i - 1], STORY[i](SS[i - 1])));

    const mono = (t) => h("span", { class: "ot-m" }, t);
    const STATUS = {
      prop: () => ["propagating: round after round, until nothing changes"],
      fix: () => ["fixpoint: no conflict, no model, so split"],
      split: () => ["split: branches on the variable ", mono("X")],
      br: () => ["branch laid on the live node"],
      ref: () => ["conflict: the branch is refuted"],
      pop: () => ["undone: the sheet is peeled off"],
      sat: () => ["sat: every facet is satisfied"],
      rew: () => ["rewound: the answer stays in the snapshot"],
      rerun: () => ["new bound: search again from the root"],
      rootx: () => ["conflict at the root: unsat"],
    };
    const TONE = { ref: "x", rootx: "x", sat: "ok" };
    const PROMPT = {
      predict: ["Predict:", " does a length bound get a solver of its own, or a tile on this node?"],
      answer: ["Answer:", " a tile on this node, the arithmetic facet, beside the equation."],
      which: ["Predict:", " the split tries X := ε first. Which branch is the first to fit |X| ≥ 1?"],
      try: ["Lever:", " press another bound; each one reruns the search from the root."],
      next: ["Next:", " when the membership facet holds a regex, how does nseq search it without listing its words?"],
    };
    const SAT = "from the snapshot";
    const READ = {
      run: ["", "searching from the root"],
      0: ["sat: X = ε, Y = a b", SAT],
      1: ["sat: X = a, Y = b", SAT],
      2: ["sat: X = a b, Y = ε", SAT],
      3: ["unsat", "root clash: no split"],
    };
    const VERDICT = { x: "✗ clash", ok: "✓ fits" };
    const OUTCOME = { out: "on the card", bx: "refuted and undone", bok: "sat and undone, its answer kept in the snapshot", nt: "never tried", offer: "not tried yet" };
    const figLabel = (S) => {
      const lay = laidOf(S);
      const out = [
        "A card tabbed inside nseq shows the root node: a search node holds one state of the search, and each facet holds one constraint kind as a tile.",
        `Equation facet tile: ${S.eq === "cb" ? "X a b = b a X" : "X Y = a b"}.`,
      ];
      if (S.slot === "mem") out.push("Membership facet tile: X ∈ a*.");
      if (S.slot === "ar")
        out.push(
          `Arithmetic facet tile${S.fresh ? ", new, on the same node" : ""}: ${S.k > 0 ? `|X| ≥ ${S.k}` : "no bound"}${S.prop > 0 ? ", |X| + |Y| = 2" : ""}${S.rootX ? "; clash: |Y| would be negative" : ""}.`,
        );
      out.push(`More facets wait in a drawer, registered on this node and empty${S.slot === "mem" ? "" : ", among them the membership facet, named by a chip"}.`);
      if (lay) out.push(`The sheet of branch ${SHEET[lay].t} lies on the card${S.mk[lay] === "x" ? " and clashes" : S.mk[lay] === "ok" ? " and fits" : ""}.`);
      const say = (b) => `${SHEET[b].t} ${OUTCOME[slotOf(S, b)]}`;
      if (S.rack)
        out.push(
          `Search tree: a rack of the split's branch sheets, all children of the root, each tethered to the card; its lanes say what a branch counts toward the depth bound. In the free lane, at no depth cost, ${say("e")} and ${say("a")}; in the +1 toward depth bound lane, for its fresh X′, ${say("f")}.`,
        );
      else if (S.rootX) out.push("Search tree: the root clashes before any split, so no sheet is laid.");
      else out.push("Search tree: two faint sheet outlines wait beside the card, tethered to it; no split yet.");
      if (S.limits)
        out.push(
          "Under a dashed depth-bound line, a plaque gives the rule: a visit that propagation leaves open at the depth bound is cut off with no verdict; if no branch fits and a visit was cut off, the depth bound doubles and the search restarts.",
        );
      return out.join(" ");
    };

    // The readout's camera matches the one on the peeled sat sheet; a fresh icon each time keeps it a new element.
    const camIcon = () => s("svg", { class: "ot-rcam", viewBox: "0 0 24 24", "aria-hidden": "true" }, s("path", { d: "M3,7 H7 L9,4 H15 L17,7 H21 V19 H3 Z" }), s("circle", { cx: 12, cy: 13, r: 4 }));
    const paint = (S, animate) => {
      if (!animate) el.classList.add("ot-snap");
      hide(cbTape, S.eq !== "cb");
      hide(myTape, S.eq !== "my");
      memTile.classList.toggle("ot-down", S.slot !== "mem");
      hide(memChip, S.slot === "mem");
      arTile.classList.toggle("ot-down", S.slot !== "ar");
      el.classList.toggle("ot-k0", S.k === 0);
      kText.textContent = String(S.k);
      hide(lineB, S.prop < 1);
      hide(rootX, !S.rootX);
      hide(badge, !S.fresh);
      hide(prop, !(S.prop > 0 && !S.split));
      el.classList.toggle("ot-sweeping", !!animate && S.prop === 1);
      for (const b of BR) {
        const c = SHEET[b];
        const sh = S.sh[b];
        const m = S.mk[b];
        const inked = sh === "ink" || sh === "v";
        sheets[b].dataset.st = sh;
        sheets[b].dataset.mk = m === "nt" ? "" : m;
        ink[b].tab.textContent = inked ? `branch ${c.t}` : "";
        ink[b].i1.textContent = inked ? c.i1 : "";
        ink[b].ia.textContent = inked ? c.ia : "";
        ink[b].vd.textContent = sh === "v" ? VERDICT[m] || "" : "";
        ink[b].i2.textContent = sh === "v" && m === "ok" ? c.i2 : "";
        const sl = slotOf(S, b);
        const done = sl === "bx" || sl === "bok";
        slots[b].dataset.s = sl;
        tag[b].v.textContent = sl === "bx" ? "✗" : sl === "bok" ? "✓" : "";
        tag[b].st.textContent = done ? "undone" : "";
        tag[b].nt.textContent = sl === "nt" ? "never tried" : "";
        teths[b].classList.toggle("ot-on", sl === "out" || done);
        hide(teths[b], !S.rack);
      }
      hide(ghosts, S.rack || S.rootX);
      hide(lanes, !S.rack);
      hide(limits, !S.limits);
      // With the limits shown, the accent outline moves from the card to the search tree, where the result lies.
      el.classList.toggle("ot-end", !!S.limits);
      // Settled there, until a lever is pressed, the card and the lever bench drop to muted grey, so the rack holds the eye.
      el.classList.toggle("ot-rest", !!S.limits && !S.st);
      // A status that fades out keeps its last words, so the pill does not shrink to an empty ring as it goes.
      if (STATUS[S.st]) {
        status.replaceChildren(...STATUS[S.st]());
        status.dataset.tone = TONE[S.st] || "";
      }
      hide(status, !S.st);
      hide(bench, !S.bench);
      btns.forEach((b, k) => b.setAttribute("aria-pressed", String(S.lever === k)));
      const r = READ[S.ans] || ["", ""];
      rv.textContent = r[0];
      rn.replaceChildren(...(r[1] === SAT ? [camIcon(), r[1]] : [r[1]]));
      hide(read, !S.ans);
      const p = PROMPT[S.prompt];
      prompt.replaceChildren(...(p ? [h("b", {}, p[0]), p[1]] : []));
      hide(prompt, !p);
      hide(evRootLit, S.slot !== "ar" || S.k === 0);
      hide(evFix, S.prop < 1);
      hide(evSplit, !S.rack);
      hide(evLoop, !S.rack);
      hide(evSolve, !S.ans);
      hide(evDepth, !S.limits);
      hide(evDouble, !S.limits);
      fig.setAttribute("aria-label", figLabel(S));
      cur = S;
      if (!animate) {
        void el.offsetWidth;
        el.classList.remove("ot-snap");
      }
    };

    // ---------- player: timed frames, applied from tick ----------
    let cur = S0;
    let frames = [];
    let t0 = 0;
    let fi = -1;
    let endAt = 0;
    let running = false;
    let ann = "";
    const advance = (now) => {
      if (!running) return;
      const e = now - t0;
      let j = fi;
      while (j + 1 < frames.length && frames[j + 1].at <= e) j++;
      if (j !== fi) {
        fi = j;
        paint(frames[j].S, true);
      }
      if (e >= endAt) {
        running = false;
        if (ann) live.textContent = ann;
        ann = "";
      }
    };
    const play = (from, shots, tail = 700) => {
      let at = 0;
      let S = from;
      frames = shots.map(([d, p]) => {
        at += d;
        S = upd(S, p);
        return { at, S };
      });
      endAt = at + tail;
      t0 = D.now();
      fi = -1;
      running = true;
      advance(t0);
    };
    const ANN = [
      "No bound: the first branch, X := ε, fits at once: sat, X = ε and Y = a b; its sheet is peeled off and the others are never tried.",
      "|X| ≥ 1: X := ε clashes and is undone; X := a fits: sat, X = a and Y = b, and its sheet is peeled off too; X := a b X′ is never tried.",
      "|X| ≥ 2: X := ε and X := a clash and are undone; X := a b X′, whose fresh X′ counts one toward the depth bound, fits: sat, X = a b and Y = ε, and its sheet is peeled off too.",
      "|X| ≥ 3: the lengths clash at the root, before any split: unsat, and no sheet is laid.",
    ];
    const explore = (k) => {
      delete el.dataset.anim;
      live.textContent = "";
      const shots = runShots(k, cur, true);
      if (D.reducedMotion()) {
        running = false;
        paint(fold(cur, shots), false);
        live.textContent = ANN[k];
        return;
      }
      ann = ANN[k];
      play(cur, shots);
    };

    const st = stepper(7, {
      el,
      describe: [
        "A tiny formula of the slide's own, X Y = a b, takes the equation tile of the same card; the membership tile drops into the drawer of registered, empty facets, where a small chip names its facet; the lever bench appears and the prompt asks for a prediction.",
        "The lever adds |X| ≥ 1: a new arithmetic-facet tile rises on the same node card, marked new, same node; the answer: a tile on this node, not a solver of its own.",
        "Propagation sweeps from the equation tile to the arithmetic tile, which gains |X| + |Y| = 2; at the fixpoint there is no conflict and no model, so the node splits; the prompt asks which branch is the first to fit |X| ≥ 1.",
        "The split offers three branches, all children of the root, as sheets in the rack, each tethered to the one card: X := ε and X := a in the free lane, at no depth cost, and X := a b X′ in the +1 toward depth bound lane, for its fresh X′; the X := ε sheet is laid on the card, |X| = 0 clashes with the length bound and the branch is refuted.",
        "The refuted sheet is peeled off and goes back to its place, stamped undone; the X := a sheet gives Y := b and |X| = 1, which fits: sat, X = a and Y = b, read from the snapshot; X := a b X′ is never tried; the prompt hands over the lever: each bound reruns the search from the root.",
        "|X| ≥ 2 reruns the search from the root: X := ε and X := a clash and are peeled off, stamped undone; X := a b X′, the one branch of this split that counts toward the depth bound, gives X′ := ε and Y := ε: sat, X = a b and Y = ε.",
        "The last sheet is peeled off too, stamped undone and marked with the snapshot that keeps its answer, so the card is back as it was and all three sheets lie fanned beside it, tethered to it; the card and the lever bench drop to muted grey until a lever is pressed; the limits appear: a plaque under the dashed depth-bound line gives the rule, a visit that propagation leaves open at the depth bound is cut off with no verdict, and if no branch fits and a visit was cut off, the depth bound doubles and the search restarts; next: when the membership facet holds a regex, how does nseq search it without listing its words?",
      ],
      onStep(step, total, { direction, instant }) {
        const animate = direction > 0 && !instant && !D.reducedMotion();
        ann = "";
        delete el.dataset.anim;
        if (!animate) {
          running = false;
          paint(SS[step], false);
          return;
        }
        if (step === 0) {
          paint(S0, false);
          el.dataset.anim = "0";
          play(S0, [[0, {}]], 1900);
          return;
        }
        paint(SS[step - 1], false);
        play(SS[step - 1], STORY[step](SS[step - 1]));
      },
    });

    return {
      group: "features",
      el,
      notes: [
        "What: One search node of nseq drawn as a card of facet tiles, beside a rack of the branch sheets its split lays on it, each tethered to the card: a teaching model computed in the browser for (= (str.++ x y) \"ab\") with a length bound (>= (str.len x) k). theory_nseq's constructor registers every facet on the single root node m_root (register_facet_bound: eq, deq, solver = arithmetic, power, mem, ncontains, replace_all, assumption, req, lex, stoi, ho); new_eq_eh puts a sequence equality into the eq facet as a word equation, and add_root_literal hands an arithmetic literal such as the length bound to the solver facet (seq-arith-input). stx::search_tree::propagate_to_fixpoint runs the propagation plugins in registration order, round after round, until a conflict, a round with no change or a round cap that grows with plugins and facets; only then, below the depth bound, a split plugin commits a split. For X·Y = a·b, word_eq_split materializes X := ε first and queues X := a (a block prefix) and X := a·b·X′ (fresh X′, an edge not marked progress). dfs tries the branches on the same live node and pop() undoes each branch's trail scope before the next (drawn as a sheet laid on the card, then peeled back into the rack, stamped undone). All three branches are children of the root: dfs recurses with depth + (cur_edge.is_progress() ? 0 : 1), so a progress edge keeps the depth and any other edge adds one; in this split X := ε and X := a are progress edges and only X := a·b·X′, the edge that brings in the fresh X′, counts toward the depth bound (the rack's lanes: the free lane, at no depth cost, and the +1 toward depth bound lane). A visit that propagation (or the conflict cache) leaves open at the depth bound ends as a depth cutoff, with no split and no verdict; solve() deepens iteratively after a cutoff: while the root ends as a depth cutoff (no branch fits and some visit was cut off), next_depth_bound doubles the depth bound up to a maximum and the search restarts from the root. The plaque under the depth-bound line states this rule; none of the slide's runs is cut off, because X := a b X′, the only visit whose edge counts toward the depth bound, is settled sat by propagation before the depth test. solve() pops every scope before it returns, so a sat answer is read from sat_snapshot() (the camera on the sat sheet and in the readout). A split gives up when it stops before covering every case (a resource bound, or a branch it could not decide): once its iterator has no next branch, dfs consults gave_up(), and if it is true the failed branches prove nothing, so the node ends unknown (or at a depth cutoff when another branch hit the depth bound), never refuted: https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L263-L267 and https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/util/stx_search_tree.h?plain=1#L1323-L1325. The chip in the drawer names the membership facet, registered on the node and empty for this formula. The propagated length fact and the clashes are drawn schematically; nseq runs more plugins than the slide shows.",
        "Why: It fixes the frame the band builds on: one live node whose facets hold every constraint kind, propagation to a fixpoint, and splits that lay branches on that node and undo them, where an edge not marked progress counts one toward the depth bound (in this split, the fresh-variable branch). Facet counts and per-facet cards come on facet-zoo; recorded walks and node counts on search-tree; split order and costs on solver-lineup and membership-splits; how a refuted node hands back its assumptions on feature-sound-conflicts and dependency-cores; regexes on feature-regex-engine.",
        "When: The entry opens what-is-nseq's root-node card (equation tile X a b = b a X, membership tile X ∈ a*). Step 1 swaps in X Y = a b (the membership tile drops into the drawer, where a chip names its facet) and asks the prediction: let the room answer before step 2 shows the arithmetic tile on the same card. Steps 3 to 5 run propagation and the split for |X| ≥ 1 (step 3 asks which branch fits first: let the room guess before step 4 lays the first sheet; the rack's lanes say what each branch counts toward the depth bound, not tree depth); step 6 reruns with |X| ≥ 2, where only the fresh-variable branch survives; step 7 peels the last sheet off, so all three lie stamped undone in the rack, tethered to the one card, moves the accent outline to the search tree, mutes the card and the lever bench until a lever is pressed, and names the limits (the plaque under the depth-bound line is the general rule, not a visit of this run: no run here is cut off); the caption adds what the stage leaves out, that a split which stops before covering every case proves nothing with its failed branches and never refutes its node. Then press the length-bound buttons: none answers at once with X := ε, and |X| ≥ 3 clashes at the root, so no sheet is laid. Outgoing question: when the membership facet, the chip in the drawer, holds a regex, how does nseq search it without listing its words? feature-regex-engine answers.",
      ].join("\n"),
      ...st,
      leave() {
        running = false;
        ann = "";
        if (el.contains(document.activeElement)) document.activeElement.blur();
      },
      tick(t) {
        advance(t);
      },
      remaining() {
        return running ? Math.max(0, t0 + endAt - D.now()) : 0;
      },
      still() {
        running = false;
        st.still();
      },
    };
  },
});
