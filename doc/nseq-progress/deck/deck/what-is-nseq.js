// what-is-nseq: where strings go inside Z3, drawn as a rigged rotary switch. smt.string_solver's seq, nseq and auto
// contacts are welded to one cable; setup closes its latch once and nseq drops into the string-solver slot, and a sweep
// of the knob over the weld leaves nseq installed (empty wires a stub solver, none no solver, and a screwed blank plate
// marks the removed legacy solver). Then the SMT core routes the formula's equality and membership to nseq while the
// switch fades to grey; nseq's intake prints a word equation and a membership slip, and both drop into the root node
// of nseq's search tree, on a card tabbed inside nseq that dashed callout lines mark as a close-up of nseq's inside.
window.CracktroDeck.slide({
  id: "what-is-nseq",
  scope: true,
  css: `
    .wn { color: light-dark(#1f2328, #e6edf3); font: 400 21px/1.4 var(--sans);
      --ac: light-dark(#374bbb, #7b8ae0); --mut: light-dark(#59636e, #8b949e); --dim: light-dark(#afb8c1, #3d444d);
      --mut-txt: var(--mut); --surf: light-dark(#ffffff, #151b23); --edge: light-dark(#d0d7de, #30363d);
      --halo: light-dark(#f6f8fa, #0b1024);
      --tint: color-mix(in srgb, var(--ac) 16%, light-dark(#ffffff, #151b23));
      --cu: light-dark(#a35a24, #d9935a); --cu-d: light-dark(#7a4019, #a8693a);
      --steel: light-dark(#d8dee4, #9aa4ae); --steel-d: light-dark(#6e7781, #3d444d);
      --knob: light-dark(#32383f, #4a525c); --knob-d: light-dark(#1f2328, #7d8590); --index: light-dark(#f6f8fa, #f6f8fa);
      --cable: light-dark(#8c959f, #6e7681); --cable-d: light-dark(#59636e, #3d444d);
      --plate: light-dark(#eef1f4, #1d242e); }
    .wn .cr-head { position: absolute; left: 96px; top: 56px; width: 1560px; gap: 12px; }
    .wn .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .wn .cr-head h2 { font: 700 60px/1.1 var(--display); text-wrap: balance; }
    .wn .wn-fig { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; overflow: visible; }
    .wn .wn-halo { paint-order: stroke; stroke: var(--halo); stroke-width: 6px; stroke-linejoin: round; }
    .wn .wn-halo-b { paint-order: stroke; stroke: var(--surf); stroke-width: 6px; stroke-linejoin: round; }
    .wn .wn-lab { fill: var(--mut); font: 500 20px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; }
    .wn .wn-note { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-card { fill: var(--surf); stroke: var(--edge); stroke-width: 1.5; }
    .wn .wn-card-t { fill: var(--ac); font: 700 20px/1 var(--mono); letter-spacing: .06em; }
    .wn .wn-code { fill: currentColor; font: 400 24px/1 var(--mono); }
    .wn .wn-str { fill: var(--ac); }
    .wn .wn-hl { fill: var(--tint); }
    .wn .wn-bar { fill: var(--ac); }
    .wn .wn-wire { fill: none; stroke: var(--dim); stroke-width: 4; stroke-linecap: round; }
    .wn .wn-lit { fill: none; stroke: var(--ac); stroke-width: 6; stroke-linecap: round; stroke-dasharray: 1; stroke-dashoffset: 0; }
    .wn .wn-hub { fill: var(--surf); stroke: var(--ac); stroke-width: 3; }
    .wn .wn-hub-t { fill: currentColor; font: 700 30px/1 var(--display); }
    .wn .wn-wlab { fill: var(--mut); font: 500 22px/1 var(--mono); }
    .wn .wn-spur { fill: none; stroke: var(--dim); stroke-width: 3; stroke-linecap: round; }
    .wn .wn-jack { fill: var(--surf); stroke: var(--dim); stroke-width: 3; }
    .wn .wn-jack-t { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-pel-b { fill: var(--surf); stroke: var(--ac); stroke-width: 3; }
    .wn .wn-pel-t { fill: var(--ac); font: 700 26px/1 var(--mono); }
    .wn .wn-slot { fill: var(--halo); stroke: var(--dim); stroke-width: 3; stroke-dasharray: 10 8; }
    .wn .wn-slot-t { fill: var(--mut); font: 400 24px/1 var(--sans); }
    .wn .wn-modb { fill: var(--surf); stroke: var(--ac); stroke-width: 3; }
    .wn .wn-mod-t { fill: currentColor; font: 700 64px/1 var(--display); }
    .wn .wn-mod-s { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-slit { fill: var(--dim); }
    .wn .wn-lamp-off { fill: var(--dim); }
    .wn .wn-lamp-halo { fill: var(--ac); opacity: .28; }
    .wn .wn-lamp-core { fill: var(--ac); }
    .wn .wn-socket { fill: var(--steel); stroke: var(--steel-d); stroke-width: 2; }
    .wn .wn-board { fill: var(--surf); stroke: var(--edge); stroke-width: 2; }
    .wn .wn-tab { fill: none; stroke: var(--edge); stroke-width: 2; }
    .wn .wn-tab-p { fill: var(--surf); }
    .wn .wn-tab-t { fill: var(--ac); font: 700 26px/1 var(--mono); }
    .wn .wn-screw circle { fill: var(--steel); stroke: var(--steel-d); stroke-width: 1.5; }
    .wn .wn-screw path { fill: none; stroke: var(--steel-d); stroke-width: 2; stroke-linecap: round; }
    .wn .wn-cable-d { fill: none; stroke: var(--cable-d); stroke-width: 22; }
    .wn .wn-cable { fill: none; stroke: var(--cable); stroke-width: 16; }
    .wn .wn-grommet { fill: var(--steel); stroke: var(--steel-d); stroke-width: 2; }
    .wn .wn-strap-d { fill: none; stroke: var(--cu-d); stroke-width: 22; stroke-linecap: round; }
    .wn .wn-strap { fill: none; stroke: var(--cu); stroke-width: 15; stroke-linecap: round; }
    .wn .wn-bead { fill: var(--cu); stroke: var(--cu-d); stroke-width: 3.5; stroke-linejoin: round; }
    .wn .wn-stud circle { fill: var(--steel); stroke: var(--steel-d); stroke-width: 2; }
    .wn .wn-stud path { fill: none; stroke: var(--steel-d); stroke-width: 3; stroke-linecap: round; }
    .wn .wn-tick { stroke: var(--mut); stroke-width: 3; stroke-linecap: round; }
    .wn .wn-pos { fill: currentColor; font: 700 28px/1 var(--mono); }
    .wn .wn-pos.wn-weld { fill: var(--cu); }
    .wn .wn-pos.wn-off { fill: var(--mut); font-weight: 500; }
    .wn .wn-tag { fill: var(--mut); font: 500 22px/1 var(--sans); }
    .wn .wn-lead { fill: none; stroke: var(--cable); stroke-width: 4; stroke-linecap: round; }
    .wn .wn-open { fill: var(--surf); stroke: var(--cable); stroke-width: 3; }
    .wn .wn-stub { fill: var(--surf); stroke: var(--mut); stroke-width: 2; }
    .wn .wn-stub-t { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-plate { fill: var(--plate); stroke: var(--mut); stroke-width: 2; }
    .wn .wn-plate-t { fill: var(--mut); font: 600 24px/1 var(--sans); }
    .wn .wn-plate-s { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-knob-b { fill: var(--knob); stroke: var(--knob-d); stroke-width: 2; }
    .wn .wn-knurl { fill: none; stroke: var(--knob-d); stroke-width: 4; stroke-dasharray: 3 6; }
    .wn .wn-blade { fill: var(--knob); stroke: var(--knob-d); stroke-width: 2; stroke-linejoin: round; }
    .wn .wn-index { stroke: var(--index); stroke-width: 5; stroke-linecap: round; }
    .wn .wn-cap { fill: var(--knob-d); }
    .wn .wn-kn-blade { fill: var(--steel); stroke: var(--steel-d); stroke-width: 2.5; }
    .wn .wn-kn-pin, .wn .wn-kn-jaw { fill: var(--steel); stroke: var(--steel-d); stroke-width: 2; }
    .wn .wn-kn-b { transform-box: view-box; transform-origin: 0 0; transform: translate(1070px, 628px) rotate(42deg);
      transition: transform .3s cubic-bezier(.55, 0, .85, .35); }
    .wn.wn-g1 .wn-kn-b { transform: translate(1070px, 628px) rotate(0deg); }
    .wn .wn-flash { fill: none; stroke: var(--ac); stroke-width: 3; opacity: 0; transform-box: fill-box; transform-origin: 50% 50%; }
    .wn .wn-spark { fill: none; stroke: light-dark(#ffc21a, #ffe38a); stroke-width: 9; stroke-linecap: round;
      stroke-dasharray: .1 1.2; stroke-dashoffset: .1; opacity: 0; }
    .wn .wn-tape { fill: light-dark(#f6f8fa, #0f1530); stroke: var(--edge); stroke-width: 1.5; }
    .wn .wn-hole { fill: var(--edge); }
    .wn .wn-cell-b { fill: var(--surf); stroke: var(--edge); stroke-width: 1.5; }
    .wn .wn-cell.wn-var .wn-cell-b { fill: var(--tint); stroke: var(--ac); }
    .wn .wn-cell-t { fill: currentColor; font: 500 30px/1 var(--mono); }
    .wn .wn-cell.wn-var .wn-cell-t { fill: var(--ac); font-weight: 700; }
    .wn .wn-eqs { fill: var(--mut); font: 500 30px/1 var(--mono); }
    .wn .wn-slip-b { fill: var(--surf); stroke: var(--edge); stroke-width: 1.5; }
    .wn .wn-slip-perf { stroke: var(--edge); stroke-width: 2; stroke-dasharray: 4 5; }
    .wn .wn-slip-t { fill: currentColor; font: 500 30px/1 var(--mono); }
    .wn .wn-slip-x { fill: var(--ac); font-weight: 700; }
    .wn .wn-arr { fill: none; stroke: var(--ac); stroke-width: 4; stroke-linecap: round; stroke-dasharray: 1; stroke-dashoffset: 0; }
    .wn .wn-head { fill: var(--ac); }
    .wn .wn-node { fill: var(--surf); stroke: var(--ac); stroke-width: 3; }
    .wn .wn-node-t { fill: currentColor; font: 700 30px/1 var(--display); }
    .wn .wn-node-g { fill: var(--mut); font: 400 22px/1 var(--sans); }
    .wn .wn-next { fill: var(--ac); font: 600 22px/1 var(--sans); }
    .wn .wn-ntab { fill: none; stroke: var(--ac); stroke-width: 3; }
    .wn .wn-ntab-p { fill: var(--surf); }
    .wn .wn-ntab-t { fill: var(--ac); font: 700 24px/1 var(--mono); }
    .wn .wn-zoom { fill: none; stroke: var(--ac); stroke-width: 2.5; stroke-dasharray: 8 9; stroke-linecap: round; }
    .wn .wn-ghost-e { fill: none; stroke: var(--dim); stroke-width: 3; stroke-dasharray: 6 7; stroke-linecap: round; }
    .wn .wn-ghost { fill: var(--halo); stroke: var(--dim); stroke-width: 3; stroke-dasharray: 6 7; }
    .wn .cr-evb.wn-ev { position: absolute; width: 52px; height: 52px; border-width: 2px; border-radius: 12px; opacity: 1; }
    .wn .cr-evb.wn-ev svg { width: 30px; height: 30px; }
    .wn .cr-evb.wn-ev:not(:hover):not(:focus-visible):not(.cue) { color: var(--ac); background: var(--surf); border-color: var(--ac); }
    .wn .wn-ev-route { left: 826px; top: 614px; }
    .wn .wn-ev-release { left: 906px; top: 891px; }
    .wn .wn-ev-family { left: 832px; top: 250px; }
    .wn .wn-ev-eq { left: 1776px; top: 312px; }
    .wn .wn-ev-mem { left: 1668px; top: 426px; }
    .wn .wn-s1, .wn .wn-s2, .wn .wn-s3, .wn .wn-s4, .wn .wn-s5, .wn .wn-pre1, .wn .wn-pre4, .wn .wn-pre5 { transition: opacity .35s, visibility .35s; }
    .wn .wn-move { transition: transform .5s ease-in-out, opacity .35s, visibility .35s; }
    .wn:not(.wn-g1) .wn-s1, .wn:not(.wn-g2) .wn-s2, .wn:not(.wn-g3) .wn-s3, .wn:not(.wn-g4) .wn-s4, .wn:not(.wn-g5) .wn-s5,
    .wn.wn-g1 .wn-pre1, .wn.wn-g4 .wn-pre4, .wn.wn-g5 .wn-pre5 { opacity: 0; visibility: hidden; }
    .wn.wn-g5 .wn-move { transform: translateY(360px); }
    /* From the routing step on, the switch's graphics fade to about a third of their strength: their colours are mixed
       toward the board rather than lowering opacity, so the plates under its labels stay opaque. Its labels keep
       opacity 1 and turn the full-strength muted text colour (--mut-txt is resolved on .wn, before the mix below). */
    .wn .wn-swp :is(path, rect, circle, line, text) { transition: fill .6s ease .15s, stroke .6s ease .15s, opacity .35s, visibility .35s; }
    .wn.wn-g3 .wn-swp {
      --mut: color-mix(in srgb, light-dark(#59636e, #8b949e) 35%, var(--surf));
      --ac: color-mix(in srgb, light-dark(#374bbb, #7b8ae0) 35%, var(--surf));
      --dim: color-mix(in srgb, light-dark(#afb8c1, #3d444d) 35%, var(--surf));
      --edge: color-mix(in srgb, light-dark(#d0d7de, #30363d) 35%, var(--surf));
      --cu: color-mix(in srgb, light-dark(#a35a24, #d9935a) 35%, var(--surf));
      --cu-d: color-mix(in srgb, light-dark(#7a4019, #a8693a) 35%, var(--surf));
      --steel: color-mix(in srgb, light-dark(#d8dee4, #9aa4ae) 35%, var(--surf));
      --steel-d: color-mix(in srgb, light-dark(#6e7781, #3d444d) 35%, var(--surf));
      --knob: color-mix(in srgb, light-dark(#32383f, #4a525c) 35%, var(--surf));
      --knob-d: color-mix(in srgb, light-dark(#1f2328, #7d8590) 35%, var(--surf));
      --index: color-mix(in srgb, light-dark(#f6f8fa, #f6f8fa) 35%, var(--surf));
      --cable: color-mix(in srgb, light-dark(#8c959f, #6e7681) 35%, var(--surf));
      --cable-d: color-mix(in srgb, light-dark(#59636e, #3d444d) 35%, var(--surf));
      --plate: color-mix(in srgb, light-dark(#eef1f4, #1d242e) 35%, var(--surf)); }
    .wn.wn-g3 .wn-swp text { fill: var(--mut-txt); }
    .wn.wn-g3 .cr-evb.wn-ev.wn-ev-swp:not(:hover):not(:focus-visible):not(.cue) { color: var(--mut); border-color: var(--dim); transition: color .6s ease .15s, border-color .6s ease .15s; }
    .wn .wn-ptr { transform-box: view-box; transform-origin: 0 0; transform: translate(1070px, 822px) rotate(-90deg); transition: transform .6s ease-in-out; }
    .wn .wn-cell, .wn .wn-slip { transform-box: fill-box; transform-origin: 50% 0; }
    .wn .wn-node { transform-box: fill-box; transform-origin: 50% 50%; }
    @keyframes wn-draw { from { stroke-dashoffset: 1; } }
    @keyframes wn-fade { from { opacity: 0; } }
    @keyframes wn-seat { from { opacity: 0; transform: translateY(-44px); } 70% { opacity: 1; transform: translateY(4px); } }
    @keyframes wn-flash { from { opacity: 1; transform: scale(.6); } to { opacity: 0; transform: scale(2); } }
    /* After setup the knob visits seq, nseq and auto, holding at each, and returns to nseq. */
    @keyframes wn-sweep {
      0% { transform: translate(1070px, 822px) rotate(-90deg); }
      12.8%, 29.8% { transform: translate(1070px, 822px) rotate(-126deg); }
      42.6%, 57.4% { transform: translate(1070px, 822px) rotate(-90deg); }
      70.2%, 87.2% { transform: translate(1070px, 822px) rotate(-54deg); }
      100% { transform: translate(1070px, 822px) rotate(-90deg); } }
    @keyframes wn-spark { from { opacity: 1; stroke-dashoffset: .1; } to { opacity: 1; stroke-dashoffset: -1; } }
    @keyframes wn-blink3 { 0%, 25%, 40%, 48%, 63%, 82%, 97%, 100% { opacity: .28; } 32%, 55.5%, 89.5% { opacity: .9; } }
    @keyframes wn-travel { 0% { opacity: 0; transform: translateX(var(--from)); } 25% { opacity: 1; } 100% { opacity: 1; transform: translateX(0); } }
    @keyframes wn-pulse { 0%, 100% { opacity: .28; } 50% { opacity: .75; } }
    @keyframes wn-print { from { opacity: 0; transform: translateY(-14px); } }
    @keyframes wn-slide { from { opacity: 0; transform: translateX(-36px); } }
    @keyframes wn-fall { 0% { transform: translateY(0); } 80% { transform: translateY(368px); } 100% { transform: translateY(360px); } }
    @keyframes wn-node-in { from { opacity: 0; transform: scale(1.04); } }
    .wn[data-anim="1"] .wn-flash { animation: wn-flash .45s ease-out .26s; }
    .wn[data-anim="1"] .wn-latch-t { animation: wn-fade .35s ease-out .35s both; }
    .wn[data-anim="1"] .wn-ev-route { animation: wn-fade .3s ease-out .6s both; }
    .wn[data-anim="1"] .wn-lit.wn-stp { animation: wn-draw .4s ease-out .45s both; }
    .wn[data-anim="1"] .wn-lit.wn-cbl { animation: wn-draw .45s ease-out .8s both; }
    .wn[data-anim="1"] .wn-pre1 { transition-delay: 1.2s; }
    .wn[data-anim="1"] .wn-mod { animation: wn-seat .55s ease-out 1.3s both; }
    .wn[data-anim="1"] .wn-lamp-on { animation: wn-fade .3s ease-out 1.8s both; }
    .wn[data-anim="2"] .wn-ptr { animation: wn-sweep 2.35s ease-in-out .45s both; }
    .wn[data-anim="2"] .wn-spark-s { animation: wn-spark .45s ease-in .75s; }
    .wn[data-anim="2"] .wn-spark-n { animation: wn-spark .3s ease-in 1.45s; }
    .wn[data-anim="2"] .wn-spark-a { animation: wn-spark .45s ease-in 2.1s; }
    .wn[data-anim="2"] .wn-lamp-halo { animation: wn-blink3 2.35s linear .45s both; }
    .wn[data-anim="2"] .wn-late { animation: wn-fade .4s ease-out 2.95s both; }
    .wn[data-anim="3"] .wn-hl, .wn[data-anim="3"] .wn-bar { animation: wn-fade .3s ease-out both; }
    .wn[data-anim="3"] .wn-lit.wn-rt { animation: wn-draw .5s ease-out .2s both; }
    .wn[data-anim="3"] .wn-lit.wn-rt2 { animation: wn-draw .5s ease-out .7s both; }
    .wn[data-anim="3"] .wn-pel { animation: wn-travel .55s cubic-bezier(.2, .6, .35, 1) .8s both; }
    .wn[data-anim="3"] .wn-pel.wn-pel2 { animation: wn-travel .65s cubic-bezier(.2, .6, .35, 1) 1.25s both; }
    .wn[data-anim="3"] .wn-wlab, .wn[data-anim="3"] .wn-ev-family { animation: wn-fade .3s ease-out .7s both; }
    .wn[data-anim="3"] .wn-lamp-halo { animation: wn-pulse .5s ease-in-out 1.9s 2 both; }
    .wn[data-anim="4"] .wn-a4 .wn-arr { animation: wn-draw .4s ease-out both; }
    .wn[data-anim="4"] .wn-a4 .wn-head { animation: wn-fade .2s ease-out .35s both; }
    .wn[data-anim="4"] .wn-tape-g { animation: wn-fade .3s ease-out .3s both; }
    .wn[data-anim="4"] .wn-cell { animation: wn-print .3s ease-out both; animation-delay: calc(.45s + var(--i) * .12s); }
    .wn[data-anim="4"] .wn-slip-g { animation: wn-slide .45s ease-out 1.4s both; }
    .wn[data-anim="4"] .wn-ev-eq { animation: wn-fade .3s ease-out 1.2s both; }
    .wn[data-anim="4"] .wn-ev-mem { animation: wn-fade .3s ease-out 1.75s both; }
    .wn[data-anim="5"] .wn-node { animation: wn-node-in .45s ease-out both; }
    .wn[data-anim="5"] .wn-node-h { animation: wn-fade .3s ease-out 1.15s both; }
    .wn[data-anim="5"] .wn-move { animation: wn-fall .8s cubic-bezier(.5, 0, .6, 1) .35s both; }
    .wn[data-anim="5"] .wn-zoom-g { animation: wn-fade .4s ease-out both; }
    .wn[data-anim="5"] .wn-ghosts { animation: wn-fade .4s ease-out 1.3s both; }
    .wn.cr-still *, html.motion-off .wn * { animation: none !important; transition: none !important; }
    @media (prefers-reduced-motion: reduce) { .wn * { animation: none !important; transition: none !important; } }
  `,
  build: ({ h, s, stepper, head }) => {
    const rad = (deg) => (deg * Math.PI) / 180;
    const f = (v) => Math.round(v * 10) / 10;
    const at = (cx, cy, r, deg) => [f(cx + r * Math.cos(rad(deg))), f(cy + r * Math.sin(rad(deg)))];
    const text = (x, y, cls, content, extra = {}) => s("text", { x, y, class: cls, ...extra }, content);
    const MID = { "text-anchor": "middle" };
    const END = { "text-anchor": "end" };
    const NB = "\u00a0";
    const Y0 = 392;
    const HUB = { x: 684, y: Y0, r: 84 };
    const DIAL = { x: 1070, y: 822, r: 170 };
    const screw = (x, y, r) =>
      s(
        "g",
        { class: "wn-screw" },
        s("circle", { cx: x, cy: y, r }),
        s("path", { d: `M${f(x - r * 0.6)},${f(y + r * 0.35)} L${f(x + r * 0.6)},${f(y - r * 0.35)}` }),
      );

    // Code lines: leading spaces kept as no-break spaces, string literals (odd pieces between quotes) tinted.
    const Q = String.fromCharCode(34);
    const codeLines = (x, y, lines) =>
      lines.map((ln, i) => {
        const lead = ln.length - ln.trimStart().length;
        const parts = ln
          .trimStart()
          .split(Q)
          .map((p, k) => (k % 2 ? s("tspan", { class: "wn-str" }, Q + p + Q) : p))
          .filter((p) => p !== "");
        return s("text", { x, y: y + i * 33, class: "wn-code" }, NB.repeat(lead), ...parts);
      });

    // ---------- the formula (top left) ----------
    const smtLines = [
      "(declare-const x String)",
      '(assert (= (str.++ x "ab")',
      '           (str.++ "ba" x)))',
      "(assert (str.in_re x",
      '   (re.* (str.to_re "a"))))',
    ];
    const card = s(
      "g",
      { class: "wn-s3" },
      s("rect", { x: 96, y: 276, width: 464, height: 232, rx: 12, class: "wn-card" }),
      s("rect", { x: 102, y: 363, width: 456, height: 66, class: "wn-hl" }),
      s("rect", { x: 102, y: 431, width: 456, height: 64, class: "wn-hl" }),
      s("rect", { x: 96, y: 363, width: 6, height: 66, class: "wn-bar" }),
      s("rect", { x: 96, y: 431, width: 6, height: 64, class: "wn-bar" }),
      text(118, 312, "wn-card-t", "SMT-LIB"),
      ...codeLines(118, 354, smtLines),
    );

    // ---------- SMT core: a live line to the string-solver slot, a muted spur to the other theories ----------
    const wireIn = `M560,${Y0} H${HUB.x - HUB.r}`;
    const wireOut = `M${HUB.x + HUB.r},${Y0} H950`;
    const RX = 440;
    const spurFrom = at(HUB.x, HUB.y, HUB.r, 120);
    const JACKS = ["arithmetic", "bit-vectors", "arrays", "datatypes"];
    const spur = s(
      "g",
      { class: "wn-s3" },
      // One curve split at t = .35 (de Casteljau) so neither half's box reaches the code text above.
      s("path", { d: `M${spurFrom} C627.3,493.9 598.1,510.4 566.4,522.2`, class: "wn-spur" }),
      s("path", { d: `M566.4,522.2 C507.6,544 ${RX},549.7 ${RX},590 V776`, class: "wn-spur" }),
      text(RX - 20, 598, "wn-lab wn-halo", "other theories", END),
      ...JACKS.map((name, i) =>
        s(
          "g",
          {},
          s("circle", { cx: RX, cy: 630 + i * 46, r: 9, class: "wn-jack" }),
          text(RX - 20, 638 + i * 46, "wn-jack-t wn-halo", name, END),
        ),
      ),
    );
    const pellet = (cx, glyph, from, extra) =>
      s(
        "g",
        { class: `wn-pel wn-s3 wn-pre4${extra}`, style: `--from:${from}px` },
        s("rect", { x: cx - 20, y: Y0 - 20, width: 40, height: 40, rx: 12, class: "wn-pel-b" }),
        text(cx, Y0 + 9, "wn-pel-t wn-halo-b", glyph, MID),
      );

    // ---------- the string-solver slot, filled by nseq at setup ----------
    const slot = s(
      "g",
      { class: "wn-pre1" },
      s("rect", { x: 950, y: 292, width: 240, height: 200, rx: 18, class: "wn-slot" }),
      text(1070, 388, "wn-slot-t", "string solver", MID),
      text(1070, 420, "wn-slot-t", "slot", MID),
    );
    const mod = s(
      "g",
      { class: "wn-mod wn-s1" },
      s("rect", { x: 950, y: 292, width: 240, height: 200, rx: 18, class: "wn-modb" }),
      text(1070, 398, "wn-mod-t", "nseq", MID),
      text(1070, 436, "wn-mod-s", "strings, sequences", MID),
      text(1070, 462, "wn-mod-s", "and regexes", MID),
      // The two output slits leave with the intake arrows at step 5, when the dashed callout lines take over the
      // box's right edge.
      s(
        "g",
        { class: "wn-pre5" },
        s("rect", { x: 1186, y: 330, width: 10, height: 24, rx: 3, class: "wn-slit" }),
        s("rect", { x: 1186, y: 432, width: 10, height: 24, rx: 3, class: "wn-slit" }),
      ),
      s("circle", { cx: 978, cy: 320, r: 9, class: "wn-lamp-off" }),
    );
    const lamp = s(
      "g",
      { class: "wn-lamp-on wn-s1" },
      s("circle", { cx: 978, cy: 320, r: 19, class: "wn-lamp-halo" }),
      s("circle", { cx: 978, cy: 320, r: 9, class: "wn-lamp-core" }),
    );

    // ---------- the setup board: smt.string_solver as a rigged rotary switch ----------
    const POS = { empty: -162, seq: -126, nseq: -90, auto: -54, none: -18 };
    const stud = (name) => at(DIAL.x, DIAL.y, DIAL.r, POS[name]);
    const [sx, sy] = stud("seq");
    const [nx, ny] = stud("nseq");
    const [ax, ay] = stud("auto");
    const [ex, ey] = stud("empty");
    const [ox, oy] = stud("none");
    const strap = `M${sx},${sy} A${DIAL.r},${DIAL.r} 0 0 1 ${ax},${ay}`;
    const strapL = `M${nx},${ny} A${DIAL.r},${DIAL.r} 0 0 0 ${sx},${sy}`;
    const strapR = `M${nx},${ny} A${DIAL.r},${DIAL.r} 0 0 1 ${ax},${ay}`;
    const cable = `M${nx},${ny} V504`;
    // A knife latch on the cable, open until setup reads the switch: the blade pivots on HINGE, its tip seats at JAW.
    const HINGE = 628;
    const JAW = 572;
    const cableLo = `M${nx},${ny} V${HINGE}`;
    const cableHi = `M${nx},566 V504`;
    // A weld bead: an irregular, smoothed copper puddle (closed Catmull-Rom curve), rotated per contact.
    const WELD = [25, 21, 24, 20, 23, 26, 21, 24, 19, 23];
    const bead = (cx, cy, turn) => {
      const n = WELD.length;
      const p = WELD.map((r, k) => {
        const [x, y] = at(cx, cy, WELD[(k + turn) % n], k * (360 / n) + turn * 11);
        return [x, y];
      });
      const q = (k) => p[(k + n) % n];
      let d = `M${q(0)}`;
      for (let k = 0; k < n; k++) {
        const [p0, p1, p2, p3] = [q(k - 1), q(k), q(k + 1), q(k + 2)];
        const c1 = [f(p1[0] + (p2[0] - p0[0]) / 6), f(p1[1] + (p2[1] - p0[1]) / 6)];
        const c2 = [f(p2[0] - (p3[0] - p1[0]) / 6), f(p2[1] - (p3[1] - p1[1]) / 6)];
        d += ` C${c1} ${c2} ${p2}`;
      }
      return s("path", { d: `${d} Z`, class: "wn-bead" });
    };
    const studEl = (x, y) =>
      s(
        "g",
        { class: "wn-stud" },
        s("circle", { cx: x, cy: y, r: 15 }),
        s("path", { d: `M${f(x - 8)},${y} H${f(x + 8)}` }),
      );
    const board = s(
      "g",
      { class: "wn-swp" },
      s("rect", { x: 584, y: 552, width: 706, height: 440, rx: 18, class: "wn-board" }),
      s("rect", { x: 641, y: 511, width: 298, height: 55, rx: 11, class: "wn-tab-p" }),
      s("path", { d: "M640,556 V522 Q640,510 652,510 H928 Q940,510 940,522 V556", class: "wn-tab" }),
      text(660, 541, "wn-tab-t wn-halo-b", "smt.string_solver"),
      ...[
        [602, 570],
        [1272, 570],
        [602, 974],
        [1272, 974],
      ].map(([x, y]) => screw(x, y, 7)),
    );
    const tick = (deg) => {
      const [x1, y1] = at(DIAL.x, DIAL.y, 134, deg);
      const [x2, y2] = at(DIAL.x, DIAL.y, 143, deg);
      return s("line", { x1, y1, x2, y2, class: "wn-tick" });
    };
    // Revealed after the sweep: empty is wired to a stub solver, none to an open lead.
    const late = s(
      "g",
      { class: "wn-s2 wn-late" },
      tick(POS.empty),
      tick(POS.none),
      s("path", { d: `M${f(ex - 15)},${ey} H772`, class: "wn-lead" }),
      s("rect", { x: 612, y: 745, width: 160, height: 50, rx: 8, class: "wn-stub" }),
      text(692, 777, "wn-stub-t", "stub solver", MID),
      s("path", { d: `M${ox},${f(oy + 15)} V847`, class: "wn-lead" }),
      s("circle", { cx: ox, cy: 858, r: 11, class: "wn-open" }),
      text(ox, 902, "wn-tag wn-halo-b", "no solver", MID),
      studEl(ex, ey),
      studEl(ox, oy),
      text(836, 755, "wn-pos wn-off wn-halo-b", "empty", MID),
      text(ox, 738, "wn-pos wn-off wn-halo-b", "none", MID),
    );
    // A screwed blank plate marks the removed legacy solver.
    const plate = s(
      "g",
      { class: "wn-s2" },
      s("rect", { x: 612, y: 872, width: 280, height: 90, rx: 8, class: "wn-plate" }),
      ...[
        [627, 887],
        [877, 887],
        [627, 947],
        [877, 947],
      ].map(([x, y]) => screw(x, y, 6)),
      text(752, 910, "wn-plate-t", "legacy solver", MID),
      text(752, 940, "wn-plate-s", "removed in 5.5.0", MID),
    );
    const labels = s(
      "g",
      {},
      text(938, 652, "wn-pos wn-weld wn-halo-b", "seq", END),
      text(1040, 622, "wn-pos wn-weld wn-halo-b", "nseq", END),
      text(1040, 594, "wn-tag wn-halo-b", "default", END),
      text(1202, 652, "wn-pos wn-weld wn-halo-b", "auto"),
    );
    const latchLabel = s(
      "g",
      { class: "wn-s1 wn-latch-t" },
      text(1098, 587, "wn-note wn-halo-b", "read once,"),
      text(1098, 617, "wn-note wn-halo-b", "at setup"),
    );
    const knife = s(
      "g",
      {},
      s("rect", { x: nx - 13, y: 560, width: 26, height: 9, rx: 2, class: "wn-kn-jaw" }),
      s("rect", { x: nx - 13, y: 566, width: 5, height: 20, rx: 1.5, class: "wn-kn-jaw" }),
      s("rect", { x: nx + 8, y: 566, width: 5, height: 20, rx: 1.5, class: "wn-kn-jaw" }),
      s(
        "g",
        { class: "wn-kn-b" },
        s("rect", { x: -6, y: JAW - HINGE, width: 12, height: HINGE - JAW + 6, rx: 4, class: "wn-kn-blade" }),
      ),
    );
    // After setup, a spark runs from each welded contact over the strap and up the one cable into nseq.
    const spark = (d, cls) => s("path", { d, class: `wn-spark ${cls}`, pathLength: 1 });
    const sparks = [
      spark(`M${sx},${sy} A${DIAL.r},${DIAL.r} 0 0 1 ${nx},${ny} V504`, "wn-spark-s"),
      spark(`M${nx},${ny} V504`, "wn-spark-n"),
      spark(`M${ax},${ay} A${DIAL.r},${DIAL.r} 0 0 0 ${nx},${ny} V504`, "wn-spark-a"),
    ];
    const knob = s(
      "g",
      {},
      s("circle", { cx: DIAL.x, cy: DIAL.y, r: 64, class: "wn-knob-b" }),
      s("circle", { cx: DIAL.x, cy: DIAL.y, r: 56, class: "wn-knurl" }),
      s(
        "g",
        { class: "wn-ptr" },
        s("path", { d: "M-36,-26 Q-60,0 -36,26 L114,10 Q128,0 114,-10 Z", class: "wn-blade" }),
        s("path", { d: "M30,0 H108", class: "wn-index" }),
      ),
      s("circle", { cx: DIAL.x, cy: DIAL.y, r: 14, class: "wn-cap" }),
    );
    const sw = s(
      "g",
      { class: "wn-swp" },
      tick(POS.seq),
      tick(POS.nseq),
      tick(POS.auto),
      s("path", { d: cableLo, class: "wn-cable-d" }),
      s("path", { d: cableLo, class: "wn-cable" }),
      s("path", { d: cableHi, class: "wn-cable-d" }),
      s("path", { d: cableHi, class: "wn-cable" }),
      s("rect", { x: 1054, y: 545, width: 32, height: 15, rx: 4, class: "wn-grommet" }),
      knife,
      s("path", { d: cable, class: "wn-lit wn-cbl wn-s1", pathLength: 1 }),
      s("circle", { cx: nx, cy: HINGE, r: 7, class: "wn-kn-pin" }),
      s("circle", { cx: nx, cy: JAW, r: 13, class: "wn-flash" }),
      s("path", { d: strap, class: "wn-strap-d" }),
      bead(sx, sy, 0),
      bead(nx, ny, 3),
      bead(ax, ay, 7),
      s("path", { d: strap, class: "wn-strap" }),
      s("path", { d: strapL, class: "wn-lit wn-stp wn-s1", pathLength: 1 }),
      s("path", { d: strapR, class: "wn-lit wn-stp wn-s1", pathLength: 1 }),
      studEl(sx, sy),
      studEl(nx, ny),
      studEl(ax, ay),
      ...sparks,
      late,
      plate,
      labels,
      latchLabel,
      knob,
    );

    // ---------- intake: word equation tape and membership slip (they drop into the root node at step 5) ----------
    const TX = 1404;
    const tokens = ["X", "a", "b", "=", "b", "a", "X"];
    let cx = TX + 8;
    const cells = tokens.map((tok, i) => {
      if (tok === "=") {
        const g = s("g", { class: "wn-cell", style: `--i:${i}` }, text(cx + 15, 352, "wn-eqs", "=", MID));
        cx += 30 + 6;
        return g;
      }
      const g = s(
        "g",
        { class: `wn-cell${tok === "X" ? " wn-var" : ""}`, style: `--i:${i}` },
        s("rect", { x: cx, y: 318, width: 46, height: 46, rx: 6, class: "wn-cell-b" }),
        text(cx + 23, 352, "wn-cell-t", tok, MID),
      );
      cx += 46 + 6;
      return g;
    });
    const tapeEnd = cx - 6 + 8;
    const holes = [];
    for (let x = TX + 12; x < tapeEnd - 4; x += 20) holes.push(s("circle", { cx: x, cy: 309, r: 2.5, class: "wn-hole" }));
    const intake = s(
      "g",
      { class: "wn-move wn-s4" },
      s(
        "g",
        { class: "wn-tape-g" },
        text(TX, 288, "wn-lab wn-halo", "word equation"),
        s("rect", { x: TX, y: 300, width: tapeEnd - TX, height: 76, rx: 4, class: "wn-tape" }),
        ...holes,
      ),
      ...cells,
      s(
        "g",
        { class: "wn-slip-g" },
        text(TX, 412, "wn-lab wn-halo", "membership constraint"),
        s(
          "g",
          { class: "wn-slip" },
          s("rect", { x: TX, y: 424, width: 250, height: 56, rx: 6, class: "wn-slip-b" }),
          s("line", { x1: TX + 18, y1: 428, x2: TX + 18, y2: 476, class: "wn-slip-perf" }),
          s("text", { x: TX + 38, y: 463, class: "wn-slip-t" }, s("tspan", { class: "wn-slip-x" }, "X"), " ∈ a*"),
        ),
      ),
    );
    const arrows = s(
      "g",
      { class: "wn-a4 wn-s4 wn-pre5" },
      s("path", { d: "M1196,342 C1290,342 1300,338 1396,338", class: "wn-arr", pathLength: 1 }),
      s("path", { d: "M1196,444 C1290,444 1300,452 1396,452", class: "wn-arr", pathLength: 1 }),
      s("path", { d: "M1387,330 L1401,338 L1387,346 Z", class: "wn-head" }),
      s("path", { d: "M1387,444 L1401,452 L1387,460 Z", class: "wn-head" }),
    );

    // ---------- the root node of nseq's search tree, drawn as a close-up of nseq's inside ----------
    // The card appears only at step 5, well clear of the switch panel, tabbed "inside nseq"; dashed callout lines from
    // the nseq box's right corners to the card's top corners mark it as a magnified view of nseq. It is opaque and
    // painted before the intake, so the tape and the slip land on it (they drop 360 units, .wn-move).
    const zoom = s(
      "g",
      { class: "wn-s5 wn-zoom-g" },
      s("path", { d: "M1184.7,297.3 L1838.7,537.3", class: "wn-zoom" }),
      s("path", { d: "M1184.7,486.7 L1385.3,537.3", class: "wn-zoom" }),
    );
    const node = s(
      "g",
      { class: "wn-s5" },
      s("rect", { x: 1380, y: 532, width: 464, height: 336, rx: 18, class: "wn-node" }),
      s(
        "g",
        { class: "wn-node-h" },
        s("rect", { x: 1406, y: 496, width: 184, height: 44, class: "wn-ntab-p" }),
        s("path", { d: "M1404,536 V506 Q1404,494 1416,494 H1580 Q1592,494 1592,506 V536", class: "wn-ntab" }),
        text(1421, 524, "wn-ntab-t wn-halo-b", "inside nseq"),
        text(1404, 578, "wn-node-t", "Root node"),
        text(1404, 610, "wn-node-g", "the start of nseq's search tree"),
        text(1820, 578, "wn-next wn-halo-b", "next: open the node", END),
      ),
    );
    const ghosts = s(
      "g",
      { class: "wn-s5 wn-ghosts" },
      s("path", { d: "M1612,868 L1564,933", class: "wn-ghost-e" }),
      s("path", { d: "M1612,868 L1660,933", class: "wn-ghost-e" }),
      s("circle", { cx: 1556, cy: 944, r: 14, class: "wn-ghost" }),
      s("circle", { cx: 1668, cy: 944, r: 14, class: "wn-ghost" }),
    );

    const LABELS = [
      "Rigged switch. Z3's SMT core has a line to a vacant string-solver slot. Below it, a setup board for the option " +
        "smt.string_solver carries a rotary switch whose positions seq, nseq and auto are welded by a copper strap to " +
        "one thick cable that runs up into the slot; the knob points at nseq, the default, and a knife latch on the " +
        "cable stands open.",
      "Setup reads the switch once: the latch snaps shut with the knob unmoved, the weld and the cable light, and nseq, " +
        "the solver for strings, sequences and regexes, drops into the slot with its lamp lit.",
      "A screwed blank plate reads: legacy solver, removed in 5.5.0. The knob sweeps to seq, back to nseq and on to " +
        "auto; at every stop a spark runs over the weld and up the same cable into nseq, which stays installed. Then " +
        "the switch's other two positions appear: empty, wired to a stub solver, and none, an open lead with no solver.",
      "The example formula arrives as an SMT-LIB script. The SMT core routes its equality and its membership along the " +
        "line labelled seq-family atoms to nseq; the other theories (arithmetic, bit-vectors, arrays, datatypes) hang " +
        "dark off the core, and the switch panel, its job done, fades to grey.",
      "nseq's intake: the equality becomes the word equation X a b = b a X on a tape, a cell per token, and the " +
        "membership becomes the slip X in a-star.",
      "The tape and the slip drop into the root node, the start of nseq's search tree, on a card tabbed inside nseq: " +
        "a close-up of nseq's inside, joined to the nseq box by dashed callout lines. The card reads: next, open the node.",
    ];
    const fig = h(
      "svg",
      { class: "wn-fig", viewBox: "0 0 1920 1080", role: "img", "aria-label": LABELS[0] },
      board,
      spur,
      s("path", { d: wireIn, class: "wn-wire wn-s3" }),
      s("path", { d: wireOut, class: "wn-wire" }),
      s("path", { d: wireIn, class: "wn-lit wn-rt wn-s3", pathLength: 1 }),
      s("path", { d: wireOut, class: "wn-lit wn-rt2 wn-s3", pathLength: 1 }),
      pellet(872, "=", -104, ""),
      pellet(920, "∈", -152, " wn-pel2"),
      card,
      s("rect", { x: HUB.x - HUB.r, y: HUB.y - HUB.r, width: 2 * HUB.r, height: 2 * HUB.r, rx: HUB.r, class: "wn-hub" }),
      text(HUB.x, Y0 + 10, "wn-hub-t", "SMT core", MID),
      text(858, 328, "wn-wlab wn-halo wn-s3", "seq-family", MID),
      text(858, 358, "wn-wlab wn-halo wn-s3", "atoms", MID),
      sw,
      zoom,
      slot,
      mod,
      lamp,
      s("g", { class: "wn-swp" }, s("rect", { x: 1052, y: 488, width: 36, height: 16, rx: 4, class: "wn-socket" })),
      node,
      ghosts,
      intake,
      arrows,
    );

    const evFamily = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 153,
      lines: [
        "+    theory_nseq::theory_nseq(context& ctx) :",
        "+        theory(ctx, ctx.get_manager().mk_family_id(\"seq\")),",
        "+        m_seq(m),",
      ],
      mark: [154],
      note: "theory_nseq is the theory of the seq family, which holds string, sequence and regex terms.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L153-L155",
    });
    const evRoute = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/smt_setup.cpp",
      file: "src/smt/smt_setup.cpp",
      first: 763,
      lines: [
        "+        if (m_params.m_string_solver == \"seq\" || m_params.m_string_solver == \"nseq\" ||",
        "+            m_params.m_string_solver == \"auto\") {",
        "+            setup_nseq();",
        "+        }",
      ],
      mark: [765],
      note: "The values seq, nseq and auto take one branch: setup_nseq registers theory_nseq.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/smt_setup.cpp?plain=1#L763-L766",
    });
    const evRelease = window.CracktroDeck.evidence({
      kind: "markdown",
      title: "RELEASE_NOTES.md: Version 5.5.0",
      file: "RELEASE_NOTES.md",
      first: 6,
      lines: [
        "This release makes `theory_nseq` the default sequence and string solver and",
        "removes the legacy `theory_seq`. The new solver uses a generic, plugin-based",
        "search-tree engine, with separate constraint modules called facets. This",
      ],
      mark: [6, 7],
      note: "Release 5.5.0 makes theory_nseq the default sequence and string solver and removes the legacy theory_seq.",
      href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L6-L8",
    });
    const evEq = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #12199 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 435,
      lines: [
        "+            proof_ref_vector used(m);",
        "+            expr_ref_vector lhs = tokenize(dep, e1, &used);",
        "+            expr_ref_vector rhs = tokenize(dep, e2, &used);",
      ],
      mark: [436, 437],
      note: "new_eq_eh tokenizes both sides of a sequence equality into the two sides of one word equation.",
      href: "https://github.com/Z3Prover/z3/blob/91af5d37973d7bcdff95cfca58025840f22f47c7/src/smt/theory_nseq.cpp?plain=1#L435-L437",
    });
    const evMem = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 523,
      lines: [
        "+        if (m_seq.str.is_in_re(e, e1, e2)) {",
        "+            ensure_enode(e1);",
        "+            // Membership facets interpret predicate lambdas without activating array theory.",
        "+            unsigned idx = mk_dep(assumption(lit));",
        "+            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);",
        "+            expr* re = is_true ? e2 : m_seq.re.mk_complement(e2);",
        "+            seq::view mv = seq::view::membership(re, m);",
      ],
      mark: [523, 528],
      note: "assign_eh takes an assigned str.in_re literal; a false literal enters with the complemented regex.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L523-L529",
    });
    const place = (btn, cls) => {
      btn.classList.add("wn-ev", ...cls.split(" "));
      return btn;
    };

    const el = h(
      "section",
      { class: "slide wn" },
      head("Features · where strings go", "seq, nseq or auto: string equalities and memberships land in nseq's root node"),
      fig,
      place(evRoute, "wn-ev-route wn-ev-swp wn-s1"),
      place(evRelease, "wn-ev-release wn-ev-swp wn-s2"),
      place(evFamily, "wn-ev-family wn-s3"),
      place(evEq, "wn-ev-eq wn-s4 wn-move"),
      place(evMem, "wn-ev-mem wn-s4 wn-move"),
    );

    const steps = stepper(5, {
      el,
      describe: [
        "Setup reads the switch once: the knife latch snaps shut with the knob still on nseq, the default; the weld and the cable light and nseq drops into the string solver slot, its lamp lit.",
        "A screwed plate marks the legacy solver, removed in 5.5.0; the knob sweeps seq, nseq and auto, a spark runs over the weld into nseq at each stop and nseq stays installed; then empty, wired to a stub solver, and none, with no solver, appear.",
        "The SMT-LIB card arrives and the SMT core routes its equality and membership, both seq-family atoms, along the line to nseq; the other theories hang dark off the core, and the switch, its job done, fades to grey.",
        "nseq takes both in: the equality prints as the word equation X a b = b a X, a cell per token, and the membership as the slip X ∈ a*.",
        "The tape and the slip drop into the root node, the start of nseq's search tree, on a card tabbed inside nseq: a close-up of nseq's inside, joined to the nseq box by dashed callout lines; the card points to the next slide: open the node.",
      ],
      onStep(step, total, { direction, instant }) {
        for (let k = 1; k <= total; k++) el.classList.toggle(`wn-g${k}`, step >= k);
        const animate = step > 0 && direction > 0 && !instant && !window.CracktroDeck.reducedMotion();
        if (animate) el.dataset.anim = String(step);
        else delete el.dataset.anim;
        fig.setAttribute("aria-label", LABELS.slice(0, step + 1).join(" "));
      },
    });

    return {
      group: "features",
      el,
      notes: [
        "What: Where strings go inside Z3. The option smt.string_solver is read once, at setup, before any atom is internalized (context::setup_context returns early once configured): setup_seq_str sends seq, nseq and auto down one branch, setup_nseq, which installs theory_nseq; empty installs a stub solver (theory_seq_empty), none no string solver, and any other value is rejected. Release 5.5.0 removed the legacy theory_seq and kept seq as an alias for nseq. Then the SMT core routes the formula's equality and membership, both of the seq family, to nseq: new_eq_eh tokenizes the equality into a word equation in the root node's eq_facet (the tape writes the script's variable x as X, the deck's notation for variables), and assign_eh adds the membership to its mem_facet. The root node belongs to nseq itself (theory_nseq's constructor builds m_root with m_tree.mk_root()), so the card is drawn as a close-up of nseq's inside.",
        "Why: It gives nseq an address and a starting point before the band opens a search node. What empty's stub and none mean in full, the seq-regular pre-pass and the two entry paths come on string-solver-selection; the other intake handlers on theory-intake. A false membership enters with the complemented regex. Preprocessing can remove an equality before the core reports it, so the slide does not claim that every equality reaches the root.",
        "When: Quiet: the entry shows the SMT core, a vacant string-solver slot and the switch with its knife latch open and the knob on nseq, the default. Setup closes the latch with the knob unmoved and seats nseq; the legacy plate appears, the knob sweeps seq, nseq and auto over the weld with a spark reaching nseq at every stop, and the empty and none positions appear. Then the atoms are routed along the line marked seq-family atoms (the switch fades to grey), the intake is printed and it drops into the root node, on a card tabbed inside nseq that dashed callout lines mark as a close-up of nseq's inside. Outgoing question: how can one node hold an equation and a membership side by side? feature-one-tree answers with facet tiles on a node card.",
      ].join("\n"),
      ...steps,
    };
  },
});
