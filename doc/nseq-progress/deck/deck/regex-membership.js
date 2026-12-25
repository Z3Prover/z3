// One derivative per letter: ∅ refutes, a variable halts the scan (#regex-membership). A derivative board for (aa|b)*
// and a bridge of letter planks, both computed in the browser: a teaching model of nseq's scan, not nseq output. Type a
// word: each letter moves the marker by one derivative and stamps its plank with it; ∅ is a trapdoor, the gate at the
// end opens on a nullable derivative, and a capital (a variable) is fog where the walk halts.
// Steps: aab, aba, YaY, the letter count at the root and the checks on each search node, then the hook:
// X = Y·a·Y ∧ X ∈ (aa|b)*, measured once under default settings.
window.CracktroDeck.slide({
  id: "regex-membership",
  scope: true,
  css: `
.rm { position: absolute; inset: 0; box-sizing: border-box; padding: 44px 88px 76px; display: grid; grid-template-rows: auto minmax(0, 1fr); gap: 20px;
  font: 400 24px/1.35 var(--sans); color: var(--ink);
  --ink: light-dark(#1f2328, #e6edf3); --mute: light-dark(#59636e, #8b949e); --line: light-dark(#d0d7de, #2d3763); --edge: light-dark(#8c959f, #5b6aa8);
  --ac: light-dark(#0b6b71, #5fd3d9); --bad: light-dark(#b42318, #ff7b72); --var: light-dark(#8a5c00, #e3b341);
  --tint: light-dark(#f6f8fa, #1b2142); --acbg: light-dark(#dff3f4, #123c47); --badbg: light-dark(#fde8e6, #3a1d2a); --varbg: light-dark(#fff4d6, #3a2f12);
  --fog: light-dark(#ebe3c9, #574d2c); }
.rm .cr-head { gap: 10px; }
.rm .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
.rm .cr-head h2 { font: 700 56px/1.08 var(--display); letter-spacing: -.01em; }
.rm .cr-lede { max-width: 1600px; color: light-dark(#31373d, #c9d1d9); font: 400 28px/1.35 var(--sans); }
.rm-m { font-family: var(--mono); font-size: .92em; font-style: normal; }
.rm-body { display: grid; grid-template-columns: minmax(0, 1fr) 690px; grid-template-rows: minmax(0, 1fr) auto; gap: 18px 28px; min-height: 0; }
.rm-card { box-sizing: border-box; min-width: 0; min-height: 0; background: var(--surface); border: 1px solid var(--line); border-radius: 18px; }
.rm-left { position: relative; }
.rm-board { position: absolute; inset: 6px; width: calc(100% - 12px); height: calc(100% - 12px); }
.rm-sq { fill: var(--tint); stroke: var(--edge); stroke-width: 3; transition: fill .2s, stroke .2s; }
.rm-sq2 { fill: none; stroke: var(--edge); stroke-width: 2; transition: stroke .2s; }
.rm-sqg.on .rm-sq { fill: var(--acbg); stroke: var(--ac); stroke-width: 4; }
.rm-sqg.on .rm-sq2 { stroke: var(--ac); }
.rm-sqg.bad .rm-sq { fill: var(--badbg); stroke: var(--bad); }
.rm-pit { stroke: var(--bad); stroke-width: 2.5; }
.rm-sqg.on .rm-pit { stroke-width: 5; }
.rm-hb { fill: var(--badbg); }
.rm-hl { stroke: var(--bad); stroke-width: 2; opacity: .45; }
.rm-rx { font: 600 30px var(--mono); fill: var(--ink); text-anchor: middle; }
.rm-tag { font: 400 20px var(--mono); fill: var(--mute); text-anchor: middle; transition: fill .2s; }
.rm-sqg.on .rm-tag { fill: var(--ink); }
.rm-ghost { font: 500 21px var(--mono); fill: var(--mute); text-anchor: middle; opacity: 0; transition: opacity .5s; }
.rm[data-step="5"] .rm-ghost { opacity: 1; }
.rm-pitlab { font: 700 22px var(--mono); fill: var(--bad); text-anchor: middle; paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-e { fill: none; stroke: var(--edge); stroke-width: 3; transition: stroke .2s, stroke-width .2s; }
.rm-ah { fill: var(--edge); transition: fill .2s; }
.rm-elab { font: 700 26px var(--mono); fill: var(--ink); text-anchor: middle; paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-elab.sm { font-size: 20px; font-weight: 500; fill: var(--mute); }
.rm-eg.lit .rm-e, .rm-eg.focus .rm-e { stroke: var(--ac); }
.rm-eg.lit .rm-ah, .rm-eg.focus .rm-ah { fill: var(--ac); }
.rm-eg.focus .rm-e { stroke-width: 6; }
.rm-eg.bad .rm-e { stroke: var(--bad); stroke-width: 5; }
.rm-eg.bad .rm-ah { fill: var(--bad); }
.rm-mk circle { fill: var(--ac); stroke: var(--surface); stroke-width: 4; transition: fill .2s; }
.rm-mk.bad circle { fill: var(--bad); }
.rm-mk.var circle { fill: var(--var); }
.rm-mk path { display: none; fill: none; stroke: var(--surface); stroke-width: 4; stroke-linecap: round; stroke-linejoin: round; }
.rm-mk.ok .g-ok, .rm-mk.bad .g-bad, .rm-mk.var .g-var { display: inline; }
.rm-walk { grid-column: 1 / -1; display: grid; gap: 8px; padding: 12px 20px 14px; }
.rm-bridge { display: block; width: 100%; height: auto; }
.rm-cliff { fill: var(--tint); stroke: var(--edge); stroke-width: 2.5; }
.rm-clab { font: 500 20px var(--mono); fill: var(--mute); text-anchor: middle; }
.rm-rope { fill: none; stroke: var(--edge); stroke-width: 2.5; }
.rm-chasm { opacity: .85; }
.rm-ground { fill: none; stroke: var(--edge); stroke-width: 3; stroke-linecap: round; }
.rm-floor { fill: none; stroke: var(--bad); stroke-width: 4; stroke-linecap: round; }
.rm-chlab { font: 700 24px var(--mono); fill: var(--bad); paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-pkb { fill: var(--tint); stroke: var(--edge); stroke-width: 2.5; transition: stroke .2s; }
.rm-pkh { display: none; stroke: var(--bad); stroke-width: 3; stroke-dasharray: 9 6; }
.rm-lid { fill: var(--edge); transform-box: fill-box; transition: transform .4s cubic-bezier(.55, 0, .9, .5), fill .2s; }
.rm-lid.l { transform-origin: 0% 50%; }
.rm-lid.r { transform-origin: 100% 50%; }
.rm-pkl { font: 700 44px var(--mono); fill: var(--ink); text-anchor: middle; }
.rm-pkl.sm { font-size: 40px; }
.rm-stp { opacity: 0; transform-box: fill-box; transform-origin: 50% 50%; }
.rm-stp.on, .rm-pk.rd .rm-stp { opacity: 1; }
.rm-pk.rd .rm-stp { animation: rm-thud .34s ease-out both; }
@keyframes rm-thud { from { opacity: 0; transform: scale(1.45); } 55% { opacity: 1; } to { opacity: 1; transform: none; } }
.rm-stb { fill: var(--surface); stroke: var(--edge); stroke-width: 2; }
.rm-stb2 { display: none; fill: none; stroke: var(--ac); stroke-width: 1.5; }
.rm-stt { font: 600 20px var(--mono); fill: var(--ink); text-anchor: middle; }
.rm-stt.s17 { font-size: 17px; }
.rm-stt.s15 { font-size: 15px; }
.rm-stp.nul .rm-stb { stroke: var(--ac); }
.rm-stp.nul .rm-stb2 { display: inline; }
.rm-stp.nil .rm-stb { fill: var(--badbg); stroke: var(--bad); }
.rm-stp.nil .rm-stt { fill: var(--bad); font-weight: 700; }
.rm-pk.cur .rm-pkb { stroke: var(--ac); stroke-width: 4; }
.rm-pk.up .rm-pkl, .rm-pkl.vr { fill: var(--var); }
.rm-pk.hole .rm-pkb { stroke: var(--bad); }
.rm-pk.hole .rm-pkh { display: inline; }
.rm-pk.hole .rm-pkl { fill: var(--bad); }
.rm-pk.hole .rm-lid { fill: var(--bad); }
.rm-pk.open .rm-lid.l { transform: rotate(80deg); }
.rm-pk.open .rm-lid.r { transform: rotate(-80deg); }
.rm-pk.skip .rm-pkb, .rm-pk.ghost .rm-pkb { fill: none; stroke-dasharray: 9 6; }
.rm-pk.skip .rm-pkl, .rm-pk.ghost .rm-pkl { fill: var(--mute); font-weight: 500; }
.rm-pk.skip .rm-lid, .rm-pk.ghost .rm-lid { opacity: .35; }
.rm-gate { fill: var(--edge); transform-box: fill-box; transform-origin: 100% 100%; transition: transform .45s ease-out, fill .2s, opacity .4s; }
.rm-trk.lift .rm-gate { transform: rotate(90deg); fill: var(--ac); }
.rm-trk.shut .rm-gate { fill: var(--bad); }
.rm-vq { font: 500 20px var(--mono); fill: var(--mute); text-anchor: middle; }
.rm-vd { font: 700 22px var(--sans); text-anchor: middle; opacity: 0; transition: opacity .3s; }
.rm-vd.ok { fill: var(--ac); }
.rm-vd.no { fill: var(--bad); }
.rm-trk.lift .rm-vd.ok, .rm-trk.shut .rm-vd.no { opacity: 1; }
.rm-trk.dim .rm-endg .rm-cliff { fill: none; stroke-dasharray: 9 6; }
.rm-trk.dim .rm-gate { opacity: .35; }
.rm-fog, .rm-foglab { opacity: 0; transition: opacity .5s; pointer-events: none; }
.rm-fogb { fill: var(--fog); opacity: .62; }
.rm-foglab { font: 700 23px var(--mono); fill: var(--var); paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-trk.fogged .rm-fog, .rm-trk.fogged .rm-foglab { opacity: 1; }
.rm-trk.fogged .rm-vq { fill: light-dark(#59636e, #c9d1d9); }
.rm-ctl { display: flex; align-items: center; gap: 16px; min-height: 52px; }
.rm-lab { display: flex; align-items: center; gap: 12px; font: 600 22px var(--sans); color: var(--ink); }
.rm-in { box-sizing: border-box; width: 230px; height: 50px; padding: 0 14px; border: 2px solid var(--edge); border-radius: 10px;
  background: var(--surface); color: var(--ink); font: 600 28px var(--mono); }
.rm-in:focus-visible { outline: 3px solid var(--ac); outline-offset: 2px; }
.rm-ps { display: flex; gap: 8px; }
.rm-p { height: 46px; padding: 0 14px; border: 2px solid var(--line); border-radius: 10px; background: var(--tint); color: var(--ink); font: 600 24px var(--mono); cursor: pointer; }
.rm-p[aria-pressed="true"] { border-color: var(--ac); background: var(--acbg); }
.rm-p:focus-visible { outline: 3px solid var(--ac); outline-offset: 2px; }
.rm-hint { font: 400 20px var(--sans); color: var(--mute); }
.rm-cap { margin: 0 0 0 auto; font: 400 20px/1.3 var(--sans); color: var(--mute); }
.rm-right { padding: 18px 24px; overflow: hidden; }
.rm-f { display: none; align-content: start; gap: 12px; }
.rm[data-step="0"] .rm-f0, .rm[data-step="1"] .rm-f1, .rm[data-step="2"] .rm-f2, .rm[data-step="3"] .rm-f3, .rm[data-step="4"] .rm-f4, .rm[data-step="5"] .rm-f5 {
  display: grid; animation: rm-fade .45s ease both; }
@keyframes rm-fade { from { opacity: 0; transform: translateY(10px); } to { opacity: 1; transform: none; } }
.rm-f h3 { margin: 0; color: var(--ink); font: 700 30px/1.18 var(--display); }
.rm-f h3 .cr-evb, .rm-seal .cr-evb, .rm-vs .cr-evb { margin-left: 10px; vertical-align: middle; }
.rm-why { transition: opacity .35s; }
.rm.rm-wait .rm-why { opacity: 0; }
.rm-ite { display: block; width: 100%; height: auto; }
.rm-node { fill: var(--tint); stroke: var(--edge); stroke-width: 2; }
.rm-leaf { stroke: var(--edge); stroke-width: 2.5; }
.rm-leaf:not(.pit) { fill: var(--tint); }
.rm-leaf.acc { stroke: var(--ac); }
.rm-leaf.pit { stroke: var(--bad); }
.rm-ntx { font: 600 23px var(--mono); fill: var(--ink); text-anchor: middle; }
.rm-ntx.pit { fill: var(--bad); font-weight: 700; paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-yn { font: 500 18px var(--mono); fill: var(--mute); paint-order: stroke; stroke: var(--surface); stroke-width: 6px; stroke-linejoin: round; }
.rm-f p.rm-seal { margin: 0; padding: 10px 14px; border-left: 4px solid var(--ac); border-radius: 4px; background: var(--tint); color: var(--ink); font: 400 20px/1.35 var(--sans); }
.rm-tb { width: 100%; border-collapse: collapse; color: var(--ink); font: 400 22px/1.3 var(--sans); }
.rm-tb caption { caption-side: bottom; padding-top: 12px; text-align: left; color: var(--mute); font: 400 20px/1.3 var(--sans); }
.rm-tb th { padding: 0 14px 8px 0; border-bottom: 2px solid var(--line); color: var(--mute); text-align: left; font: 600 17px/1.2 var(--mono); letter-spacing: .05em; text-transform: uppercase; }
.rm-tb td { padding: 20px 14px 20px 0; border-bottom: 1px solid var(--line); vertical-align: middle; }
.rm-tb td.rm-cw { font: 700 28px/1 var(--mono); }
.rm-pill { display: inline-block; padding: 4px 14px; border: 2px solid var(--edge); border-radius: 999px; background: var(--surface); color: var(--ink); font: 600 22px/1.2 var(--mono); white-space: nowrap; }
.rm-pill.nul { border-color: var(--ac); box-shadow: inset 0 0 0 3px var(--surface), inset 0 0 0 5px var(--ac); }
.rm-ok, .rm-no { font-weight: 700; white-space: nowrap; }
.rm-ok { color: var(--ac); }
.rm-no { color: var(--bad); }
.rm-nd { display: grid; border: 2px solid var(--bad); border-radius: 14px; overflow: hidden; background: var(--surface); }
.rm-ndh { display: flex; align-items: baseline; flex-wrap: wrap; gap: 4px 12px; padding: 12px 16px; border-bottom: 1px solid var(--line); background: var(--tint); color: var(--mute); font: 400 19px/1.3 var(--sans); }
.rm-ndh b { color: var(--ink); font: 700 17px/1.3 var(--mono); letter-spacing: .06em; text-transform: uppercase; }
.rm-ndr { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 16px; border-bottom: 1px solid var(--line); color: var(--ink); font: 600 26px/1.25 var(--mono); }
.rm-ndr.dim { color: var(--mute); font: 400 20px/1.3 var(--sans); }
.rm-rsn { padding: 3px 10px; border: 2px solid var(--bad); border-radius: 8px; color: var(--bad); font: 700 17px/1.2 var(--mono); letter-spacing: .06em; text-transform: uppercase; }
.rm-ndf { padding: 14px 16px; background: var(--badbg); color: var(--bad); font: 700 22px/1.3 var(--sans); }
.rm-hd { display: flex; align-items: baseline; flex-wrap: wrap; gap: 6px 14px; }
.rm-hd small { color: var(--mute); font: 600 17px/1.2 var(--mono); letter-spacing: .05em; text-transform: uppercase; }
.rm-fl { color: var(--ink); font: 600 29px/1.25 var(--mono); white-space: nowrap; }
.rm-flow { display: block; width: 100%; height: auto; }
.rm-frm { fill: none; stroke: var(--line); stroke-width: 2; }
.rm-flab { font: 400 18px var(--sans); fill: var(--mute); }
.rm-fbad { font: 700 20px var(--sans); fill: var(--bad); }
.rm-flow .rm-e.bad { stroke: var(--bad); stroke-width: 3.5; }
.rm-flow .rm-ah.bad { fill: var(--bad); }
.rm-flow .rm-e.dash { stroke-dasharray: 7 6; }
.rm-ch { fill: var(--tint); stroke: var(--edge); stroke-width: 2; }
.rm-cht { font: 500 20px var(--sans); fill: var(--ink); text-anchor: middle; }
.rm-chs { font: 500 18px var(--mono); fill: var(--mute); text-anchor: middle; }
.rm-chg.root .rm-ch { fill: var(--badbg); stroke: var(--bad); stroke-width: 3; }
.rm-chg.root .rm-cht { font-weight: 700; }
.rm-chg.hi .rm-ch { fill: var(--acbg); stroke: var(--ac); stroke-width: 3.5; }
.rm-chg.hi .rm-cht { font-weight: 700; }
.rm-chg.hi .rm-chs { fill: var(--ac); }
.rm-chg.nx .rm-ch { stroke-dasharray: 3 5; }
.rm-chg.cmp .rm-ch { fill: none; stroke-dasharray: 8 6; }
.rm-vs { display: grid; grid-template-columns: auto minmax(0, 1fr); align-items: baseline; gap: 12px 18px; margin: 0; padding: 14px 18px;
  border: 1px solid var(--line); border-radius: 12px; }
.rm-f3 .rm-vs { gap: 18px; padding: 20px; }
.rm-vs dt { color: var(--mute); font: 600 17px/1.3 var(--mono); letter-spacing: .05em; text-transform: uppercase; }
.rm-vs dd { margin: 0; color: var(--ink); font: 400 23px/1.35 var(--sans); }
.rm-vs dd.rm-m { font-family: var(--mono); }
.rm-vs dd.var { color: var(--var); }
.rm-n { color: var(--ink); font: 700 28px/1.2 var(--display); }
.rm-f p.rm-ms { margin: 0; color: var(--ink); font: 600 18px/1.4 var(--mono); }
.rm-f h3.rm-q { color: var(--ac); font-size: 32px; }
.rm .cr-evb:not(:hover):not(:focus-visible):not(.cue) { opacity: 1; color: light-dark(#59636e, #c9d1d9); border-color: light-dark(#8c959f, #8b949e); }
.rm.cr-still *, html.motion-off .rm * { animation: none !important; transition: none !important; }
@media (prefers-reduced-motion: reduce) { .rm * { animation: none !important; transition: none !important; } }
`,
  build: ({ h, s, head, stepper, uid, url }) => {
    const D = window.CracktroDeck;

    // A teaching model of the scan, computed here: smart constructors, nullable and the Brzozowski derivative.
    const EMPTY = { k: "0" }, EPS = { k: "1" };
    const chr = c => ({ t: "c", c, k: c });
    const cat = (a, b) => (a === EMPTY || b === EMPTY ? EMPTY : a === EPS ? b : b === EPS ? a : { t: "cat", a, b, k: `(${a.k}.${b.k})` });
    const alt = (a, b) => (a === EMPTY ? b : b === EMPTY ? a : a.k === b.k ? a : { t: "alt", a, b, k: `(${a.k}|${b.k})` });
    const star = a => (a === EMPTY || a === EPS ? EPS : { t: "star", a, k: `(${a.k})*` });
    const nullable = r => r === EPS || r.t === "star" || (r.t === "cat" && nullable(r.a) && nullable(r.b)) || (r.t === "alt" && (nullable(r.a) || nullable(r.b)));
    const derive = (r, c) =>
      !r.t ? EMPTY
      : r.t === "c" ? (r.c === c ? EPS : EMPTY)
      : r.t === "alt" ? alt(derive(r.a, c), derive(r.b, c))
      : r.t === "star" ? cat(derive(r.a, c), r)
      : alt(cat(derive(r.a, c), r.b), nullable(r.a) ? derive(r.b, c) : EMPTY);
    const plain = r => r.t === "c" || (r.t === "cat" && plain(r.a) && plain(r.b));
    const part = r => (r.t === "alt" ? `(${show(r)})` : show(r));
    const show = r =>
      r === EMPTY ? "∅" : r === EPS ? "ε"
      : r.t === "c" ? r.c
      : r.t === "star" ? (r.a.t === "c" ? `${r.a.c}*` : `(${show(r.a)})*`)
      : r.t === "alt" ? `${show(r.a)}|${show(r.b)}`
      : plain(r) ? show(r.a) + show(r.b) : `${part(r.a)}·${part(r.b)}`;

    // The board: every state reachable from (aa|b)* by a, b or any other letter ("c" stands for the others).
    const R0 = star(alt(cat(chr("a"), chr("a")), chr("b")));
    const CLASSES = ["a", "b", "c"];
    const states = [R0], index = new Map([[R0.k, 0]]), delta = [];
    for (let i = 0; i < states.length; i++) {
      delta[i] = {};
      for (const c of CLASSES) {
        const d = derive(states[i], c);
        if (!index.has(d.k)) index.set(d.k, states.push(d) - 1);
        delta[i][c] = index.get(d.k);
      }
    }
    if (states.length !== 3 || states[2] !== EMPTY) throw new Error("regex-membership: the board expects three derivative states");
    const NAME = states.map(show);
    const classOf = ch => (ch === "a" || ch === "b" ? ch : "c");
    const isVar = ch => ch >= "A" && ch <= "Z";

    // The walk of a word: one hop per letter until ∅ (a trapdoor) or a variable (fog); nullability decides at the end.
    const traceOf = w => {
      const hops = [];
      let q = 0, end = "", at = w.length;
      for (let i = 0; i < w.length; i++) {
        const ch = w[i];
        if (isVar(ch)) { end = "var"; at = i; break; }
        const to = delta[q][classOf(ch)];
        hops.push({ ch, from: q, to });
        q = to;
        if (states[q] === EMPTY) { end = "empty"; at = i; break; }
      }
      if (!end) end = !w ? "idle" : nullable(states[q]) ? "accept" : "reject";
      return { w, hops, end, at, q };
    };

    // ---------- board geometry (viewBox 1000 x 376): two squares of 250 x 150 and the pit ----------
    const SW = 250, SH = 150;
    const REST = [[295, 172], [805, 172], [550, 338]];
    const EDGES = {
      "0>0": { P: [[170, 100], [92, 78], [92, 182], [170, 160]], L: [84, 140] },
      "0>1": { P: [[420, 96], [500, 50], [600, 50], [680, 96]], L: [550, 44] },
      "1>0": { P: [[680, 166], [600, 212], [500, 212], [420, 166]], L: [550, 238] },
      "0>2": { P: [[400, 206], [400, 282], [428, 314], [470, 314]], L: [352, 330], sm: true },
      "1>2": { P: [[700, 206], [700, 282], [672, 314], [630, 314]], L: [770, 330], sm: true },
    };
    const arrow = (P, len = 16, w = 8) => {
      const [x3, y3] = P[3], [x2, y2] = P[2], d = Math.hypot(x3 - x2, y3 - y2), ux = (x3 - x2) / d, uy = (y3 - y2) / d;
      const bx = x3 - ux * len, by = y3 - uy * len, f = v => +v.toFixed(1);
      return `M${x3} ${y3}L${f(bx - uy * w)} ${f(by + ux * w)}L${f(bx + uy * w)} ${f(by - ux * w)}Z`;
    };
    const bez = (P, t) => {
      const u = 1 - t;
      return [0, 1].map(k => u * u * u * P[0][k] + 3 * u * u * t * P[1][k] + 3 * u * t * t * P[2][k] + t * t * t * P[3][k]);
    };
    const lerp = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
    const ease = t => (t < 0.5 ? 2 * t * t : 1 - 2 * (1 - t) * (1 - t));
    const f1 = v => +v.toFixed(1);
    const hatch = name => s("pattern", { id: uid(name), width: 14, height: 14, patternUnits: "userSpaceOnUse", patternTransform: "rotate(45)" },
      s("rect", { class: "rm-hb", width: 14, height: 14 }), s("line", { class: "rm-hl", x1: 3, y1: 0, x2: 3, y2: 14 }));
    const glyphs = () => [
      s("path", { class: "g-ok", d: "M-9 1l6 6 12-13" }),
      s("path", { class: "g-bad", d: "M-7-7l14 14M7-7l-14 14" }),
      s("path", { class: "g-var", d: "M-5-8v16M5-8v16" }),
    ];

    const board = s("svg", {
      class: "rm-board", viewBox: "0 0 1000 376", role: "img",
      "aria-label": `Derivative board for ${NAME[0]}: the start square ${NAME[0]} is nullable, the square ${NAME[1]} is not, and the pit ∅ is empty. Letter a moves between the two squares, b loops on ${NAME[0]}, and b from ${NAME[1]} or any other letter falls into ∅.`,
    });
    board.append(s("defs", {}, hatch("hatch")));
    const square = (x, y, k) => {
      const g = s("g", { class: "rm-sqg" }, s("rect", { class: "rm-sq", x, y, width: SW, height: SH, rx: 22 }));
      if (nullable(states[k])) g.append(s("rect", { class: "rm-sq2", x: x + 9, y: y + 9, width: SW - 18, height: SH - 18, rx: 15 }));
      g.append(
        s("text", { class: "rm-rx", x: x + SW / 2, y: y + 46 }, NAME[k]),
        s("text", { class: "rm-tag", x: x + SW / 2, y: y + 76 }, nullable(states[k]) ? "nullable" : "not nullable"));
      return g;
    };
    const squares = [
      square(170, 56, 0),
      square(680, 56, 1),
      s("g", { class: "rm-sqg" }, s("rect", { class: "rm-pit", x: 470, y: 270, width: 160, height: 90, rx: 14, fill: url("hatch") }),
        s("text", { class: "rm-pitlab", x: 550, y: 302 }, `${NAME[2]} empty`)),
    ];
    // Shown on the held frame only, as a hint for the next slide.
    const ghosts = [s("text", { class: "rm-ghost", x: 295, y: 240 }, "even a's read"), s("text", { class: "rm-ghost", x: 805, y: 240 }, "odd a's read")];
    const start = s("g", {}, s("path", { class: "rm-e", d: "M220 4V50" }), s("path", { class: "rm-ah", d: arrow([[220, 4], [220, 4], [220, 30], [220, 56]]) }),
      s("text", { class: "rm-elab sm", x: 166, y: 34 }, "start"));
    const edges = new Map();
    for (const [id, e] of Object.entries(EDGES)) {
      const [i, j] = id.split(">").map(Number);
      const label = CLASSES.filter(c => delta[i][c] === j).map(c => (c === "c" ? "other" : c)).join(", ");
      edges.set(id, s("g", { class: "rm-eg" },
        s("path", { class: "rm-e", d: `M${e.P[0]}C${e.P[1]} ${e.P[2]} ${e.P[3]}` }),
        s("path", { class: "rm-ah", d: arrow(e.P) }),
        s("text", { class: `rm-elab${e.sm ? " sm" : ""}`, x: e.L[0], y: e.L[1] }, label)));
    }
    for (let i = 0; i < 2; i++) for (const c of CLASSES) if (!edges.has(`${i}>${delta[i][c]}`)) throw new Error("regex-membership: a derivative has no edge on the board");
    const edgeOf = hop => edges.get(`${hop.from}>${hop.to}`);
    const marker = s("g", { class: "rm-mk", transform: `translate(${REST[0]})` }, s("circle", { r: 20 }), ...glyphs());
    board.append(...squares, ...ghosts, start, ...edges.values(), marker);

    // ---------- the bridge: one plank per letter between two cliffs, over the ∅ pit (viewBox 1744 x 308) ----------
    const BW = 1744, BH = 308, TOP = 92, PH = 92, WY = TOP - 22, HOPH = 34, GROUND = 296, FALLY = GROUND - 21;
    const CLIFF = 220, ENDW = 240, GAP = 14;
    const bridge = s("svg", { class: "rm-bridge", viewBox: `0 0 ${BW} ${BH}`, role: "img" });
    const bridgeDefs = s("defs", {}, hatch("hatch2"),
      s("filter", { id: uid("fog"), x: "-10%", y: "-40%", width: "120%", height: "180%" }, s("feGaussianBlur", { stdDeviation: 9 })));
    const walker = s("g", { class: "rm-mk rm-wk" }, s("circle", { r: 18 }), ...glyphs());
    // A stamp shows the derivative left after the plank's letter: a double ring when nullable, red for ∅.
    const stamp = (cx, y, k, on, fs = 20) => {
      const t = NAME[k], w = Math.max(48, 20 + 0.6 * fs * [...t].length);
      const kind = states[k] === EMPTY ? " nil" : nullable(states[k]) ? " nul" : "";
      return s("g", { class: `rm-stp${kind}${on ? " on" : ""}` },
        s("rect", { class: "rm-stb", x: cx - w / 2, y, width: w, height: 30, rx: 15 }),
        s("rect", { class: "rm-stb2", x: cx - w / 2 + 4, y: y + 4, width: w - 8, height: 22, rx: 11 }),
        s("text", { class: `rm-stt${fs < 20 ? ` s${fs}` : ""}`, x: cx, y: y + 21 }, t));
    };
    const cliff = (x, w) => s("path", {
      class: "rm-cliff", d: `M${x} ${GROUND}V${TOP + 12}Q${x} ${TOP} ${x + 12} ${TOP}H${x + w - 12}Q${x + w} ${TOP} ${x + w} ${TOP + 12}V${GROUND}Z`,
    });
    const buildTrack = tr => {
      const ghost = tr.end === "idle", letters = ghost ? ["?", "?", "?"] : [...tr.w];
      const N = letters.length, P = Math.min(300, Math.floor((BW - 60 - CLIFF - ENDW - GAP) / N)), W = P - GAP;
      const fs = W < 120 ? 15 : W < 150 ? 17 : 20;
      const ox = Math.round((BW - (CLIFF + GAP + P * N + ENDW)) / 2);
      const px = i => ox + CLIFF + GAP + P * i, xE = px(N), xc = xE + ENDW / 2 + 12;
      const rope = (a, b) => s("path", { class: "rm-rope", d: `M${a} ${TOP + 14}H${b}M${a} ${TOP + PH - 14}H${b}` });
      const g = s("g", { class: "rm-trk" },
        s("rect", { class: "rm-chasm", x: ox + CLIFF, y: TOP + PH + 8, width: xE - ox - CLIFF, height: GROUND - TOP - PH - 8, fill: url("hatch2") }),
        cliff(ox, CLIFF),
        stamp(ox + CLIFF / 2, TOP + 20, 0, true),
        s("text", { class: "rm-clab", x: ox + CLIFF / 2, y: TOP + 84 }, "start"),
        rope(ox + CLIFF, px(0)));
      // The fog hides the way on, never the word: labels it would cover are drawn above it, at full contrast.
      const fogged = i => tr.end === "var" && i >= tr.at, above = [];
      const planks = letters.map((ch, i) => {
        const x = px(i), pg = s("g", { class: "rm-pk" },
          s("rect", { class: "rm-pkb", x, y: TOP, width: W, height: PH, rx: 12 }),
          s("rect", { class: "rm-pkh", x, y: TOP, width: W, height: PH, rx: 12, fill: url("hatch2") }),
          s("rect", { class: "rm-lid l", x, y: TOP - 4, width: W / 2, height: 9, rx: 4 }),
          s("rect", { class: "rm-lid r", x: x + W / 2, y: TOP - 4, width: W / 2, height: 9, rx: 4 }));
        const lab = s("text", { class: `rm-pkl${W < 150 ? " sm" : ""}${fogged(i) && isVar(ch) ? " vr" : ""}`, x: x + W / 2, y: TOP + 48 }, ch);
        if (fogged(i)) above.push(lab);
        else pg.append(lab);
        if (i < tr.hops.length) pg.append(stamp(x + W / 2, TOP + 56, tr.hops[i].to, false, fs));
        g.append(pg, rope(x + W, px(i + 1)));
        return pg;
      });
      const ask = s("text", { class: "rm-vq", x: xc, y: TOP + 40 }, "nullable?");
      if (tr.end === "var") above.push(ask);
      g.append(
        s("g", { class: "rm-endg" }, cliff(xE, ENDW),
          s("rect", { class: "rm-gate", x: xE + 12, y: TOP - 70, width: 14, height: 70, rx: 5 }),
          ...(tr.end === "var" ? [] : [ask]),
          s("text", { class: "rm-vd ok", x: xc, y: TOP + 82 }, "✓ a member"),
          s("text", { class: "rm-vd no", x: xc, y: TOP + 82 }, "✗ not a member")),
        s("path", { class: "rm-ground", d: `M${ox - 30} ${GROUND}H${xE + ENDW + 30}` }),
        s("path", { class: "rm-floor", d: `M${ox + CLIFF + 6} ${GROUND}H${xE - 6}` }),
        s("text", { class: "rm-chlab", x: ox + CLIFF + 14, y: GROUND - 14 }, "∅"));
      if (tr.end === "var") {
        const x0 = px(tr.at) - 10, x1 = xE + ENDW + 6, fw = x1 - x0;
        g.append(
          s("g", { class: "rm-fog", filter: url("fog") },
            s("rect", { class: "rm-fogb", x: x0, y: TOP - 22, width: fw, height: PH + 44, rx: 40 }),
            s("ellipse", { class: "rm-fogb", cx: x0 + fw * 0.3, cy: TOP - 16, rx: fw * 0.24, ry: 24 }),
            s("ellipse", { class: "rm-fogb", cx: x0 + fw * 0.72, cy: TOP - 12, rx: fw * 0.26, ry: 22 })),
          ...above,
          s("text", { class: "rm-foglab", x: x0 + 20, y: TOP - 40 }, `? the scan halts at ${tr.w[tr.at]}`));
      }
      return { g, planks, pos: i => (i < 0 ? ox + CLIFF - 46 : px(i) + W / 2), endX: xc };
    };
    let track = null;
    const setTrack = tr => {
      track = buildTrack(tr);
      bridge.replaceChildren(bridgeDefs, track.g, walker);
      bridge.setAttribute("aria-label", tr.end === "idle"
        ? `The walk: a start cliff stamped ${NAME[0]}, empty planks waiting for a word, and a gate that asks whether the last derivative is nullable.`
        : `The walk of ${tr.w}: one plank per letter, stamped with its derivative when read; a plank whose derivative is ∅ is a trapdoor into the pit, a variable is fog, and the gate asks whether the last derivative is nullable.`);
    };

    // ---------- controls and the live verdict ----------
    const input = h("input", { class: "rm-in", type: "text", maxLength: 10, spellcheck: false, autocomplete: "off", autocapitalize: "off" });
    const PRESETS = ["aab", "aba", "aaa", "YaY"];
    const presets = PRESETS.map(w => h("button", { type: "button", class: "rm-p", "aria-pressed": "false", onclick: () => setWord(w, true, false) }, w));
    const live = h("p", { class: "cr-live", role: "status" });
    const walk = h("div", { class: "rm-card rm-walk" },
      h("div", { class: "rm-ctl" },
        h("label", { class: "rm-lab" }, "Word", input),
        h("div", { class: "rm-ps", role: "group", "aria-label": "Example words" }, ...presets),
        h("span", { class: "rm-hint" }, "Capitals are variables"),
        h("p", { class: "rm-cap" }, "Computed here, in your browser: a teaching model, not nseq output.")),
      bridge,
      live);

    // ---------- the right panel: one headline and one visual per step ----------
    const RH = 40;
    const ite = s("svg", {
      class: "rm-ite", viewBox: "0 0 640 166", role: "img",
      "aria-label": `The derivative of ${NAME[0]} as a tree of tests on the next letter: if it is a, ${NAME[delta[0].a]}; else if it is b, ${NAME[delta[0].b]}; else ${NAME[delta[0].c]}.`,
    });
    const leaf = (x, y, w, k) => [
      s("rect", { class: `rm-leaf${states[k] === EMPTY ? " pit" : nullable(states[k]) ? " acc" : ""}`, x, y, width: w, height: RH, rx: 12, ...(states[k] === EMPTY ? { fill: url("hatch") } : {}) }),
      s("text", { class: `rm-ntx${states[k] === EMPTY ? " pit" : ""}`, x: x + w / 2, y: y + 28 }, NAME[k]),
    ];
    const test = (y, c) => [s("rect", { class: "rm-node", x: 0, y, width: 200, height: RH, rx: 20 }), s("text", { class: "rm-ntx", x: 100, y: y + 28 }, `next = ${c} ?`)];
    const link = (x1, y1, x2, y2, yes, lx, ly) => [
      s("path", { class: "rm-e", d: `M${x1} ${y1}L${x2} ${y2}` }),
      s("path", { class: "rm-ah", d: arrow([[x1, y1], [x1, y1], [x1, y1], [x2, y2]], 12, 6) }),
      s("text", { class: "rm-yn", x: lx, y: ly }, yes ? "yes" : "no"),
    ];
    ite.append(
      ...link(200, 24, 380, 24, true, 262, 15), ...link(100, 44, 100, 64, false, 114, 60),
      ...link(200, 84, 380, 84, true, 262, 75), ...link(100, 104, 100, 124, false, 114, 120),
      ...test(4, "a"), ...leaf(380, 4, 260, delta[0].a), ...test(64, "b"), ...leaf(380, 64, 260, delta[0].b), ...leaf(0, 124, 200, delta[0].c));

    // Where the scan sits: the letter count at the root first; with no conflict there, the checks of each search node in order.
    const flow = s("svg", {
      class: "rm-flow", viewBox: "0 0 640 252", role: "img",
      "aria-label": "Under default settings a letter count runs at the root first; a conflict there means no search node opens. With no conflict, each search node runs its checks in order: disequations, length abstractions (next slide), a precheck (do the memberships share a word?), the derivative scan (this walk), and witnesses, which run only as a completion.",
    });
    const chip = (x, y, w, label, sub, c) => s("g", { class: `rm-chg${c ? ` ${c}` : ""}` },
      s("rect", { class: "rm-ch", x, y, width: w, height: 42, rx: 21 }),
      s("text", { class: "rm-cht", x: x + w / 2, y: y + 28 }, label),
      ...(sub ? [s("text", { class: "rm-chs", x: x + w / 2, y: y + 62 }, sub)] : []));
    const join = (x1, x2, y, c = "") => [
      s("path", { class: `rm-e${c}`, d: `M${x1} ${y}H${x2 - 8}` }),
      s("path", { class: `rm-ah${c}`, d: arrow([[x1, y], [x1, y], [x1, y], [x2, y]], 11, 6) }),
    ];
    flow.append(
      s("rect", { class: "rm-frm", x: 1, y: 72, width: 638, height: 178, rx: 16 }),
      ...join(300, 342, 21, " bad"),
      s("text", { class: "rm-fbad", x: 350, y: 28 }, "✗ conflict: no node opens"),
      s("path", { class: "rm-e", d: "M150 42V64" }), s("path", { class: "rm-ah", d: arrow([[150, 42], [150, 42], [150, 42], [150, 72]], 11, 6) }),
      s("text", { class: "rm-flab", x: 166, y: 62 }, "no conflict: on each search node, in order"),
      ...join(176, 196, 107), ...join(428, 448, 107),
      s("path", { class: "rm-e", d: "M572 107H612V160H116V164" }), s("path", { class: "rm-ah", d: arrow([[116, 160], [116, 160], [116, 160], [116, 174]], 11, 6) }),
      ...join(216, 244, 195, " dash"),
      chip(0, 0, 300, "letter count at the root", "", "root"),
      chip(16, 86, 160, "disequations", "", ""),
      chip(196, 86, 232, "length abstractions", "next slide", "nx"),
      chip(448, 86, 124, "precheck", "any common word?", ""),
      chip(16, 174, 200, "derivative scan", "this walk", "hi"),
      chip(244, 174, 140, "witnesses", "completion only", "cmp"));

    const code = t => h("span", { class: "rm-m" }, t);
    const FORMULA = "X = Y·a·Y ∧ X ∈ (aa|b)*";

    const layers = [
      h("div", { class: "rm-f rm-f0" },
        h("h3", {}, "A derivative is the regex left after a letter",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #9965 · src/ast/rewriter/seq_derive.h",
            file: "src/ast/rewriter/seq_derive.h",
            first: 41,
            lines: [
              "+     * Symbolic derivative engine for regular expressions.",
              "+     *",
              "+     * Given a regex r, operator()(r) computes a symbolic derivative δ(r)",
              "+     * represented as an ITE-tree over character predicates (using de Bruijn",
              "+     * variable 0 for the character). Evaluating the ITE-tree for a concrete",
              "+     * character 'a' yields the classical Brzozowski derivative δ_a(r).",
              "+     *",
              "+     * The ITE-tree structure implicitly defines minterms (equivalence classes",
              "+     * of characters indistinguishable by the regex).",
            ],
            mark: [41, 43, 44, 48],
            note: "The class comment of seq::derive: one symbolic derivative as an ITE-tree whose leaves are the Brzozowski derivatives per class of characters.",
            href: "https://github.com/Z3Prover/z3/pull/9965/files#diff-7ea1d7045b12899363a97b3bed8f344938cfe9461762e706bcc055999478e759R41",
          })),
        ite,
        h("p", { class: "rm-seal" }, "In the Lean proof assistant, derivatives are proved sound and complete.",
          window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: Sequence and regex semantics (Z3SeqProofs)",
            file: "lean/README.md",
            first: 176,
            lines: [
              "The `Z3SeqProofs` library is a separate, growing Lean development providing",
              "the semantic backing for c3mv's sequence/regex engine (`src/ast/rewriter/",
              "seq_derive.*`, `src/ast/seq/seq_mem_facet.*`, `src/ast/rewriter/",
              "seq_range_predicate.*`): an `EffectiveBooleanAlgebra` (EBA) typeclass, a",
              "closed regex type `RE` with reference language semantics, Brzozowski",
              "derivatives (`null`/`derivative`) proved sound and complete against that",
              "semantics, a concrete EBA instance modeling `seq::range_predicate`",
            ],
            mark: [176, 177, 180, 181],
            note: "The Lean README introduces Z3SeqProofs as the semantic backing of the derivative engine and the mem facet, with derivatives and the nullable test (null) proved sound and complete.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L176-L182",
          }))),
      h("div", { class: "rm-f rm-f1" },
        h("h3", {}, "Out of letters: nullability decides",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
            file: "src/ast/seq/seq_mem_facet.cpp",
            first: 828,
            lines: [
              "+            if (!bad) {",
              "+                expr_ref nb = m_rw.is_nullable(cur);",
              "+                if (m_rw.m().is_false(nb)) {",
              "+                    n.set_conflict(stx::br_plugin_base, sm.m_dep);",
              "+                    return stx::simplify_result::conflict;",
              "+                }",
              "+                if (m_rw.m().is_true(nb)) {",
              "+                    f.remove(i, symbol(\"seq-mem-nullable\"));",
              "+                    changed = true;",
              "+                    continue;",
            ],
            mark: [829, 830, 831, 834, 835],
            note: "When the whole word was letters, the nullable test of the last derivative decides: false is a conflict, true removes the membership as satisfied.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L828-L837",
          })),
        h("table", { class: "rm-tb rm-why" },
          h("caption", {}, "Double ring: nullable, it accepts the empty word"),
          h("thead", {}, h("tr", {}, h("th", { scope: "col" }, "Word"), h("th", { scope: "col" }, "Last stamp"), h("th", { scope: "col" }, "Gate"))),
          h("tbody", {},
            h("tr", {}, h("td", { class: "rm-cw" }, "aab"), h("td", {}, h("span", { class: "rm-pill nul" }, NAME[0])), h("td", { class: "rm-ok" }, "✓ opens: a member")),
            h("tr", {}, h("td", { class: "rm-cw" }, "aaa"), h("td", {}, h("span", { class: "rm-pill" }, NAME[1])), h("td", { class: "rm-no" }, "✗ shut: not a member"))))),
      h("div", { class: "rm-f rm-f2" },
        h("h3", {}, "An empty derivative is a trapdoor",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
            file: "src/ast/seq/seq_mem_facet.cpp",
            first: 794,
            lines: [
              "+                VERIFY(u.str.is_unit(t, elem));",
              "+                // Keep concrete witness checks factored instead of distributing intersections over unions.",
              "+                cur = m.is_value(elem) ?",
              "+                    m_rw.get_derive()(derivative_kind::brzozowski_t, elem, cur) :",
              "+                    m_rw.mk_derivative(elem, cur);",
              "+                if (u.re.is_empty(cur)) {",
              "+                    n.set_conflict(stx::br_plugin_base, sm.m_dep);",
              "+                    return stx::simplify_result::conflict;",
              "+                }",
            ],
            mark: [796, 797, 798, 799],
            note: "Each leading unit of the word derives the regex, and an empty derivative is an immediate conflict whose dependency is the membership's.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L794-L802",
          })),
        h("div", { class: "rm-nd rm-why", role: "group", "aria-label": `A search node closed by a conflict whose reason is the membership aba ∈ ${NAME[0]}` },
          h("div", { class: "rm-ndh" }, h("b", {}, "Search node"), h("span", {}, "one case of the search, with its facts")),
          h("div", { class: "rm-ndr" }, h("span", {}, `aba ∈ ${NAME[0]}`), h("span", { class: "rm-rsn" }, "reason")),
          h("div", { class: "rm-ndr dim" }, "… the other facts of this case"),
          h("div", { class: "rm-ndf" }, "✗ conflict: the node closes"))),
      h("div", { class: "rm-f rm-f3" },
        h("h3", {}, "A variable halts the scan",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
            file: "src/ast/seq/seq_mem_facet.cpp",
            first: 786,
            lines: [
              "+            expr_ref cur(sm.m_view.m_state, m_rw.m());",
              "+            bool bad = false;",
              "+            expr* elem = nullptr;",
              "+            for (auto t : sm.m_str) {",
              "+                if (!u.str.is_unit(t)) { ",
              "+                    bad = true; ",
              "+                    break; ",
              "+                }",
            ],
            mark: [789, 790, 791, 792],
            note: "The scan reads the word's tokens from the left and stops at the first one that is not a single letter, such as a variable: no derivative is taken past it.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L786-L793",
          })),
        h("dl", { class: "rm-vs rm-why" },
          h("dt", {}, "Formula"), h("dd", { class: "rm-m" }, FORMULA),
          h("dt", {}, "Word of X"), h("dd", { class: "rm-m" }, "Y·a·Y"),
          h("dt", {}, "Halts at"), h("dd", { class: "var" }, code("Y"), ", with no letter read"),
          h("dt", {}, "Verdict"), h("dd", {}, "none: the membership stays open"))),
      h("div", { class: "rm-f rm-f4" },
        h("h3", {}, "A letter count at the root",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/smt/theory_nseq.cpp",
            file: "src/smt/theory_nseq.cpp",
            first: 1334,
            lines: [
              "+        seq::eq_tree::dep_tracker letter_dep = nullptr;",
              "+        if (!m.proofs_enabled() && m_ambient->mem_facet(*m_root).check_letter_conflict(m_ambient->eq_facet(*m_root), letter_dep)) {",
              "+            ++m_num_letter_refuted;",
              "+            report_conflict(letter_dep);",
              "+            return FC_CONTINUE;",
              "+        }",
            ],
            mark: [1335, 1337, 1338],
            note: "Under default settings (proofs off), final check runs this letter count on the root before the search tree solves, so a refutation here opens no search node. With proofs on it is skipped here, and the same count runs inside the search, on the first node.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L1334-L1339",
          }),
          ", then checks on each search node",
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
            file: "src/ast/seq/seq_mem_facet.cpp",
            first: 681,
            lines: [
              "+        eq_tree::dep_tracker letter_dep = nullptr;",
              "+        if (f.check_letter_conflict(ac.eq_facet_ref(), letter_dep)) {",
              "+            ++m_stats.m_num_letter_refuted;",
              "+            n.set_conflict(stx::br_plugin_base, letter_dep);",
              "+            return stx::simplify_result::conflict;",
              "+        }",
              "+        // Check length consequences before derivative products or witness search.",
              "+        for (unsigned i = f.qhead(); i < f.memberships().size(); ++i) {",
            ],
            mark: [684, 685, 687],
            note: "The order in code: a conflict closes the node at once, and lengths are checked before derivative products or witness search.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L681-L688",
          })),
        flow),
      h("div", { class: "rm-f rm-f5" },
        h("div", { class: "rm-hd" }, h("div", { class: "rm-fl" }, FORMULA), h("small", {}, "default settings")),
        h("dl", { class: "rm-vs" },
          h("dt", {}, "This walk"), h("dd", { class: "var" }, "halts at ", code("Y"), ": no verdict"),
          h("dt", {}, "nseq"), h("dd", {}, h("span", { class: "rm-n" }, "unsat, 0 search nodes"),
            window.CracktroDeck.evidence({
              kind: "run",
              title: "z3 -st smt.string_solver=nseq · default settings",
              first: 1,
              href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/one-derivative-per-letter-refutes-a-variable-halts-the-scan.md",
              lines: [
                "(declare-const x String)",
                "(declare-const y String)",
                "(assert (str.in_re x (re.* (re.union (str.to_re \"aa\") (str.to_re \"b\")))))",
                "(assert (= x (str.++ y \"a\" y)))",
                "(check-sat)",
                "$ z3 -st smt.string_solver=nseq m6.smt2",
                "unsat",
                " :nseq-root-letter-count-refutations 1",
                " :num-allocs                         135077",
                " :num-checks                         1",
                " :rlimit-count                       607",
                " :seq-regular-steps                  221",
                " :seq-regular-unsupported            2",
                " :solve-eqs-elim-vars                1",
              ],
              mark: [7, 8, 13, 14],
              note: "Default settings (proofs off), one fresh process: the answer, then an unbroken run of the statistics, which print sorted by name. :nseq-root-letter-count-refutations 1 is the letter count at the root refuting the formula. No :seq-stx-num-dfs-nodes line falls between :seq-regular-unsupported and :solve-eqs-elim-vars: an absent key counts as 0 search nodes.",
            })),
          h("dt", {}, "Refuted by"), h("dd", {}, "a letter count at the root")),
        h("p", { class: "rm-ms" }, "MEASURED · 1 run, build 3d30d3a1a · snapshot 2026-12-22"),
        h("h3", { class: "rm-q" }, "How can a letter count refute a word the walk cannot read?")),
    ];

    const root = h("section", { class: "slide rm" },
      head("Regex engine · memberships", "One derivative per letter: ∅ refutes, a variable halts the scan", ["Type a word: is it in ", code(NAME[0]), ", and where does the walk stop?"]),
      h("div", { class: "rm-body" }, h("div", { class: "rm-card rm-left" }, board), h("div", { class: "rm-card rm-right" }, ...layers), walk));

    // ---------- the walk, driven by the slide clock: the board marker and the walker hop together ----------
    const LEAD = 260, HOP = 600, END = 600, SETTLE = 200, IDLE = 250;
    let word = null, trace = traceOf(""), t0 = 0, running = false, typedAt = 0, phase = "", speak = false;
    setTrack(trace);
    const GLYPH = { accept: "ok", reject: "bad", empty: "bad", var: "var", idle: "" };
    const span = () => LEAD + trace.hops.length * HOP + (trace.end === "idle" ? 0 : END);
    const statusOf = tr =>
      tr.end === "accept" ? `${tr.w}: the walk ends on ${NAME[tr.q]}, which is nullable, so the word is a member.`
      : tr.end === "reject" ? `${tr.w}: the walk ends on ${NAME[tr.q]}, which is not nullable, so the word is not a member.`
      : tr.end === "empty" ? `${tr.w}: letter ${tr.at + 1} leaves ∅, a trapdoor, so the membership is refuted.`
      : tr.end === "var" ? `${tr.w}: ${tr.w[tr.at]} is a variable, so the scan halts after ${tr.at} letter${tr.at === 1 ? "" : "s"}, with no verdict.`
      : "";
    // j: the hop in flight (-1 before the first, K after the last); landed: its plank is reached; fin: the ending plays or is over.
    const render = (j, landed, fin, done) => {
      const tr = trace, K = tr.hops.length;
      const L = j < 0 ? 0 : j >= K ? K : landed ? j + 1 : j;
      const on = j < 0 ? 0 : j >= K ? tr.q : landed ? tr.hops[j].to : tr.hops[j].from;
      const failed = fin && (tr.end === "empty" || tr.end === "reject");
      squares.forEach((g, k) => g.setAttribute("class", `rm-sqg${k === on ? (failed ? " on bad" : " on") : ""}`));
      const look = new Map();
      for (let k = 0; k < L; k++) look.set(edgeOf(tr.hops[k]), "lit");
      if (j >= 0 && j < K) look.set(edgeOf(tr.hops[j]), tr.hops[j].to === 2 ? "bad" : "focus");
      if (fin && tr.end === "empty") look.set(edgeOf(tr.hops[K - 1]), "bad");
      edges.forEach(g => g.setAttribute("class", `rm-eg${look.has(g) ? ` ${look.get(g)}` : ""}`));
      const glyph = fin ? GLYPH[tr.end] : L > 0 && tr.hops[L - 1].to === 2 ? "bad" : "";
      marker.setAttribute("class", `rm-mk${glyph ? ` ${glyph}` : ""}`);
      walker.setAttribute("class", `rm-mk rm-wk${glyph ? ` ${glyph}` : ""}`);
      track.planks.forEach((p, i) => {
        const c = ["rm-pk"];
        if (tr.end === "idle") c.push("ghost");
        else {
          if (isVar(tr.w[i])) c.push("up");
          if (i < L) {
            c.push("rd");
            if (tr.hops[i].to === 2) c.push(fin ? "hole open" : "hole");
          } else if (j >= 0 && j < K && i === j) c.push("cur");
          if (fin && tr.end === "empty" && i > tr.at) c.push("skip");
        }
        p.setAttribute("class", c.join(" "));
      });
      const look2 = fin ? { accept: " lift", reject: " shut", empty: " dim", var: " fogged" }[tr.end] || "" : "";
      track.g.setAttribute("class", `rm-trk${look2}`);
      if (done) {
        root.classList.remove("rm-wait");
        // Steps are announced by describe(); the status speaks only for walks the audience starts.
        if (speak) live.textContent = statusOf(tr);
      }
    };
    const place = (j, u, e) => {
      const tr = trace, K = tr.hops.length;
      let p = REST[j < 0 ? 0 : tr.q];
      if (j >= 0 && j < K) {
        const hop = tr.hops[j], P = EDGES[`${hop.from}>${hop.to}`].P;
        p = u < 0.15 ? lerp(REST[hop.from], P[0], u / 0.15) : u < 0.85 ? bez(P, ease((u - 0.15) / 0.7)) : lerp(P[3], REST[hop.to], (u - 0.85) / 0.15);
      }
      marker.setAttribute("transform", `translate(${f1(p[0])} ${f1(p[1])})`);
      let x, y = WY;
      if (j < 0) x = track.pos(-1);
      else if (j < K) {
        const v = Math.min(1, u / 0.85), a = track.pos(j - 1), b = track.pos(j);
        x = a + (b - a) * ease(v);
        y = WY - HOPH * Math.sin(Math.PI * v);
      } else {
        const a = track.pos(K - 1);
        x = a;
        if (tr.end === "accept") {
          x = a + (track.endX - a) * ease(e);
          y = WY - 26 * Math.sin(Math.PI * e);
        } else if (tr.end === "reject" || tr.end === "var") x = a + 26 * Math.sin(Math.PI * e);
        else if (tr.end === "empty") y = e < 0.3 ? WY : WY + (FALLY - WY) * ((e - 0.3) / 0.7) ** 2;
      }
      walker.setAttribute("transform", `translate(${f1(x)} ${f1(y)})`);
    };
    const paint = dt => {
      const K = trace.hops.length, hopsEnd = LEAD + K * HOP, total = span(), done = dt >= total;
      let j, u = 0, e = 0;
      if (done) {
        j = K;
        e = 1;
      } else if (dt < LEAD) j = -1;
      else if (dt < hopsEnd) {
        j = Math.floor((dt - LEAD) / HOP);
        u = (dt - LEAD - j * HOP) / HOP;
      } else {
        j = K;
        e = (dt - hopsEnd) / END;
      }
      const fin = done || (j >= K && trace.end !== "idle");
      const key = `${j}:${u >= 0.85}:${fin}:${done}`;
      if (key !== phase) {
        phase = key;
        render(j, u >= 0.85, fin, done);
      }
      place(j, u, e);
      if (dt >= total + SETTLE) running = false;
    };
    const settle = () => {
      running = false;
      typedAt = 0;
      root.classList.remove("rm-wait");
      phase = "";
      paint(Infinity);
    };
    const syncPresets = () => presets.forEach((b, i) => b.setAttribute("aria-pressed", String(PRESETS[i] === word)));
    const load = w => {
      word = w;
      syncPresets();
      trace = traceOf(w);
      setTrack(trace);
      live.textContent = "";
      typedAt = 0;
      phase = "";
    };
    // Start a walk of w: animated from the slide clock, or settled at once (reduced motion, Back, still()).
    const setWord = (w, animate, fromStep) => {
      if (input.value !== w) input.value = w;
      load(w);
      speak = !fromStep;
      if (animate && !D.reducedMotion()) {
        root.classList.toggle("rm-wait", fromStep && trace.end !== "idle");
        t0 = D.now();
        running = true;
        paint(0);
      } else settle();
    };
    input.addEventListener("input", () => {
      const w = input.value.replace(/[^A-Za-z]/g, "").slice(0, 10);
      if (w !== input.value) input.value = w;
      root.classList.remove("rm-wait");
      if (w === word) return;
      load(w);
      speak = true;
      running = false;
      if (D.reducedMotion()) return settle();
      typedAt = D.now();
      paint(0);
    });
    // Keys typed into the word stay in the field; Enter walks now, Escape hands the keyboard back to the deck.
    input.addEventListener("keydown", e => {
      if (e.key === "Tab") return;
      e.stopPropagation();
      if (e.key === "Escape") {
        e.preventDefault();
        input.blur();
      } else if (e.key === "Enter") {
        e.preventDefault();
        setWord(word ?? "", true, false);
      }
    });

    const WORDS = ["", "aab", "aba", "YaY", "YaY", "YaY"];
    const st = stepper(5, {
      el: root,
      onStep: (i, n, { direction, instant }) => {
        const animate = direction > 0 && !instant && !D.reducedMotion();
        speak = false;
        if (WORDS[i] !== word) setWord(WORDS[i], animate, true);
        else if (!animate || !running) settle();
      },
      describe: [
        `The word aab crosses the bridge: its planks are stamped ${NAME[1]}, ${NAME[0]} and ${NAME[0]}; the last stamp is nullable, so the gate opens and aab is a member. A table sets it beside aaa, whose last stamp ${NAME[1]} is not nullable, so the gate stays shut.`,
        `The word aba: after a, the letter b leaves ∅, so its plank is a trapdoor and the walker drops into the pit. A search node card shows the membership aba ∈ ${NAME[0]} as the reason of the conflict that closes the node.`,
        `The word YaY comes from ${FORMULA}: Y is a variable, drawn as fog, so the walk halts on the start cliff with no letter read; the membership stays open, with no verdict.`,
        "A flow diagram: under default settings a letter count runs at the root first, and a conflict there means no search node opens. With no conflict, each search node runs its checks in order: disequations, length abstractions (next slide), a precheck that asks whether the memberships share a word, the derivative scan (this walk), and witnesses, which run only as a completion.",
        `Back to ${FORMULA} under default settings: the walk halts at Y with no verdict, while nseq, in one measured run, answers unsat with 0 search nodes, refuted by a letter count at the root. The two squares of the board are labelled even a's read and odd a's read. The slide asks how a letter count can refute a word the walk cannot read.`,
      ],
    });

    return {
      group: "regex-engine",
      notes:
        "What: A derivative board for (aa|b)* and a bridge of letter planks, computed in the browser: a teaching model, not nseq output. In nseq, seq::derive builds each derivative as an ITE tree over character predicates; the board's squares are its leaves. In the Lean proof assistant, Z3SeqProofs proves derivatives and the nullable test sound and complete against a reference semantics (lean/README.md). The walk is the derivative scan of mem_propagation::propagate: each leading letter derives the regex (Brzozowski for concrete letters; seq::monadic defaults to light Antimirov), ∅ is an immediate conflict whose dependency is the membership's, nullability decides when the letters run out, and a variable halts the scan. A dead state is refuted too (live_states::reachable_live, seq::is_dead); for (aa|b)* the only dead state is ∅. On each search node mem_propagation runs, in order: the disequation rules (only once the equations are solved and the memberships structurally satisfied: X ≠ w becomes X ∈ ¬w, and X ≠ Y over two different single-letter stars becomes |X| + |Y| > 0), the letter-count refutation and the length loop (the chip length abstractions), the precheck (view_witness::check: do a variable's memberships share a word; smt.seq.regex_precheck, on by default), then the scan. Witnesses run in mem_witness_split, a completion plugin tried only after the ordinary splits are exhausted; regex_witness covers ground words with a non-unit token or more than 256 tokens.\n" +
        "Why: m6, X = Y·a·Y ∧ X ∈ (aa|b)*, is unsat with 0 search nodes under default settings: with proofs off, theory_nseq::final_check_eh runs mem_facet::check_letter_conflict on the root before m_tree.solve() (:nseq-root-letter-count-refutations 1). With proof=true that root check is skipped: the search opens 1 node and the node's letter count refutes it (:seq-mem-letter-count-num-refuted 1, :seq-stx-num-dfs-nodes 1); the proof-dag slide owns that path. How a letter count refutes this formula, the parity of the letter a, opens length-abstraction.\n" +
        "When: Live: ask the room to type a word and predict whether it is a member and where the walk stops; Next walks aab, aba and YaY, shows the letter count at the root and the checks on each search node, then poses the question.",
      el: root,
      ...st,
      stepNav: true,
      enter(d) {
        typedAt = 0;
        st.enter(d);
      },
      leave() {
        if (root.contains(document.activeElement)) document.activeElement.blur();
        typedAt = 0;
        running = false;
      },
      still() {
        st.still();
      },
      tick() {
        const now = D.now();
        if (typedAt && now - typedAt >= IDLE) {
          typedAt = 0;
          t0 = now;
          running = true;
          phase = "";
        }
        if (running) paint(now - t0);
      },
      remaining() {
        const now = D.now();
        if (typedAt) return Math.max(1, IDLE - (now - typedAt)) + span() + SETTLE;
        return running ? Math.max(0, t0 + span() + SETTLE - now) : 0;
      },
    };
  },
});
