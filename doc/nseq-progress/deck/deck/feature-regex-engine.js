// Derivative states find a word; letter counts refute without one (#feature-regex-engine). A trace across four
// panels: one membership tile on a search node, b·X·X ∈ a*(bbb)*, read by the regex engine in turn: derivatives
// (a tree of tests on the next letter), views (each occurrence of X pinned to derivative states), the search over
// states (one state at a time; X = b fits), and letter counts drawn as punched cards on a light table. When the
// equation X = Y·Y·Y joins as a second card no column passes: the search panel greys out, its X = b a fit for the
// membership alone, and the node is refuted with both tiles as its reason.
// A worked example of the engine's steps, not a recorded run.
window.CracktroDeck.slide({
  id: "feature-regex-engine",
  scope: true,
  css: `
.fre { position: absolute; inset: 0; font: 400 24px/1.35 var(--sans); color: var(--ink);
  --ink: light-dark(#1f2328, #e6edf3); --mute: light-dark(#59636e, #8b949e); --line: light-dark(#d0d7de, #2d3763); --edge: light-dark(#8c959f, #5b6aa8);
  --ac: light-dark(#374bbb, #7b8ae0); --bad: light-dark(#b42318, #ff7b72); --var: light-dark(#8a5c00, #e3b341);
  --tint: light-dark(#f6f8fa, #1b2142); --acbg: light-dark(#e3e7fa, #1f2a5c); --badbg: light-dark(#fde8e6, #3a1d2a); }
.fre .cr-head { position: absolute; left: 88px; top: 40px; width: 1744px; gap: 10px; }
.fre .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
.fre .cr-head h2 { font: 700 56px/1.08 var(--display); letter-spacing: -.01em; }
.fre .cr-lede { max-width: 1600px; color: light-dark(#31373d, #c9d1d9); font: 400 28px/1.35 var(--sans); }
.fre-body { position: absolute; left: 88px; top: 248px; width: 1744px; height: 752px; }
.fre-svg { position: absolute; left: 0; top: 0; width: 1744px; height: 752px; overflow: visible; }
.fre-svg text { font-family: var(--sans); }
.fre-v { font-family: var(--mono); font-weight: 700; fill: var(--var); }
.fre-m { font-family: var(--mono); }
.fre-card { fill: var(--surface); stroke: var(--edge); stroke-width: 2; transition: stroke .35s; }
.fre-svg .fre-cap { font: 700 18px var(--sans); letter-spacing: .08em; fill: var(--mute); }
.fre-svg .fre-cap2 { font: 400 18px var(--sans); letter-spacing: 0; fill: var(--mute); }
.fre-tl { fill: var(--tint); stroke: var(--edge); stroke-width: 2; transition: fill .35s, stroke .35s; }
.fre-t1 .fre-tl, .fre-t2 .fre-tl { fill: var(--acbg); stroke: var(--ac); stroke-width: 3; }
.fre.t2 .fre-t1 .fre-tl { fill: var(--tint); stroke: var(--edge); stroke-width: 2; }
.fre-svg .fre-tt { font: 500 26px var(--mono); fill: var(--ink); text-anchor: middle; }
.fre-svg .fre-st { font: 500 22px var(--sans); fill: var(--mute); text-anchor: end; }
.fre-svg .fre-st.bad { font-weight: 700; fill: var(--bad); }
.fre-qb { fill: var(--surface); stroke: var(--edge); stroke-width: 2; }
.fre-svg .fre-qt { font: 500 24px var(--sans); fill: var(--ink); }
.fre-pan { fill: var(--surface); stroke: var(--line); stroke-width: 2; stroke-dasharray: 8 7; transition: stroke .35s; }
.fre-p.seen .fre-pan { stroke: var(--edge); stroke-dasharray: none; }
.fre-p.act .fre-pan { stroke: var(--ac); stroke-width: 3; }
.fre-p.bad .fre-pan { stroke: var(--bad); stroke-width: 3; }
.fre-svg .fre-pt { font: 700 26px var(--sans); fill: var(--mute); transition: fill .35s; }
.fre-p.seen .fre-pt { fill: var(--ink); }
.fre-p.off .fre-pan { fill: var(--tint); stroke: var(--line); stroke-width: 2; stroke-dasharray: 8 7; transition: fill .45s 1.2s, stroke .45s 1.2s; }
.fre-p.off .fre-pt { fill: var(--mute); transition: fill .45s 1.2s; }
.fre-svg .fre-ps { font: 400 20px var(--sans); fill: var(--mute); }
.fre-nd { fill: var(--tint); stroke: var(--edge); stroke-width: 2; transition: fill .35s, stroke .35s; }
.fre-nd.lit { fill: var(--acbg); stroke: var(--ac); stroke-width: 3; }
.fre-nd.nul { fill: var(--badbg); stroke: var(--bad); stroke-width: 3; }
.fre-nd.q { stroke-dasharray: 6 5; }
.fre.ctx .fre-nd.lit, .fre.ctx .fre-nd.nul { fill: var(--tint); stroke: var(--edge); stroke-width: 2; }
.fre-nd2 { fill: var(--tint); stroke: var(--edge); stroke-width: 1.5; }
.fre-nd.idle, .fre-nd2.idle { stroke: var(--line); }
.fre-dash { stroke-dasharray: 6 6; }
.fre-svg .fre-nt { font: 500 22px var(--mono); fill: var(--ink); text-anchor: middle; }
.fre-svg .fre-nt.sans { font: 500 20px var(--sans); }
.fre-e { fill: none; stroke: var(--edge); stroke-width: 2.5; stroke-linejoin: round; }
.fre-w { fill: none; stroke: var(--ac); stroke-width: 4; stroke-linejoin: round; transition: stroke .35s; }
.fre.ctx .fre-w { stroke: var(--edge); }
.fre-svg .fre-el { font: 400 18px var(--sans); fill: var(--mute); }
.fre-svg .fre-xl { font: 700 22px var(--mono); fill: var(--var); }
.fre-svg .fre-tg { font: 600 20px var(--sans); fill: var(--ink); }
.fre-svg .fre-note { font: 400 20px var(--sans); fill: var(--mute); }
.fre-svg .fre-nb { font: 400 18px var(--sans); fill: var(--bad); text-anchor: middle; transition: fill .35s; }
.fre.ctx .fre-nb { fill: var(--mute); }
.fre-ld { fill: none; stroke: var(--edge); stroke-width: 2; stroke-dasharray: 2 6; stroke-linecap: round; }
.fre-svg .fre-vd { font: 500 20px var(--mono); fill: var(--ink); }
.fre-svg .fre-vd2 { font: 400 18px var(--mono); fill: var(--mute); }
.fre-ok { fill: none; stroke: var(--ac); stroke-width: 3.5; stroke-linecap: round; stroke-linejoin: round; transition: stroke .35s; }
.fre.ctx .fre-ok { stroke: var(--mute); }
.fre-no { fill: none; stroke: var(--mute); stroke-width: 3; stroke-linecap: round; }
.fre.eq .fre-srch path { opacity: .4; transition: opacity .45s 1.2s, stroke .35s; }
.fre.eq .fre-srch .fre-nt, .fre.eq .fre-srch .fre-vd { fill: var(--mute); transition: fill .45s 1.2s; }
.fre-tag { fill: var(--surface); stroke: var(--edge); stroke-width: 2; }
.fre-svg .fre-tag-t { font: 500 20px var(--sans); fill: var(--ink); }
.fre-svg .fre-hd { font: 500 20px var(--mono); fill: var(--mute); }
.fre-svg .fre-dg { font: 600 20px var(--mono); fill: var(--ink); text-anchor: middle; }
.fre-lamp { fill: var(--ac); }
.fre-beam { fill: var(--ac); opacity: .3; transform-box: fill-box; transform-origin: 50% 0; transform: scaleY(0); transition: transform .45s ease-in var(--d, 0s); }
.fre-beam.in { transform: none; }
.fre-pc { fill: var(--tint); stroke: var(--edge); stroke-width: 2; fill-rule: evenodd; stroke-linejoin: round; transition: stroke .35s; }
.fre-c2m { transform: translateX(240px); transition: transform .6s cubic-bezier(.2, .7, .3, 1); }
.fre-c2m.in { transform: none; }
.fre-svg .fre-cl { font: 500 20px var(--mono); fill: var(--ink); }
.fre-floor { fill: var(--edge); }
.fre-spot { fill: var(--ac); }
.fre-stop { fill: none; stroke: var(--bad); stroke-width: 5; stroke-linecap: round; }
.fre-svg .fre-res { font: 600 20px var(--sans); fill: var(--ink); }
.fre-svg .fre-res2 { font: 400 20px var(--sans); fill: var(--mute); }
.fre-svg .fre-resb { font: 700 20px var(--sans); fill: var(--bad); }
.fre-ret { fill: none; stroke: var(--bad); stroke-width: 4; stroke-linejoin: round; }
.fre-mk-tr { color: var(--ac); }
.fre.ctx .fre-mk-tr { color: var(--edge); }
.fre-mk-n { color: var(--edge); }
.fre-mk-bad { color: var(--bad); }
.fre.done .fre-card { stroke: var(--bad); stroke-width: 3; }
.fre.done .fre-tile .fre-tl { fill: var(--badbg); stroke: var(--bad); stroke-width: 3; }
.fre.done .fre-pc { stroke: var(--bad); }
.fre [data-k] { opacity: 0; visibility: hidden; transition: opacity .45s, visibility 0s .45s; }
.fre [data-k].on { opacity: 1; visibility: visible; transition: opacity .45s var(--d, .05s), visibility 0s; }
.fre .cr-evb.fre-ev { position: absolute; width: 40px; height: 40px; border-radius: 10px; background: var(--surface); }
.fre .cr-evb.fre-ev svg { width: 24px; height: 24px; }
.fre .cr-evb.fre-ev[data-k]:not(.on) { opacity: 0; visibility: hidden; }
.fre .fre-ev-d { left: 304px; top: 168px; }
.fre .fre-ev-v { left: 708px; top: 168px; }
.fre .fre-ev-s { left: 1132px; top: 168px; }
.fre .fre-ev-c { left: 1688px; top: 168px; }
.fre .fre-ev-m { left: 1688px; top: 690px; }
.fre.fre-snap *, .fre.cr-still *, html.motion-off .fre * { animation: none !important; transition: none !important; }
@media (prefers-reduced-motion: reduce) { .fre * { animation: none !important; transition: none !important; } }
`,
  build: ({ h, s, head, stepper, uid, url }) => {
    const D = window.CracktroDeck;
    // Capitals are variables: amber, in the monospace face.
    const fx = t => t.split(/([XY])/).filter(Boolean).map(p => (p === "X" || p === "Y" ? s("tspan", { class: "fre-v" }, p) : p));
    const m = t => s("tspan", { class: "fre-m" }, t);
    const mf = t => s("tspan", { class: "fre-m" }, ...fx(t));
    const T = (x, y, cls, ...kids) => s("text", { x, y, class: cls }, ...kids);
    const R = (x, y, w, ht, cls, rx = 10) => s("rect", { x, y, width: w, height: ht, rx, class: cls });
    const P = (d, cls, mk) => s("path", mk ? { d, class: cls, "marker-end": url(mk) } : { d, class: cls });
    const mark = (name, cls, size) => {
      const el = D.aw.arrow(uid(name), "currentColor", size);
      el.setAttribute("class", cls);
      return el;
    };
    const tick = (x, y) => P(`M${x} ${y} l6 7 l12 -15`, "fre-ok");
    const cross = (x, y) => P(`M${x} ${y} l14 14 m0 -14 l-14 14`, "fre-no");

    const PANELS = [
      { x: 0, w: 360, n: "1 · Derivatives", sub: ["what one letter leaves"] },
      { x: 384, w: 380, n: "2 · Views", sub: ["variables pinned to states"] },
      { x: 788, w: 400, n: "3 · Search", sub: ["one state at a time"] },
      { x: 1212, w: 532, n: "4 · Letter counts", sub: ["the letter ", m("b"), ", modulo 3"] },
    ];
    const panels = PANELS.map(p =>
      s("g", { class: "fre-p" }, R(p.x + 1, 151, p.w - 2, 600, "fre-pan", 18), T(p.x + 24, 192, "fre-pt", p.n), T(p.x + 24, 222, "fre-ps", ...p.sub)),
    );

    const node = s(
      "g",
      {},
      R(1, 1, 1186, 114, "fre-card", 16),
      T(24, 36, "fre-cap", "SEARCH NODE ", s("tspan", { class: "fre-cap2", dx: 6 }, "worked example")),
      s("g", { class: "fre-tile fre-t1" }, R(24, 50, 400, 50, "fre-tl"), T(224, 84, "fre-tt", ...fx("b·X·X ∈ a*(bbb)*"))),
      s("g", { class: "fre-tile fre-t2", "data-k": 4 }, R(444, 50, 240, 50, "fre-tl"), T(564, 84, "fre-tt", ...fx("X = Y·Y·Y"))),
      s("text", { x: 1164, y: 84, class: "fre-st", "data-k": 0, "data-e": 5 }, "open"),
      s("text", { x: 1164, y: 84, class: "fre-st bad", "data-k": 5 }, "REFUTED · reason: both tiles"),
    );
    const question = s(
      "g",
      { "data-k": 5 },
      R(1213, 1, 530, 114, "fre-qb", 16),
      T(1236, 50, "fre-qt", "When a node is refuted, what does"),
      T(1236, 84, "fre-qt", "the SMT core get back?"),
    );

    // 1 · Derivatives: the first letter b enters a tree of tests on the next letter.
    const derive = s(
      "g",
      {},
      P("M265 100 V296", "fre-w", "mk-tr"),
      s("text", { x: 253, y: 270, class: "fre-el", "text-anchor": "end" }, "first letter ", m("b")),
      R(186, 302, 158, 42, "fre-nd lit"),
      T(265, 331, "fre-nt", "next = b?"),
      P("M265 344 V406", "fre-w", "mk-tr"),
      T(277, 382, "fre-el", "yes"),
      P("M186 323 H91 V406", "fre-e", "mk-n"),
      T(138, 314, "fre-el", "no"),
      R(205, 412, 120, 42, "fre-nd lit"),
      T(265, 441, "fre-nt", "bb(bbb)*"),
      R(16, 412, 150, 42, "fre-nd"),
      T(91, 441, "fre-nt", "next = a?"),
      P("M91 454 V516", "fre-e", "mk-n"),
      T(102, 492, "fre-el", "yes"),
      R(31, 522, 120, 42, "fre-nd"),
      T(91, 551, "fre-nt", "a*(bbb)*"),
      P("M166 433 H186 V516", "fre-e", "mk-n"),
      T(194, 494, "fre-el", "no"),
      R(162, 522, 48, 42, "fre-nd nul"),
      T(186, 551, "fre-nt", "∅"),
      T(186, 592, "fre-nb", "nothing left"),
    );

    // 2 · Views: after b, each occurrence of X is pinned to derivative states, not to a word.
    const views = s(
      "g",
      { "data-k": 1 },
      P("M325 433 H620", "fre-w", "mk-tr"),
      R(626, 412, 120, 42, "fre-nd lit"),
      T(686, 441, "fre-nt", "bb(bbb)*"),
      P("M686 454 V516", "fre-e", "mk-n"),
      T(700, 494, "fre-xl", "X"),
      R(656, 522, 60, 42, "fre-nd q"),
      T(686, 551, "fre-nt", "?"),
      P("M686 564 V626", "fre-e", "mk-n"),
      T(700, 604, "fre-xl", "X"),
      R(626, 632, 120, 42, "fre-nd"),
      R(630, 636, 112, 34, "fre-nd2", 7),
      T(686, 660, "fre-nt sans", "accepting"),
      T(404, 482, "fre-tg", "reach view"),
      T(404, 508, "fre-note", "ends at ?"),
      P("M524 490 H672", "fre-ld"),
      T(404, 592, "fre-tg", "membership view"),
      T(404, 618, "fre-note", "ends accepting"),
      P("M582 600 H672", "fre-ld"),
      T(404, 712, "fre-note", ...fx("Same X: both hold.")),
    );

    // 3 · Search: the unknown state is tried one live state at a time.
    const search = s(
      "g",
      { class: "fre-srch", "data-k": 2 },
      P("M716 543 H812 V453 H830", "fre-w", "mk-tr"),
      P("M716 543 H830", "fre-w", "mk-tr"),
      P("M812 543 V633 H830", "fre-e fre-dash", "mk-n"),
      R(836, 432, 130, 42, "fre-nd"),
      T(901, 461, "fre-nt", "bb(bbb)*"),
      R(836, 522, 130, 42, "fre-nd lit"),
      T(901, 551, "fre-nt", "b(bbb)*"),
      R(836, 612, 130, 42, "fre-nd idle"),
      R(840, 616, 122, 34, "fre-nd2 idle", 7),
      T(901, 641, "fre-nt", "(bbb)*"),
      // One state at a time: the verdicts land in order and the search stops at the first fit.
      s("g", { "data-k": 2, style: "--d: .4s" }, cross(984, 446)),
      s(
        "g",
        { "data-k": 2, style: "--d: .9s" },
        tick(982, 543),
        T(1010, 551, "fre-vd", ...fx("X = b")),
        s("text", { x: 1010, y: 578, class: "fre-vd2", "data-k": 2, "data-e": 4 }, ...fx("b·X·X = bbb")),
        s("text", { x: 1010, y: 578, class: "fre-vd2", "data-k": 4, style: "--d: 1.2s" }, ...fx("#b(X) = 1")),
      ),
      s("g", { "data-k": 2, style: "--d: 1.3s" }, T(984, 641, "fre-note", "not tried")),
      T(812, 712, "fre-note", "The disjunction is never built."),
      // Once the equation joins, the panel greys out: its fit satisfies the membership alone.
      s(
        "g",
        { "data-k": 4, style: "--d: 1.2s" },
        R(812, 330, 352, 84, "fre-tag", 12),
        T(832, 360, "fre-cap", "MEMBERSHIP ALONE"),
        T(832, 392, "fre-tag-t", mf("X = b"), " fails ", mf("X = Y·Y·Y")),
      ),
    );

    // 4 · Letter counts: punched cards on a light table. A column of light that reaches the floor is a remainder of
    // #b(X) modulo 3 that every card allows.
    const counts = s(
      "g",
      {},
      s(
        "g",
        { "data-k": 3 },
        T(1236, 306, "fre-hd", ...fx("#b(X)")),
        T(1544, 306, "fre-dg", "0"),
        T(1616, 306, "fre-dg", "1"),
        T(1688, 306, "fre-dg", "2"),
        R(1508, 316, 216, 12, "fre-lamp", 6),
        s(
          "g",
          {},
          s("rect", { x: 1522, y: 328, width: 44, height: 44, class: "fre-beam", "data-m": 3 }),
          s("rect", { x: 1594, y: 328, width: 44, height: 44, class: "fre-beam", "data-m": 3 }),
          s("rect", { x: 1666, y: 328, width: 44, height: 44, class: "fre-beam", "data-m": 3 }),
          s("rect", { x: 1594, y: 372, width: 44, height: 116, class: "fre-beam", style: "--d: .3s", "data-m": 3 }),
        ),
        P("M1520 372 H1724 V428 H1508 V384 Z M1594 384 H1638 V416 H1594 Z", "fre-pc"),
        T(1236, 394, "fre-cl", ...fx("b·X·X ∈ a*(bbb)*")),
        T(1236, 420, "fre-cl", ...fx("1 + 2·#b(X) ≡ 0")),
        R(1508, 596, 216, 10, "fre-floor", 3),
      ),
      s(
        "g",
        { "data-k": 3, "data-e": 4 },
        s("rect", { x: 1594, y: 488, width: 44, height: 108, class: "fre-beam", style: "--d: .6s", "data-m": 3 }),
      ),
      s(
        "g",
        { "data-k": 3, "data-e": 4, style: "--d: .9s" },
        s("ellipse", { cx: 1616, cy: 601, rx: 30, ry: 9, class: "fre-spot" }),
        s("text", { x: 1616, y: 636, class: "fre-vd", "text-anchor": "middle" }, ...fx("X = b")),
        T(1236, 628, "fre-res", "one column passes:"),
        T(1236, 654, "fre-res2", "a fit proves nothing"),
      ),
      s("g", { "data-k": 4 }, s("g", { class: "fre-c2m", "data-m": 4 }, P("M1520 488 H1724 V544 H1508 V500 Z M1522 500 H1566 V532 H1522 Z", "fre-pc"))),
      s(
        "g",
        { "data-k": 4 },
        T(1236, 510, "fre-cl", ...fx("X = Y·Y·Y")),
        T(1236, 536, "fre-cl", ...fx("#b(X) = 3·#b(Y) ≡ 0")),
        P("M1590 488 H1642", "fre-stop"),
        T(1236, 628, "fre-resb", "no column passes:"),
        T(1236, 654, "fre-resb", "conflict"),
        T(1236, 712, "fre-note", "Memberships drive the count; equations join."),
      ),
    );

    const back = P("M1290 150 V134 H1060 V122", "fre-ret", "mk-bad");
    back.setAttribute("data-k", "5");

    const SAY = [
      "A search node holds the tile b·X·X ∈ a*(bbb)*, a worked example. Its first letter b enters the derivative panel, a tree of tests on the next letter: if it is b, bb(bbb)* remains; else if it is a, a*(bbb)*; any other letter leaves ∅, which refutes. Three more panels wait: views, search and letter counts.",
      "Views: from bb(bbb)*, the first X must end at an unknown state ? (a reach view) and the second X must end accepting (a membership view); both hold for the same X.",
      "Search, one state at a time: for ? = bb(bbb)* no X fits; for b(bbb)* X = b fits, giving the word bbb, and the search stops there, so (bbb)* is not tried. The disjunction is never built.",
      "Letter counts for the letter b modulo 3, drawn as punched cards on a light table: the card b·X·X ∈ a*(bbb)* reads 1 + 2·#b(X) ≡ 0, one hole at remainder 1; light passes one column, which X = b fits, and a fit proves nothing.",
      "The tile X = Y·Y·Y joins as a second card, #b(X) = 3·#b(Y) ≡ 0, one hole at remainder 0: no column passes, a conflict found without building a word. Memberships drive the count; equations join. The search panel greys out, tagged membership alone: X = b, with #b(X) = 1, fails X = Y·Y·Y.",
      "The node is refuted, its reason both tiles. Next: when a node is refuted, what does the SMT core get back?",
    ];
    const svg = h(
      "svg",
      { class: "fre-svg", viewBox: "0 0 1744 752", width: "1744", height: "752", role: "img", "aria-label": SAY[0] },
      s("defs", {}, mark("mk-tr", "fre-mk-tr", 4.5), mark("mk-n", "fre-mk-n", 5), mark("mk-bad", "fre-mk-bad", 4.5)),
      ...panels,
      node,
      question,
      derive,
      views,
      search,
      counts,
      back,
    );

    const place = (btn, cls, k) => {
      btn.classList.add("fre-ev", cls);
      if (k) btn.setAttribute("data-k", String(k));
      return btn;
    };
    const evDerive = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #9965 · src/ast/rewriter/seq_derive.h",
      file: "src/ast/rewriter/seq_derive.h",
      first: 40,
      lines: [
        "+    /**",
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
      mark: [43, 44, 46],
      note: "The derivative is one if-then-else tree of tests on the next letter; evaluating it at a letter gives what remains after that letter.",
      href: "https://github.com/Z3Prover/z3/pull/9965/files#diff-7ea1d7045b12899363a97b3bed8f344938cfe9461762e706bcc055999478e759R40",
    });
    const evViews = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #10532 · src/ast/rewriter/seq_view.h",
      file: "src/ast/rewriter/seq_view.h",
      first: 10,
      lines: [
        "+    A view: a constraint on one sequence value, stated against a derivative",
        "+    automaton instead of as a concrete word.  Reading the value drives the",
        "+    automaton from m_state; the view holds when",
        "+",
        "+        m_target ? the run ends at m_target      (reach view)",
        "+                 : the end state is nullable     (membership view)",
        "+",
        "+    Views on the same value are conjunctive: the admissible values are the",
        "+    intersection of their languages.  See seq_monadic, which reports the",
        "+    decomposition it commits to as views.",
      ],
      mark: [14, 15, 17],
      note: "A reach view ends at a target state, a membership view at a nullable one, and all views on one value must hold.",
      href: "https://github.com/Z3Prover/z3/pull/10532/files#diff-6e8ddcb5ba80b3fceaabc67b98fecf58c3d8f6d1f61af0d1b5d8619d8bd8d6efR10",
    });
    const evSearch = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/seq/seq_monadic.h",
      file: "src/ast/seq/seq_monadic.h",
      first: 10,
      lines: [
        "+    Monadic decomposition for regex membership of sequence terms that",
        "+    are concatenations of variables and constant elements.",
        "+",
        "+    The solver never materializes the decomposition as a DNF and never",
        "+    builds `reach(q)` as a regex. Instead it explores the decomposition",
        "+    as a depth-first search tree over per-variable `seq::view`s and",
        "+    checks accumulated views with lazy product-reachability.",
      ],
      mark: [13, 14, 15],
      note: "The search walks the cases depth-first over views and never writes their disjunction out.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_monadic.h?plain=1#L10-L16",
    });
    const evCounts = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
      file: "src/ast/seq/seq_mem_facet.cpp",
      first: 120,
      lines: [
        "+    // For each chosen letter sigma and modulus m, profile_abs over-approximates",
        "+    // the possible #sigma(w) mod m for words in each regex R. Membership s in R",
        "+    // becomes c + sum_t a_t*n_t (mod m) in residues(R): literals determine c,",
        "+    // token multiplicities determine a_t, and each opaque token's n_t is free.",
        "+    // Equations add #sigma(lhs) - #sigma(rhs) == 0 (mod m).",
        "+    //",
        "+    // Try up to six letters and moduli 2..5, with at most 1,000,000 residue",
        "+    // assignments per pass. If none satisfies the rows, their joined dependencies",
        "+    // justify a conflict. A feasible assignment does not establish string",
        "+    // satisfiability; skipped/unsupported cases also remain inconclusive.",
      ],
      mark: [122, 124, 127, 128],
      note: "A membership becomes a row of allowed remainders and an equation a row ≡ 0; if no assignment fits every row, the joined rows justify a conflict, while a fit proves nothing.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L120-L129",
    });
    const evFirst = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/seq/seq_mem_facet.cpp",
      file: "src/ast/seq/seq_mem_facet.cpp",
      first: 198,
      lines: [
        "+                    rows.push_back(row);",
        "+                }",
        "+                if (rows.empty())",
        "+                    continue; // Equation-only refutation belongs to the abelian rule.",
      ],
      mark: [200, 201],
      note: "A pass in which no membership restricts the remainders is skipped: memberships drive the count, and equations join their rows.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_mem_facet.cpp?plain=1#L198-L201",
    });

    const root = h(
      "section",
      { class: "slide fre" },
      head(
        "Features · regex engine",
        "Derivative states find a word; letter counts refute without one",
        "Follow the membership tile through the engine.",
      ),
      h(
        "div",
        { class: "fre-body" },
        svg,
        place(evDerive, "fre-ev-d", 0),
        place(evViews, "fre-ev-v", 1),
        place(evSearch, "fre-ev-s", 2),
        place(evCounts, "fre-ev-c", 3),
        place(evFirst, "fre-ev-m", 4),
      ),
    );

    const shown = [...root.querySelectorAll("[data-k]")];
    const moved = [...root.querySelectorAll("[data-m]")];
    const ACTIVE = [0, 1, 2, 3, 3, -1];
    const st = stepper(5, {
      el: root,
      onStep: (i, n, meta) => {
        const { direction = 1, instant = false } = meta || {};
        root.classList.toggle("fre-snap", instant || direction < 0 || D.reducedMotion());
        for (const el of shown) {
          const k = Number(el.getAttribute("data-k"));
          const e = el.hasAttribute("data-e") ? Number(el.getAttribute("data-e")) : Infinity;
          el.classList.toggle("on", i >= k && i < e);
        }
        for (const el of moved) el.classList.toggle("in", i >= Number(el.getAttribute("data-m")));
        panels.forEach((p, j) => {
          p.classList.toggle("seen", i >= j);
          p.classList.toggle("act", ACTIVE[i] === j);
          p.classList.toggle("bad", j === 3 && i >= 5);
          p.classList.toggle("off", j === 2 && i >= 4);
        });
        root.classList.toggle("ctx", i >= 3);
        root.classList.toggle("t2", i === 4);
        root.classList.toggle("eq", i >= 4);
        root.classList.toggle("done", i >= 5);
        svg.setAttribute("aria-label", SAY.slice(0, i + 1).join(" "));
      },
      describe: [
        "The trace enters the views panel: after the constant b the state is bb(bbb)*. The first X must end at an unknown state ?, a reach view; the second X must end in an accepting state, a membership view; both views constrain the same X.",
        "The search tries the live states for ? one at a time: bb(bbb)* admits no X that fits both views; b(bbb)* admits X = b, giving the word bbb, and the search stops at this first fit, so (bbb)* is not tried. The disjunction of the cases is never built.",
        "Letter counts as punched cards on a light table: a lamp lights the three remainders of #b(X) modulo 3. Every word of a*(bbb)* has a multiple of three b's, so the membership's card reads 1 + 2·#b(X) ≡ 0 and has one hole, at remainder 1. Light reaches the floor in that column; X = b fits it, and a fit proves nothing.",
        "The equation X = Y·Y·Y joins the node and slides in as a second card: #b(X) = 3·#b(Y) ≡ 0, one hole at remainder 0. No column passes both cards, so the floor stays dark: a conflict, found without building a word. Memberships drive the count; equations join it. Then the search panel greys out, tagged membership alone: its X = b, with #b(X) = 1, fails X = Y·Y·Y, which needs #b(X) ≡ 0 modulo 3.",
        "The node card turns red: refuted, with both tiles as its reason, carried back by a red wire from the letter-count panel. The slide asks what the SMT core gets back when a node is refuted.",
      ],
    });

    return {
      group: "features",
      notes:
        "What: A worked example traced across four panels of the regex engine. Derivatives: seq::derive builds the symbolic derivative of a regex as an ITE tree over character predicates; evaluating it at a letter gives the Brzozowski derivative, and the tree implicitly defines the minterms (classes of letters the regex cannot tell apart). Views: seq::view constrains one sequence value against a derivative automaton; a reach view ends at a target state, a membership view at a nullable one, and views on one value are conjunctive. Search: seq::monadic gives each occurrence of a variable a frame; a frame before the variable's last occurrence tries reach views to the next live state, the last one gets a membership view, and group_nonempty intersects a variable's views by lazy product reachability; run_search stops at the first accepting leaf, and neither a DNF nor reach(q) is ever built. Letter counts: mem_facet::check_letter_conflict, with profile_abs over-approximating #σ(w) mod m for each regex; up to six letters (the most frequent in the memberships and equations), moduli 2 to 5, a pass skipped above 1,000,000 residue assignments; no feasible assignment gives a conflict whose dependency joins the rows' dependencies, and a feasible one proves nothing. It runs at the root and in branches.\n" +
        "Why: In this example the modulus 2 rows allow every remainder and are skipped, and a pass in which no membership restricts the remainders is left to the abelian rule; modulus 3 is the first pass that restricts: the membership leaves #b(X) ≡ 1, the equation #b(X) ≡ 0, since Y's coefficient 3 vanishes modulo 3. With no eligible membership the check returns at once (https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L155-L156), so memberships drive it and equations join. Derivative modes and recorded walks belong to regex-membership, letter counts and their refutations to length-abstraction, the decomposition search to monadic-decomposition.\n" +
        "When: Quiet: five presses walk the trace from the node's tile through derivatives, views and the search; letter counts then refute the node without building a word, and the last frame asks the next slide's question.",
      el: root,
      ...st,
      still() {
        st.still();
      },
    };
  },
});
