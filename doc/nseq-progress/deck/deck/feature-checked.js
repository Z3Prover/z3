// feature-checked: the per-step obligation as the keystone of an arch. One step of z3's proof of the opening formula
// (premise, fact) becomes, in the C++ proof checker, one side condition, premises ⇒ fact: the keystone. On the left, a
// yard of tested keystones is the certificate audit reported with PR #12199: the same 86 proofs after commits 4, 6 and
// 7, stacks of checked obligations (to scale) stamped 0 invalid, and at each tower's foot grey unstamped dots, one per
// obligation left unknown at the check's time limit, keyed "1 dot = 1 obligation · towers to scale". On the right, the
// arch of Lean's walk proof rises around the keystone, which it assumes holds, and carries the inscription "refuted
// walk ⇒ valid conflict clause / under stated assumptions".
window.CracktroDeck.slide({
  id: "feature-checked",
  scope: true,
  css: `
    .fc { color: light-dark(#1f2328, #e6edf3); font: 400 21px/1.4 var(--sans);
      --ink: light-dark(#1f2328, #e6edf3); --ac: light-dark(#374bbb, #7b8ae0); --mut: light-dark(#59636e, #8b949e);
      --surf: light-dark(#ffffff, #151b23); --edge: light-dark(#d0d7de, #30363d);
      --tint: color-mix(in srgb, var(--ac) 14%, light-dark(#ffffff, #151b23));
      --stone: light-dark(#ece6d9, #353c46); --joint: light-dark(#8c8473, #6e7681); --plan: light-dark(#8c959f, #6e7681);
      --grey: light-dark(#afb8c1, #484f58); --gline: light-dark(#6e7781, #8b949e); }
    .fc .cr-head { position: absolute; left: 96px; top: 56px; width: 1560px; gap: 12px; }
    .fc .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .fc .cr-head h2 { font: 700 60px/1.1 var(--display); text-wrap: balance; }

    .fc .fc-a { position: absolute; margin: 0; box-sizing: border-box; white-space: nowrap; }
    .fc .fc-c { translate: -50% 0; }
    .fc .fc-svg { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; overflow: visible; pointer-events: none; }

    .fc .fc-rowa, .fc .fc-rowb, .fc .fc-rowd, .fc .fc-rowe { display: flex; align-items: center; gap: 14px; }
    .fc .fc-rowa { left: 96px; top: 250px; height: 36px; }
    .fc .fc-sh { padding: 3px 10px; border-radius: 8px; background: var(--surf); color: var(--ac); font: 600 17px/24px var(--mono);
      letter-spacing: .08em; text-transform: uppercase; }
    .fc .fc-tab { padding: 4px 12px; border: 2px solid var(--ac); border-radius: 8px; background: var(--tint); color: var(--ink);
      font: 500 18px/24px var(--mono); transition: border-color .4s, background-color .4s, color .4s; }
    .fc.s1 .fc-tab { border-color: var(--plan); border-style: dashed; background-color: var(--surf); color: var(--mut); transition-delay: .9s; }
    .fc .fc-note { padding: 3px 8px; border-radius: 8px; background: var(--surf); color: var(--mut); font: 400 17px/24px var(--sans); }
    .fc .fc-tabnote { opacity: 0; visibility: hidden; translate: -8px 0; transition: opacity .4s, visibility .4s, translate .4s; }
    .fc.s1 .fc-tabnote { opacity: 1; visibility: visible; translate: none; transition-delay: .9s; }

    .fc .fc-rowb { left: 96px; top: 322px; height: 56px; color: var(--ink); font: 400 27px/1 var(--mono); }
    .fc .fc-chip { position: relative; padding: 12px 18px; border: 2.5px solid var(--edge); border-radius: 10px; background: var(--surf);
      transition: border-color .45s, border-radius .45s; }
    .fc.s1 .fc-chip { border-color: var(--ac); border-radius: 28px; transition-delay: .45s; }
    .fc .fc-lab { position: absolute; left: 0; bottom: calc(100% + 5px); padding: 1px 6px; border-radius: 6px; background: var(--surf);
      color: var(--mut); font: 600 15px/20px var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .fc .fc-mid { position: relative; width: 112px; height: 56px; }
    .fc .fc-conc, .fc .fc-imp { position: absolute; inset: 0; display: grid; place-items: center; transition: opacity .4s, visibility .4s; }
    .fc .fc-conc span { padding: 2px 8px; border-radius: 8px; background: var(--surf); color: var(--mut); font: 500 20px/1.2 var(--sans); }
    .fc .fc-imp { opacity: 0; visibility: hidden; }
    .fc .fc-imp span { display: grid; place-items: center; width: 68px; height: 52px; border-radius: 26px; background: var(--ac);
      color: var(--surf); font: 700 30px/1 var(--mono); }
    .fc.s1 .fc-conc { opacity: 0; visibility: hidden; transition-delay: .45s; }
    .fc.s1 .fc-imp { opacity: 1; visibility: visible; transition-delay: .45s; }
    .fc .fc-tok { left: 96px; top: 388px; padding: 2px 8px; border-radius: 6px; background: var(--surf); color: var(--mut);
      font: 400 16px/22px var(--mono); }
    .fc .fc-tok b { color: var(--ink); font-weight: 600; }

    .fc .fc-rowd { left: 96px; top: 420px; height: 44px; }
    .fc .fc-box { padding: 6px 12px; border: 2px solid var(--ac); border-radius: 8px; background: var(--surf); color: var(--ink);
      font: 400 22px/28px var(--sans); }
    .fc .fc-box b { color: var(--ac); font-weight: 700; }
    .fc .fc-rowe { left: 96px; top: 474px; height: 36px; }
    .fc .fc-ctag { padding: 1px 8px; border: 2px dashed var(--plan); border-radius: 8px; background: var(--surf); color: var(--mut);
      font: 600 15px/22px var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .fc .fc-cf { padding: 2px 10px; border-radius: 8px; background: var(--surf); color: var(--ink); font: 400 20px/28px var(--mono); }
    .fc .fc-r1 { opacity: 0; visibility: hidden; transform: translateY(8px); transition: opacity .4s, visibility .4s, transform .4s; }
    .fc.s1 .fc-r1 { opacity: 1; visibility: visible; transform: none; transition-delay: var(--d, 0s); }
    /* At the last step the step rows drop to secondary weight (muted ink, quiet borders), so the arch keeps the accent. */
    .fc .fc-rowb, .fc .fc-sh, .fc .fc-box, .fc .fc-box b, .fc .fc-cf, .fc .fc-tok b, .fc .fc-imp span {
      transition: color .45s, border-color .45s, background-color .45s; }
    .fc.s4 .fc-rowb, .fc.s4 .fc-sh, .fc.s4 .fc-box, .fc.s4 .fc-box b, .fc.s4 .fc-cf, .fc.s4 .fc-tok b { color: var(--mut); }
    .fc.s4 .fc-chip, .fc.s4 .fc-box { border-color: var(--edge); }
    .fc.s4 .fc-imp span { background-color: var(--mut); }

    .fc .fc-st { fill: var(--stone); stroke: var(--joint); stroke-width: 2.5; stroke-linejoin: round; }
    .fc .fc-jt { fill: none; stroke: var(--joint); stroke-width: 1.5; }
    .fc .fc-gnd { fill: none; stroke: var(--joint); stroke-width: 3; }
    .fc .fc-ol, .fc .fc-frame { fill: none; stroke: var(--plan); stroke-width: 2.5; stroke-dasharray: 10 8; transition: opacity .4s; }
    .fc.s3 .fc-ol { opacity: 0; transition-delay: .9s; }
    .fc.s2 .fc-frame { opacity: 0; }
    .fc .fc-key { fill: var(--ac); stroke: var(--ac); stroke-width: 2; stroke-linejoin: round; }
    .fc .fc-key, .fc .fc-kl { opacity: 0; visibility: hidden; transform: translateY(-40px);
      transition: opacity .35s, visibility .35s, transform .5s cubic-bezier(.3, 1.35, .6, 1); }
    .fc.s1 .fc-key, .fc.s1 .fc-kl { opacity: 1; visibility: visible; transform: none; transition-delay: .5s; }
    .fc .fc-kl { left: 1490px; top: 366px; translate: -50% 0; padding: 0 8px; background: var(--ac); color: var(--surf);
      font: 800 30px/36px var(--sans); letter-spacing: .04em; text-align: center; }
    .fc .fc-arw { fill: none; stroke: var(--ac); stroke-width: 4; stroke-linecap: butt; stroke-dasharray: 1; stroke-dashoffset: 1; opacity: 0; }
    .fc.s1 .fc-arw { opacity: 1; stroke-dashoffset: 0; transition: opacity .15s .9s, stroke-dashoffset .6s .9s ease-out; }
    .fc .fc-ahm { fill: var(--ac); }

    .fc .fc-arch { opacity: 0; visibility: hidden; transform: translateY(-18px); transition: opacity .45s, visibility .45s, transform .45s ease-out; }
    .fc.s3 .fc-arch { opacity: 1; visibility: visible; transform: none; transition-delay: var(--d, 0s); }
    .fc .fc-chain { fill: none; stroke: var(--joint); stroke-width: 3; stroke-dasharray: 7 4; }
    .fc .fc-lean { left: 1302px; top: 600px; width: 376px; padding: 10px 16px 12px; border: 3px solid var(--joint); border-radius: 10px;
      background: var(--surf); }
    .fc .fc-lh { margin: 0; color: var(--ac); font: 600 15px/20px var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .fc .fc-ll { margin: 6px 0 0; color: var(--ink); font: 400 22px/30px var(--sans); }
    .fc .fc-ll + .fc-ll { margin-top: 0; }
    .fc .fc-ll b { color: var(--ac); }

    .fc .fc-plq { left: 1170px; top: 248px; width: 640px; height: 99px; padding: 2px 16px 3px; border: 3px solid var(--joint);
      border-radius: 8px 8px 0 0; background: var(--surf); text-align: center; opacity: 0; visibility: hidden; transform: translateY(-28px);
      transition: opacity .45s, visibility .45s, transform .55s cubic-bezier(.3, 1.35, .6, 1); }
    .fc.s4 .fc-plq { opacity: 1; visibility: visible; transform: none; transition-delay: .2s; }
    .fc .fc-pm { margin: 0; color: var(--ink); font: 700 28px/31px var(--sans); }
    .fc .fc-pm b { color: var(--ac); }
    .fc .fc-ps { margin: 6px 0 0; color: var(--mut); font: 400 16px/20px var(--sans); }

    .fc .fc-q { padding: 8px 18px; border-radius: 12px; background: var(--surf); color: var(--ink); font: 600 28px/1.2 var(--sans);
      translate: -50% -50%; transition: opacity .4s, visibility .4s; }
    .fc .fc-q1 { left: 665px; top: 722px; }
    .fc .fc-q2 { left: 1490px; top: 640px; }
    .fc.s2 .fc-q1, .fc.s3 .fc-q2 { opacity: 0; visibility: hidden; }

    .fc .fc-stk { transform-box: fill-box; transform-origin: 50% 100%; transform: scaleY(0); visibility: hidden;
      transition: transform .6s ease-out, visibility .6s; }
    .fc.s2 .fc-stk { transform: none; visibility: visible; transition-delay: var(--d, 0s); }
    .fc .fc-cap { fill: var(--ac); }
    .fc .fc-unk { fill: var(--grey); stroke: var(--gline); stroke-width: 1.5; }
    .fc .fc-r2 { opacity: 0; visibility: hidden; transition: opacity .4s, visibility .4s; }
    .fc.s2 .fc-r2 { opacity: 1; visibility: visible; transition-delay: var(--d, 0s); }
    .fc .fc-cnt { padding: 0 6px; border-radius: 6px; background: var(--surf); color: var(--ink); font: 700 26px/32px var(--sans); }
    .fc .fc-stamp { display: flex; flex-direction: column; align-items: center; gap: 8px; padding: 0 10px 4px; border: 3px solid var(--ac);
      border-radius: 10px; background: var(--surf); translate: -50% -50%; transform: scale(1.6) rotate(-5deg);
      transition: opacity .3s, visibility .3s, transform .3s cubic-bezier(.3, 1.35, .6, 1); }
    .fc.s2 .fc-stamp { transform: rotate(-5deg); }
    .fc .fc-stamp b { color: var(--ink); font: 800 32px/40px var(--display); }
    .fc .fc-stamp span { color: var(--ac); font: 700 13px/16px var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .fc .fc-pc { padding: 0 6px; border-radius: 6px; background: var(--surf); color: var(--mut); font: 700 18px/24px var(--sans); }
    .fc .fc-lbl { padding: 1px 8px; border-radius: 6px; background: var(--surf); color: var(--ink); font: 500 19px/24px var(--sans); }
    .fc .fc-lbl2 { width: 172px; color: var(--mut); font: 400 17px/22px var(--sans); white-space: normal; }
    .fc .fc-unl { width: auto; padding: 1px 6px; }
    .fc .fc-dg { padding: 0 8px; border-radius: 6px; background: var(--surf); color: var(--ink); font: 700 24px/30px var(--mono); }
    .fc .fc-c7 { padding: 1px 8px; border-radius: 6px; background: var(--surf); color: var(--mut); font: 400 15px/20px var(--sans); }
    .fc .fc-ax { padding: 1px 8px; border-radius: 6px; background: var(--surf); color: var(--mut); font: 600 15px/20px var(--mono);
      letter-spacing: .06em; text-transform: uppercase; }
    .fc .fc-leg { padding: 1px 8px; border-radius: 6px; background: var(--surf); color: var(--mut); font: 400 17px/22px var(--sans); }
    .fc .fc-leg::before { content: ""; display: inline-block; box-sizing: border-box; width: 12px; height: 12px; margin-right: 7px;
      border: 1.5px solid var(--gline); border-radius: 50%; background: var(--grey); vertical-align: -1px; }
    .fc .fc-meas { left: 230px; top: 936px; padding: 5px 12px; border: 1.5px solid var(--edge); border-radius: 10px; background: var(--surf);
      color: var(--mut); font: 500 15px/20px var(--sans); }
    .fc .fc-meas b { margin-right: 4px; color: var(--ac); font-weight: 700; letter-spacing: .06em; }

    .fc .fc-next { left: 1490px; top: 932px; translate: -50% 0; padding: 4px 14px; border-radius: 10px; background: var(--surf);
      color: var(--ac); font: 600 21px/1.3 var(--sans); opacity: 0; visibility: hidden; transform: translateY(8px);
      transition: opacity .4s, visibility .4s, transform .4s; }
    .fc.s4 .fc-next { opacity: 1; visibility: visible; transform: none; transition-delay: 1.2s; }

    .fc .cr-evb.fc-ev { position: absolute; width: 52px; height: 52px; border-width: 2px; border-radius: 12px; opacity: 1; }
    .fc .cr-evb.fc-ev svg { width: 30px; height: 30px; }
    .fc .cr-evb.fc-ev:not(:hover):not(:focus-visible):not(.cue) { color: var(--ac); background: var(--surf); border-color: var(--ac); }
    .fc .fc-ev-step { left: 832px; top: 324px; }
    .fc .fc-ev-check { left: 554px; top: 416px; }
    .fc .fc-ev-audit { left: 1066px; top: 929px; }
    .fc .fc-ev-hyp { left: 301px; top: 37px; }
    .fc .fc-ev-walk { left: -70px; top: 24px; }
    .fc .fc-ev.fc-w1, .fc .fc-ev.fc-w2 { visibility: hidden; }
    .fc.s1 .fc-ev.fc-w1, .fc.s2 .fc-ev.fc-w2 { visibility: visible; }

    .fc.fc-inst *, .fc.fc-inst *::before, .fc.fc-inst *::after { transition: none !important; }
    .fc.cr-still *, html.motion-off .fc * { animation: none !important; transition: none !important; }
    @media (prefers-reduced-motion: reduce) { .fc * { animation: none !important; transition: none !important; } }
  `,
  build: ({ h, s, stepper, head, uid, url }) => {
    const at = (tag, cls, x, y, extra, ...kids) =>
      h(tag, { class: `fc-a ${cls}`, style: `left:${x}px;top:${y}px;${extra || ""}` }, ...kids);
    const f = (n) => Math.round(n * 10) / 10;

    // The step: seq-length-equality from z3's proof of the opening formula (drawn without the proof's "0 +"). Its premise
    // is seq-eq-tokenize's form of the hypothesis "ba"·X = X·"ab"; the closure (the root's seq-search) keeps the strings.
    const rowA = h(
      "div",
      { class: "fc-a fc-rowa" },
      h("span", { class: "fc-sh" }, "One proof step"),
      h("span", { class: "fc-tab" }, "rule seq-length-equality"),
      h("span", { class: "fc-note fc-tabnote" }, "used only to spot closures"),
    );
    const rowB = h(
      "div",
      { class: "fc-a fc-rowb" },
      h("span", { class: "fc-chip" }, h("span", { class: "fc-lab" }, "premise"), "b·a·X = X·a·b"),
      h(
        "span",
        { class: "fc-mid" },
        h("span", { class: "fc-conc" }, h("span", {}, "concludes")),
        h("span", { class: "fc-imp" }, h("span", {}, "⇒")),
      ),
      h("span", { class: "fc-chip" }, h("span", { class: "fc-lab" }, "fact"), "1+1+|X| = |X|+1+1"),
    );
    const tok = h("p", { class: "fc-a fc-tok" }, "tokenized from ", h("b", {}, '"ba"·X = X·"ab"'));
    const rowD = h(
      "div",
      { class: "fc-a fc-rowd fc-r1", style: "--d:.2s" },
      h("span", { class: "fc-sh" }, "proof checker"),
      h("span", { class: "fc-box" }, "builds premises ", h("b", {}, "⇒"), " fact"),
    );
    const rowE = h(
      "div",
      { class: "fc-a fc-rowe fc-r1", style: "--d:1.3s" },
      h("span", { class: "fc-ctag" }, "closure"),
      h("span", { class: "fc-cf" }, '"ba"·X = X·"ab" ∧ X ∈ a* ⇒ false'),
      h("span", { class: "fc-note" }, "must hold alone"),
    );

    // The arch of Lean's walk proof: centre (CX, CY), extrados RO, intrados RI; a flat-topped keystone whose sides run to
    // the centre, four voussoirs a side, piers to the ground GY.
    const CX = 1490, CY = 712, RO = 330, RI = 235, KT = 347, GY = 985;
    const TK = Math.atan(150 / (CY - KT));
    const KB = CY - RI * Math.cos(TK);
    const KH = RI * Math.sin(TK);
    const pt = (r, a) => `${f(CX + r * Math.cos(a))},${f(CY - r * Math.sin(a))}`;
    const stone = (a1, a2) => `M${pt(RO, a1)} A${RO},${RO} 0 0 0 ${pt(RO, a2)} L${pt(RI, a2)} A${RI},${RI} 0 0 1 ${pt(RI, a1)} Z`;
    const N = 4, SPAN = (Math.PI / 2 - TK) / N;
    const ring = [];
    for (let k = 0; k < N; k++) {
      const d = `--d:${(0.2 + 0.15 * k).toFixed(2)}s`;
      ring.push(s("path", { class: "fc-st fc-arch", style: d, d: stone(k * SPAN, (k + 1) * SPAN) }));
      ring.push(s("path", { class: "fc-st fc-arch", style: d, d: stone(Math.PI - (k + 1) * SPAN, Math.PI - k * SPAN) }));
    }
    const pier = (x0, x1) => {
      const top = CY + 18, bot = GY - 24, joints = [];
      for (let y = top + 46; y < bot - 10; y += 46) joints.push(`M${x0},${y} H${x1}`);
      return s(
        "g",
        { class: "fc-arch", style: "--d:0s" },
        s("rect", { class: "fc-st", x: x0, y: top, width: x1 - x0, height: bot - top }),
        s("path", { class: "fc-jt", d: joints.join(" ") }),
        s("rect", { class: "fc-st", x: x0 - 10, y: CY, width: x1 - x0 + 20, height: 18 }),
        s("rect", { class: "fc-st", x: x0 - 12, y: bot, width: x1 - x0 + 24, height: 24 }),
      );
    };
    const outline = `M${CX - RO},${GY} V${CY} A${RO},${RO} 0 0 1 ${CX + RO},${CY} V${GY} M${CX - RI},${GY} V${CY} A${RI},${RI} 0 0 1 ${CX + RI},${CY} V${GY}`;
    const keyD = `M${CX - 150},${KT} H${CX + 150} L${f(CX + KH)},${f(KB)} H${f(CX - KH)} Z`;

    // The yard: the audit's three runs as stacks of checked obligations, heights to scale (2,906 = 230 px), each
    // stamped 0 invalid, and at each tower's foot a pile of grey, unstamped dots, one per obligation left unknown; a key
    // says so.
    const BY = 830, HM = 230, SW = 120, MAX = 2906;
    const AUD = [
      { x: 300, c: "4", n: 2858, t: "2,858", u: 2 },
      { x: 520, c: "6", n: 2906, t: "2,906", u: 8 },
      { x: 740, c: "7", n: 1817, t: "1,817", u: 5 },
    ];
    const yardSvg = [], yardHtml = [];
    AUD.forEach(({ x, c, n, t, u }, i) => {
      const x0 = x - SW / 2, hgt = (HM * n) / MAX, top = BY - hgt, joints = [];
      for (let r = 0, yb = BY; yb > top + 4; r++, yb -= 24) {
        const yt = Math.max(top, yb - 24);
        if (yt > top) joints.push(`M${x0},${f(yt)} H${x0 + SW}`);
        for (const xv of r % 2 ? [x0 + 30, x0 + 90] : [x0 + 60]) joints.push(`M${xv},${f(yb)} V${f(yt)}`);
      }
      yardSvg.push(
        s(
          "g",
          { class: "fc-stk", style: `--d:${(0.15 * i).toFixed(2)}s` },
          s("rect", { class: "fc-st", x: x0, y: f(top), width: SW, height: f(hgt) }),
          s("path", { class: "fc-jt", d: joints.join(" ") }),
          s("path", { class: "fc-cap", d: `M${x - 42},${f(top - 24)} H${x + 42} L${x + 28},${f(top)} H${x - 28} Z` }),
        ),
      );
      const px = x + 88, rows = [], dots = [];
      for (let left = u; left > 0; left -= 3) rows.push(Math.min(3, left));
      rows.forEach((m, r) => {
        const cy = BY - 7 - r * 14, x1 = px - ((m - 1) * 15) / 2;
        for (let j = 0; j < m; j++) dots.push(`M${f(x1 + j * 15 - 5.5)},${cy} a5.5,5.5 0 1,0 11,0 a5.5,5.5 0 1,0 -11,0 Z`);
      });
      yardSvg.push(s("path", { class: "fc-unk fc-r2", style: "--d:1.5s", d: dots.join(" ") }));
      yardHtml.push(
        at("p", "fc-c fc-cnt fc-r2", x, f(top - 62), `--d:${(0.5 + 0.15 * i).toFixed(2)}s`, t),
        at("p", "fc-stamp fc-r2", x, 770, `--d:${(1 + 0.15 * i).toFixed(2)}s`, h("b", {}, "0"), h("span", {}, "invalid")),
        at("p", "fc-c fc-pc fc-r2", px, BY - rows.length * 14 - 28, "--d:1.5s", String(u)),
        at("p", "fc-c fc-dg fc-r2", x, 838, "--d:.3s", c),
      );
      if (i === 0) {
        yardHtml.push(at("p", "fc-lbl fc-lbl2 fc-unl fc-r2", x + 67, BY - rows.length * 14 - 60, "--d:1.6s", "unknown"));
      }
      if (i === 2) {
        yardHtml.push(
          at("p", "fc-lbl fc-r2", x + 52, f(top - 58), "--d:.9s", "obligations checked"),
          at("p", "fc-lbl fc-lbl2 fc-r2", px + 22, BY - rows.length * 14 - 38, "--d:1.6s", "unknown at the check's time limit"),
          at("p", "fc-c7 fc-r2", x + 34, 842, "--d:.9s", "core closures shrink proofs"),
        );
      }
    });
    yardHtml.push(
      at("p", "fc-c fc-ax fc-r2", 520, 876, "--d:.3s", "PR #12199 · after commit"),
      at("p", "fc-leg fc-r2", 680, 875, "--d:1.6s", "1 dot = 1 obligation · towers to scale"),
      at(
        "p",
        "fc-meas fc-r2",
        230,
        936,
        "--d:1.8s",
        h("b", {}, "MEASURED"),
        " sample: the same 86 proofs after each commit · judge: Z3 5.4.1, old string solver · snapshot 2026-12-22",
      ),
    );

    const svg = s(
      "svg",
      { class: "fc-svg", width: 1920, height: 1080, viewBox: "0 0 1920 1080", "aria-hidden": "true" },
      s(
        "defs",
        {},
        s("marker", { id: uid("ah"), viewBox: "0 0 10 10", refX: 6, refY: 5, markerWidth: 4, markerHeight: 4, orient: "auto" }, s("path", { class: "fc-ahm", d: "M0,0 L10,5 L0,10 z" })),
      ),
      s("rect", { class: "fc-frame", x: 230, y: 530, width: 870, height: 380, rx: 16 }),
      s("path", { class: "fc-gnd", d: `M1110,${GY} H1870` }),
      s("path", { class: "fc-ol", d: outline }),
      pier(CX - RO, CX - RI),
      pier(CX + RI, CX + RO),
      ...ring,
      s("path", { class: "fc-chain fc-arch", style: "--d:1s", d: `M${CX - 60},${f(KB - 2)} V600 M${CX + 60},${f(KB - 2)} V600` }),
      s("path", { class: "fc-key", d: keyD }),
      ...yardSvg,
      s("path", { class: "fc-arw", d: "M616,441 C820,441 1110,330 1350,392", pathLength: 1, "marker-end": url("ah") }),
    );

    const lean = h(
      "div",
      { class: "fc-a fc-lean fc-arch", style: "--d:1s" },
      h("p", { class: "fc-lh" }, "Lean's walk proof assumes"),
      h("p", { class: "fc-ll" }, "all premises hold"),
      h("p", { class: "fc-ll" }, h("b", {}, "⇒"), " the fact holds"),
    );
    const plaque = h(
      "div",
      { class: "fc-a fc-plq" },
      h("p", { class: "fc-pm" }, "refuted walk ", h("b", {}, "⇒"), " valid conflict clause", h("br", {}), "under stated assumptions"),
      h("p", { class: "fc-ps" }, "the model names a minority of rule labels"),
    );

    const evStep = window.CracktroDeck.evidence({
      kind: "run",
      title: "t1 · z3 proof=true smt.string_solver=nseq",
      first: 1,
      href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/each-proof-step-yields-one-obligation-an-audit-found-none-invalid-and-leans-walk-proof-assumes-each-holds.md",
      lines: [
        "(set-option :produce-unsat-cores true)",
        "(declare-const x String)",
        '(assert (! (= (str.++ x "ab") (str.++ "ba" x)) :named eq))',
        '(assert (! (str.in_re x (re.* (str.to_re "a"))) :named mem))',
        "(check-sat)",
        "(get-proof)",
        "$ z3 proof=true smt.string_solver=nseq t1-proof.smt2",
        "unsat",
        "…",
        '(let ((?x38 (str.to_re "a")))',
        "(let ((?x39 (re.* ?x38)))",
        "(let (($x40 (str.in_re x ?x39)))",
        "…",
        '(let ((?x27 (str.++ "ba" x)))',
        '(let ((?x25 (str.++ x "ab")))',
        "…",
        "(let ((?x94 (str.len x)))",
        "…",
        "(let ((?x92 (+ 0 1)))",
        "…",
        "(let (($x70 (= (str.++ (seq.unit (_ Char 98)) (str.++ (seq.unit (_ Char 97)) x)) (str.++ x (str.++ (seq.unit (_ Char 97)) (seq.unit (_ Char 98)))))))",
        "(let ((@x73 ((_ seq.proof seq-eq-add) ((_ seq.proof seq-eq-tokenize) (hypothesis (= ?x27 ?x25)) $x70) $x70)))",
        "(let ((@x100 ((_ seq.proof seq-length-equality) @x73 (= (+ (+ ?x92 1) ?x94) (+ (+ (+ 0 ?x94) 1) 1)))))",
        "…",
        "(let ((@x192 ((_ seq.proof seq-search) ((_ seq.proof power-peel:n<=0) ((_ seq.proof seq-split) @x161 @x207 $x211) $x211) ((_ seq.proof power-peel:n>=1) ((_ seq.proof seq-split) @x209 @x238 $x244) $x244) (=> (and (= ?x27 ?x25) $x40) false))))",
        "…",
      ],
      mark: [23, 25],
      note: "Lines of z3's proof of the opening formula; the stage writes x as X. Each seq.proof step names its rule, then lists the proofs of its premises and ends with its fact: step @x100 (seq-length-equality) reads the proof @x73 of b·a·x = x·a·b, which seq-eq-tokenize derives from the hypothesis \"ba\"·x = x·\"ab\", and concludes the length equation drawn without its zeros. @x192 (seq-search) is the root's closure: its fact, the untokenized equation and the membership imply false, must hold on its own.",
    });
    const evCheck = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/proofs/proof_checker.cpp",
      file: "src/ast/proofs/proof_checker.cpp",
      first: 164,
      lines: [
        "+        if (!m.is_implies(fact, initial, conclusion) || !m.is_false(conclusion))",
        "+            return false;",
        "+        // Closures discharge local hypotheses, so their facts must hold",
        "+        // independently of their parents, not just follow from them.",
        "+        side_conditions.push_back(fact);",
        "+    }",
        "+    else {",
        "+        expr_ref antecedent(mk_and(premises), m);",
        "+        side_conditions.push_back(m.mk_implies(antecedent, fact));",
        "+    }",
      ],
      mark: [168, 172],
      note: "check1_seq reads the rule name only to tell a closure (seq-search, seq-split) from a step: a closure's fact, assumptions ⇒ false, is its own side condition, and any other step yields premises ⇒ fact.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/proofs/proof_checker.cpp?plain=1#L164-L173",
    });
    const evAudit = window.CracktroDeck.evidence({
      kind: "pull",
      title: "PR #12199",
      file: "PR #12199 · nseq: precise proofs: covered premises and core closures",
      first: 103,
      lines: [
        "  | | commit 4 | commit 6 | commit 7 |",
        "  |---|---|---|---|",
        "  | seq proof steps | 26,695 | 15,412 | 6,137 |",
        "  | obligations checked | 2,858 | 2,906 | 1,817 |",
        "  | invalid | 0 | 0 | 0 |",
        "  | unknown at the check's time limit | 2 | 8 | 5 |",
        "  | steps whose premises are consistent and entail the fact | 33.3% | 73.5% | 75.5% |",
        "  | seq-conflicts with an open hypothesis outside their clause | 14 of 367 | 8 of 367 | 0 of 122 |",
        "  | splits without a choice | 8 | 8 | 0 |",
      ],
      mark: [106, 107, 108],
      note: "The certificate audit of 86 proofs (every fourth of the 341 proofs that commit 4 changes), the same 86 after each of commits 4, 6 and 7, each proof step checked as an SMT obligation by pip z3-solver 5.4.1 with the old string solver: no obligation was invalid, and a few stayed unknown at the check's time limit, which the PR does not state. Commit 7's core closures close a refuted node over the leaves of its conflict dependency instead of its full state, so its proofs are smaller: 6,137 seq proof steps instead of 15,412.",
      href: "https://github.com/Z3Prover/z3/pull/12199",
      outcome: "Merged 2026-12-21",
    });
    const evHyp = window.CracktroDeck.evidence({
      kind: "markdown",
      title: "lean/README.md: what solve_valid assumes",
      file: "lean/README.md",
      first: 365,
      lines: [
        "literal as its dependency (`WalkInv.assume_lens`). The soundness of the",
        "search (`solve_valid`) assumes that the facts and log entries of the root",
        "are entailed by their dependencies (`RootOK`), that the skolem table is",
        "well-ordered and the literals of the dependency read no skolem, and the",
        "contract of the engine (`NContract`): its steps, splits and conflicts are",
        "rules of the node invariant, a lookup returns a hit, and every entry it",
        "caches covers the node it is taken at and is refuted relative to that",
        "node's log. By the audit of what the rules read, the C++ before #12087 met",
        "the last only in runs without the latent cache hazards K3, K4 and K5",
        "(`Soundness.lean`). The guards of #12087 discharge it (`Guard.lean`):",
        "`gsolve_valid` replaces it by the purity obligations of `NGContract`,",
        "under which an entry only needs to cover its node.",
      ],
      mark: [366, 369, 370],
      note: "solve_valid, the soundness of the search, assumes among others the engine's contract NContract, under which propagation takes steps of the rules, and each step keeps the node invariant. Deriving a fact whose dependency contains its premises' keeps the walk invariant when WalkInv.derive's rule hypothesis holds: all premises hold ⇒ the fact holds, the step's obligation.",
      href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L365-L376",
    });
    const evWalk = window.CracktroDeck.evidence({
      kind: "markdown",
      title: "lean/README.md: WalkInv and solve_valid",
      file: "lean/README.md",
      first: 300,
      lines: [
        "`Z3SeqProofs/NSeq/` models the search of the nseq solver (`theory_nseq`;",
        "`src/ast/seq/seq_eq_facet.*`, `seq_mem_facet.*`, `seq_monadic.*`). A search",
        "node holds word equations, memberships of words in views, and arithmetic",
        "and character facts, each with a dependency on input literals. A rule",
        "propagates facts, splits the node, or refutes it. `Constraint.lean` states",
        "the invariant of the walk down the search tree, `WalkInv`: under a",
        "valuation that satisfies the final dependency `D`, every fact whose",
        "dependency lies in `D` holds. A rule is sound when it keeps the invariant,",
        "so a conflict on facts with dependencies in `D` is impossible",
        "(`WalkInv.conflict`). `Search.lean` and `Soundness.lean` lift the rules",
        "to the whole search: when `solve` reports unsat, the conflict clause that",
        "`theory_nseq` builds from its dependency is valid (`solve_valid`).",
      ],
      mark: [307, 309, 310, 311],
      note: "When solve reports unsat, the conflict clause that theory_nseq builds from the dependency is valid (solve_valid), proved by lifting the rules that keep the walk invariant to the whole search; the plate's panel quotes the theorem's assumptions.",
      href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L300-L311",
    });
    const place = (btn, cls) => {
      btn.classList.add("fc-ev", ...cls.split(" "));
      return btn;
    };
    lean.append(place(evHyp, "fc-ev-hyp"));
    plaque.append(place(evWalk, "fc-ev-walk"));

    const fig = h(
      "div",
      { class: "fc-fig", role: "group" },
      svg,
      rowA,
      rowB,
      tok,
      rowD,
      rowE,
      h("p", { class: "fc-a fc-kl" }, "PREMISES", h("br", {}), "⇒ FACT"),
      ...yardHtml,
      place(evStep, "fc-ev-step"),
      place(evCheck, "fc-ev-check fc-w1"),
      place(evAudit, "fc-ev-audit fc-w2"),
      lean,
      plaque,
      h("p", { class: "fc-a fc-q fc-q1" }, "Each step: checked?"),
      h("p", { class: "fc-a fc-q fc-q2" }, "The whole walk: proved?"),
    );
    const el = h(
      "section",
      { class: "slide fc" },
      head("Features · checked steps, proved walk", "Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds"),
      fig,
      h("p", { class: "fc-a fc-next" }, "next: where nseq comes from"),
    );

    const DESCRIBE = [
      "The proof checker turns the step into one side condition, premises ⇒ fact. The rule tab dims: the checker reads a rule's name only to spot a closure, whose fact, \"ba\"·X = X·\"ab\" ∧ X ∈ a* ⇒ false, must hold alone. An arrow sets that obligation as the keystone of the dashed arch: PREMISES ⇒ FACT.",
      "A yard of tested keystones: the audit reported with PR #12199 checked the same 86 proofs after commits 4, 6 and 7. Stacks drawn to scale hold 2,858, 2,906 and 1,817 obligations checked, each stamped 0 invalid; at each tower's foot lie 2, 8 and 5 grey, unstamped dots, one per obligation unknown at the check's time limit, as the key says: 1 dot = 1 obligation, towers to scale; the first pile is labelled unknown. Commit 7's core closures shrink the proofs. Measured on a sample, judged by Z3 5.4.1 with its old string solver.",
      "The arch of Lean's walk proof rises around the keystone, and a plate hanging from the keystone says what the proof assumes: all premises hold ⇒ the fact holds.",
      "An inscription settles on the keystone in two lines: refuted walk ⇒ valid conflict clause, under stated assumptions. A smaller line adds that the model names a minority of the rule labels, and the step rows recede to muted ink. Next: where nseq comes from.",
    ];
    const LABELS = [
      "One proof step from z3's proof of the opening formula: the rule seq-length-equality; its premise b·a·X = X·a·b, tokenized from \"ba\"·X = X·\"ab\"; and the fact it concludes, 1 + 1 + |X| = |X| + 1 + 1. Below, a dashed frame asks: each step checked? On the right, the dashed outline of an arch asks: the whole walk proved?",
      ...DESCRIBE,
    ];

    return {
      group: "features",
      el,
      notes: [
        "What: Features (d) and (e). With proofs on (proof=true), nseq records each step as a seq.proof term: seq_util::mk_proof puts the rule name in the parameter, the proofs of the premises in the arguments and the fact last. proof_checker::check1_seq turns a step into one side condition, (=> (and premise facts) fact). The checker reads a rule's name only to spot a closure (seq-search or seq-split, through is_seq_closure): a closure's fact must have the form (=> X false) and is its own side condition, since a closure discharges local hypotheses. The example is a step of z3's proof of the opening formula (z3 proof=true smt.string_solver=nseq on a build of the snapshot): seq-length-equality, from the premise b·a·x = x·a·b, which seq-eq-tokenize derives from the hypothesis \"ba\"·x = x·\"ab\" (the solver's swapped form of x·\"ab\" = \"ba\"·x), to (0+1)+1+|x| = ((0+|x|)+1)+1, drawn without the zeros; the closure is the root's seq-search fact, which keeps the equation untokenized. The keystone is that obligation, premises ⇒ fact. The yard is the certificate audit in the body of PR #12199 (merged 2026-12-21): 86 proofs, every fourth of the 341 proofs that its commit 4 changes, checked again after each group of commits, the groups ending at commits 4, 6 and 7; each proof step is an SMT obligation judged by pip z3-solver 5.4.1 with the old string solver. Stack heights are to scale; each grey dot is one obligation left unknown, as the key says. Commit 7, Core closures, closes a refuted node over the facts of the leaves of its conflict dependency, and the choices on the path that dependency covers, instead of over its full state, so the proofs shrink (6,137 seq proof steps instead of 15,412) and fewer obligations are left to check. Unknown means undecided at the check's time limit, not a failure; the PR does not publish that limit (its 20 s limit belongs to the benchmark runs). In Lean, WalkInv (NSeq/Constraint.lean) says that under a valuation that satisfies D, a set of literals, every fact whose dependency lies in D holds; WalkInv.derive (O1, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Constraint.lean?plain=1#L303-L312) keeps it, for a fact whose dependency contains its premises', when hrule, (∀ p ∈ ps, p.cstr.Holds T V) → c.Holds T V, holds: the side condition again, so the walk proof assumes that the keystone holds. Refuted.sound (NSeq/Search.lean, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Search.lean?plain=1#L186-L202) is an induction over the walk: a step keeps the invariant, a split keeps it in some branch, and a conflict whose leaves lie in D excludes it, so a refuted node violates every invariant the rules preserve. The root satisfies the invariant under any valuation that satisfies the dependency of an unsat answer, so solve_valid (NSeq/Soundness.lean, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Soundness.lean?plain=1#L456-L472) concludes that no valuation does: the conflict clause, which negates those literals, is valid. Among solve_valid's assumptions is the engine's contract, NContract (NSeq/Soundness.lean, https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/Z3SeqProofs/NSeq/Soundness.lean?plain=1#L373-L397): propagation takes steps of the rules, and each step keeps the node invariant.",
        "Why: The band's guarantee: each step of a search whose facts carry their dependencies can be checked on its own, and the walk built from such steps is proved sound. The two halves meet at one obligation: the audit tests it on a sample, and Lean's walk proof assumes it holds; neither proves the other. Limits: the audit is a sample, not every proof, reported with the PR and not re-run here; its judge is an older Z3, and no checker outside Z3 reads nseq proofs yet (the PR lists exporting nseq proofs to a checker such as Lean as not done). solve_valid assumes an empty cache at the start, a root whose facts and log entries are entailed, a well-ordered skolem table, dependency literals that read no skolem, and the engine's contract NContract (its steps, splits and conflicts are rules of the node invariant, a lookup returns a hit, and every entry it caches covers the node it is taken at and is refuted relative to that node's log). The Lean model names only a minority of the rule labels, and naming is not modelling: the opening formula's walk uses power rules, which the model leaves out. The audit's full table comes on proof-audit, steps and the rule census on proof-dag, where outside checking stops on certificate-gap, and the Lean coverage and assumptions on lean-walk-invariant.",
        "When: Release of the features band, after feature-sound-conflicts. Before the first press ask: can a checker that knows no rule still check a step? Then the keystone drops in, the audit yard fills, the arch of Lean's walk proof rises around the keystone and the inscription settles on top. Outgoing question: where does nseq come from? The setting band answers.",
      ].join("\n"),
      ...stepper(4, {
        el,
        describe: DESCRIBE,
        onStep(i, n, { instant }) {
          if (instant) el.classList.add("fc-inst");
          for (let k = 1; k <= 4; k++) el.classList.toggle(`s${k}`, i >= k);
          fig.setAttribute("aria-label", LABELS.slice(0, i + 1).join(" "));
          if (instant) {
            void el.offsetWidth;
            el.classList.remove("fc-inst");
          }
        },
      }),
    };
  },
});
