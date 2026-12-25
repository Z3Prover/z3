// One cut reaches seven of twelve facets; arithmetic gets only its length (#word-equations). w1 (asserted x·y = y·x,
// |x| = |y|, x ≠ y; capitals on stage) at search node n0: the eq facet stores the equation as Y·X = X·Y on a token
// tape. word_eq_split offers five Nielsen cuts as chips under an n0 root; dropping one on the tape plugs it into a hub. The facet rows
// regroup by what broadcast_subst sends: one brace to the 7 of 12 that implement subst_sink_i, a ruler cable (the
// length equation only) to the solver facet, nothing to the other four. Then the tape viewer shows the child, rewritten
// in place. Steps: cuts, n4 sent, the rewrite, verdict, depth-bound cost.
window.CracktroDeck.slide({
  id: "word-equations",
  scope: true,
  css: `
    .we { --we-fg: light-dark(#1f2328, #e6edf3); --we-mu: light-dark(#59636e, #9198a1); --we-ac: light-dark(#0b6b71, #5fd3d9);
      --we-am: light-dark(#9a6700, #e3b341); --we-no: light-dark(#cf222e, #ff7b72); --we-ln: light-dark(#d0d7de, #30363d);
      --we-sf: var(--surface, light-dark(#ffffff, #151a32)); --we-s2: light-dark(#f6f8fa, #1b2142);
      --we-at: color-mix(in srgb, var(--we-ac) 16%, var(--we-sf));
      color: var(--we-fg); font: 400 22px/1.36 var(--sans); }
    .we code { font: inherit; font-family: var(--mono); background: none; padding: 0; color: inherit; }
    .we .cr-head { position: absolute; left: 72px; top: 40px; width: 1776px; gap: 14px; }
    .we .cr-head .kicker { margin: 0; color: var(--we-ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .we .cr-head h2 { margin: 0; color: var(--we-fg); font: 700 54px/1.1 var(--display); letter-spacing: -.01em; white-space: nowrap; }

    .we .we-pn { position: absolute; box-sizing: border-box; background: var(--we-sf); border: 2px solid var(--we-ln); border-radius: 14px; }
    .we .we-fx { transition: opacity .35s ease, transform .35s ease; }
    .we .we-fx.we-hid { visibility: hidden; opacity: 0; transform: translateY(8px); }
    .we .we-g { transition: opacity .35s ease; }
    .we .we-g.we-hid { visibility: hidden; opacity: 0; }
    .we .we-eb { color: var(--we-mu); font: 600 17px/1 var(--mono); letter-spacing: .04em; }
    .we .fr { color: var(--we-am); }
    .we .st-i { padding: 0 3px; border: 2px dashed var(--we-am); border-radius: 6px; color: var(--we-am); }
    .we .sep::before { content: "·"; color: var(--we-mu); }
    .we .grip { flex: none; width: 12px; height: 18px; color: var(--we-mu);
      background: radial-gradient(circle, currentColor 1.7px, transparent 2.2px) 0 0 / 6px 6px; }
    .we .cr-evb:not(:hover):not(:focus-visible):not(.cue) { opacity: 1; color: var(--we-mu); border-color: var(--we-mu); background: var(--we-sf); }
    .we .cr-evb.lb { display: inline-flex; align-items: center; width: auto; gap: 6px; padding: 0 10px 0 7px; font: 600 16px/1 var(--sans); }

    .we .we-tape { position: absolute; left: 64px; width: 312px; height: 64px; }
    .we .we-tape.a { top: 104px; }
    .we .we-tape.b { top: 180px; }
    .we .we-cell { box-sizing: border-box; display: grid; place-items: center; width: 72px; height: 64px; border: 2px solid var(--we-ln);
      border-radius: 8px; background: var(--we-s2); color: var(--we-fg); font: 700 32px/1 var(--mono); }
    .we .we-tape > .we-cell { position: absolute; top: 0; }
    .we .we-cell.st { border: 2px dashed var(--we-am); color: var(--we-am); background: color-mix(in srgb, var(--we-am) 12%, var(--we-sf)); }
    .we .we-cell.out { visibility: hidden; opacity: 0; }
    .we .we-cell.x { color: var(--we-mu); }
    .we .we-cell.x::after { content: ""; position: absolute; left: 6px; right: 6px; top: 50%; height: 4px; margin-top: -2px; border-radius: 2px;
      background: var(--we-ac); transform-origin: left center; }
    .we .we-cell.mv.an { animation: we-slide .5s ease both; }
    .we .we-cell.out.an { animation: we-out .45s ease both; }
    .we .we-cell.inc.an { animation: we-in .35s ease .3s both; }
    .we .we-cell.mv.x.an { animation: we-slide .5s ease both, we-mute .3s ease .8s both; }
    .we .we-cell.inc.x.an { animation: we-in .35s ease .3s both, we-mute .3s ease .8s both; }
    .we .we-cell.x.an::after { animation: we-strk .3s ease .8s both; }
    .we .we-deco { position: absolute; left: 0; top: 0; }
    .we .we-blk { position: absolute; top: 100px; height: 148px; box-sizing: border-box; border: 2px solid var(--we-ac); border-radius: 12px; }
    .we .we-tag { position: absolute; color: var(--we-ac); font: 600 18px/1.25 var(--sans); white-space: nowrap; }
    .we .we-blk.an, .we .we-tag.an { animation: we-in .35s ease 1.2s both; }

    .we .we-root { left: 72px; top: 172px; width: 432px; height: 464px; transition: border-color .2s, box-shadow .2s; }
    .we .we-root.tgt { border: 2px dashed var(--we-ac); }
    .we .we-root.drop { border-style: solid; box-shadow: 0 0 0 6px color-mix(in srgb, var(--we-ac) 35%, transparent); }
    .we .we-root .we-eb { position: absolute; left: 20px; top: 10px; display: flex; align-items: center; gap: 8px; height: 26px; white-space: nowrap; }
    .we .we-root .we-eb .we-np { padding: 3px 8px; font-size: 16px; }
    .we .we-as { position: absolute; left: 20px; top: 40px; color: var(--we-mu); font: 400 18px/1.2 var(--sans); white-space: nowrap; }
    .we .we-as code { color: var(--we-fg); font-weight: 600; }
    .we .we-sa { position: absolute; left: 20px; top: 72px; color: var(--we-mu); font: 400 16px/1 var(--sans); }
    .we .we-root.ch .we-sa { visibility: hidden; }
    .we .we-root.tgt:not(.ch) .we-tape > .we-cell:first-child { border-color: var(--we-ac); }
    .we .we-eqs { position: absolute; left: 27px; top: 158px; color: var(--we-mu); font: 700 32px/1 var(--mono); }
    .we .we-cut { position: absolute; left: 139px; top: 96px; width: 0; height: 156px; border-left: 3px dashed var(--we-ac); }
    .we .we-cut::before { content: "✂"; position: absolute; left: -12px; top: -27px; color: var(--we-ac); font: 22px/1 var(--sans); }
    .we .we-rul { position: absolute; left: 64px; top: 254px; width: 152px; height: 16px; box-sizing: border-box; border: 2px solid var(--we-fg);
      border-bottom: 0; transition: width .45s ease;
      background: repeating-linear-gradient(90deg, transparent 0 73px, var(--we-fg) 73px 75px, transparent 75px 80px) 0 0 / 100% 14px no-repeat,
        repeating-linear-gradient(90deg, transparent 0 15px, var(--we-fg) 15px 17px, transparent 17px 33px, var(--we-fg) 33px 35px,
          transparent 35px 51px, var(--we-fg) 51px 53px, transparent 53px 80px) 0 0 / 100% 7px no-repeat; }
    .we .we-rl { position: absolute; left: 232px; top: 250px; font: 600 21px/1 var(--mono); transition: left .45s ease; }
    .we .we-root.ch .we-rl { visibility: hidden; }

    .we .we-key { position: absolute; left: 20px; top: 306px; width: 392px; box-sizing: border-box; padding-top: 22px; border-top: 2px solid var(--we-ln);
      display: grid; grid-template-columns: auto auto; justify-content: space-between; gap: 18px 16px; }
    .we .we-key > span { display: flex; align-items: center; gap: 10px; font: 400 19px/1.1 var(--sans); white-space: nowrap; }
    .we .we-key .we-cell { width: 40px; height: 38px; border-radius: 6px; }
    .we .we-key svg { flex: none; overflow: visible; }
    .we .we-key .rp { fill: none; stroke: var(--we-fg); stroke-width: 2; }
    .we .we-key .kc { fill: var(--we-s2); stroke: var(--we-ln); stroke-width: 2; }
    .we .we-key .kx { fill: none; stroke: var(--we-ac); stroke-width: 3; stroke-dasharray: 5 4; }

    .we .we-vd { left: 72px; top: 656px; width: 432px; height: 196px; padding: 12px 20px; display: grid; align-content: start; gap: 6px; }
    .we .we-vd .big { color: var(--we-no); font: 700 34px/1.15 var(--mono); transition: color .3s ease; }
    .we .we-vd .ln { display: flex; align-items: center; gap: 8px; min-height: 36px; font: 500 20px/1.2 var(--sans); white-space: nowrap; }
    .we .we-vd .mu { color: var(--we-mu); }
    .we .we-vd .x { color: var(--we-no); font: 700 20px/1 var(--mono); transition: color .3s ease; }

    .we .we-n0 { left: 530px; top: 160px; height: 42px; padding: 0 14px; display: flex; align-items: center; gap: 10px; border-color: var(--we-mu);
      border-radius: 12px; white-space: nowrap; }
    .we .we-n0 .nm { color: var(--we-mu); font: 600 16px/1 var(--mono); }
    .we .we-n0 .eq { font: 700 22px/1 var(--mono); }
    .we .we-chip { position: absolute; left: 566px; width: 204px; height: 80px; box-sizing: border-box; padding: 8px 12px 10px 14px; display: grid;
      align-content: space-between; border: 2px solid var(--we-ac); border-radius: 12px; background: var(--we-sf); color: var(--we-fg); font: inherit;
      text-align: left; cursor: grab; touch-action: none; user-select: none; -webkit-user-select: none;
      transition: opacity .35s ease, transform .35s ease, background-color .25s ease, border-color .25s ease; }
    .we .we-chip .top { display: flex; align-items: center; height: 18px; }
    .we .we-chip .nm { color: var(--we-mu); font: 600 16px/1 var(--mono); }
    .we .we-chip .pb { display: none; margin-left: 10px; padding: 2px 5px; border: 2px dashed var(--we-am); border-radius: 6px; background: var(--we-sf);
      color: var(--we-am); font: 700 17px/1 var(--mono); }
    .we .we-chip.deep .pb { display: inline-block; }
    .we .we-chip.on .nm { color: var(--we-fg); }
    .we .we-chip .cu { display: flex; align-items: center; gap: 10px; font: 700 24px/1 var(--mono); white-space: nowrap; transition: color .25s ease; }
    .we .we-chip .cu .st-i { margin-left: 2px; }
    .we .we-chip.on { background: var(--we-at); box-shadow: inset 5px 0 0 var(--we-ac); }
    .we .we-chip.cl { background: var(--we-s2); border-color: var(--we-mu); }
    .we .we-chip.cl .cu { color: var(--we-mu); }
    .we .we-chip .bd { position: absolute; right: 10px; top: 3px; display: block; color: var(--we-no); font: 700 17px/1 var(--mono);
      white-space: nowrap; }
    .we .we-chip .bd b { font: 700 34px/1 var(--mono); }
    .we .we-chip .bd .why + b { margin-left: 4px; }
    .we .we-chip .bd i { margin-left: 2px; font: 800 30px/1 var(--mono); font-style: normal; }
    .we .we-chip.deep { transform: translateX(84px); }
    .we .we-chip:focus-visible { outline: 3px solid var(--we-ac); outline-offset: 3px; }
    .we .we-ghost { position: absolute; z-index: 5; width: 204px; height: 60px; box-sizing: border-box; display: grid; place-items: center;
      border: 2px dashed var(--we-ac); border-radius: 12px; background: var(--we-sf); color: var(--we-fg); font: 700 24px/1 var(--mono);
      pointer-events: none; box-shadow: 0 12px 32px rgb(0 0 0 / .35); }
    .we .we-dl { position: absolute; top: 692px; padding: 4px 8px; border: 2px solid var(--we-mu); border-radius: 7px; background: var(--we-sf);
      color: var(--we-fg); font: 700 18px/1 var(--mono); white-space: nowrap; }
    .we .we-dl.pl { border-style: dashed; border-color: var(--we-am); color: var(--we-am); }
    .we .we-af { position: absolute; left: 558px; top: 724px; height: 30px; padding: 0 8px; display: flex; align-items: center; gap: 10px;
      border-radius: 8px; background: var(--we-sf); color: var(--we-ac); font: 600 19px/1 var(--sans); white-space: nowrap; }
    .we .we-af .grip { color: var(--we-ac); }
    .we .we-dn { left: 566px; top: 744px; padding: 8px 16px; display: grid; gap: 2px; border: 3px solid var(--we-am); }
    .we .we-dn .ln { display: flex; align-items: center; gap: 8px; min-height: 38px; font: 500 20px/1.2 var(--sans); white-space: nowrap; }

    .we .we-pred { left: 876px; top: 470px; width: 256px; height: 148px; padding: 14px 16px; border: 2px dashed var(--we-mu); display: grid;
      align-content: start; gap: 8px; }
    .we .we-pred .q { font: 600 21px/1.25 var(--sans); }
    .we .we-hub { left: 876px; top: 470px; width: 256px; height: 148px; padding: 14px; border: 3px solid var(--we-ac); display: grid;
      align-content: center; justify-items: start; gap: 16px; }
    .we .we-hub .cu { font: 700 30px/1 var(--mono); white-space: nowrap; }
    .we .we-hub .ln { display: flex; align-items: center; gap: 4px; font: 500 20px/1.2 var(--sans); white-space: nowrap; }
    .we .we-hub .ln b { color: var(--we-ac); font: 700 23px/1 var(--mono); }
    .we .we-ck { left: 876px; top: 236px; width: 256px; padding: 8px 10px 8px 12px; display: grid; gap: 4px; }
    .we .we-ck > span { display: flex; align-items: center; gap: 8px; min-height: 38px; font: 500 19px/1.1 var(--sans); white-space: nowrap; }
    .we .we-ck svg { flex: none; overflow: visible; }
    .we .we-ck .nil { width: 40px; text-align: center; color: var(--we-mu); font: 700 22px/1 var(--mono); }
    .we .we-ck .ks { fill: none; stroke: var(--we-ac); stroke-width: 6; }
    .we .we-ck .kl { fill: none; stroke: var(--we-fg); stroke-width: 3; }
    .we .we-ck .kt { fill: none; stroke: var(--we-fg); stroke-width: 12; stroke-dasharray: 2 7; }

    .we .we-sh { position: absolute; left: 1300px; top: 164px; width: 548px; height: 44px; box-sizing: border-box; padding: 0 8px 0 12px; display: flex;
      align-items: center; justify-content: space-between; border-radius: 10px; background: var(--we-sf); font: 600 21px/1 var(--sans); white-space: nowrap; }
    .we .we-sh .t { display: flex; align-items: center; gap: 10px; }
    .we .we-sh .r { color: var(--we-mu); font: 500 19px/1 var(--sans); }
    .we .we-np { padding: 4px 10px; border: 2px solid var(--we-ln); border-radius: 999px; background: var(--we-sf); font: 700 19px/1 var(--mono);
      transition: border-color .25s, color .25s; }
    .we .we-np.on { border-color: var(--we-ac); color: var(--we-ac); }

    .we .we-bay { position: absolute; left: 1100px; top: 200px; width: 760px; height: 760px; pointer-events: none; }
    .we .we-bay > svg { position: absolute; left: 0; top: 0; width: 760px; height: 760px; overflow: visible; pointer-events: none; }
    .we .we-gh { position: absolute; left: 204px; height: 30px; padding: 0 8px; display: flex; align-items: center; gap: 10px; border-radius: 8px;
      background: var(--we-sf); font: 600 18px/1 var(--sans); white-space: nowrap; }
    .we .we-gh.g1 { top: 14px; color: var(--we-ac); }
    .we .we-gh.g3 { top: 516px; color: var(--we-mu); }
    .we .we-gh:not(.we-hid) { transition-delay: .85s; }
    .we .we-gh .cr-evb { width: 30px; height: 30px; }
    .we .we-gh .cr-evb svg { width: 18px; height: 18px; }
    .we .we-row { position: absolute; left: 200px; width: 548px; box-sizing: border-box; display: grid; grid-template-columns: 206px 1fr auto;
      align-items: center; column-gap: 12px; padding: 0 6px 0 22px; border: 2px solid var(--we-ln); border-radius: 10px; background: var(--we-sf);
      transition: top .45s ease, opacity .35s ease, border-color .3s ease, color .3s ease; }
    .we .we-row.ar { align-items: start; padding-top: 6px; }
    .we .we-bay.sh .we-row > :not(.port) { animation: we-dip .45s linear; }
    .we .we-row .nm { display: grid; font: 500 20px/26px var(--sans); white-space: nowrap; }
    .we .we-row .hl { color: var(--we-mu); font: 400 18px/26px var(--sans); visibility: hidden; opacity: 0; transition: opacity .35s ease; }
    .we .we-bay.gp .we-row .hl { visibility: visible; opacity: 1; transition-delay: .95s; }
    .we .we-row .ct { display: grid; justify-items: start; font: 600 20px/26px var(--mono); white-space: nowrap; }
    .we .we-row .ct > span { position: relative; }
    .we .we-row .m { color: var(--we-mu); font-weight: 500; }
    .we .we-row .rs { color: var(--we-mu); font: 400 18px/26px var(--sans); }
    .we .we-row .ok { color: var(--we-ac); }
    .we .we-row .bad, .we .we-row .inf { color: var(--we-no); }
    .we .we-row .xo, .we .we-row .xo .fr { color: var(--we-mu); }
    .we .we-row .ct > .xo { padding-right: 3px; }
    .we .we-row .xo::after { content: ""; position: absolute; left: -3px; right: 0; top: 50%; height: 3px; margin-top: -1px; border-radius: 2px;
      background: var(--we-mu); transform-origin: left center; }
    .we .we-row .xo.an { animation: we-in .4s ease both, we-mute .3s ease 1.05s both; }
    .we .we-row .xo.an::after { animation: we-strk .3s ease 1.05s both; }
    .we .we-row .xo.an.late { animation: we-in .35s ease 1.1s both, we-mute .3s ease 2.2s both; }
    .we .we-row .xo.an.late::after { animation: we-strk .3s ease 2.2s both; }
    .we .we-row .ev { align-self: center; }
    .we .we-row .port { position: absolute; left: -13px; top: 50%; width: 22px; height: 22px; margin-top: -11px; box-sizing: border-box; display: grid;
      place-items: center; border: 3px solid var(--we-ln); border-radius: 50%; background: var(--we-sf); transition: border-color .3s ease; }
    .we .we-row .pf { width: 10px; height: 10px; border-radius: 50%; background: var(--we-ac); transform: scale(0); transition: transform .3s ease; }
    .we .we-row.k-len .pf { background: var(--we-fg); }
    .we .we-bay.on .we-row.k-sink { border-color: var(--we-ac); transition-delay: 0s, 0s, 1.1s, 0s; }
    .we .we-bay.on .we-row.k-len { border-color: var(--we-mu); transition-delay: 0s, 0s, .95s, 0s; }
    .we .we-bay.gp .we-row.k-none { border-style: dashed; color: var(--we-mu); }
    .we .we-bay.gp .we-row.k-none .port { border-style: dashed; }
    .we .we-bay.on .k-sink .port { border-color: var(--we-ac); transition-delay: 1.1s; }
    .we .we-bay.on .k-len .port { border-color: var(--we-fg); transition-delay: .95s; }
    .we .we-bay.on .k-sink .pf { transform: scale(1); transition-delay: 1.1s; }
    .we .we-bay.on .k-len .pf { transform: scale(1); transition-delay: .95s; }
    .we .we-tr, .we .we-br, .we .we-sb { fill: none; stroke: var(--we-ac); stroke-dasharray: 1 1; stroke-dashoffset: 1;
      transition: stroke-dashoffset .4s ease, stroke-opacity .3s ease; }
    .we .we-tr { stroke-width: 6; }
    .we .we-br, .we .we-sb { stroke-width: 4; }
    .we .we-cl { fill: none; stroke: var(--we-fg); stroke-width: 3; stroke-dasharray: 1 1; stroke-dashoffset: 1;
      transition: stroke-dashoffset .5s ease, stroke-opacity .3s ease; }
    .we .we-ct { fill: none; stroke: var(--we-fg); stroke-width: 12; stroke-dasharray: 2 9; opacity: 0; transition: opacity .25s ease, stroke-opacity .3s ease; }
    .we .we-bay.on .we-tr, .we .we-bay.on .we-cl { stroke-dashoffset: 0; transition-delay: .45s, 0s; }
    .we .we-bay.on .we-br, .we .we-bay.on .we-sb { stroke-dashoffset: 0; transition-delay: .85s, 0s; }
    .we .we-bay.on .we-ct { opacity: 1; transition-delay: .95s, 0s; }
    .we .we-mvp { fill: none; stroke: var(--we-fg); stroke-width: 3; stroke-dasharray: 1 1; stroke-dashoffset: 1;
      transition: stroke-dashoffset .45s ease, stroke-opacity .3s ease; }
    .we .we-mvh { fill: none; stroke: var(--we-fg); stroke-width: 3; stroke-linecap: round; stroke-linejoin: round; opacity: 0;
      transition: opacity .2s ease, stroke-opacity .3s ease; }
    .we .we-ov.mv .we-mvp { stroke-dashoffset: 0; transition-delay: .3s, 0s; }
    .we .we-ov.mv .we-mvh { opacity: 1; transition-delay: .75s, 0s; }
    .we .we-ov.mv.late .we-mvp { transition-delay: 1.45s, 0s; }
    .we .we-ov.mv.late .we-mvh { transition-delay: 1.9s, 0s; }

    .we .we-strip { left: 72px; top: 868px; height: 40px; display: flex; align-items: center; gap: 10px; padding: 0 16px; border-radius: 10px;
      color: var(--we-mu); font: 500 18px/1 var(--mono); white-space: nowrap; }
    .we .we-strip b { color: var(--we-fg); letter-spacing: .08em; }

    .we .we-svg { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; overflow: visible; pointer-events: none; }
    .we .we-svg path { fill: none; }
    .we .we-rail { stroke: var(--we-mu); stroke-width: 3; stroke-linecap: round; }
    .we .we-dg { stroke: var(--we-mu); stroke-width: 2; stroke-dasharray: 4 6; }
    .we .we-cord { stroke: var(--we-ac); stroke-width: 6; stroke-dasharray: 1 1; stroke-dashoffset: 1; transition: stroke-dashoffset .25s ease, stroke-opacity .3s ease; }
    .we .we-cord.go { stroke-dashoffset: 0; }
    .we .we-glh { stroke: var(--we-sf); stroke-width: 10; }
    .we .we-gla { stroke: var(--we-ac); stroke-width: 3; stroke-dasharray: 6 5; }
    .we .we-svg .we-glm path { fill: var(--we-ac); }
    .we.dim .we-tr, .we.dim .we-br, .we.dim .we-sb, .we.dim .we-cl, .we.dim .we-ct, .we.dim .we-cord, .we.dim .we-mvp, .we.dim .we-mvh, .we.dim .we-gla { stroke-opacity: .35; }
    .we.dim .we-svg .we-glm path { fill-opacity: .35; }
    .we.dim .we-vd .big, .we.dim .we-vd .x, .we.dim .we-chip .bd { color: var(--we-mu); }
    /* Step 5 (depth): the tape, the hub, the facets and the verdict step back; text keeps full opacity, in the muted ink. */
    .we.dim .we-root, .we.dim .we-hub, .we.dim .we-ck, .we.dim .we-sh, .we.dim .we-bay, .we.dim .we-vd {
      --we-fg: var(--we-mu); --we-ac: var(--we-mu); --we-am: var(--we-mu); --we-no: var(--we-mu); color: var(--we-mu); }
    .we.dim .we-root.tgt, .we.dim .we-hub, .we.dim .we-bay .we-row.k-sink, .we.dim .we-bay .we-row.k-len, .we.dim .we-bay .we-row .port { border-color: var(--we-ln); }

    .we .we-sr { position: absolute; width: 1px; height: 1px; margin: -1px; overflow: hidden; clip-path: inset(50%); white-space: nowrap; }

    @keyframes we-in { from { opacity: 0; transform: translateY(6px); } to { opacity: 1; transform: none; } }
    @keyframes we-slide { from { transform: translateX(var(--dx, 0px)); } }
    @keyframes we-out { from { opacity: 1; visibility: visible; } to { opacity: 0; visibility: hidden; } }
    @keyframes we-strk { from { transform: scaleX(0); } }
    @keyframes we-mute { from { color: var(--we-fg); } }
    @keyframes we-dip { 0%, 100% { opacity: 1; } 12%, 88% { opacity: .7; } }
    .we .nw { animation: we-in .4s ease both; }
    .we .nwd { animation: we-in .35s ease 1.1s both; }
    .we .nwm { animation: we-in .35s ease .75s both; }
    .we .nwl { animation: we-in .35s ease 1.9s both; }
    .we.we-now *, .we.we-now *::before, .we.we-now *::after { transition: none !important; animation: none !important; }
    .we.cr-still *, .we.cr-still *::before, .we.cr-still *::after { transition: none !important; animation: none !important; }
    @media (prefers-reduced-motion: reduce) {
      .we *, .we *::before, .we *::after { transition: none !important; animation: none !important; }
    }
  `,
  build: ({ h, s, stepper, head }) => {
    const CD = window.CracktroDeck;
    const DATA = { snapshot: "2026-12-22", nodes: 6, splits: 1 };
    // theory_nseq.cpp registration order at 3d30d3a1a. sink: implements subst_sink_i (apply_subst); len: the solver
    // facet, which broadcast_subst gives only add_length_constraint; none: receives nothing (why: what it holds).
    const FACETS = [
      { id: "eq", name: "word equations", kind: "sink" },
      { id: "deq", name: "disequations", kind: "sink" },
      { id: "solver", name: "arithmetic", kind: "len" },
      { id: "power", name: "powers", kind: "sink" },
      { id: "mem", name: "memberships", kind: "sink" },
      { id: "ncontains", name: "not-contains", kind: "sink" },
      { id: "replace_all", name: "replace-all", kind: "sink" },
      { id: "assumption", name: "branch assumptions", kind: "none", why: "Boolean facts" },
      { id: "req", name: "regex equations", kind: "none", why: "regex pairs" },
      { id: "lex", name: "lexicographic order", kind: "sink" },
      { id: "stoi", name: "string-to-int", kind: "none", why: "to-int terms" },
      { id: "ho", name: "higher-order ops", kind: "none", why: "map/fold terms" },
    ];
    const NSINK = FACETS.filter((f) => f.kind === "sink").length;
    const ROWH = (f) => (f.kind === "len" ? 92 : 46);
    // Registration order until a cut plugs in; then grouped by what the cut sends: the token facets (deq last, beside
    // arithmetic), arithmetic, and the four that hear nothing.
    const TOP_REG = [];
    FACETS.reduce((y, f) => (TOP_REG.push(y), y + ROWH(f) + 6), 212);
    const G1 = ["eq", "power", "mem", "ncontains", "replace_all", "lex", "deq"];
    const G3 = FACETS.filter((f) => f.kind === "none").map((f) => f.id);
    const TOP_GRP = FACETS.map((f) => (f.kind === "len" ? 614 : f.kind === "sink" ? 244 + 52 * G1.indexOf(f.id) : 748 + 52 * G3.indexOf(f.id)));
    const SINK_Y = G1.map((_, i) => 267 + 52 * i);
    const CHIP_Y = [256, 352, 448, 544, 640];
    const DEEP = 84;
    const HUB = { x: 876, y: 544, r: 1132 };
    const BAY = { x: 1100, y: 200, w: 760, h: 760 };

    // The root as the eq facet stores it (y x = x y in the trace), the input disequation and the five cuts.
    const ROOT = { eq: [["Y", "X"], ["X", "Y"]], deq: [["X"], ["Y"]] };
    const CUTS = [
      { v: "Y", repl: [] },
      { v: "X", repl: [] },
      { v: "Y", repl: ["X"], guard: "Y" },
      { v: "Y", repl: ["X", "Y′"], fresh: "Y′", guard: "Y" },
      { v: "X", repl: ["Y", "X′"], fresh: "X′", guard: "X" },
    ];
    const sub = (w, v, r) => w.flatMap((t) => (t === v ? r : [t]));
    const cancel = ([a, b]) => {
      let i = 0;
      while (i < a.length && i < b.length && a[i] === b[i]) i++;
      let j = 0;
      while (j < a.length - i && j < b.length - i && a[a.length - 1 - j] === b[b.length - 1 - j]) j++;
      return [a.slice(i, a.length - j), b.slice(i, b.length - j)];
    };
    const word = (w) => (w.length ? w.join("·") : "ε");
    const lens = (w) => (w.length ? w.map((t) => `|${t}|`).join(" + ") : "0");
    const cutText = (c) => `${c.v}:=${c.repl.length ? c.repl.join("·") : "ε"}`;
    // Small-length search: can any lengths satisfy |X| = |Y|, the cut's length equation, its guard and the propagated positivity?
    const lengthsClose = (c, pos) => {
      const R = [0, 1, 2, 3, 4];
      const sum = (L, w) => w.reduce((n, t) => n + L[t], 0);
      for (const a of R) for (const b of R) for (const p of R) for (const q of R) {
        const L = { X: a, Y: b, "X′": p, "Y′": q };
        if (L.X !== L.Y || L[c.v] !== sum(L, c.repl)) continue;
        if (c.guard && L[c.guard] <= 0) continue;
        if (pos && sum(L, pos) <= 0) continue;
        return false;
      }
      return true;
    };
    const NODES = CUTS.map((c) => {
      const eqS = ROOT.eq.map((w) => sub(w, c.v, c.repl));
      const eqC = cancel(eqS);
      const solved = !eqC[0].length && !eqC[1].length;
      const dS = ROOT.deq.map((w) => sub(w, c.v, c.repl));
      const dC = cancel(dS);
      const conflict = !dC[0].length && !dC[1].length;
      const pos = conflict ? null : !dC[0].length ? dC[1] : !dC[1].length ? dC[0] : null;
      return {
        eq: solved ? `${word(eqS[0])} = ${word(eqS[1])}` : `${word(eqC[0])} = ${word(eqC[1])}`,
        solved,
        deq: conflict ? `${word(dS[0])} ≠ ${word(dS[1])}` : `${word(dC[0])} ≠ ${word(dC[1])}`,
        conflict,
        moved: !!pos,
        len: `|${c.v}| = ${lens(c.repl)}`,
        l3: pos ? `${lens(pos)} > 0` : c.guard ? `|${c.guard}| > 0` : null,
        why: conflict ? `${word(dS[0])}≠${word(dS[1])}` : lengthsClose(c, pos) ? "lengths" : "open",
      };
    });
    // A child's two tapes: the cut substituted into each side of n0 (the variable's cell leaves, its replacement
    // arrives, the other cells slide over), then the shared front (p cells) and back (q cells) struck.
    const tapeOf = (k) => {
      const c = CUTS[k];
      const sides = ROOT.eq.map((w) => {
        const cells = [];
        let j = 0;
        w.forEach((t, i) => {
          if (t !== c.v) {
            cells.push({ t, j, cls: "mv", dx: (i - j) * 80 });
            j++;
            return;
          }
          cells.push({ t, j: i, cls: "out", gone: true });
          for (const r of c.repl) cells.push({ t: r, j: j++, cls: r === c.fresh ? "inc st" : "inc" });
        });
        return cells;
      });
      const kept = sides.map((cs) => cs.filter((x) => !x.gone));
      const [a, b] = kept;
      let p = 0;
      while (p < a.length && p < b.length && a[p].t === b[p].t) p++;
      let q = 0;
      while (q < a.length - p && q < b.length - p && a[a.length - 1 - q].t === b[b.length - 1 - q].t) q++;
      kept.forEach((cs) => cs.forEach((x) => (x.x = x.j < p || x.j >= cs.length - q)));
      const solved = p + q >= a.length && p + q >= b.length;
      return { sides, p, q, len: Math.max(a.length, b.length), solved, words: kept.map((cs) => cs.map((x) => x.t)) };
    };
    const ROOT_TAPE = ROOT.eq.map((w) => w.map((t, j) => ({ t, j, cls: "" })));

    const fmt = (t) =>
      String(t)
        .split(/([XY]′)/)
        .filter(Boolean)
        .map((p) => (/^[XY]′$/.test(p) ? h("span", { class: "fr" }, p) : p));
    const cutNodes = (c) => {
      if (!c.fresh) return [cutText(c)];
      return [`${c.v}:=${c.repl.filter((t) => t !== c.fresh).join("·")}·`, h("span", { class: "st-i" }, c.fresh)];
    };
    const cell = (t, cls) => h("span", { class: `we-cell${cls ? ` ${cls}` : ""}` }, t);
    const show = (node, on) => node.classList.toggle("we-hid", !on);

    // ---------- the tape viewer: n0 (or the dropped cut's child) on two token tapes, with the ruler ----------
    const cutLine = h("span", { class: "we-cut we-fx we-hid", "aria-hidden": "true" });
    const rootEb = h("span", { class: "we-eb" });
    const paintEb = (k) =>
      rootEb.replaceChildren(
        ...(k == null
          ? ["tape shows search node", h("span", { class: "we-np" }, "n0")]
          : ["tape shows", h("span", { class: "we-np on" }, `n${k + 1}`), h("span", { class: "sep", "aria-hidden": "true" }), "child of n0"]),
      );
    const tapeA = h("span", { class: "we-tape a" });
    const tapeB = h("span", { class: "we-tape b" });
    const deco = h("span", { class: "we-deco", "aria-hidden": "true" });
    const ruler = h("span", { class: "we-rul", "aria-hidden": "true" });
    const rulerLbl = h("span", { class: "we-rl" }, "|X| = |Y|");
    const kCut = h(
      "span",
      { class: "we-fx" },
      s(
        "svg",
        { width: 44, height: 40, viewBox: "0 0 44 40", "aria-hidden": "true" },
        s("rect", { class: "kc", x: 1, y: 8, width: 17, height: 24, rx: 4 }),
        s("rect", { class: "kc", x: 26, y: 8, width: 17, height: 24, rx: 4 }),
        s("path", { class: "kx", d: "M22 1V39" }),
      ),
      "Nielsen cut",
    );
    const key = h(
      "div",
      { class: "we-key", role: "group", "aria-label": "Key" },
      h("span", {}, cell("", "k"), "token"),
      h("span", {}, cell("", "k st"), "fresh variable"),
      h(
        "span",
        {},
        s("svg", { width: 44, height: 16, viewBox: "0 0 44 16", "aria-hidden": "true" }, s("path", { class: "rp", d: "M1 1H43M1 1V14M22 1V14M43 1V14M11.5 1V8M32.5 1V8" })),
        "length arithmetic",
      ),
      kCut,
    );
    const ROOT_LABEL =
      "Tape viewer, showing search node n0, the root: w1 asserts X·Y = Y·X, |X| = |Y| and X ≠ Y; the word facet stores Y·X = X·Y on two token tapes, with the ruler |X| = |Y|. Drop a cut chip here.";
    const root = h(
      "div",
      { class: "we-pn we-root", role: "group", "aria-label": ROOT_LABEL },
      rootEb,
      h("span", { class: "we-as" }, h("code", {}, "w1"), " asserts ", h("code", {}, "X·Y = Y·X"), ", ", h("code", {}, "|X| = |Y|"), ", ", h("code", {}, "X ≠ Y")),
      h("span", { class: "we-sa" }, "stored as"),
      tapeA,
      h("span", { class: "we-eqs", "aria-hidden": "true" }, "="),
      tapeB,
      deco,
      cutLine,
      ruler,
      rulerLbl,
      key,
    );
    // The root of the five-cut tree (its evidence: the five Nielsen cases); the viewer shows it until a cut is dropped.
    const n0Chip = h(
      "div",
      { class: "we-pn we-n0 we-fx we-hid", role: "group", "aria-label": "Search node n0, the root of the five cuts: Y·X = X·Y" },
      h("span", { class: "nm" }, "n0"),
      h("span", { class: "eq" }, "Y·X = X·Y"),
      window.CracktroDeck.evidence({
        kind: "diff",
        title: "PR #11966 · src/ast/seq/seq_eq_facet.cpp",
        file: "src/ast/seq/seq_eq_facet.cpp",
        first: 568,
        lines: [
          "+                if ((lv || !lu) && (rv || !ru)) {",
          "+                    // Two variables use the standard five Nielsen cases:",
          "+                    // either side is empty, the variables are equal, or",
          "+                    // one properly extends the other. The non-empty cases",
          "+                    // are guarded by len(v) > 0 to keep branches disjoint.",
        ],
        mark: [569, 570, 571, 572],
        note: "word_eq_split: the two-variable case opens with the five Nielsen cases; the non-empty ones are guarded by len(v) > 0 so the branches stay disjoint.",
        href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.cpp?plain=1#L568-L572",
      }),
    );
    const setRuler = (n) => {
      ruler.style.width = `${n * 80 - 8}px`;
      rulerLbl.style.left = `${64 + n * 80 + 8}px`;
    };
    // Lay out n0's tapes, or child k's; go: animate from n0 (cells slide, leave and arrive; the shared part is struck).
    const paintTape = (k, go) => {
      const tp = k == null ? null : tapeOf(k);
      const sides = tp ? tp.sides : ROOT_TAPE;
      [tapeA, tapeB].forEach((tape, si) =>
        tape.replaceChildren(
          ...sides[si]
            .filter((x) => go || !x.gone)
            .map((x) =>
              h(
                "span",
                {
                  class: ["we-cell", x.cls, x.x && "x", go && "an"].filter(Boolean).join(" "),
                  style: { left: `${x.j * 80}px`, ...(go && x.dx ? { "--dx": `${x.dx}px` } : {}) },
                },
                x.t,
              ),
            ),
        ),
      );
      const an = go ? " an" : "";
      const dk = [];
      if (tp && tp.solved) dk.push(h("span", { class: `we-tag${an}`, style: { left: `${64 + tp.len * 80 + 10}px`, top: "162px" } }, "solved ✓"));
      else if (tp) {
        const l = 64 + tp.p * 80 - 6;
        const r = 64 + (tp.len - tp.q) * 80 - 2;
        dk.push(
          h("span", { class: `we-blk${an}`, style: { left: `${l}px`, width: `${r - l}px` } }),
          h("span", { class: `we-tag${an}`, style: { left: `${r + 12}px`, top: "162px" } }, "n0's shape"),
        );
      }
      deco.replaceChildren(...dk);
      setRuler(tp ? tp.len : 2);
      paintEb(tp ? k : null);
      root.setAttribute(
        "aria-label",
        tp
          ? `Tape viewer, showing n${k + 1}, a child of n0: the cut ${cutText(CUTS[k])} turns the tapes into ${tp.words.map(word).join(" = ")}; ${
              tp.solved ? "both sides match, so the word equation is solved." : `the shared front is struck, leaving ${NODES[k].eq}, the same shape as n0.`
            }`
          : ROOT_LABEL,
      );
    };
    // ---------- verdict (step 4) ----------
    const verdict = h(
      "div",
      { class: "we-pn we-vd we-fx we-hid" },
      h("span", { class: "big" }, "unsat"),
      h(
        "span",
        { class: "ln" },
        h("span", {}, `${DATA.nodes} search nodes`),
        h("span", { class: "sep" }),
        h("span", {}, `${DATA.splits} Nielsen split`),
        window.CracktroDeck.evidence({
          kind: "run",
          title: "w1 · z3 -st smt.string_solver=nseq",
          first: 1,
          href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/one-cut-reaches-seven-of-twelve-facets-arithmetic-gets-only-its-length.md",
          lines: [
            "(declare-const x String)",
            "(declare-const y String)",
            "(assert (= (str.++ x y) (str.++ y x)))",
            "(assert (= (str.len x) (str.len y)))",
            "(assert (not (= x y)))",
            "(check-sat)",
            "$ z3 -st smt.string_solver=nseq w1.smt2",
            "unsat",
            ":seq-nielsen-split-num-splits 1",
            ":seq-stx-num-dfs-nodes 6",
          ],
        }),
      ),
      h("span", { class: "ln mu" }, h("span", { class: "x" }, "⊥*"), "lengths clash, inferred"),
      h(
        "span",
        { class: "ln" },
        "Lean model: no sixth cut",
        window.CracktroDeck.evidence({
          kind: "markdown",
          title: "lean/README.md: module table (word equations)",
          file: "lean/README.md",
          first: 331,
          lines: [
            "| `NielsenSplit.lean` | `word_eq_split::split`: length alignment, `seq-eq-char`, the five-way split and the block split, forward and backward | `fiveWay_exhaustive`, `blockSplit_exhaustive`, `WalkInv.fiveWay`, `WalkInv.blockSplit`, `WalkInv.charEq`, `WalkInv.lengthAlign` |",
            "| `EqRules.lean` | the substitution log (`apply_subst`, `eliminate`), `simplify_equation`, `reduce_eq` (`reduce_front`, `reduce_back`, `split_bag`), `eq_split` | `NodeInv`, `elim_sound`, `ReduceSound.andThen`, `WalkInv.reduce_clash`, `WalkInv.eqSplit`, `NodeInv.solve`, `NodeInv.fiveWay` |",
            "| `DeqRules.lean` | `deq_facet` (`simplify`, `deq_propagation`, `deq_split`) and the disequations of `new_diseq_eh` | `cancelDeq_neq_iff`, `deqSplit_exhaustive`, `deqSplit_sound`, `WalkInv.deqSplit`, `NodeInv.deqSplit`, `NodeInv.deqEmptySide` |",
          ],
          mark: [331, 332, 333],
          note: "The Lean README module table maps NielsenSplit, EqRules and DeqRules to the C++ functions they model; fiveWay_exhaustive is proved for this Lean model of the split, not for the C++ itself.",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L331-L333",
        }),
      ),
    );

    // ---------- the five cut chips, hanging off n0 ----------
    const chipLabel = (k, closed, deep) => {
      const c = CUTS[k];
      const n = NODES[k];
      const base = `n${k + 1}, a child of n0: the cut ${cutText(c)}${c.fresh ? ` with the fresh variable ${c.fresh}` : ""}`;
      const cost = deep ? (c.fresh ? "; it adds one toward the depth bound" : "; it is free for the depth bound") : "";
      if (closed)
        return `${base}: closed, ${n.conflict ? `on ${n.deq} in the disequations` : "on lengths (inferred)"}${cost}. Drag it onto the tape, or press Enter, to replay it.`;
      return `${base}. Drag it onto the tape, or press Enter, to send it to the facets.`;
    };
    const badges = [];
    const chips = CUTS.map((c, k) => {
      const n = NODES[k];
      const bd = h(
        "span",
        { class: "bd we-fx we-hid", "aria-hidden": "true" },
        ...(n.conflict ? [h("span", { class: "why" }, n.why), h("b", {}, "⊥")] : [h("b", {}, "⊥"), h("i", {}, "*")]),
      );
      badges.push(bd);
      return h(
        "button",
        { class: "we-chip we-fx we-hid", type: "button", style: { top: `${CHIP_Y[k] - 40}px` }, "aria-label": chipLabel(k, false, false) },
        h("span", { class: "top" }, h("span", { class: "nm" }, `n${k + 1}`), ...(c.fresh ? [h("span", { class: "pb", "aria-hidden": "true" }, "+1")] : [])),
        h("span", { class: "cu" }, h("span", { class: "grip", "aria-hidden": "true" }), h("span", {}, ...cutNodes(c))),
        bd,
      );
    });
    // Depth-bound cost: the two columns the chips sit in at step 5.
    const dls = [
      h("span", { class: "we-dl we-fx we-hid", style: { left: "560px" } }, "free"),
      h("span", { class: "we-dl pl we-fx we-hid", style: { left: `${560 + DEEP}px` } }, "+1 toward bound"),
    ];
    const afford = h("div", { class: "we-af we-fx we-hid" }, h("span", { class: "grip", "aria-hidden": "true" }), "drag onto the tape");
    const labelled = (b, text) => {
      b.classList.add("lb");
      b.setAttribute("aria-label", `Show evidence: ${text}`);
      b.append(h("span", {}, text));
      return b;
    };
    const depthNote = h(
      "div",
      { class: "we-pn we-dn we-fx we-hid" },
      h(
        "span",
        { class: "ln" },
        "depth bound counts only stamped cuts",
        labelled(
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/ast/seq/seq_eq_facet.cpp",
            file: "src/ast/seq/seq_eq_facet.cpp",
            first: 619,
            lines: [
              "+                        expr_ref_vector repl(m);",
              "+                        if (fwd) { repl.push_back(v2); repl.push_back(v1p); }",
              "+                        else     { repl.push_back(v1p); repl.push_back(v2); }",
              "+                        br.push_back(branch{ fwd ? \"v1:=v2.v1'\" : \"v1:=v1'.v2\", v1, repl, v1_pos, false });",
              "+                    }",
              "+                    {",
              "+                        expr_ref_vector repl(m);",
              "+                        if (fwd) { repl.push_back(v1); repl.push_back(v2p); }",
              "+                        else     { repl.push_back(v2p); repl.push_back(v1); }",
              "+                        br.push_back(branch{ fwd ? \"v2:=v1.v2'\" : \"v2:=v2'.v1\", v2, repl, v2_pos, false });",
            ],
            mark: [622, 628],
            note: "The two extension branches mint a fresh variable and are marked non-progress (false), so each counts once against the depth bound. The block split, used when a variable faces letters, marks its whole-block branch with a fresh tail (v:=c·v′) non-progress the same way; w1 never takes it.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.cpp?plain=1#L619-L628",
          }),
          "split",
        ),
        labelled(
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/util/stx_search_tree.h",
            file: "src/util/stx_search_tree.h",
            first: 1182,
            lines: [
              "+                        // progress edges (a variable eliminated, an arithmetic decision) are",
              "+                        // free; only edges introducing fresh variables count towards the bound",
              "+                        cr = dfs(depth + (cur_edge.is_progress() ? 0 : 1), &cur_edge, child_pure);",
            ],
            mark: [1182, 1183, 1184],
            note: "The search's depth bound: progress edges are free; only edges that introduce fresh variables count.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1182-L1184",
          }),
          "bound",
        ),
      ),
    );
    // ---------- the hub: the predict card until a cut plugs in ----------
    const pred = h("div", { class: "we-pn we-pred we-fx" }, h("span", { class: "we-eb" }, "predict"), h("span", { class: "q" }, "Which seven facets will hear a cut?"));
    const hubCut = h("span", { class: "cu" });
    const hub = h(
      "div",
      { class: "we-pn we-hub we-fx we-hid" },
      hubCut,
      h(
        "span",
        { class: "ln" },
        "reaches ",
        h("b", {}, `${NSINK} of ${FACETS.length}`),
        window.CracktroDeck.evidence({
          kind: "run",
          title: "Facets at 3d30d3a1a · git grep",
          first: 1,
          href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/one-cut-reaches-seven-of-twelve-facets-arithmetic-gets-only-its-length.md",
          lines: [
            "$ git grep -h -o -E 'register_facet_bound<seq::[a-z_]+>' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src/smt/theory_nseq.cpp",
            "register_facet_bound<seq::eq_facet>",
            "register_facet_bound<seq::deq_facet>",
            "register_facet_bound<seq::solver_facet>",
            "register_facet_bound<seq::power_facet>",
            "register_facet_bound<seq::mem_facet>",
            "register_facet_bound<seq::ncontains_facet>",
            "register_facet_bound<seq::replace_all_facet>",
            "register_facet_bound<seq::assumption_facet>",
            "register_facet_bound<seq::req_facet>",
            "register_facet_bound<seq::lex_facet>",
            "register_facet_bound<seq::stoi_facet>",
            "register_facet_bound<seq::ho_facet>",
            "$ git grep -h 'public subst_sink_i' 3d30d3a1ac0d59f46dfb429952bd77d05049e925 -- src",
            "    class eq_facet : public stx::facet_i, public subst_sink_i {",
            "    class deq_facet : public stx::facet_i, public subst_sink_i {",
            "    class lex_facet : public stx::facet_i, public subst_sink_i {",
            "    class mem_facet : public stx::facet_i, public subst_sink_i {",
            "    class ncontains_facet : public stx::facet_i, public subst_sink_i {",
            "    class power_facet : public stx::facet_i, public subst_sink_i {",
            "    class replace_all_facet : public stx::facet_i, public subst_sink_i {",
          ],
        }),
      ),
    );
    const nilLine = h("span", { class: "we-fx we-hid" }, h("span", { class: "nil" }, "∅"), "empty");
    const ckey = h(
      "div",
      { class: "we-pn we-ck we-fx we-hid", role: "group", "aria-label": "Cable key" },
      h(
        "span",
        {},
        s("svg", { width: 40, height: 16, viewBox: "0 0 40 16", "aria-hidden": "true" }, s("path", { class: "ks", d: "M2 8H38" })),
        "substitution",
        window.CracktroDeck.evidence({
          kind: "diff",
          title: "PR #11966 · src/ast/seq/seq_eq_facet.h",
          file: "src/ast/seq/seq_eq_facet.h",
          first: 67,
          lines: [
            "+    // Mixin for facets that must stay synchronized with token",
            "+    // substitutions chosen elsewhere.",
            "+    class subst_sink_i {",
            "+    public:",
            "+        virtual ~subst_sink_i() = default;",
            "+        // `subst_dep` justifies the substitution itself. Each sink joins",
            "+        // it into the dependencies of the constraints it mutates.",
            "+        virtual void apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) = 0;",
            "+    };",
          ],
          mark: [67, 68, 72, 73, 74],
          note: "subst_sink_i, the substitution sink every token-based facet implements: each sink rewrites its constraints and joins the substitution's dependency into them.",
          href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.h?plain=1#L67-L75",
        }),
      ),
      h(
        "span",
        {},
        s(
          "svg",
          { width: 40, height: 16, viewBox: "0 0 40 16", "aria-hidden": "true" },
          s("path", { class: "kl", d: "M2 8H38" }),
          s("path", { class: "kt", d: "M2 8H38" }),
        ),
        "length only",
        window.CracktroDeck.evidence({
          kind: "diff",
          title: "PR #11966 · src/ast/seq/seq_eq_facet.cpp",
          file: "src/ast/seq/seq_eq_facet.cpp",
          first: 403,
          lines: [
            "+            if (auto* sink = dynamic_cast<subst_sink_i*>(&target.facet(id)))",
            "+                sink->apply_subst(var, repl, subst_dep);",
            "+        }",
            "+        // Also assert the matching length equation for sequence-sorted",
            "+        // variables. Character-sorted substitutions have no len().",
            "+        if (var->get_sort()->get_family_id() != mgr.mk_family_id(\"seq\"))",
            "+            return;",
            "+        expr_ref_vector lhs(mgr);",
            "+        lhs.push_back(var);",
            "+        sf.add_length_constraint(lhs, repl, subst_dep, substitution);",
          ],
          mark: [403, 404, 406, 412],
          note: "broadcast_subst: every facet that is a subst_sink_i applies the substitution; then the arithmetic (solver) facet gets only the matching length equation.",
          href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.cpp?plain=1#L403-L412",
        }),
      ),
      nilLine,
    );

    // ---------- the patch bay: twelve facets, regrouped by what a cut sends them ----------
    const nodePill = h("span", { class: "we-np" }, "n0");
    const shR = h("span", { class: "r we-fx" }, "one per kind of constraint");
    const shead = h("div", { class: "we-sh" }, h("span", { class: "t" }, "facets of", nodePill), shR);
    const gh1 = h(
      "div",
      { class: "we-gh g1 we-fx we-hid" },
      "work on tokens",
      window.CracktroDeck.evidence({
        kind: "markdown",
        title: "RELEASE_NOTES.md, 5.5.0: word equations and disequalities",
        file: "RELEASE_NOTES.md",
        first: 49,
        lines: [
          "- **Word equations and disequalities:** `eq_facet` applies Nielsen",
          "  transformations directly to `expr_ref`/`seq_util` terms, stripping",
          "  common prefixes, making forced substitutions, and detecting symbol",
          "  clashes. A separate split plugin makes Nielsen choices. `deq_facet`",
          "  consumes broadcast substitutions to discharge disequalities or detect",
          "  conflicts without branching itself. Token-list facets share the",
          "  `subst_sink_i` substitution interface.",
        ],
        mark: [52, 53, 54, 55],
        note: "Release notes for 5.5.0: deq_facet consumes broadcast substitutions, and the token-list facets share the subst_sink_i interface.",
        href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L49-L55",
      }),
    );
    const gh3 = h("div", { class: "we-gh g3 we-fx we-hid" }, "no token lists");
    const rowEv = {
      deq: window.CracktroDeck.evidence({
        kind: "diff",
        title: "PR #11966 · src/ast/seq/seq_eq_facet.h",
        file: "src/ast/seq/seq_eq_facet.h",
        first: 377,
        lines: [
          "+    /**",
          "+     * Facet holding pending word disequations (`lhs != rhs`). It reacts",
          "+     * to substitutions broadcast from other facets, discharges a",
          "+     * disequation once distinct leading constants are exposed, and",
          "+     * reports a conflict if both sides reduce to empty.",
          "+     */",
          "+    class deq_facet : public stx::facet_i, public subst_sink_i {",
        ],
        mark: [378, 379, 380, 381],
        note: "deq_facet holds the disequations: it rewrites them as substitutions arrive and reports a conflict when both sides reduce to empty (n3: X ≠ X cancels to ε ≠ ε).",
        href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.h?plain=1#L377-L383",
      }),
      solver: window.CracktroDeck.evidence({
        kind: "diff",
        title: "PR #11966 · src/ast/seq/seq_eq_facet.cpp",
        file: "src/ast/seq/seq_eq_facet.cpp",
        first: 1182,
        lines: [
          "+            if (!dq.active() || (!dq.m_lhs.empty() && !dq.m_rhs.empty()))",
          "+                continue;",
          "+            auto& sf = ac.solver_facet_ref();",
          "+            auto& a = sf.get_arith_util();",
          "+            expr_ref len = mk_side_len(u, a, m, dq.m_lhs.empty() ? dq.m_rhs : dq.m_lhs);",
          "+            expr_ref zero(a.mk_int(0), m);",
          "+            sf.add_constraint(a.mk_gt(len, zero), dq.m_dep, dq.m_proof, symbol(\"seq-deq-nonempty\"));",
          "+            f.remove_disequation_trailed(i);",
        ],
        mark: [1182, 1186, 1188, 1189],
        note: "deq_propagation: a disequation with one empty side leaves the disequation facet (removed) and becomes len(other side) > 0 in the arithmetic facet (rule seq-deq-nonempty).",
        href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_eq_facet.cpp?plain=1#L1182-L1189",
      }),
    };
    const rows = FACETS.map((f, i) => {
      const ct = h("span", { class: "ct" });
      const row = h(
        "div",
        {
          class: `we-row k-${f.kind}${f.kind === "len" ? " ar" : ""}`,
          "data-cr-chart-mark": "",
          style: { top: `${TOP_REG[i] - BAY.y}px`, height: `${ROWH(f)}px` },
        },
        h("span", { class: "port", "aria-hidden": "true" }, h("span", { class: "pf", "data-cr-chart-mark": "" })),
        h("span", { class: "nm" }, f.name, ...(f.kind === "len" ? [h("span", { class: "hl" }, "holds lengths")] : [])),
        ct,
        h("span", { class: "ev" }, ...(rowEv[f.id] ? [rowEv[f.id]] : [])),
      );
      return { f, row, ct, last: [] };
    });
    // One trunk from the hub to a brace over the seven token facets; a ruler cable (length only) to arithmetic.
    const AR = `M${HUB.r} 568C1210 568 1210 660 1288 660`;
    const cables = [
      s("path", { class: "we-tr", d: `M${HUB.r} 520C1190 520 1190 423 1246 423`, pathLength: 1, "data-cr-chart-mark": "" }),
      s("path", { class: "we-br", d: "M1246 423Q1258 423 1258 411V279Q1258 267 1270 267", pathLength: 1 }),
      s("path", { class: "we-br", d: "M1246 423Q1258 423 1258 435V567Q1258 579 1270 579", pathLength: 1 }),
      ...SINK_Y.map((y, i) => s("path", { class: "we-sb", d: `M${i === 0 || i === SINK_Y.length - 1 ? 1270 : 1258} ${y}H1288`, pathLength: 1 })),
      s("path", { class: "we-cl", d: AR, pathLength: 1, "data-cr-chart-mark": "" }),
      s("path", { class: "we-ct", d: AR }),
    ];
    const vb = `${BAY.x} ${BAY.y} ${BAY.w} ${BAY.h}`;
    // deq -> arithmetic: a disequation with an empty side leaves for arithmetic as a length fact.
    const ov = s(
      "svg",
      { class: "we-ov", viewBox: vb, width: BAY.w, height: BAY.h, "aria-hidden": "true" },
      s("path", { class: "we-mvp", pathLength: 1, d: "M1626 579H1740Q1764 579 1764 603V663Q1764 687 1740 687H1694" }),
      s("path", { class: "we-mvh", d: "M1706 679L1694 687L1706 695" }),
    );
    const bay = h(
      "div",
      { class: "we-bay", "data-cr-chart": "", role: "group", "aria-label": "The twelve facets of the search node and what a cut sends each" },
      s("svg", { viewBox: vb, width: BAY.w, height: BAY.h, "aria-hidden": "true" }, ...cables),
      gh1,
      gh3,
      ...rows.map((r) => r.row),
      ov,
    );

    const strip = h(
      "div",
      { class: "we-pn we-strip" },
      h("b", {}, "MEASURED"),
      h("span", { class: "sep" }),
      h("span", {}, "w1, build of 3d30d3a1a"),
      h("span", { class: "sep" }),
      h("span", {}, `snapshot ${DATA.snapshot}`),
    );
    const live = h("div", { class: "we-sr", "aria-live": "polite" });

    // ---------- wires: n0 to the chips, depth guides, the viewer link, and the cord from the chosen chip to the hub ----------
    const P = (d, cls) => s("path", { d, class: cls });
    const rails = s(
      "g",
      { class: "we-g we-hid" },
      P(`M542 202V${CHIP_Y[4]}`, "we-rail"),
      ...CHIP_Y.map((y) => P(`M542 ${y}H700`, "we-rail")),
    );
    const depthG = s("g", { class: "we-g we-hid" }, P("M566 206V688", "we-dg"), P(`M${566 + DEEP} 206V688`, "we-dg"));
    // A dashed link from the chip on the tape to the viewer's edge; its halo lifts it over the rails.
    const VIEW_R = 504;
    const glHalo = P("", "we-glh");
    const glLine = s("path", { d: "", class: "we-gla", "marker-end": "url(#we-glk)" });
    const glk = CD.aw.arrow("we-glk", "currentColor", 4);
    glk.setAttribute("class", "we-glm");
    const glG = s("g", { class: "we-g we-hid" }, s("defs", {}, glk), glHalo, glLine);
    const cord = s("path", { class: "we-cord go", pathLength: 1, d: `M770 ${HUB.y}H${HUB.x}` });
    const cordG = s("g", { class: "we-g we-hid" }, cord);
    const svg = s("svg", { class: "we-svg", viewBox: "0 0 1920 1080", width: 1920, height: 1080, "aria-hidden": "true" }, depthG, rails, glG, cordG);

    const el = h(
      "section",
      { class: "slide we" },
      svg,
      head("Word equations", "One cut reaches seven of twelve facets; arithmetic gets only its length"),
      root,
      verdict,
      n0Chip,
      ...chips,
      ...dls,
      afford,
      depthNote,
      pred,
      hub,
      ckey,
      shead,
      bay,
      strip,
      live,
    );
    // ---------- state ----------
    const CANON = [null, null, 3, 3, 3, 3];
    const MODE = [null, null, "sent", "rewritten", "rewritten", "rewritten"];
    let step = 0;
    let sel = null;
    let mode = null;
    let lever = false;
    let entering = false;
    let drag = null;
    let noClick = -1;
    let tapeKey = null;

    // Each facet's lines for the selected child: { t: text, m: muted, mk: mark, xo: struck (it left the facet),
    // hd: handed over by the disequations, rs: what a facet that hears nothing holds instead }.
    const linesOf = (f, n, on, rew, marks) => {
      if (f.id === "eq") return [rew ? { t: n.eq, mk: n.solved ? "ok" : null } : { t: "Y·X = X·Y" }];
      if (f.id === "deq") {
        if (!rew) return [{ t: "X ≠ Y" }];
        return [n.conflict ? { t: n.deq, mk: marks ? "bad" : null } : { t: n.deq, xo: n.moved, m: !n.moved }];
      }
      if (f.id === "solver")
        return [
          { t: "|X| = |Y|", m: on },
          ...(on ? [{ t: n.len }] : []),
          ...(rew && n.l3 ? [{ t: n.l3, hd: n.moved, mk: marks && !n.conflict ? "inf" : null }] : []),
        ];
      if (f.kind === "none") return on ? [{ t: f.why, rs: true }] : [];
      return rew ? [{ t: "∅", m: true }] : [];
    };
    const MK = { ok: " ✓", bad: " ⊥", inf: " ⊥*" };
    const instantly = (fn) => {
      el.classList.add("we-now");
      fn();
      void el.offsetWidth;
      el.classList.remove("we-now");
    };
    // anim: null (instant), "pulse" (a cut plugs in: cables draw, lines arrive with them) or "step" (lines change in
    // place); force: replay the tape rewrite even when that child is already on the tape.
    const paint = (anim, force) => {
      const k = sel;
      const on = k != null;
      const c = on ? CUTS[k] : null;
      const n = on ? NODES[k] : null;
      const rew = on && mode === "rewritten";
      const marks = step >= 4;
      const deep = step >= 5;
      const pulse = anim === "pulse";
      const want = rew ? k : null;
      const tapeGo = !!anim && want != null && (force || want !== tapeKey);
      if (pulse || tapeGo) {
        // Reset what replays: the cord and cables (a new plug), the hand-off arrow, and the ruler (back to n0's width).
        el.classList.add("we-now");
        if (pulse) {
          bay.classList.remove("on");
          cord.classList.remove("go");
        }
        if (tapeGo) setRuler(2);
        ov.classList.remove("mv");
        void el.offsetWidth;
        el.classList.remove("we-now");
        void el.offsetWidth;
      }
      root.classList.toggle("tgt", step >= 1);
      root.classList.toggle("ch", want != null);
      show(cutLine, step >= 1 && want == null);
      show(kCut, want == null);
      [rails, n0Chip, ...chips].forEach((x) => show(x, step >= 1));
      show(afford, step >= 1 && !deep);
      chips.forEach((b, j) => {
        b.classList.toggle("on", j === k);
        b.classList.toggle("deep", deep && !!CUTS[j].fresh);
        b.classList.toggle("cl", marks);
        b.setAttribute("aria-label", chipLabel(j, marks, deep));
      });
      // The viewer link steps back with the viewer at step 5.
      show(glG, want != null && !(deep && !lever));
      if (want != null) {
        const gx = 566 + (deep && CUTS[want].fresh ? DEEP : 0);
        const gy = CHIP_Y[want] - 26;
        glHalo.setAttribute("d", `M${gx} ${gy}H${VIEW_R + 6}`);
        glLine.setAttribute("d", `M${gx} ${gy}H${VIEW_R + 6}`);
      }
      badges.forEach((b) => show(b, marks));
      [...dls, depthG, depthNote].forEach((x) => show(x, deep));
      show(verdict, marks);
      show(pred, !on);
      [hub, ckey, cordG, gh1, gh3].forEach((x) => show(x, on));
      show(shR, !on);
      show(nilLine, rew);
      el.classList.toggle("dim", deep && !lever);
      if (on) {
        hubCut.replaceChildren(...cutNodes(c));
        const x = 770 + (deep && c.fresh ? DEEP : 0);
        const y = CHIP_Y[k];
        const dx = Math.max(12, (HUB.x - x) / 2);
        cord.setAttribute("d", y === HUB.y ? `M${x} ${y}H${HUB.x}` : `M${x} ${y}C${x + dx} ${y} ${HUB.x - dx} ${HUB.y} ${HUB.x} ${HUB.y}`);
      }
      cord.classList.add("go");
      nodePill.textContent = on ? `n${k + 1}` : "n0";
      nodePill.classList.toggle("on", on);
      bay.classList.toggle("on", on);
      // Rows that change place cross each other; their text dips while they move.
      const regroup = !!anim && on !== bay.classList.contains("gp");
      bay.classList.remove("sh");
      if (regroup) void bay.offsetWidth;
      bay.classList.toggle("sh", regroup);
      bay.classList.toggle("gp", on);
      rows.forEach((r, i) => (r.row.style.top = `${(on ? TOP_GRP : TOP_REG)[i] - BAY.y}px`));
      for (const r of rows) {
        const spec = linesOf(r.f, n, on, rew, marks);
        r.ct.replaceChildren(
          ...spec.map((ln, i) => {
            const prev = r.last[i];
            const fresh = !prev || prev.t !== ln.t;
            const changed = fresh || prev.mk !== ln.mk || !!prev.xo !== !!ln.xo;
            let fx = "";
            if (anim && changed) {
              if (ln.xo) fx = pulse ? "an late" : "an";
              else if (ln.hd && fresh) fx = pulse ? "nwl" : "nwm";
              else fx = pulse ? "nwd" : "nw";
            }
            const cls = [ln.m && "m", ln.rs && "rs", ln.xo && "xo", fx].filter(Boolean).join(" ");
            return h("span", cls ? { class: cls } : {}, ...fmt(ln.t), ln.mk ? h("span", { class: ln.mk }, MK[ln.mk]) : null);
          }),
        );
        r.last = spec;
      }
      ov.classList.toggle("mv", rew && n.moved);
      ov.classList.toggle("late", pulse);
      paintTape(want, tapeGo);
      tapeKey = want;
    };
    const paintStep = (i, meta) => {
      dragEnd();
      const from = step;
      step = i;
      sel = CANON[i];
      mode = MODE[i];
      lever = false;
      live.textContent = "";
      const instant = !!meta.instant || entering || !(meta.direction > 0) || CD.reducedMotion();
      if (instant) instantly(() => paint(null));
      else paint(i === 2 && from < 2 ? "pulse" : "step");
    };
    const apply = (k) => {
      if (step < 1) return;
      sel = k;
      mode = "rewritten";
      lever = true;
      if (CD.reducedMotion()) instantly(() => paint(null));
      else paint("pulse", true);
      const n = NODES[k];
      live.textContent = `n${k + 1}, ${cutText(CUTS[k])}, reaches ${NSINK} of ${FACETS.length} facets; arithmetic gets only ${n.len}. ${
        n.solved ? "Both tapes match: the word equation is solved." : `The tapes leave ${n.eq}, the shape of n0.`
      }`;
    };

    // ---------- drag a cut chip onto the tape (a click, Enter or Space also plugs it in) ----------
    const toSlide = (e) => {
      const r = el.getBoundingClientRect();
      const z = r.width / 1920 || 1;
      return [(e.clientX - r.left) / z, (e.clientY - r.top) / z];
    };
    const overRoot = ([x, y]) => x >= 72 && x <= VIEW_R && y >= 172 && y <= 636;
    function dragEnd() {
      if (drag) {
        if (drag.ghost) drag.ghost.remove();
        if (drag.b.hasPointerCapture && drag.b.hasPointerCapture(drag.id)) drag.b.releasePointerCapture(drag.id);
        drag = null;
      }
      root.classList.remove("drop");
    }
    chips.forEach((b, k) => {
      b.addEventListener("pointerdown", (e) => {
        if (e.button !== 0 || step < 1) return;
        dragEnd();
        drag = { k, b, id: e.pointerId, x0: e.clientX, y0: e.clientY, ghost: null };
        b.setPointerCapture(e.pointerId);
      });
      b.addEventListener("pointermove", (e) => {
        if (!drag || drag.id !== e.pointerId) return;
        if (!drag.ghost) {
          if (Math.hypot(e.clientX - drag.x0, e.clientY - drag.y0) < 6) return;
          drag.ghost = h("div", { class: "we-ghost", "aria-hidden": "true" }, h("span", {}, ...cutNodes(CUTS[k])));
          el.append(drag.ghost);
        }
        const p = toSlide(e);
        drag.ghost.style.left = `${p[0] - 102}px`;
        drag.ghost.style.top = `${p[1] - 30}px`;
        root.classList.toggle("drop", overRoot(p));
      });
      const up = (e, cancelled) => {
        if (!drag || drag.id !== e.pointerId) return;
        const moved = !!drag.ghost;
        const hit = !cancelled && moved && overRoot(toSlide(e));
        dragEnd();
        if (moved) noClick = e.timeStamp + 400;
        if (hit) apply(k);
      };
      b.addEventListener("pointerup", (e) => up(e, false));
      b.addEventListener("pointercancel", (e) => up(e, true));
      b.addEventListener("click", (e) => {
        if (e.timeStamp > noClick) apply(k);
      });
    });

    const st = stepper(5, {
      el,
      onStep: (i, n, meta) => paintStep(i, meta),
      describe: [
        "Five cut chips hang off n0: Y or X empty, Y equal to X, or one extending the other with a stamped fresh variable. Drag one onto the tape.",
        `n4, the cut Y:=X·Y′, plugs into the hub: the facets regroup, the ${NSINK} that work on tokens get the substitution through one brace, arithmetic gets only the length, and four with no token lists stay dark.`,
        "The tape now shows n4, a child of n0, and changes in place: Y becomes X·Y′, the shared X is struck, and Y′·X = X·Y′ has n0's shape; ε ≠ Y′ leaves the disequations as |Y′| > 0 in arithmetic.",
        `All five children close: n3 on X ≠ X, the others on lengths (inferred from the trace). Unsat in ${DATA.nodes} search nodes and ${DATA.splits} Nielsen split.`,
        "n4 and n5 each add +1 toward the depth bound, which counts only edges that bring in a fresh variable; n1, n2 and n3 are free. Next: powers.",
      ],
    });
    paint(null);

    return {
      group: "facets",
      el,
      notes: [
        `What: w1 asserts x·y = y·x, |x| = |y| and x ≠ y (lowercase in SMT-LIB, capitals on stage). At the root n0 the eq facet holds the equation as y·x = x·y: theory_nseq::new_eq_eh files the two sides in the order the core passes them, so the tape shows Y·X = X·Y and the first cut lands on Y. Predict: which seven of the ${FACETS.length} facets hear a cut? Once a cut plugs in, the rows regroup by what broadcast_subst sends: the seven token-based facets that implement subst_sink_i (eq, deq, power, mem, ncontains, replace_all, lex) get apply_subst through one brace; the solver facet holds lengths and gets only add_length_constraint (for n4, |Y| = |X| + |Y′|); assumption (branch-local Boolean assumptions), req (pending regex (dis)equality requests), stoi ((stoi term, depth) pairs) and ho (map/fold terms) hold no token lists and receive nothing. On w1 only eq, deq and the solver facet hold constraints (the solver facet holds 8 at n0; the stage shows |X| = |Y|), so five sinks are reached but empty (∅). The left panel is a viewer: it shows n0 until a cut is dropped, then that cut's child (its eyebrow names the node); the n0 chip at the top of the five-cut tree is the root all five children hang off.`,
        "Why: word_eq_split cuts the two head variables five ways: Y:=ε, X:=ε, Y:=X, Y:=X·Y′, X:=Y·X′; Y:=X and the two extensions carry a len(v) > 0 guard that keeps the branches disjoint (n3's |Y| > 0 is that guard; the stage leaves out n4's and n5's guards). At n4 the tapes become X·Y′·X = X·X·Y′; the eq facet strips the shared X and keeps Y′·X = X·Y′, the root's commuting shape over the fresh Y′: the textbook Nielsen loop, which word rules alone could keep cutting. deq_propagation turns ε ≠ Y′ into |Y′| > 0 in the solver facet (rule seq-deq-nonempty) and removes the disequation (remove_disequation_trailed), so the stage strikes it. n3 closes in the deq facet: X ≠ X cancels to ε ≠ ε (deq_facet::simplify, rule seq-deq-identical). For n1, n2, n4 and n5 the trace lists only the new constraints; their lengths contradict |X| = |Y| (n4: |Y| = |X| + |Y′| with |Y′| > 0), which is our inference, marked ⊥*. Depth: word_eq_split pushes the two extension branches as non-progress edges, and the search's depth bound counts each non-progress edge on the path from the root once while progress edges (a variable eliminated, an arithmetic decision) are free (stx_search_tree.h); the step-5 columns show that cost (free, or +1 toward the bound), not the tree level: all five chips are children of n0. The block split, used when a variable faces letters, pushes its whole-block branch with a fresh tail (v:=c·v′) as non-progress too (v:=ε is always tried first, with no clash check; a proper prefix whose next letter clashes is skipped); w1 never takes it. fiveWay_exhaustive and blockSplit_exhaustive (NielsenSplit.lean) are proved for a Lean model of the split, not for the C++.",
        "When: → per step: the five cuts off the n0 root; n4 plugged in (the rows regroup: one brace to the seven token facets, a ruler cable to arithmetic, four dark with what they hold instead); the tape rewrite (the viewer now shows n4, a child of n0, linked to its chip: Y′ stamped, the shared X struck, the disequation handed to arithmetic as |Y′| > 0); the verdict (closed chips, unsat); depth-bound cost (n4 and n5 move into the +1 column with a +1 badge; the tape, hub, facets and verdict step back). From step 1 drag a cut chip onto the tape, or focus it and press Enter (a click works too): the tape rewrites in place and the hub, brace and facet rows show that cut's child. Next or Back restores the scripted frame. Next slide: powers stay one token.",
      ].join("\n"),
      ...st,
      enter(dir) {
        entering = true;
        st.enter(dir);
        entering = false;
      },
      leave() {
        dragEnd();
      },
    };
  },
});
