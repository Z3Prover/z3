// title: the deck's title over a live walk of nseq's search on one tiny public formula, t1: x·"ab" = "ba"·x with
// x in a*. Five presses grow the facet-tile search tree (the deck motif), close it red and return the conflict
// clause to the SMT core. The open-problems finale redraws this tree with its open branches dashed.
window.CracktroDeck.slide({
  id: "title",
  scope: true,
  css: `
.tt { --acc: #7b8ae0; --fill: #374bbb; --tint: #d6daf5; --deep: #1c265e; --red: #f85149; --red2: #ff7b72;
  --mut: #a3aec4; --txt: #e6edf3; --hd: #f0f6fc; --edge: #4a5590; color: var(--txt); }
.tt .tt-left { position: absolute; left: 96px; top: 170px; width: 670px; }
.tt .kicker { margin: 0 0 4px; color: var(--acc); }
.tt .tt-h1 { margin: 0; --lg: #7b8ae0; --wdth: 100; color: var(--hd); font-family: var(--sans); font-weight: 700; letter-spacing: 0; }
.tt .tt-h1 .line { display: block; white-space: nowrap; }
.tt .tt-h1 .tt-l1 { font-size: 200px; line-height: .9; }
.tt .tt-h1 .tt-l2 { margin-top: 10px; font-size: 62px; line-height: 1.1; }
.active .tt-h1 .ch { animation: settle .7s cubic-bezier(.2,.9,.2,1) both; animation-delay: calc(var(--i) * 30ms + .15s); }
.tt .tt-lead { margin: 36px 0 0; font: 500 30px/1.36 var(--sans); color: var(--txt); text-wrap: pretty; }
.tt .tt-lead b { color: var(--acc); font-weight: 700; }
.tt .tt-cue { margin: 36px 0 0; font: 500 24px/1.3 var(--mono); color: var(--mut); }
.tt .tt-fig { position: absolute; left: 808px; top: 56px; width: 1032px; height: 884px; }
.tt .tt-panel { position: absolute; background: var(--surface); border: 2px solid var(--edge); border-radius: 16px; }
.tt .tt-cap { font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.tt .tt-core { left: 0; top: 0; width: 1032px; height: 184px; }
.tt .tt-core > .tt-cap { position: absolute; left: 24px; top: 14px; }
.tt .tt-lits { position: absolute; left: 24px; top: 52px; display: grid; grid-template-columns: auto auto; gap: 10px 20px; align-items: center; }
.tt .tt-lit { display: flex; align-items: center; gap: 12px; padding: 7px 14px; border: 1.5px solid var(--edge); border-radius: 12px; background: var(--deep); font: 500 26px/1.3 var(--mono); color: var(--hd); white-space: nowrap; }
.tt .tt-alone { display: flex; align-items: center; gap: 10px; font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.tt .tt-ans { position: absolute; left: 716px; top: 14px; width: 292px; }
.tt .tt-val { display: block; height: 48px; margin-top: 12px; white-space: nowrap; }
.tt .tt-q { font: 600 36px/48px var(--sans); color: var(--acc); }
.tt .tt-unsat { font: 700 44px/48px var(--sans); color: var(--red); }
.tt .tt-cl { position: absolute; left: 716px; top: 120px; display: flex; align-items: center; gap: 10px; }
.tt .tt-clause { padding: 3px 12px; border: 2px solid var(--red); border-radius: 8px; font: 600 26px/1.25 var(--mono); color: var(--red2); white-space: nowrap; }
.tt .tt-tag { display: inline-block; padding: 1px 9px; border-radius: 7px; font: 600 20px/1.3 var(--mono); white-space: nowrap; }
.tt .tt-tag.eq { background: var(--fill); color: var(--tint); border: 1.5px solid var(--fill); }
.tt .tt-tag.mem { color: var(--tint); border: 1.5px solid var(--acc); }
.tt .tt-node { padding: 14px 18px 16px; }
.tt .tt-node::after { content: ""; position: absolute; inset: -4px; border: 3px solid var(--red); border-radius: 18px; box-shadow: 0 0 22px #f8514955; opacity: 0; transition: opacity .45s; pointer-events: none; }
.tt .tt-root { left: 0; top: 270px; width: 1032px; height: 170px; }
.tt .tt-n1 { left: 0; top: 556px; width: 490px; height: 170px; }
.tt .tt-n2 { left: 542px; top: 556px; width: 490px; height: 170px; }
.tt .tt-nh { display: flex; align-items: center; justify-content: space-between; gap: 16px; height: 30px; }
.tt .tt-ns { display: flex; align-items: center; gap: 8px; font: 600 20px/1.25 var(--mono); color: var(--red2); white-space: nowrap; }
.tt .tt-tiles { display: flex; gap: 16px; margin-top: 10px; }
.tt .tt-tile { flex: 1 1 0; min-width: 0; padding: 6px 14px 8px; border: 1.5px solid var(--edge); border-radius: 10px; background: var(--deep); }
/* root tiles on a fixed grid: the membership tile spans the power and arithmetic slots until propagation */
.tt .tt-root .tt-tiles { display: grid; grid-template-columns: 340px 260px 360px; }
.tt .tt-root .tt-tile { grid-row: 1; }
.tt .tt-root .tt-te { grid-column: 1; }
.tt .tt-root .tt-tm { grid-column: 2 / 4; }
.tt .tt-root .tt-tp { grid-column: 2; }
.tt .tt-root .tt-ta { grid-column: 3; }
.tt .tt-th { display: flex; align-items: center; justify-content: space-between; gap: 14px; height: 30px; }
.tt .tt-tags { display: flex; gap: 8px; }
.tt .tt-exw { display: block; height: 44px; margin-top: 4px; white-space: nowrap; }
.tt .tt-ex { font: 500 30px/44px var(--mono); color: var(--hd); white-space: nowrap; }
.tt .tt-n1 .tt-ex, .tt .tt-n2 .tt-ex { font-size: 28px; }
.tt .tt-ex sup { font-size: 20px; line-height: 0; vertical-align: 13px; }
.tt .tt-dot { color: var(--mut); }
.tt .tt-tok { position: relative; display: inline-block; }
.tt .tt-tok.k { padding: 0 4px; }
.tt .tt-tok.k::after { content: ""; position: absolute; inset: 2px 0 0; border: 2px solid var(--red); border-radius: 5px; opacity: 0; transition: opacity .35s .15s; }
.tt .tt-pill { position: absolute; translate: -50% -50%; padding: 4px 12px; border: 1.5px solid var(--edge); border-radius: 999px; background: var(--surface); font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.tt .tt-pill.e { color: var(--tint); border-color: var(--acc); font-size: 24px; }
.tt .tt-pill sup { font-size: 18px; line-height: 0; vertical-align: 9px; }
.tt .tt-pill.r { color: var(--red2); border-color: var(--red); }
.tt .tt-wires { position: absolute; left: 0; top: 0; overflow: visible; pointer-events: none; }
.tt .tt-fcw { position: absolute; inset: 0; pointer-events: none; }
.tt .tt-w { fill: none; stroke-width: 3; stroke-linecap: round; }
.tt .tt-w.m { stroke: var(--mut); }
.tt .tt-w.a { stroke: var(--acc); }
.tt .tt-w.r { stroke: var(--red); }
.tt .tt-ahm { fill: var(--mut); }
.tt .tt-ahr { fill: var(--red); }
.tt .tt-legend { position: absolute; left: 0; top: 780px; display: flex; gap: 12px; }
.tt .tt-lgb { display: flex; align-items: center; gap: 26px; padding: 8px 16px; border-radius: 10px; background: var(--surface); }
.tt .tt-key { display: flex; align-items: center; gap: 10px; font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.tt .tt-sw { width: 32px; height: 20px; border: 1.5px solid var(--edge); border-radius: 5px; background: var(--deep); }
.tt .tt-sw.r { background: none; border: 2.5px solid var(--red); }
.tt .tt-meas { position: absolute; left: 0; top: 836px; display: flex; align-items: center; gap: 14px; padding: 4px 4px 4px 16px; border: 1.5px solid var(--edge); border-radius: 10px; background: var(--surface); font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.tt .tt-meas b { color: var(--acc); font-weight: 700; }
/* step state: hidden until its step, then shown; visibility keeps hidden buttons out of the tab order */
.tt .tt-st { opacity: 0; visibility: hidden; transform: translateY(14px);
  transition: opacity .45s, transform .5s cubic-bezier(.2,.9,.2,1), visibility 0s .5s; }
.tt .tt-st.tt-pill { transform: scale(.85); }
.tt .tt-j1 { opacity: 0; visibility: hidden; transform: scale(.3); transition: opacity .25s, transform .25s, visibility 0s .25s; }
.tt.s1 .tt-j1, .tt.s2 .tt-at2, .tt.s3 .tt-at3, .tt.s4 .tt-at4, .tt.s5 .tt-at5 { opacity: 1; visibility: visible; transform: none; transition-delay: 0s; }
.tt.s1 .tt-j1 { transition: opacity .3s .8s, transform .45s cubic-bezier(.3,1.6,.5,1) .8s, visibility 0s .8s; }
.tt.s2 .tt-at2.tt-pill { transition-delay: .25s, .25s, 0s; }
.tt.s5 .tt-at5.tt-late { transition-delay: .5s, .5s, 0s; }
.tt .tt-off1 { transition: opacity .3s, visibility 0s 0s; }
.tt.s1 .tt-off1 { opacity: 0; visibility: hidden; transition: opacity .3s, visibility 0s .3s; }
/* propagation swaps the membership tile for the power and arithmetic tiles (never both at once), then rewrites the equation */
.tt .tt-sx { transition: opacity .2s .2s, visibility 0s .2s; }
.tt.s1 .tt-sx { opacity: 0; visibility: hidden; transition: opacity .2s, visibility 0s .2s; }
.tt .tt-sn { opacity: 0; visibility: hidden; transform: translateY(14px); transition: opacity .2s, transform .2s, visibility 0s .2s; }
.tt.s1 .tt-sn { opacity: 1; visibility: visible; transform: none; transition: opacity .45s .2s, transform .5s cubic-bezier(.2,.9,.2,1) .2s, visibility 0s .2s; }
.tt.s1 .tt-sn.tt-ta { transition-delay: .32s, .32s, .32s; }
.tt.s1 .tt-eqw > .tt-in { animation-delay: .5s; }
.tt.s3 .tt-n1::after, .tt.s3 .tt-n2::after, .tt.s4 .tt-root::after, .tt.s3 .tt-tok.k::after { opacity: 1; }
.tt .tt-grow { opacity: 0; transform: scale(0); transition: transform .5s cubic-bezier(.2,.9,.2,1), opacity .2s; }
.tt.s2 .tt-grow.g2, .tt.s5 .tt-grow.g5 { opacity: 1; transform: none; }
.tt .tt-redge { opacity: 0; transition: opacity .45s; }
.tt.s4 .tt-redge { opacity: 1; }
.tt .tt-in { display: inline-block; animation: ttin .5s cubic-bezier(.2,.9,.2,1) both; }
.tt .tt-typed > span { animation: ttty .01s linear both; animation-delay: calc(var(--k) * 70ms + .35s); }
@keyframes ttin { from { opacity: 0; transform: translateY(10px); } }
@keyframes ttty { from { opacity: 0; } }
@keyframes ttup { from { opacity: 0; transform: translateY(18px); } }
.active .tt-lead { animation: ttup .8s cubic-bezier(.2,.9,.2,1) both .95s; }
.active .tt-cuew { animation: ttup .6s cubic-bezier(.2,.9,.2,1) both 1.5s; }
.active .tt-core { animation: ttup .7s cubic-bezier(.2,.9,.2,1) both .35s; }
.active .tt-root, .active .tt-wires, .active .tt-fcw { animation: ttup .7s cubic-bezier(.2,.9,.2,1) both .65s; }
.active .tt-legend, .active .tt-meas { animation: ttup .7s cubic-bezier(.2,.9,.2,1) both 1.1s; }
.tt.tt-inst *, .tt.tt-inst *::before, .tt.tt-inst *::after { transition: none !important; }
@media (prefers-reduced-motion: reduce) {
  .tt *, .tt *::before, .tt *::after { transition-duration: .001s !important; transition-delay: 0s !important; animation-duration: .001s !important; animation-delay: 0s !important; }
}
`,
  build: ({ h, s, letters, resetIndex, stepper, uid, url }) => {
    const tag = name => h("span", { class: `tt-tag ${name}` }, name);
    // "a^n a b = b a a^n": tokens joined by "·", "^" starts an exponent; clash boxes the first token of each side.
    const ex = (src, o = {}) => {
      const side = str =>
        str.split(" ").map((t, i) => {
          const [base, exp] = t.split("^");
          return [
            i ? h("span", { class: "tt-dot" }, "·") : null,
            h("span", { class: o.clash && i === 0 ? "tt-tok k" : "tt-tok" }, base, exp ? h("sup", {}, exp) : null),
          ];
        });
      const [l, r] = src.split(" = ");
      return h("span", { class: "tt-ex" }, side(l), " = ", side(r));
    };
    const plain = text => h("span", { class: "tt-ex" }, text);
    // A readout whose content is replaced (never cross-faded) when its key changes; a step press animates the new content.
    const readouts = [];
    const readout = (cls, pick) => {
      const el = h("span", { class: cls });
      let key = null;
      readouts.push((step, instant) => {
        const [k, make] = pick(step);
        if (k === key) return;
        key = k;
        const n = make();
        if (!instant) n.classList.add(n.classList.contains("tt-ty") ? "tt-typed" : "tt-in");
        el.replaceChildren(n);
      });
      return el;
    };
    const tile = (label, tags, expr, cls = "") => h("div", { class: `tt-tile ${cls}`.trim() }, h("div", { class: "tt-th" }, label, h("span", { class: "tt-tags" }, tags)), expr);
    const pw = exp => ["a", h("sup", {}, exp)];
    const cap = text => h("span", { class: "tt-cap" }, text);
    const typed = (text, cls) => h("span", { class: `${cls} tt-ty` }, [...text].map((c, k) => h("span", { "--k": k }, c)));

    resetIndex();
    // Gradient-clipped letters have a transparent colour, so diagnose cannot measure them; at 62-200px bold they
    // keep well over 3:1 on the faint grid in both themes.
    const title = h(
      "h1",
      { class: "tt-h1", "data-cracktro-see-through-text": "ignore" },
      letters("nseq:", "l-grad tt-l1"),
      " ",
      letters("Z3's sequence solver", "l-grad tt-l2"),
    );

    const left = h(
      "div",
      { class: "tt-left" },
      h("p", { class: "kicker" }, "Z3Prover presents"),
      title,
      h("p", { class: "tt-lead" }, h("b", {}, "One search tree"), " holds equations, regexes and lengths. The literals its dead ends rest on add up to one clause for the SMT core."),
      h("div", { class: "tt-cuew" }, h("p", { class: "tt-cue tt-off1" }, "Press → to step the search")),
    );

    const answer = readout("tt-val", step => (step < 5 ? ["q", () => h("span", { class: "tt-q" }, "sat or unsat?")] : ["u", () => typed("unsat", "tt-unsat")]));
    const core = h(
      "div",
      { class: "tt-panel tt-core" },
      cap("SMT core · asserted literals"),
      h(
        "div",
        { class: "tt-lits" },
        h("div", { class: "tt-lit" }, tag("eq"), 'X·"ab" = "ba"·X'),
        h(
          "div",
          { class: "tt-alone tt-st tt-at4" },
          'alone: sat, X = "bab"',
          window.CracktroDeck.evidence({
            kind: "run",
            title: "t1-eq · z3 smt.string_solver=nseq",
            first: 1,
            href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/nseq-z3s-sequence-solver.md",
            lines: [
              "(declare-const x String)",
              '(assert (= (str.++ x "ab") (str.++ "ba" x)))',
              "(check-sat)",
              "(get-model)",
              "$ z3 smt.string_solver=nseq t1-eq.smt2",
              "sat",
              "(",
              "  (define-fun x () String",
              '    "bab")',
              ")",
            ],
          }),
        ),
        h("div", { class: "tt-lit" }, tag("mem"), "X ∈ a*"),
        h(
          "div",
          { class: "tt-alone tt-st tt-at4" },
          'alone: sat, X = "a"',
          window.CracktroDeck.evidence({
            kind: "run",
            title: "t1-mem · z3 smt.string_solver=nseq",
            first: 1,
            href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/nseq-z3s-sequence-solver.md",
            lines: [
              "(declare-const x String)",
              '(assert (str.in_re x (re.* (str.to_re "a"))))',
              "(check-sat)",
              "(get-model)",
              "$ z3 smt.string_solver=nseq t1-mem.smt2",
              "sat",
              "(",
              "  (define-fun x () String",
              '    "a")',
              ")",
            ],
          }),
        ),
      ),
      h("div", { class: "tt-ans" }, cap("check-sat"), answer),
      h(
        "div",
        { class: "tt-cl tt-st tt-at5 tt-late" },
        h("span", { class: "tt-clause" }, "¬eq ∨ ¬mem"),
        window.CracktroDeck.evidence({
          kind: "diff",
          title: "PR #11966 · src/smt/theory_nseq.cpp",
          file: "src/smt/theory_nseq.cpp",
          first: 1035,
          lines: [
            "+            ctx.mk_clause(clause.size(), clause.data(),",
            "+                          ctx.mk_justification(justification_proof_wrapper(ctx, lemma)), CLS_TH_AXIOM);",
            "+        }",
            "+        else",
            "+            ctx.mk_th_axiom(get_id(), clause.size(), clause.data());",
            "+        ++m_num_conflicts;",
            "+    }",
          ],
          mark: [1039, 1040],
          note: "Either branch adds the clause to the SMT core as a theory axiom, and each report adds one to the nseq conflicts statistic.",
          href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L1035-L1041",
        }),
      ),
    );

    // Equations are drawn as asserted, with the string variable in capitals; the solver stores them with the sides
    // swapped (see the notes). Run panels keep the verbatim SMT-LIB x.
    const eqExpr = readout("tt-exw tt-eqw", step => (step < 1 ? ["x", () => ex("X a b = b a X")] : ["n", () => ex("a^n a b = b a a^n")]));
    const exw = n => h("span", { class: "tt-exw" }, n);
    const root = h(
      "div",
      { class: "tt-panel tt-node tt-root" },
      h(
        "div",
        { class: "tt-nh" },
        cap("search node 0 · root"),
        h(
          "div",
          { class: "tt-ns tt-st tt-at4" },
          "refuted · dependency core",
          tag("eq"),
          tag("mem"),
          window.CracktroDeck.evidence({
            kind: "diff",
            title: "PR #11966 · src/smt/theory_nseq.cpp",
            file: "src/smt/theory_nseq.cpp",
            first: 1480,
            lines: [
              "+        case stx::search_result::unsat: {",
              "+            seq::eq_tree::dep_tracker dep = m_root->conflict_dep();",
              "+            if (dep || m_proofs.get_proof()) {",
              "+                report_conflict(dep, m_proofs.get_proof());",
              "+                return FC_CONTINUE;",
              "+            }",
              "+            return FC_GIVEUP;",
            ],
            mark: [1481, 1483],
            note: "When the search refutes the root, final_check_eh reads the root's conflict dependency and reports it as one conflict.",
            href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L1480-L1486",
          }),
        ),
      ),
      h(
        "div",
        { class: "tt-tiles" },
        tile(cap("equation facet"), [tag("eq"), h("span", { class: "tt-tag mem tt-j1" }, "mem")], eqExpr, "tt-te"),
        tile(cap("membership facet"), [tag("mem")], exw(plain("X ∈ a*")), "tt-tm tt-sx"),
        tile(cap("power facet"), [tag("mem")], exw(ex("X = a^n")), "tt-tp tt-sn"),
        // Part of the trace's solver facet: the length equality and the template's lower bound, both resting on mem.
        tile(cap("arithmetic facet"), [tag("mem")], exw(h("span", { class: "tt-ex" }, "|X| = |", pw("n"), "|, n ≥ 0")), "tt-ta tt-sn"),
      ),
    );
    const child = (cls, n, src) =>
      h(
        "div",
        { class: `tt-panel tt-node ${cls} tt-st tt-at2` },
        h("div", { class: "tt-nh" }, cap(`search node ${n}`), h("div", { class: "tt-ns tt-st tt-at3" }, "a clashes with b")),
        h("div", { class: "tt-tiles" }, tile(cap("equation facet"), [tag("eq"), tag("mem")], h("span", { class: "tt-exw" }, ex(src, { clash: true })))),
      );

    const ah = uid("ah"), ahr = uid("ahr");
    const grow = (cls, d, ox, oy, marker) =>
      s("path", { class: `tt-w ${cls} tt-grow`, d, style: `transform-origin: ${ox}px ${oy}px`, ...(marker ? { "marker-end": marker } : {}) });
    const wires = s(
      "svg",
      { class: "tt-wires", width: 1032, height: 884, viewBox: "0 0 1032 884", "aria-hidden": "true" },
      s(
        "defs",
        {},
        s("marker", { id: ah, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto" }, s("path", { class: "tt-ahm", d: "M0,0 L10,5 L0,10 z" })),
        s("marker", { id: ahr, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto" }, s("path", { class: "tt-ahr", d: "M0,0 L10,5 L0,10 z" })),
      ),
      s("path", { class: "tt-w m", d: "M300,188 L300,265", "marker-end": url("ah") }),
      grow("a g2", "M386,442 L245,554", 386, 442),
      grow("a g2", "M646,442 L787,554", 646, 442),
      s("path", { class: "tt-w r tt-redge", d: "M386,442 L245,554" }),
      s("path", { class: "tt-w r tt-redge", d: "M646,442 L787,554" }),
      grow("r g5", "M830,267 L830,170", 830, 267, url("ahr")),
    );

    const fig = h(
      "div",
      { class: "tt-fig", role: "group" },
      core,
      root,
      child("tt-n1", 1, "a b = b a"),
      child("tt-n2", 2, "a a^n−1 a b = b a a a^n−1"),
      wires,
      h("div", { class: "tt-fcw" }, h("span", { class: "tt-pill", style: "left: 396px; top: 227px" }, "final check")),
      h("span", { class: "tt-pill tt-st tt-at2", style: "left: 516px; top: 466px" }, "power-peel split"),
      // Each case pill carries the child's new length fact (the trace's solver facet at nodes 1 and 2).
      h("span", { class: "tt-pill e tt-st tt-at2", style: "left: 288px; top: 520px" }, "n ≤ 0, |", pw("n"), "| = 0"),
      h("span", { class: "tt-pill e tt-st tt-at2", style: "left: 744px; top: 520px" }, "n ≥ 1, |", pw("n"), "| = 1 + |", pw("n−1"), "|"),
      h("span", { class: "tt-pill r tt-st tt-at5", style: "left: 700px; top: 227px" }, "conflict clause"),
      h(
        "div",
        { class: "tt-legend" },
        h(
          "div",
          { class: "tt-lgb" },
          h("span", { class: "tt-key" }, h("i", { class: "tt-sw" }), "facet: one kind of constraint"),
          h("span", { class: "tt-key" }, tag("eq"), "a literal the fact rests on"),
        ),
        h("div", { class: "tt-lgb tt-st tt-at3" }, h("span", { class: "tt-key" }, h("i", { class: "tt-sw r" }), "refuted")),
      ),
      h(
        "div",
        { class: "tt-meas" },
        h("span", {}, h("b", {}, "MEASURED"), " · one tiny public formula, build of 3d30d3a1a · snapshot 2026-12-22"),
        window.CracktroDeck.evidence({
          kind: "run",
          title: "t1 · z3 -st smt.string_solver=nseq",
          first: 1,
          href: "https://github.com/Z3Prover/z3/blob/nseq-progress/doc/nseq-progress/deck/refresh/nseq-z3s-sequence-solver.md",
          lines: [
            "(set-option :produce-unsat-cores true)",
            "(declare-const x String)",
            '(assert (! (= (str.++ x "ab") (str.++ "ba" x)) :named eq))',
            '(assert (! (str.in_re x (re.* (str.to_re "a"))) :named mem))',
            "(check-sat)",
            "(get-unsat-core)",
            "$ z3 -st smt.string_solver=nseq t1.smt2",
            "unsat",
            "(eq mem)",
            ":nseq-conflicts 1",
            ":seq-power-peel-num-splits 1",
            ":seq-stx-num-dfs-nodes 3",
            ":seq-word-template-num-rewrites 1",
          ],
        }),
      ),
    );

    const el = h("section", { class: "slide tt" }, left, fig);

    const DESCRIBE = [
      "Propagation: the word template rewrites X ∈ a* to the power X = aⁿ, and the arithmetic facet records |X| = |aⁿ| and n ≥ 0, all resting on mem; substituting the power turns the equation into aⁿ·a·b = b·a·aⁿ, which now rests on both eq and mem.",
      "One power-peel split covers every case: n ≤ 0 gives node 1, where |aⁿ| = 0 and the equation reads a·b = b·a; n ≥ 1 gives node 2, where |aⁿ| = 1 + |aⁿ⁻¹| and the equation reads a·aⁿ⁻¹·a·b = b·a·a·aⁿ⁻¹.",
      "Both children clash on their first letters, a against b, and close red.",
      'The root closes red: its dependency core is the union of its children\'s, eq and mem, and each literal alone is sat (X = "bab", X = "a").',
      "The root's conflict clause ¬eq ∨ ¬mem goes back to the SMT core, and check-sat answers unsat.",
    ];
    const LABELS = [
      'nseq\'s search tree for one tiny formula. The SMT core asserts eq, X·"ab" = "ba"·X, and mem, X ∈ a*. Final check builds the root, search node 0, with an equation facet X·a·b = b·a·X tagged eq and a membership facet X ∈ a* tagged mem. Sat or unsat?',
      ...DESCRIBE,
    ];

    return {
      group: "title",
      el,
      notes:
        'What: The deck\'s title over a live walk of nseq\'s search on one tiny public formula, t1: X·"ab" = "ba"·X with X ∈ a* (the stage writes the string variable x of the SMT-LIB file in capitals; run panels keep it verbatim). On a build of 3d30d3a1a it is unsat with core (eq mem): 3 search nodes, 1 power-peel split, 1 word-template rewrite and 1 nseq conflict, counts for this formula only. Each literal alone is sat: z3 smt.string_solver=nseq on one literal per file gives x = "bab" and x = "a". The arithmetic tile and the case pills draw part of the trace\'s solver facet (12, 14 and 15 constraints at nodes 0, 1 and 2): |X| = |aⁿ| and n ≥ 0 rest on mem (proof rules seq-length-equality and seq-mem-word-template-lower), and each child adds its length fact (power-nonpositive-unfold or power-peel-positive-unfold, then seq-length-equality).\n' +
        "Why: The deck's main picture. One search tree holds the string constraints as facets on its nodes, and every fact carries the input literals it rests on, so a refuted tree becomes one conflict clause for the SMT core (theory_nseq::final_check_eh reads the root's conflict dependency, theory_nseq::report_conflict adds the clause); later bands add the cache, proofs and the Lean model.\n" +
        'When: Ask "sat or unsat?" before the first press. The slide draws each equation as asserted; the solver stores it with the sides swapped (its seq-input fact turns x·"ab" = "ba"·x into "ba"·x = x·"ab", and the trace\'s root holds b a aⁿ = aⁿ a b); equality is symmetric. The finale redraws this tree with its open branches dashed.',
      ...stepper(5, {
        el,
        describe: DESCRIBE,
        onStep(i, n, { instant }) {
          if (instant) el.classList.add("tt-inst");
          for (let k = 1; k <= 5; k++) el.classList.toggle(`s${k}`, i >= k);
          for (const r of readouts) r(i, instant);
          fig.setAttribute("aria-label", LABELS.slice(0, i + 1).join(" "));
          if (instant) {
            void el.offsetWidth;
            el.classList.remove("tt-inst");
          }
        },
      }),
    };
  },
});
