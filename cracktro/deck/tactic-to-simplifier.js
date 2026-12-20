// Quality: nine of the agent's tactic-to-simplifier issues became merged ports; der shows what each port does.
window.CracktroDeck.slide({
  id: "tactic-to-simplifier",
  css: `
    .z3-t2s { display: grid; grid-template-columns: 600px 1fr; gap: 30px; align-items: start; }
    .z3-t2s .cd { display: grid; gap: 12px; }
    .z3-t2s .fl { font: 500 18px var(--mono); letter-spacing: .06em; color: #9198a1; }
    .z3-t2s .fl b { color: var(--ac); font-weight: 600; }
    .z3-t2s .stk { display: grid; }
    .z3-t2s .stk > * { grid-area: 1 / 1; }
    .z3-t2s pre { margin: 0; padding: 16px 20px; border-radius: 14px; background: #0d1117e8; border: 1px solid #30363d;
      font: 400 16.5px/1.42 var(--mono); color: #c9d1d9; white-space: pre; overflow: hidden; transition: opacity .5s, transform .7s cubic-bezier(.5, 0, .2, 1); transform-origin: top; }
    .z3-t2s pre i { color: #8b949e; font-style: normal; }
    .z3-t2s pre b { color: var(--ac); font-weight: 600; }
    .z3-t2s .af { opacity: 0; border-color: var(--ac); }
    .ct:not([data-step="0"]) .z3-t2s .bf { opacity: 0; transform: scaleY(.15); }
    .ct:not([data-step="0"]) .z3-t2s .af { opacity: 1; transition-delay: .3s; }
    .z3-t2s .sw { display: grid; }
    .z3-t2s .sw > * { grid-area: 1 / 1; transition: opacity .4s; }
    .z3-t2s .sw .a1 { opacity: 0; }
    .ct:not([data-step="0"]) .z3-t2s .sw .a0 { opacity: 0; }
    .ct:not([data-step="0"]) .z3-t2s .sw .a1 { opacity: 1; }
    .z3-t2s .evs { display: flex; gap: 14px; flex-wrap: wrap; }
    .z3-t2s .src { font: 400 15px/1.4 var(--mono); color: #9198a1; }
    .z3-t2s .src b { color: #e3b341; font-weight: 500; letter-spacing: .08em; }
    .z3-t2s svg { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-t2s .ln { fill: #9198a1; font: 500 17px var(--mono); letter-spacing: .08em; }
    .z3-t2s .ln tspan { fill: #6e7681; letter-spacing: 0; }
    .z3-t2s .lnu { fill: var(--ac); }
    .z3-t2s .lane { fill: color-mix(in srgb, var(--ac) 7%, transparent); }
    .z3-t2s .dv { stroke: #6e7681; stroke-width: 2; stroke-dasharray: 6 6; }
    .z3-t2s .ax { stroke: #6e7681; stroke-width: 2; }
    .z3-t2s .dt { fill: #9198a1; font: 500 17px var(--mono); text-anchor: middle; }
    .z3-t2s .ch { transform: translate(var(--x), var(--yt)); transition: transform .8s cubic-bezier(.5, 0, .2, 1), opacity .4s; opacity: 0; }
    .z3-t2s .ch.d0, .ct[data-step="2"] .z3-t2s .ch, .ct[data-step="3"] .z3-t2s .ch, .ct[data-step="4"] .z3-t2s .ch { opacity: 1; }
    .ct:not([data-step="0"]) .z3-t2s .ch.d0, .ct[data-step="3"] .z3-t2s .ch.ok, .ct[data-step="4"] .z3-t2s .ch.ok { transform: translate(var(--x), var(--ys)); }
    .z3-t2s .ch rect { fill: #151b23; stroke: #6e7681; stroke-width: 2; transition: fill .5s, stroke .5s; }
    .z3-t2s .ch text { fill: #c9d1d9; font: 500 14.5px var(--mono); letter-spacing: -.04em; text-anchor: middle; }
    .z3-t2s .ch.d0 rect { stroke: var(--ac); stroke-width: 3; }
    .ct:not([data-step="0"]) .z3-t2s .ch.d0 rect, .ct[data-step="3"] .z3-t2s .ch.ok rect { fill: color-mix(in srgb, var(--ac) 30%, #151b23); stroke: var(--ac); }
    .ct:not([data-step="0"]) .z3-t2s .ch.d0 text, .ct[data-step="3"] .z3-t2s .ch.ok text { fill: #f0f6fc; }
    .ct[data-step="4"] .z3-t2s .ch.ok rect { fill: color-mix(in srgb, var(--ac) 14%, #151b23); stroke: #6e7681; stroke-width: 2; }
    .ct[data-step="4"] .z3-t2s .ch:not(.rp) text { fill: #8b949e; }
    .ct[data-step="4"] .z3-t2s .ch.rp rect { stroke: var(--ac); stroke-width: 3; stroke-dasharray: 7 5; }
    .ct[data-step="4"] .z3-t2s .ch.rp text { fill: #f0f6fc; font-weight: 600; }
    .z3-t2s .sc { fill: #f0f6fc; font: 600 26px var(--sans); display: none; }
    .z3-t2s .sc tspan { fill: var(--ac); }
    .ct[data-step="0"] .z3-t2s .s0, .ct[data-step="1"] .z3-t2s .s1, .ct[data-step="2"] .z3-t2s .s2, .ct[data-step="3"] .z3-t2s .s3, .ct[data-step="4"] .z3-t2s .s4 { display: inline; }
    @media (prefers-reduced-motion: reduce) { .z3-t2s pre, .z3-t2s .ch, .z3-t2s .ch rect, .z3-t2s .sw > * { transition: none; } }
  `,
  build: ({ h, s, head, em, steps, stepped, blob }) => {
    const { aw, evidence } = window.CracktroDeck;
    // Every issue labelled tactic-to-simplifier (Z3Prover/z3, all states, as of 2026-12-08), by run date column.
    // [tactic, issue, column, tactic-lane slot, simplifier-lane slot or -1, merged PR]
    const RUNS = ["Feb 21", "Feb 26", "Mar 12", "Mar 26", "Apr 4", "Apr 11"];
    const ISSUES = [
      ["der", 8716, 0, 0, 0, 8730], ["nnf", 8717, 0, 0, -1], ["bvarray2uf", 8718, 0, 1, 1, 8729],
      ["max-bv-sharing", 8719, 0, 2, 2, 8727], ["factor", 8720, 0, 3, 3, 8725], ["cofactor-term-ite", 8721, 0, 4, 4, 8726],
      ["blast-term-ite", 8777, 1, 0, 0, 8780], ["bv1-blast", 8778, 1, 1, 1, 8779],
      ["purify-arith", 8951, 2, 0, -1], ["injectivity", 8950, 2, 1, 0, 8955], ["special-relations", 8952, 2, 2, 1, 8954],
      ["nnf", 9134, 3, 0, -1], ["normalize-bounds", 9135, 3, 1, -1], ["reduce-bv-size", 9136, 3, 2, -1],
      ["nnf", 9229, 4, 0, -1], ["fpa2bv", 9230, 4, 1, -1], ["normalize-bounds", 9231, 4, 2, -1],
      ["normalize-bounds", 9279, 5, 0, -1],
    ];
    const REPEAT = ["nnf", "normalize-bounds"];
    const landed = ISSUES.filter(r => r[4] >= 0).length;
    const PITCH = 168, CW = 160, CHH = 36, colX = c => 8 + c * PITCH;
    const yS = j => 224 - j * 46, yT = k => 318 + k * 46;
    const g = [
      s("rect", { class: "lane", x: 0, y: 34, width: 1010, height: 236, rx: 12 }),
      s("text", { class: "ln lnu", x: 8, y: 22 }, "SIMPLIFIER LAYER ", s("tspan", {}, "· dependent_expr_simplifier, ADD_SIMPLIFIER")),
      s("line", { class: "dv", x1: 0, y1: 280, x2: 1010, y2: 280 }),
      s("text", { class: "ln", x: 8, y: 306 }, "TACTIC LAYER ", s("tspan", {}, "· goal code, ADD_TACTIC")),
      s("line", { class: "ax", x1: 0, y1: 474, x2: 1010, y2: 474 }),
    ];
    RUNS.forEach((d, c) => { g.push(s("text", { class: "dt", x: colX(c) + CW / 2, y: 502 }, d)); });
    ISSUES.forEach(([t, n, c, k, j], i) => {
      const cls = ["ch", i === 0 ? "d0" : "", j >= 0 ? "ok" : "", REPEAT.includes(t) ? "rp" : ""].filter(Boolean).join(" ");
      g.push(s("g", { class: cls, style: `--x:${colX(c)}px;--yt:${yT(k)}px;--ys:${yS(Math.max(j, 0))}px` },
        s("rect", { width: CW, height: CHH, rx: 18 }),
        s("text", { x: CW / 2, y: 24 }, t)));
    });
    const ts = x => s("tspan", {}, x);
    const msgs = [
      () => ["Feb 21: the first issue names ", ts("der"), ", a tactic with no simplifier."],
      () => ["Merged a day later: ", ts("der"), " now registers in both layers."],
      () => [`${ISSUES.length} issues over six dates, ${new Set(ISSUES.map(r => r[0])).size} different tactics.`],
      () => [ts(`${landed} of ${ISSUES.length}`), " became merged ports, each written by Copilot, merged by a maintainer."],
      () => [ts("nnf"), " and ", ts("normalize-bounds"), " came back three times: the check skips closed issues."],
    ];
    g.push(...msgs.map((m, i) => s("text", { class: `sc s${i}`, x: 0, y: 556 }, ...m())));
    const label = `Measured timeline of every GitHub issue labelled tactic-to-simplifier, as of December 8 2026: ${ISSUES.length} issues filed on six dates from February 21 to April 11 2026, naming ${new Set(ISSUES.map(r => r[0])).size} tactics. ${landed} led to merged pull requests by Copilot and rise from the tactic layer to the simplifier layer: ${ISSUES.filter(r => r[4] >= 0).map(r => r[0]).join(", ")}. The rest stay tactics; nnf and normalize-bounds were filed three times each.`;
    const svg = aw.svg({ cls: "z3-t2s-tl", viewBox: "0 0 1010 570", label }, ...g);
    const before = h("pre", { class: "bf" },
      h("b", {}, "class der_tactic : public tactic"), " {\n",
      "    ", h("i", {}, "// … imp, translate, cleanup, ~der_tactic"), "\n",
      "    void operator()(", h("b", {}, "goal"), " & g) {\n",
      "        for (auto [curr, dep, pr] : g) {\n",
      "            m_r(curr, new_curr, new_pr);\n",
      "            g.update(idx++, new_curr, new_pr, dep);\n",
      "        }\n",
      "        g.elim_redundancies();\n",
      "    }\n",
      "};"
    );
    const after = h("pre", { class: "af" },
      "inline tactic * mk_der_tactic(ast_manager & m,\n",
      "        params_ref const & p = params_ref()) {\n",
      "    return alloc(", h("b", {}, "dependent_expr_state_tactic"), ", m, p,\n",
      "        [](auto& m, auto& p, auto& s) {\n",
      "            return alloc(", h("b", {}, "der_simplifier"), ", m, p, s); });\n",
      "}\n",
      h("i", {}, "ADD_TACTIC(\"der\", …)"), "\n",
      h("b", {}, "ADD_SIMPLIFIER(\"der\", …)")
    );
    const files = h("div", { class: "sw fl" },
      h("span", { class: "a0" }, "BEFORE · der_tactic.cpp, 87 lines"),
      h("span", { class: "a1" }, h("b", {}, "AFTER #8730"), " · .cpp deleted, wrapper in .h")
    );
    const diff = h("div", { class: "sw fl" },
      h("span", { class: "a0" }, "a tactic class that walks the goal"),
      h("span", { class: "a1" }, "−87 goal lines · +42 in der_simplifier.h")
    );
    const ev1 = evidence({
      kind: "issue", title: "The first proposal: der", file: "Issue #8716 body", first: 1,
      href: "https://github.com/Z3Prover/z3/issues/8716", outcome: "Closed as completed; PR #8730 merged",
      lines: [
        "## Summary",
        "",
        "The `der` tactic (described as: \"destructive equality resolution\") currently only exists as a `tactic` and has no corresponding `dependent_expr_simplifier`. This issue proposes converting it to expose it as both a tactic (via the `dependent_expr_state_tactic` wrapper) and a simplifier.",
      ],
      note: "Each issue names one tactic and the wrapper; Copilot opened PR #8730 from it and a maintainer merged it.",
    });
    const F = ".github/workflows/tactic-to-simplifier.md";
    const ev2 = evidence({
      kind: "markdown", title: "Why nnf came back", file: F, first: 140, mark: [142, 144], href: blob(F, 140, 144),
      lines: [
        "Before creating any issue, search for existing open issues to avoid duplicates:",
        "",
        "Use GitHub tools to search: `repo:${{ github.repository }} is:issue is:open label:tactic-to-simplifier \"<tactic-name>\"`",
        "",
        "Also check cache memory for previously created issues.",
      ],
      note: "The search is is:open, so a closed proposal can be filed again unless cache memory remembers it.",
    });
    const card = h("div", { class: "cd" }, files, h("div", { class: "stk" }, before, after), diff,
      h("div", { class: "evs" }, ev1, ev2),
      h("div", { class: "src" }, h("b", {}, "MEASURED"), " · every issue labelled tactic-to-simplifier and its PR, Z3Prover/z3, as of Dec 8 2026"));
    const el = h("section", { class: "slide ct quality" },
      head("tactic-to-simplifier", ["Nine tactics ", em("became simplifiers")], "Each weekly issue names one tactic for Copilot to port and a maintainer to merge."),
      h("div", { class: "ct-body" }, h("div", { class: "z3-t2s" }, card, svg))
    );
    const st = steps(el, 4);
    return {
      id: "tactic-to-simplifier", group: "quality", el,
      notes: `What: Z3 has two transformation layers: tactics work on whole goals; simplifiers (dependent_expr_simplifier) rewrite one formula at a time and are the newer one. Weekly, the agent lists every ADD_TACTIC and ADD_SIMPLIFIER, picks tactics with no simplifier and files at most three issues a run. Measured, as of Dec 8 2026: ${ISSUES.length} issues labelled tactic-to-simplifier, Feb 21 to Apr 11 2026; ${landed} led to merged PRs written by Copilot and merged by a maintainer. der shows the port: its 87-line der_tactic.cpp was deleted and mk_der_tactic became a dependent_expr_state_tactic wrapper around a new 42-line der_simplifier.\nWhy: The migration is real but uneven: nnf and normalize-bounds were proposed three times each, because the duplicate check searches open issues only.\nWhen: Press → to port der, add all ${ISSUES.length} issues, lift the ${landed} that landed, then ring the repeats. Show evidence opens issue #8716 and the duplicate-check lines.`,
      ...stepped(st),
    };
  },
});
