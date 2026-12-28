// Product: every binding's check() is a thin call into one C function, so one wrong answer in the core reaches every tool.
(() => {
  // Steps: 0 core + C API, 1 eight bindings, 2 tools + predict, 3 an illustrative core bug travels up (Peak), 4 the fix travels the same path.
  const N = 4;
  // Each binding's Solver.check() and the C call it makes (src/api at this commit; Julia per README.md "Julia").
  const BIND = [
    ["C++", "Z3_solver_check", "", "src/api/c++/z3++.h:3169"],
    ["Python", "Z3_solver_check_", "assumptions", "src/api/python/z3/z3.py:7920"],
    [".NET", "Native.", "Z3_solver_check", "src/api/dotnet/Solver.cs:400"],
    ["Java", "Native.", "solverCheck", "src/api/java/Solver.java:244"],
    ["JavaScript", "solver_check_", "assumptions", "src/api/js/src/high-level/high-level.ts:2248"],
    ["OCaml", "Z3native.", "solver_check", "src/api/ml/z3.ml:1973"],
    ["Go", "C.Z3_solver_check", "", "src/api/go/solver.go:89"],
    ["Julia", "Z3.jl wraps", "the C API", "README.md, Julia section"],
  ];
  const TOOLS = ["Program verifiers", "Symbolic execution", "Test generators", "Type checkers"];
  const W = 1760, CW = 200, CG = (W - 8 * CW) / 9;
  const cx = i => Math.round(CG + i * (CW + CG) + CW / 2);
  const TW = 380, TG = (W - 4 * TW) / 5;
  const tx = i => Math.round(TG + i * (TW + TG) + TW / 2);
  // Tier delays: the bug (step 3) and the fix (step 4) climb core → C API → bindings → tools.
  const D = { core: 0, api: .45, bind: .9, tool: 1.35 };
  const hides = [];
  for (let f = 1; f <= 2; f++) for (let s = 0; s < f; s++) hides.push(`.ct.ze[data-step="${s}"] [data-from="${f}"]`);
  const only = k => `.ct.ze[data-step="${k}"]`;
  window.CracktroDeck.slide({
    id: "z3-everywhere",
    css: `
      .ze .ct-body { gap: 18px; }
      .ze-svg { display: block; width: 100%; height: auto; overflow: visible; }
      .ze-svg [data-from] { transition: opacity .45s ease; }
      ${hides.join(", ")} { opacity: 0; }
      .ze-svg .t { transition: stroke .45s ease var(--d), fill .45s ease var(--d), opacity .45s ease var(--d); }
      .ze-svg .box { fill: #151b23; stroke: #3d444d; stroke-width: 2; }
      .ze-svg .core { fill: #0d1f33; stroke: var(--ac); stroke-width: 3; }
      .ze-svg .wire { fill: none; stroke: #6e7681; stroke-width: 3; }
      .ze-svg .nm { fill: #f0f6fc; font: 700 28px var(--display); }
      .ze-svg .nm.sm { font-size: 26px; }
      .ze-svg .call { fill: #9198a1; font: 400 18px var(--mono); }
      .ze-svg .k { fill: #9198a1; font: 500 18px var(--mono); letter-spacing: .1em; }
      .ze-svg .api { fill: #e6edf3; font: 500 24px var(--mono); }
      .ze-svg .api b, .ze-svg .acc { fill: var(--ac); }
      .ze-svg .st { font: 600 21px var(--mono); opacity: 0; }
      .ze-svg .st.ok { fill: #9198a1; }
      .ze-svg .st.bad { fill: #f0883e; }
      .ze-svg .st.fix { fill: var(--ac); }
      .ze-svg .badge { opacity: 0; }
      .ze-svg .badge circle { stroke-width: 3; fill: #0d1117; }
      .ze-svg .badge.bad circle { stroke: #f0883e; }
      .ze-svg .badge.fix circle { stroke: var(--ac); }
      .ze-svg .badge text { font: 700 24px var(--sans); }
      .ze-svg .badge.bad text { fill: #f0883e; }
      .ze-svg .badge.fix text { fill: var(--ac); }
      .ze-svg .bug { opacity: 0; }
      .ze-svg .bug rect { fill: #2a1708; stroke: #f0883e; stroke-width: 2.5; stroke-dasharray: 9 6; }
      .ze-svg .bug text { fill: #f0883e; font: 600 21px var(--mono); }
      .ze-svg .fixed { opacity: 0; }
      .ze-svg .fixed rect { fill: #0d1f33; stroke: var(--ac); stroke-width: 2.5; }
      .ze-svg .fixed text { fill: var(--ac); font: 600 21px var(--mono); }
      .ct.ze:not([data-step="3"]):not([data-step="4"]) .st.ok { opacity: 1; }
      ${only(3)} .box.t, ${only(3)} .core.t { stroke: #f0883e; stroke-dasharray: 10 6; }
      ${only(3)} .core.t { fill: #2a1708; }
      ${only(3)} .wire.t { stroke: #f0883e; stroke-dasharray: 10 7; }
      ${only(3)} .st.bad, ${only(3)} .badge.bad, ${only(3)} .bug { opacity: 1; }
      ${only(4)} .box.t { stroke: var(--ac); }
      ${only(4)} .wire.t { stroke: var(--ac); }
      ${only(4)} .st.fix, ${only(4)} .badge.fix, ${only(4)} .fixed { opacity: 1; }
      .ze-say { display: grid; justify-items: center; }
      .ze-say > p { grid-area: 1 / 1; margin: 0; font-size: 32px; line-height: 1.3; color: #e6edf3; text-align: center; opacity: 0; transition: opacity .35s ease; }
      .ze-say > p b { color: var(--ac); font-weight: 600; }
      .ze-say > p .warn { color: #f0883e; }
      ${[0, 1, 2, 3, 4].map(s => `${only(s)} .ze-say > p[data-only="${s}"]`).join(", ")} { opacity: 1; }
      @media (prefers-reduced-motion: reduce) { .ze-svg .t, .ze-svg [data-from], .ze-say > p { transition: none; } }
    `,
    build: ({ h, head, em, steps, stepped }) => {
      const { aw, s } = window.CracktroDeck;
      const d = k => ({ "--d": `${D[k]}s` });
      // Geometry (viewBox units): tools 0–112, bus 158, bindings 206–326, C API 388–452, core 498–566.
      const TY = 8, TH = 104, BUS = 158, BY = 206, BH = 120, AY = 388, AH = 64, CY = 498, CH = 68;
      const status = (x, y, ok, bad, fix) => [
        s("text", { class: "st ok t", ...d("tool"), x, y, "text-anchor": "middle" }, ok),
        s("text", { class: "st bad t", ...d("tool"), x, y, "text-anchor": "middle" }, bad),
        s("text", { class: "st fix t", ...d("tool"), x, y, "text-anchor": "middle" }, fix),
      ];
      const tools = TOOLS.flatMap((t, i) => {
        const x = tx(i);
        return [
          s("path", { class: "wire t", ...d("tool"), d: `M${x} ${TY + TH} V${BUS}` }),
          s("rect", { class: "box t", ...d("tool"), x: x - TW / 2, y: TY, width: TW, height: TH, rx: 14 }),
          s("text", { class: "nm", x, y: TY + 44, "text-anchor": "middle" }, t),
          ...status(x, TY + 82, "trusts the answer", "✕ wrong verdict", "✓ right verdict"),
        ];
      });
      const bus = s("path", { class: "wire t", ...d("tool"), d: `M${cx(0)} ${BUS} H${cx(7)}` });
      const badge = (x, y, cls, t, k) => s("g", { class: `badge ${cls} t`, ...d(k) },
        s("circle", { cx: x, cy: y, r: 19 }),
        s("text", { x, y: y + 8, "text-anchor": "middle" }, t));
      const binds = BIND.flatMap(([name, a, b], i) => {
        const x = cx(i);
        return [
          s("path", { class: "wire t", ...d("bind"), d: `M${x} ${BUS} V${BY}` }),
          s("path", { class: "wire t", ...d("bind"), d: `M${x} ${BY + BH} V${AY}` }),
          s("rect", { class: "box t", ...d("bind"), x: x - CW / 2, y: BY, width: CW, height: BH, rx: 14 }),
          s("text", { class: "nm sm", x, y: BY + 42, "text-anchor": "middle" }, name),
          s("text", { class: "call", x, y: BY + 76, "text-anchor": "middle" }, a),
          ...(b ? [s("text", { class: "call", x, y: BY + 100, "text-anchor": "middle" }, b)] : []),
          badge(x + CW / 2 - 6, BY + 6, "bad", "✕", "bind"), badge(x + CW / 2 - 6, BY + 6, "fix", "✓", "bind"),
        ];
      });
      const api = [
        s("rect", { class: "box t", ...d("api"), x: CG, y: AY, width: W - 2 * CG, height: AH, rx: 14 }),
        s("text", { class: "k", x: CG + 24, y: AY + 40 }, "C API"),
        s("text", { class: "api", x: W / 2 + 40, y: AY + 41, "text-anchor": "middle" },
          "src/api/z3_api.h  ·  Z3_lbool ", s("tspan", { class: "acc" }, "Z3_solver_check"), "(Z3_context c, Z3_solver s)"),
        badge(W - CG - 6, AY + 6, "bad", "✕", "api"), badge(W - CG - 6, AY + 6, "fix", "✓", "api"),
        s("path", { class: "wire t", ...d("api"), d: `M${W / 2} ${AY + AH} V${CY}` }),
      ];
      const coreW = 760, cx0 = W / 2 - coreW / 2;
      const core = [
        s("rect", { class: "core t", ...d("core"), x: cx0, y: CY, width: coreW, height: CH, rx: 16 }),
        s("text", { class: "k", x: cx0 + 24, y: CY + 42 }, "CORE"),
        s("text", { class: "api", x: cx0 + coreW / 2 + 40, y: CY + 43, "text-anchor": "middle" }, "one solver: src/smt, src/sat, theories"),
        s("g", { class: "bug t", ...d("core") },
          s("rect", { x: cx0 + coreW + 28, y: CY + 4, width: W - CG - cx0 - coreW - 28, height: CH - 8, rx: 12 }),
          s("text", { x: cx0 + coreW + 48, y: CY + 30 }, "✕ says sat where unsat is right"),
          s("text", { x: cx0 + coreW + 48, y: CY + 54 }, "illustrative bug")),
        s("g", { class: "fixed t", ...d("core") },
          s("rect", { x: cx0 + coreW + 28, y: CY + 4, width: W - CG - cx0 - coreW - 28, height: CH - 8, rx: 12 }),
          s("text", { x: cx0 + coreW + 48, y: CY + 30 }, "✓ fixed once, in the core"),
          s("text", { x: cx0 + coreW + 48, y: CY + 54 }, "one commit, one release")),
      ];
      const svg = aw.svg({ cls: "ze-svg", viewBox: `0 0 ${W} ${CY + CH + 6}`,
        label: "Layered diagram: one solver core at the bottom, the C API function Z3_solver_check above it, eight language bindings (C++, Python, .NET, Java, JavaScript, OCaml, Go, Julia) that each call it, and program verifiers, symbolic execution, test generators and type checkers on top. An illustrative wrong answer in the core climbs every layer; the fix climbs the same path." },
        s("g", { "data-from": 2 }, ...tools, bus), s("g", { "data-from": 1 }, ...binds), ...api, ...core);
      const say = (n, ...t) => h("p", { "data-only": String(n) }, ...t);
      const el = h("section", { class: "slide ct product ze" },
        head("Bindings", ["One wrong answer in the core becomes ", em("a wrong verdict in every tool")]),
        h("div", { class: "ct-body" },
          svg,
          h("div", { class: "ze-say", "aria-live": "polite" },
            say(0, "Every Z3 answer comes from one core, through one C function: ", h("b", {}, "Z3_solver_check"), "."),
            say(1, "Eight more languages wrap that call and hand its answer back unchanged."),
            say(2, h("b", {}, "Predict:"), " the core gets one answer wrong. Which of these tools notice?"),
            say(3, h("span", { class: "warn" }, "None of them."), " The wrong sat climbs every layer and becomes their verdict."),
            say(4, "The fix climbs the same path: ", h("b", {}, "repair the core once"), ", and every language and tool gets it.")
          )
        )
      );
      const st = steps(el, N);
      return {
        id: "z3-everywhere", group: "product", el,
        notes: "What: Every binding's Solver.check() is a thin call into one C function, Z3_solver_check (or its _assumptions variant) in src/api/z3_api.h: C++ z3++.h:3169, Python z3.py:7920, .NET Solver.cs:400, Java Solver.java:244, JavaScript high-level.ts:2248, OCaml z3.ml:1973, Go solver.go:89; the Julia package Z3.jl wraps the C API (README). Each returns the core's answer without re-checking it. The bug on screen is illustrative, not a real incident; the wiring is real. The tool kinds on top are categories, not a measured list.\nWhy: Reach cuts both ways: a soundness bug in the core becomes a wrong verdict in every verifier and analyser built on any binding, and a single fix reaches all of them. That is why this repository invests in checks on the core.\nWhen: Build core, bindings and tools; at step 2 ask the audience who notices a wrong answer; press → for the bug, then → for the fix. Next: Optimize.",
        ...stepped(st),
      };
    },
  });
})();
