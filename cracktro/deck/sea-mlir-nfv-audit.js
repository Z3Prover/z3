// Proof: the shortcut (build the PR, let its Z3 judge itself) is struck out; extracts and the pinned release solver take its place.
window.CracktroDeck.slide({
  id: "sea-mlir-nfv-audit",
  css: `
    .sm-svg { display: block; width: 100%; height: auto; overflow: visible; }
    .sm-svg .sm-c rect { fill: #151b23; stroke: #484f58; stroke-width: 2; }
    .sm-svg .sm-l { fill: #f0f6fc; font: 600 25px var(--sans); }
    .sm-svg .sm-s { fill: #9198a1; font: 400 17px var(--mono); }
    .sm-svg .sm-k { fill: #8b949e; font: 500 17px var(--mono); letter-spacing: 1.5px; }
    .sm-svg .sm-k.ac { fill: var(--ac); }
    .sm-svg .sm-w { fill: none; stroke: #8b949e; stroke-width: 3; }
    .sm-svg .sm-aw { fill: none; stroke: var(--ac); stroke-width: 3; stroke-dasharray: 8 7; }
    .slide.active .sm-svg .sm-aw { animation: sm-dash 1.2s linear infinite; }
    .sm-svg .sm-loop { fill: none; stroke: #f0883e; stroke-width: 3; stroke-dasharray: 10 8; }
    .sm-svg .sm-lt { fill: #f0883e; font: 500 20px var(--mono); }
    .sm-svg .sm-a rect { fill: color-mix(in srgb, var(--ac) 14%, #0d1117); stroke: var(--ac); }
    .sm-svg .sm-peak rect { fill: color-mix(in srgb, var(--ac) 26%, #0d1117); stroke: var(--ac); stroke-width: 4; }
    .sm-svg .sm-peak .sm-s { fill: var(--ac); }
    .sm-svg .sm-x { stroke: #f0883e; stroke-width: 5; stroke-linecap: round; }
    .sm-svg .sm-stamp rect { fill: #f0883e22; stroke: #f0883e; stroke-width: 3; }
    .sm-svg .sm-stamp text { fill: #f0883e; font: 800 22px var(--mono); letter-spacing: 3px; }
    .sm-svg .sm-stamp { transform-box: fill-box; transform-origin: center; transform: rotate(-5deg); }
    .sm-svg .sm-sw { fill: none; stroke: var(--ac); stroke-width: 3; stroke-dasharray: 6 6; }
    .sm-svg .sm-swt { fill: var(--ac); font: 500 18px var(--mono); }
    .sm-svg .sm-n { fill: #9198a1; font: 400 19px var(--mono); }
    .sm-svg .sm-o rect { fill: #0d1117; stroke: var(--ac); stroke-width: 2; }
    .sm-svg .sm-o text { fill: #f0f6fc; font: 500 19px var(--mono); }
    .sm-svg .sm-o.dim rect { stroke: #484f58; }
    .sm-svg .sm-o.dim text { fill: #9198a1; }
    .sm-svg .sm-short { transition: opacity .4s; }
    .ct:is([data-step="1"], [data-step="2"], [data-step="3"]) .sm-svg .sm-build > :not(.sm-x):not(.sm-stamp) { opacity: .4; }
    .ct:is([data-step="2"], [data-step="3"]) .sm-svg .sm-short { opacity: .45; }
    .ct:is([data-step="2"], [data-step="3"]) .sm-svg .sm-loop { stroke: #484f58; }
    .ct:is([data-step="2"], [data-step="3"]) .sm-svg .sm-lt { fill: #8b949e; }
    .slide.active .sm-svg .cr-reveal-current :is(.sm-stamp, .sm-drop) { animation: sm-in .5s cubic-bezier(.3,1.5,.4,1) both; }
    .sm-svg .sm-drop { transform-box: fill-box; transform-origin: center; }
    @keyframes sm-dash { to { stroke-dashoffset: -30; } }
    @keyframes sm-in { from { transform: translateY(-36px) scale(1.15); opacity: 0; } }
    @media (prefers-reduced-motion: reduce) { .slide.active .sm-svg :is(.sm-aw, .sm-stamp, .sm-drop) { animation: none !important; } }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence } = window.CracktroDeck;
    const F = ".github/workflows/sea-mlir-nfv-audit.md";
    const X = i => 117 + i * 234, CW = 206, TY = 150, BY = 420;
    const t = (x, y, cls, s, anchor = "middle") => `<text class="${cls}" x="${x}" y="${y}" text-anchor="${anchor}">${aw.esc(s)}</text>`;
    const chip = (cx, y, label, sub, cls = "", w = CW) =>
      `<g class="sm-c ${cls}"><rect x="${cx - w / 2}" y="${y - 48}" width="${w}" height="96" rx="16"/>${t(cx, y - 6, "sm-l", label)}${t(cx, y + 26, "sm-s", sub)}</g>`;
    const wire = (a, b, y, cls = "sm-w", m = "smA") => `<path class="${cls}" d="M${a + CW / 2 + 4} ${y} H${b - CW / 2 - 6}" marker-end="url(#${m})"/>`;
    const strike = (x1, x2, y) => `<line class="sm-x" x1="${x1}" y1="${y + 40}" x2="${x2}" y2="${y - 40}"/>`;
    const stamp = (cx, y, s, w) => `<g class="sm-stamp"><rect x="${cx - w / 2}" y="${y - 22}" width="${w}" height="44" rx="8"/>${t(cx, y + 8, "", s)}</g>`;
    const wide = X(4) + CW / 2 - (X(1) - CW / 2), wideX = (X(1) + X(4)) / 2;
    const AUDIT = [["PR diff", "read as text"], ["Extract", "≤ 3 functions"], ["Clang 18", "fixed command"], ["SeaHorn", "harness + sassert"], ["sea-mlir", "exported model"]];
    const markup = `<defs>${aw.arrow("smA", "#8b949e")}${aw.arrow("smC", "#56d4dd")}${aw.arrow("smO", "#f0883e")}</defs>
      <g data-step="0">
        <g class="sm-short">
          ${t(1640, 22, "sm-k", "THE SHORTCUT", "end")}
          <path class="sm-loop" d="M${X(5)} ${TY - 52} C${X(5)} 40, ${X(0)} 40, ${X(0)} ${TY - 54}" marker-end="url(#smO)"/>
          ${t(702, 22, "sm-lt", "the code under review would grade itself")}
          ${chip(X(0), TY, "PR head", "src/**/*.cpp")}
          ${wire(X(0), wideX - wide / 2 + CW / 2, TY)}
          <g class="sm-build">${chip(wideX, TY, "Build the PR", "its build system · flags · headers · preprocessor", "", wide)}</g>
          ${wire(wideX + wide / 2 - CW / 2, X(5), TY)}
          <g class="sm-z3">${chip(X(5), TY, "PR-built Z3", "the code on trial")}</g>
          ${wire(X(5), X(6), TY)}
          ${chip(X(6), TY, "Verdict?", "proves nothing")}
        </g>
      </g>
      <g data-step="1">
        ${strike(wideX - 300, wideX + 300, TY)}${stamp(wideX, TY - 68, "NEVER", 150)}
        <path class="sm-sw" d="M${wideX} ${TY + 52} V${BY - 92}" marker-end="url(#smC)"/>
        ${t(wideX + 16, 300, "sm-swt", "replaced by", "start")}
        ${t(1640, 300, "sm-k ac", "THE AUDIT", "end")}
        ${AUDIT.map(([l, s], i) => (i ? wire(X(i - 1), X(i), BY, "sm-aw", "smC") : "") + chip(X(i), BY, l, s, "sm-a")).join("")}
        ${t(wideX, 512, "sm-n", "compiled in the agent container; PR code never runs")}
      </g>
      <g data-step="2">
        ${strike(X(5) - 90, X(5) + 90, TY)}${stamp(X(5), TY - 68, "NEVER", 150)}
        <path class="sm-sw" d="M${X(5)} ${TY + 52} V${BY - 54}" marker-end="url(#smC)"/>
        ${t(X(5) + 14, 300, "sm-swt", "swapped for", "start")}
        ${wire(X(4), X(5), BY, "sm-aw", "smC")}
        <g class="sm-drop">${chip(X(5), BY, "Release Z3", "pinned v0.9.1", "sm-peak")}</g>
        <path class="sm-w" d="M${X(5)} ${BY + 50} V${BY + 92}" marker-end="url(#smA)"/>
        ${chip(X(5), BY + 142, "Bitwuzla", "disagree ⇒ inconclusive", "", 248)}
      </g>
      <g data-step="3">
        ${wire(X(5), X(6), BY, "sm-aw", "smC")}
        ${chip(X(6), BY, "Verdict", "scope: PARTIAL", "sm-a")}
        ${["proved", "counterexample", "inconclusive"].map((o, i) => `<g class="sm-o${i === 2 ? " dim" : ""}"><rect x="${X(6) - 103}" y="${BY + 62 + i * 44}" width="206" height="36" rx="18"/>${t(X(6), BY + 87 + i * 44, "", o)}</g>`).join("")}
      </g>`;
    const label = "Two tracks. The shortcut: PR head, build the PR with its build system, flags, headers and preprocessor, a Z3 built from the PR, and a verdict that proves nothing, because the code under review would grade itself. Building the PR is struck out (never) and replaced by the audit: the PR diff read as text, an extract of at most three functions, Clang 18 with a fixed command, SeaHorn with an assertion harness, and a sea-mlir model. The PR-built Z3 is struck out and swapped for the release Z3 from the pinned v0.9.1 bundle; Bitwuzla re-checks, and disagreement means inconclusive. The verdict is proved, counterexample or inconclusive, and the scope is always PARTIAL.";
    const svg = aw.svg({ cls: "sm-svg", viewBox: "0 0 1640 610", label }, markup);
    const ev1 = evidence({
      kind: "markdown", title: "Never build the PR", file: F, first: 152, mark: [152, 155], href: blob(F, 152, 155),
      lines: [
        "Never check out or build the PR, run its scripts, execute compiled PR code,",
        "import its plugins or install its dependencies. Only isolated, reviewed audit",
        "extracts may be compiled with the trusted frontend inside the agent container;",
        "never compile an entire fetched PR file or use its build flags/preprocessor code.",
      ],
      note: "Only small reviewed extracts are compiled, with the trusted frontend; the PR's own build never runs.",
    });
    const ev2 = evidence({
      kind: "markdown", title: "The release solver, never the PR's Z3", file: F, first: 252, mark: [254, 255], href: blob(F, 252, 256),
      lines: [
        "2. Run each final model with `sea-vc MODEL --solver=z3 --timeout=50 --mem-limit=4`,",
        "   through the installed one-minute wrapper that also bounds lowering and encoding. Use",
        "   the bundled release solver, never a Z3 built from the PR. For scalar/BV models,",
        "   repeat with `--solver=bitwuzla`: disagreement makes the obligation inconclusive.",
        "   Record whether a non-Z3 backend independently corroborated each result.",
      ],
      note: "Models are checked by the Z3 bundled with sea-mlir v0.9.1 (pinned by the setup script); Bitwuzla re-checks scalar and bit-vector models.",
    });
    const el = h("section", { class: "slide ct proof" },
      head("sea-mlir-nfv-audit", ["Never let Z3 ", em("verify a build of itself")], "The sea-mlir audit compiles small extracts and judges them with a pinned release solver."),
      h("div", { class: "ct-body" }, svg, h("div", { class: "sm-ev" }, ev1, ev2))
    );
    const st = steps(el, 3);
    return {
      id: "sea-mlir-nfv-audit", group: "proof", el,
      notes: "What: On PRs that change native sources in src/, the obvious shortcut would be to build the PR and run its Z3, but then the code under review grades itself. The workflow forbids building the PR, running its scripts or using its flags and preprocessor code. Instead it reads the diff as text, extracts at most three changed functions (three obligations in total), compiles them with Clang 18 through SeaHorn into a sea-mlir model, and checks it with the Z3 bundled in the pinned sea-mlir v0.9.1 release; Bitwuzla re-checks scalar and bit-vector models and any disagreement is inconclusive. Verdicts are proved, counterexample or inconclusive, and the scope is always reported as PARTIAL.\nWhy: A modified solver cannot vouch for itself; an independent, pinned solver plus a second backend keeps the evidence honest.\nWhen: Press → to strike the PR build, again to swap in the release solver (the peak), and once more for the verdicts. Show evidence opens the two rules in sea-mlir-nfv-audit.md.",
      ...stepped(st),
    };
  },
});
