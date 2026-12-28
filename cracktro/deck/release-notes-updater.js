// Community: three inputs merge into a read-only agent; commit subjects come out as release-note bullets in a discussion.
window.CracktroDeck.slide({
  id: "release-notes-updater",
  css: `
    .z3-rn { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-rn .src { fill: #151b23; stroke: #30363d; stroke-width: 2; }
    .z3-rn .fn { fill: #9198a1; font: 500 22px var(--mono); }
    .z3-rn .val { fill: #f0f6fc; font: 600 30px var(--mono); }
    .z3-rn .uline { fill: #6e7681; font: 500 22px var(--mono); }
    .z3-rn .role { fill: #9198a1; font: 400 21px var(--sans); }
    .z3-rn .tick { fill: #6e7681; }
    .z3-rn .tick.hot { fill: var(--ac); }
    .z3-rn .tick.cut { fill: #6e7681; }
    .z3-rn .x { stroke: #f0f6fc; stroke-width: 3; }
    .z3-rn .hl { fill: var(--ac); font: 600 18px var(--mono); text-anchor: middle; }
    .z3-rn .hl .cutt { fill: #9198a1; }
    .z3-rn .wire { fill: none; stroke: #6e7681; stroke-width: 3; }
    .z3-rn .wire.hot { stroke: var(--ac); }
    .z3-rn .ag { fill: #f0f6fc; font: 600 24px var(--sans); text-anchor: middle; }
    .z3-rn .ags { fill: #9198a1; font: 400 20px var(--mono); text-anchor: middle; }
    .z3-rn .doc { fill: #0d1117; stroke: var(--ac); stroke-width: 2; }
    .z3-rn .bar { fill: color-mix(in srgb, var(--ac) 18%, #0d1117); }
    .z3-rn .dt { fill: #f0f6fc; font: 600 23px var(--mono); }
    .z3-rn .il { fill: #e3b341; font: 600 18px var(--mono); letter-spacing: .1em; text-anchor: end; }
    .z3-rn .md { fill: #c9d1d9; font: 400 22px var(--mono); }
    .z3-rn .md .h { fill: #f0f6fc; font-weight: 600; }
    .z3-rn .md .m { fill: #8b949e; }
    .z3-rn .md .a { fill: var(--ac); }
    .z3-rn .gone { fill: #8b949e; font: 400 22px var(--mono); text-decoration: line-through; }
    .z3-rn .why { fill: #9198a1; font: 400 20px var(--sans); font-style: italic; }
    .z3-rn .peak { fill: #f0f6fc; font: 600 25px var(--sans); }
    .z3-rn .loop { fill: none; stroke: var(--ac); stroke-width: 3; stroke-dasharray: 10 8; }
    .z3-rn .rel { fill: #f0f6fc; font: 600 24px var(--sans); }
    .z3-rn .rels { fill: #9198a1; font: 400 21px var(--sans); }
    .ct[data-step="2"] .z3-rn .w2, .ct[data-step="3"] .z3-rn .w2 { stroke: var(--ac); }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence, s } = window.CracktroDeck;
    // git log --no-merges --format=%h z3-5.5.0..477eea1, oldest first (measured: 32 commits, 2026-12-04 to 2026-12-08)
    const N = 32;
    const HOT = { 21: "eba031b", 26: "46cf173" }, CUT = { 23: "f42b483" };
    const SX = 34, SW = 11, SP = 14.5;
    const ticks = [], marks = [];
    for (let i = 0; i < N; i++) {
      const x = SX + i * SP;
      const cls = HOT[i] ? " hot" : CUT[i] ? " cut" : "";
      ticks.push(s("rect", { class: "tick", x, y: 236, width: SW, height: 44, rx: 3 }));
      if (cls) {
        marks.push(s("rect", { class: `tick${cls}`, x, y: 236, width: SW, height: 44, rx: 3 }));
        if (CUT[i]) marks.push(s("path", { class: "x", d: `M${x - 3} 230 l${SW + 6} 56 M${x + SW + 3} 230 l${-SW - 6} 56` }));
      }
    }
    marks.push(s("text", { class: "hl", x: 34, y: 314, style: "text-anchor:start" },
      "2 drafted (eba031b, 46cf173) · ", s("tspan", { class: "cutt" }, "1 left out (f42b483)")));
    const src = (y, hgt, file, body, role) => [
      s("rect", { class: "src", x: 10, y, width: 520, height: hgt, rx: 16 }),
      s("text", { class: "fn", x: 34, y: y + 38 }, file),
      ...body,
      s("text", { class: "role", x: 34, y: y + hgt - 20 }, role),
    ];
    const g = [s("defs", {}, aw.arrow("rnA", "#8b949e"), aw.arrow("rnB", "#ffa657"))];
    // Step 0: the three inputs, as they stand at commit 477eea1.
    g.push(s("g", { "data-step": 0 },
      ...src(10, 140, "scripts/VERSION.txt", [s("text", { class: "val", x: 34, y: 92 }, "5.5.0.0")], "next version, for the heading"),
      ...src(170, 200, "git log z3-5.5.0..HEAD", ticks, "32 commits since the 5.5.0 tag, Dec 4–8 · measured"),
      ...src(390, 160, "RELEASE_NOTES.md", [
        s("text", { class: "val", x: 34, y: 462, style: "font-size:26px" }, "Version 5.5.0"),
        s("text", { class: "uline", x: 250, y: 462 }, "=============="),
      ], "last release and the house style")));
    // Step 1: the inputs merge into a read-only agent.
    const AX = 700, AY = 290;
    g.push(s("g", { "data-step": 1 },
      s("path", { class: "wire", d: `M530 80 C610 80 600 ${AY - 20} ${AX - 50} ${AY - 14}`, "marker-end": "url(#rnA)" }),
      s("path", { class: "wire w2", d: `M530 270 C590 270 600 ${AY} ${AX - 50} ${AY}`, "marker-end": "url(#rnA)" }),
      s("path", { class: "wire", d: `M530 470 C610 470 600 ${AY + 20} ${AX - 50} ${AY + 14}`, "marker-end": "url(#rnA)" }),
      aw.agent({ x: AX, y: AY, engine: "copilot", cls: "on" }),
      s("text", { class: "ag", x: AX, y: AY + 80 }, "Copilot"),
      s("text", { class: "ags", x: AX, y: AY + 110 }, "contents: read"),
      s("path", { class: "wire", d: `M${AX + 52} ${AY} H850`, "marker-end": "url(#rnA)" }),
      s("rect", { class: "doc", x: 860, y: 10, width: 780, height: 440, rx: 18 }),
      s("path", { class: "bar", d: "M860 28 a18 18 0 0 1 18 -18 h744 a18 18 0 0 1 18 18 v42 h-780z" }),
      s("text", { class: "dt", x: 886, y: 50 }, "[Release Notes] discussion"),
      s("text", { class: "il", x: 1618, y: 48 }, "ILLUSTRATIVE"),
      s("text", { class: "md", x: 886, y: 112 }, s("tspan", { class: "h" }, "Version X.Y.Z")),
      s("text", { class: "md", x: 886, y: 142 }, s("tspan", { class: "m" }, "=============="))));
    // Step 2 (Peak): real commit subjects become bullets in the file's style; a build tweak is left out.
    g.push(s("g", { "data-step": 2 }, ...marks,
      s("text", { class: "md", x: 886, y: 196 }, "- Drop the objectives of the last"),
      s("text", { class: "md", x: 886, y: 226 }, "  optimization on pop, fixes #12003,"),
      s("text", { class: "md", x: 886, y: 256 }, "  ", s("tspan", { class: "a" }, "…/z3/pull/12011")),
      s("text", { class: "md", x: 886, y: 300 }, "- Opt-in alpha-equivalent quantifier"),
      s("text", { class: "md", x: 886, y: 330 }, "  interning, fixes #11906, ", s("tspan", { class: "a" }, "…/pull/11916")),
      s("text", { class: "gone", x: 886, y: 380 }, "Bump pypa/gh-action-pypi-publish"),
      s("text", { class: "why", x: 886, y: 414 }, "left out: the prompt lists build tweaks as not substantial"),
      s("text", { class: "peak", x: 860, y: 500 }, "Commit subjects in, house-style bullets out, credited to their PRs")));
    // Step 3 (Release): only a maintainer writes the file, which then styles next week's draft.
    g.push(s("g", { "data-step": 3 },
      s("path", { class: "loop", d: "M1250 450 V585 H270 V556", "marker-end": "url(#rnB)" }),
      aw.maintainer({ x: 1250, y: 585, w: 0, cls: "on" }),
      s("text", { class: "rel", x: 1310, y: 577 }, "A maintainer edits the file"),
      s("text", { class: "rels", x: 1310, y: 607 }, "the agent can only post the discussion"),
      s("text", { class: "rels", x: 300, y: 620 }, "the applied notes set the style of next week's draft")));
    const label = "Flow diagram. Three inputs at commit 477eea1: scripts/VERSION.txt reads 5.5.0.0; git log shows 32 commits since the z3-5.5.0 tag (measured, December 4 to 8, 2026); RELEASE_NOTES.md opens with Version 5.5.0. They merge into a read-only Copilot agent that drafts a [Release Notes] discussion. Illustrative draft: two real commit subjects become bullets with their pull request links, and a dependency bump is left out as a build tweak. A maintainer applies the draft to RELEASE_NOTES.md, closing the loop.";
    const svg = aw.svg({ cls: "z3-rn", viewBox: "0 0 1640 630", label }, ...g);
    const F = ".github/workflows/release-notes-updater.md";
    const evOut = evidence({
      kind: "yaml", title: "Read-only, one discussion out", file: F, first: 15, mark: [16, 32, 33], href: blob(F, 15, 35),
      lines: ["permissions:", "  contents: read", "  issues: read", "  pull-requests: read", "  discussions: read", "  copilot-requests: write", "", "network: defaults", "", "tools:", "  github:", "    toolsets: [default]", "  bash: [\":*\"]", "  edit: {}", "", "safe-outputs:", "  report-failure-as-issue: false", "  create-discussion:", "    title-prefix: \"[Release Notes] \"", "    category: \"Announcements\"", "    close-older-discussions: false"],
      note: "The agent can read the repository; its only write is a [Release Notes] discussion.",
    });
    const evCut = evidence({
      kind: "markdown", title: "What the draft leaves out", file: F, first: 105, mark: [109], href: blob(F, 105, 109),
      lines: ["NOT substantial (but still acknowledge external contributions):", "- Documentation typos", "- Code style changes", "- Minor refactoring without functional impact", "- Build script tweaks (unless they fix major issues)"],
      note: "Maintainer changes must be substantial; external contributions are acknowledged even when minor.",
    });
    const el = h("section", { class: "slide ct community" },
      head("release-notes-updater", ["Commits in, ", em("a release-notes draft out")], "Every week, in the style of the file it will be pasted into."),
      h("div", { class: "ct-body" }, svg,
        h("p", { class: "ct-src" }, "Measured: git log --no-merges z3-5.5.0..477eea1. Draft illustrative, from real commit subjects. ", evOut, " ", evCut))
    );
    const st = steps(el, 3);
    return {
      id: "release-notes-updater", group: "community", el,
      notes: "What: Weekly, the agent reads scripts/VERSION.txt for the next version, RELEASE_NOTES.md for the last release and its style, and the commits since the last tag: 32 at commit 477eea1, between December 4 and 8 (measured with git log --no-merges z3-5.5.0..477eea1). It posts a [Release Notes] discussion. The draft bullets are illustrative, written from two real commit subjects (eba031b, 46cf173); the dependabot bump f42b483 is shown left out because the prompt calls build tweaks not substantial.\nWhy: The agent only drafts; a maintainer edits RELEASE_NOTES.md, and that file sets the style of the next draft.\nWhen: Press → to merge the inputs, turn commits into bullets, then close the loop. Show evidence opens the permissions and the prompt's not-substantial list.",
      ...stepped(st),
    };
  },
});
