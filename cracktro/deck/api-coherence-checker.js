// Quality: measured share of each API family's C functions that each binding calls (grep of src/api at 477eea1).
window.CracktroDeck.slide({
  id: "api-coherence-checker",
  css: `
    .z3-hm { display: block; width: 100%; height: auto; overflow: visible; }
    .z3-hm .bn { fill: #9198a1; font: 600 24px var(--mono); text-anchor: middle; }
    .z3-hm .fn { fill: #f0f6fc; font: 600 25px var(--sans); }
    .z3-hm .fc { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-hm .c { stroke: #30363d; stroke-width: 1; }
    .z3-hm .v { fill: #f0f6fc; font: 600 25px var(--mono); text-anchor: middle; }
    .z3-hm .u { fill: none; stroke: #6e7681; stroke-width: 2; stroke-dasharray: 6 6; }
    .z3-hm .uq { fill: #6e7681; font: 600 25px var(--mono); text-anchor: middle; }
    .z3-hm .cap { fill: #9198a1; font: 400 20px var(--mono); }
    .z3-hm .cap .il { fill: #e3b341; font-weight: 500; letter-spacing: .08em; }
    .z3-hm .rg { fill: none; stroke: #e3b341; stroke-width: 5; display: none; }
    .z3-hm .mn { fill: none; stroke: #e3b341; stroke-width: 4; stroke-dasharray: 10 5; display: none; }
    .z3-hm .msg { fill: #f0f6fc; font: 600 27px var(--sans); display: none; }
    .z3-hm .msg tspan.hi { fill: #e3b341; }
    .z3-hm .sk { stroke: #f0f6fc; stroke-width: 4; display: none; }
    .ct[data-step="0"] .z3-hm .m0, .ct[data-step="1"] .z3-hm .m1, .ct[data-step="2"] .z3-hm .m2,
    .ct[data-step="3"] .z3-hm .m3, .ct[data-step="4"] .z3-hm .m4 { display: inline; }
    .ct[data-step="1"] .z3-hm .r1, .ct[data-step="2"] .z3-hm .r2 { display: inline; }
    .ct[data-step="3"] .z3-hm .mn, .ct[data-step="4"] .z3-hm .mn { display: inline; }
    .ct[data-step="4"] .z3-hm .sk { display: inline; }
    .ct[data-step="4"] .z3-hm .mn.fp2 { stroke: #6e7681; }
  `,
  build: ({ h, head, em, steps, stepped, blob }) => {
    const { aw, evidence } = window.CracktroDeck;
    const B = ["Java", ".NET", "C++", "Python", "JS", "OCaml", "Go"];
    // [family, C functions in family, functions each binding calls (order of B), step it appears]
    const R = [
      ["Solver", 40, [36, 38, 38, 39, 33, 36, 39], 0],
      ["Bit-vectors", 40, [39, 40, 40, 39, 37, 39, 34], 0],
      ["Arrays & sets", 22, [22, 21, 20, 21, 20, 20, 21], 0],
      ["Optimize", 29, [27, 27, 26, 29, 26, 23, 25], 1],
      ["Datatypes", 17, [17, 17, 16, 13, 11, 15, 14], 1],
      ["Fixedpoint", 35, [24, 24, 22, 27, 23, 22, 29], 2],
      ["Floating point", 81, [81, 80, 43, 68, 39, 78, 53], 2],
    ];
    const pct = (k, n) => Math.round(100 * k / n);
    const X0 = 300, CW = 160, GAP = 8, cx = i => X0 + i * (CW + GAP), Y0 = 52, RH = 56, ry = r => Y0 + r * RH, CH = 48;
    const at = (f, b) => [cx(b), ry(R.findIndex(r => r[0] === f))];
    const { s } = window.CracktroDeck;
    const g = [];
    [...B, "Rust"].forEach((b, i) => { g.push(s("text", { class: "bn", x: cx(i) + CW / 2, y: 34 }, b)); });
    // Each binding's weakest family (outlined at the peak).
    const weakest = B.map((_, b) => R.reduce((m, r, ri) => pct(r[2][b], r[1]) < pct(R[m][2][b], R[m][1]) ? ri : m, 0));
    R.forEach(([f, n, ks, st], r) => {
      const row = [s("text", { class: "fn", x: 0, y: ry(r) + 33 }, f), s("text", { class: "fc", x: X0 - 14, y: ry(r) + 32, "text-anchor": "end" }, String(n))];
      ks.forEach((k, b) => {
        const p = pct(k, n), mix = Math.max(6, Math.round((p - 40) * 1.2));
        row.push(
          s("rect", { class: "c", x: cx(b), y: ry(r), width: CW, height: CH, rx: 8, style: `fill: color-mix(in srgb, var(--ac) ${mix}%, #151b23)` }),
          s("text", { class: "v", x: cx(b) + CW / 2, y: ry(r) + 33 }, `${p}%`),
        );
      });
      row.push(
        s("rect", { class: "u", x: cx(7) + 2, y: ry(r) + 2, width: CW - 4, height: CH - 4, rx: 8 }),
        s("text", { class: "uq", x: cx(7) + CW / 2, y: ry(r) + 33 }, "?"),
      );
      g.push(s("g", { "data-step": st }, row));
    });
    const ring = (f, b, cls) => { const [x, y] = at(f, b); return s("rect", { class: cls, x: x - 4, y: y - 4, width: CW + 8, height: CH + 8, rx: 11 }); };
    g.push(ring("Datatypes", 4, "rg r1"), ring("Floating point", 4, "rg r2"));
    weakest.forEach((ri, b) => { g.push(ring(R[ri][0], b, `mn${ri === 6 && b === 2 ? " fp2" : ""}`)); });
    const [sx, sy] = at("Floating point", 2);
    g.push(s("line", { class: "sk", x1: sx + 14, y1: sy + CH / 2, x2: sx + CW - 14, y2: sy + CH / 2 }));
    const yB = ry(R.length) + 10;
    const hi = text => s("tspan", { class: "hi" }, text);
    g.push(s("text", { class: "cap", x: 0, y: yB + 10 }, s("tspan", { class: "il" }, "MEASURED"), " · grep of src/api at 477eea1 · % of the family’s C functions (count at left) each binding calls · Rust not scanned"));
    const all = 354, tot = 817;
    const msgs = [
      ["Core first: solver, bit-vectors, arrays. ", hi("Every binding calls over 80%.")],
      ["Datatypes: high-level JS calls ", hi("11 of 17"), "; Python calls 13."],
      ["Floating point: high-level JS calls ", hi("39 of 81"), ", with no fpa min, max or eq."],
      [hi("Every binding's weakest family is below 80%"), `; only ${all} of ${tot} C functions reach all seven.`],
      ["But C++ 53% is spelling: fpa_sort(e, s) covers fpa_sort_single. ", hi("So the agent verifies before it posts.")],
    ];
    msgs.forEach((m, i) => { g.push(s("text", { class: `msg m${i}`, x: 0, y: yB + 62 }, m)); });
    const label = [
      "Heat map, measured: share of each API family's C functions that each of seven bindings calls; Rust not scanned.",
      "Solver, bit-vectors and arrays are over 80% in every binding.",
      "Datatypes add a JS gap at 65%; floating point drops to 48% in JS and 53% in C++.",
      `Every binding's weakest family is below 80%, and only ${all} of ${tot} C functions are called by all seven. The C++ floating-point cell is a naming difference, not a missing feature, so the agent verifies each candidate gap.`,
    ];
    const svg = aw.svg({ cls: "z3-hm", viewBox: `0 0 1640 ${yB + 80}`, label: label.join(" ") }, ...g);
    const F = ".github/workflows/api-coherence-checker.md";
    const ev = evidence({
      kind: "markdown", title: "Verify before reporting", file: F, first: 128, mark: [129, 131], href: blob(F, 128, 131),
      lines: [
        "**Critical**: Before finalizing recommendations:",
        "- **Verify each recommendation** is still valid by checking the current codebase",
        "- **Do not report issues that have been resolved** - verify the code hasn't been updated to fix the gap",
        "- Only include issues that are confirmed to still exist in the current codebase",
      ],
      note: "Each run picks 3-5 API families (line 73) and reports only gaps it has confirmed in the code.",
    });
    const el = h("section", { class: "slide ct quality" },
      head("api-coherence-checker", ["Every binding lags somewhere; ", em("the agent checks which gaps are real")], "How much of each C API family seven bindings actually call, measured from the source."),
      h("div", { class: "ct-body" }, svg, ev)
    );
    const st = steps(el, 4);
    return {
      id: "api-coherence-checker", group: "quality", el,
      notes: `What: The heat map is measured, not illustrative. For each API family, a cell is the share of its C functions (Z3_API declarations in src/api/z3*.h) whose name appears in that binding's source: Java and OCaml via their Native wrappers, .NET, C++, Python and Go via the Z3_ name, high-level JS via Z3.<name>. Rust is the external prove-rs crate and was not scanned. Only ${all} of ${tot} functions are called by all seven.\nWhy: A grep only finds candidates. C++ floating point looks like 53%, but context::fpa_sort(e, s) covers the fpa_sort_single family; Python uses mk_eq rather than mk_iff. Real gaps exist too: high-level JS has no fpa min, max or eq. That's why the daily agent takes 3-5 families per run, re-verifies cached issues and posts only confirmed gaps to a discussion.\nWhen: Press → to add rows; step 4 outlines each binding's weakest family; step 5 strikes the false gap. Show evidence opens the prompt's verification rule.`,
      ...stepped(st),
    };
  },
});
