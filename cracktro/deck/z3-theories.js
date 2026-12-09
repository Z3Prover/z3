// Product: one real SMT-LIB query whose answer needs strings, bit-vectors and arrays together.
(() => {
  // Steps: 0 predict, 1 strings, 2 bit-vectors, 3 arrays, 4 answer. Verified with z3-solver 5.4.1: sat, s = "z3!", n = #x03.
  const N = 4;
  const rng = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
  // [data-in="a b"] shows an element only on steps a..b; [data-hot~="k"] accents a code line on step k.
  const hides = [];
  for (let a = 0; a <= N; a++) for (let b = a; b <= N; b++) hides.push(...rng(0, N).filter(s => s < a || s > b).map(s => `.ct.zt[data-step="${s}"] [data-in="${a} ${b}"]`));
  const hots = rng(1, 3).map(k => `.ct.zt[data-step="${k}"] [data-hot~="${k}"]`);
  const cold = rng(1, 3).map(k => `.ct.zt[data-step="${k}"] .zt-q > div:not([data-hot~="${k}"])`);
  const lit = rng(1, 3).map(k => rng(k, N).map(s => `.ct.zt[data-step="${s}"] .zt-th[data-k="${k}"]`).join(", "));
  const now = rng(1, 3).map(k => `.ct.zt[data-step="${k}"] .zt-th[data-k="${k}"]`);
  window.CracktroDeck.slide({
    id: "z3-theories",
    css: `
      .zt .ct-body { grid-template-columns: 962px 1fr; gap: 38px; align-items: start; }
      .zt-q { display: grid; gap: 0; padding: 26px 22px; font-size: 24px; line-height: 1.78; }
      .zt-q > div { display: grid; grid-template-columns: 1fr auto; gap: 14px; align-items: baseline; padding: 0 10px; border-radius: 8px;
        transition: opacity .35s ease, background-color .35s ease; }
      .zt-q .tag { font: 500 16px/1 var(--mono); letter-spacing: .06em; text-transform: uppercase; color: #8b949e; }
      ${cold.join(", ")} { opacity: .38; }
      ${hots.join(", ")} { background: #79c0ff1f; }
      ${hots.map(s => s + " .tag").join(", ")} { color: var(--ac); }
      ${hides.join(", ")} { display: none; }
      .zt-right { display: grid; gap: 40px; align-content: start; }
      .zt-track { display: grid; grid-template-columns: 1fr auto 1fr auto 1fr; gap: 10px; align-items: center; }
      .zt-th { display: grid; gap: 8px; justify-items: center; padding: 18px 8px; border-radius: 14px; border: 2px dashed #3d444d; background: #151b23e0;
        color: #8b949e; transition: border-color .35s ease, color .35s ease, background-color .35s ease; }
      .zt-th b { font: 700 27px/1.15 var(--display); }
      .zt-th span { font: 400 19px/1.2 var(--mono); }
      ${lit.join(", ")} { border-style: solid; border-color: var(--ac); color: #e6edf3; }
      ${now.join(", ")} { background: #79c0ff2e; }
      .zt-hand { display: grid; justify-items: center; gap: 4px; font: 500 17px/1.1 var(--mono); color: #8b949e; }
      .zt-hand i { font: 700 40px/1 var(--display); font-style: normal; color: #8b949e; }
      .zt-s { display: grid; grid-template-columns: auto repeat(5, 100px); gap: 12px; align-items: center; }
      .zt-s > b { font: 500 34px/1 var(--mono); color: #c9d1d9; padding-right: 6px; }
      .zt-slot { display: grid; gap: 8px; justify-items: center; }
      .zt-box { width: 100px; height: 100px; display: grid; place-items: center; border-radius: 12px; border: 2px dashed #3d444d;
        font: 600 56px/1 var(--mono); color: #6e7681; }
      .zt-box.on { border-style: solid; border-color: var(--ac); color: #f0f6fc; background: #151b23e0; }
      .zt-box.gone { border-style: solid; border-color: #3d444d; color: #6e7681; background: repeating-linear-gradient(45deg, #30363d66 0 6px, transparent 6px 14px); font-size: 40px; }
      .zt-slot > span { font: 400 20px/1 var(--mono); color: #8b949e; }
      .zt-say > p { margin: 0; padding: 20px 26px; border-left: 4px solid var(--ac); border-radius: 0 16px 16px 0; background: #151b23e0;
        font-size: 31px; line-height: 1.4; color: #e6edf3; }
      .zt-say .ct-lbl { display: block; margin-bottom: 8px; font: 500 20px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: var(--ac); }
      .zt-say code { font-size: .92em; }
      @media (prefers-reduced-motion: reduce) { .zt-q > div, .zt-th { transition: none; } }
    `,
    build: ({ h, head, em, steps, stepped }) => {
      const ln = (hot, tag, ...code) => h("div", hot ? { "data-hot": hot } : {}, h("span", {}, ...code), h("span", { class: "tag" }, tag));
      const q = h("pre", { class: "ct-code zt-q", "aria-label": "SMT-LIB query" },
        ln("", "strings", "(declare-const s String)"),
        ln("", "bit-vectors", "(declare-const n (_ BitVec 8))"),
        ln("", "arrays", "(declare-const a (Array (_ BitVec 8) String))"),
        ln("1", "strings", '(assert (str.prefixof "z3" s))'),
        ln("2", "strings · bit-vectors", "(assert (= (str.len s) (bv2nat n)))"),
        ln("2", "bit-vectors", "(assert (bvult n #x04))"),
        ln("1 3", "arrays · strings", "(assert (= (select a n) (str.at s 2)))"),
        ln("1", "arrays", '(assert (not (= (select a n) "")))'),
        ln("3", "arrays", '(assert (= (select a #x03) "!"))'),
        ln("", "", "(check-sat)", h("b", { class: "ans", "data-in": "4 4" }, "  ; sat")),
        ln("", "", "(get-value (s n))", h("b", { class: "ans", "data-in": "4 4" }, '  ; "z3!" #x03'))
      );
      const th = (k, name, sub) => h("div", { class: "zt-th", "data-k": String(k) }, h("b", {}, name), h("span", {}, sub));
      const hand = t => h("div", { class: "zt-hand", "aria-hidden": "true" }, h("i", {}, "→"), t);
      const track = h("div", { class: "zt-track" },
        th(1, "Strings", "len(s) ≥ 3"), hand("len(s)"), th(2, "Bit-vectors", "n = #x03"), hand("n"), th(3, "Arrays", 's[2] = "!"'));
      // One slot per character of s; each child box is shown on the steps in its data-in range.
      const box = (cls, range, t) => h("div", { class: "zt-box " + cls, "data-in": range }, t);
      const slot = (i, ...boxes) => h("div", { class: "zt-slot" }, ...boxes, h("span", {}, `s[${i}]`));
      const strip = h("div", { class: "zt-s", role: "img", "aria-label": 'The characters of s fill in step by step until s = "z3!".' },
        h("b", {}, "s ="),
        slot(0, box("", "0 0", "?"), box("on", "1 4", "z")),
        slot(1, box("", "0 0", "?"), box("on", "1 4", "3")),
        slot(2, box("", "0 0", "?"), box("on", "1 2", "?"), box("on", "3 4", "!")),
        slot(3, box("", "0 1", "?"), box("gone", "2 4", "✕")),
        slot(4, box("", "0 1", "?"), box("gone", "2 4", "✕")));
      const c = t => h("code", {}, t);
      const say = (n, lbl, ...t) => h("p", { "data-in": `${n} ${n}` }, h("span", { class: "ct-lbl" }, lbl), ...t);
      const el = h("section", { class: "slide ct product zt" },
        head("Theories", ["One formula, three theories, ", em("one answer")]),
        h("div", { class: "ct-body" },
          q,
          h("div", { class: "zt-right" },
            track,
            strip,
            h("div", { class: "zt-say", "aria-live": "polite" },
              say(0, "Predict", "Each line alone allows many strings. Which s satisfies all six asserts?"),
              say(1, "Strings", "s starts with ", c('"z3"'), " and s[2] is a real character, so s has at least 3 characters."),
              say(2, "Bit-vectors", "len(s) = n and n < 4 as an 8-bit word, so n = ", c("#x03"), ": exactly 3 characters."),
              say(3, "Arrays", c("a[#x03]"), " = ", c('"!"'), " and a[n] = s[2] with n = ", c("#x03"), ", so s[2] = ", c('"!"'), "."),
              say(4, "Answer", "sat: s = ", c('"z3!"'), ", n = ", c("#x03"), ". Drop any one assert and s is no longer forced.")
            )
          )
        )
      );
      const st = steps(el, N);
      return {
        id: "z3-theories", group: "product", el,
        notes: "What: One SMT-LIB query over a string s, an 8-bit bit-vector n and an array a from bit-vectors to strings. Z3 (z3-solver 5.4.1) answers sat with s = \"z3!\", n = #x03, and s is the only solution; removing any one of the six asserts makes it non-unique (each checked). The walk-through reads the constraints theory by theory for people; Z3 itself interleaves its string, bit-vector and array solvers by exchanging equalities over shared terms, not in this fixed order.\nWhy: Real questions mix kinds of data: a path condition touches text, machine words and memory at once. No single theory decides this query; the combination does.\nWhen: Ask the audience to guess s at Predict, then press → once per theory; next is who calls Z3.",
        ...stepped(st),
      };
    },
  });
})();
