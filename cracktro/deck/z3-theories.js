// Product: the theories Z3 reasons about, each backed by a solver directory in src/.
window.CracktroDeck.slide({
  id: "z3-theories",
  css: `
    .z3-th { display: grid; gap: 10px; padding: 24px 26px; border-radius: 18px; background: #151b23e0; border: 1px solid #30363d; }
    .z3-th b { font: 700 32px/1.2 var(--display); color: #f0f6fc; }
    .z3-th code { font-size: 21px; color: var(--ac); }
    .z3-th span { font-size: 23px; color: #9198a1; }
  `,
  build: ({ h, head, em }) => {
    const T = [
      ["Arithmetic", "(+ x (* 2 y))", "integers, reals, non-linear"],
      ["Bit-vectors", "(bvadd a #x0f)", "machine words, overflow"],
      ["Arrays", "(select m k)", "memory, maps"],
      ["Strings & sequences", "(str.++ s t)", "inputs, regexes"],
      ["Datatypes", "(cons h tl)", "lists, trees, records"],
      ["Floating point", "(fp.add rne a b)", "IEEE 754"],
      ["Quantifiers", "(forall ((i Int)) …)", "axioms, invariants"],
      ["Uninterpreted functions", "(f (f x))", "abstraction"],
    ];
    return {
      id: "z3-theories", group: "product",
      notes: "What: The theories a Z3 formula can mix: arithmetic, bit-vectors, arrays, strings and sequences, algebraic datatypes, IEEE floating point, quantifiers and uninterpreted functions. Each has its own decision procedure under src/ (smt, sat, nlsat, ast and friends).\nWhy: Mixing theories in one query is what makes Z3 useful for program verification: a single path condition touches integers, memory and strings at once.\nWhen: One look, then move on to who calls Z3.",
      el: h("section", { class: "slide ct product" },
        head("Theories", ["One query can mix ", em("many kinds of math")], "Z3 combines decision procedures, so a single formula can talk about numbers, memory and text together."),
        h("div", { class: "ct-grid4" }, T.map(([n, c, s]) => h("div", { class: "z3-th" }, h("b", {}, n), h("code", {}, c), h("span", {}, s))))
      ),
    };
  },
});
