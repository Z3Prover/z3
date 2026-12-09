// Product: a formula goes in, an answer and a model come out.
window.CracktroDeck.slide({
  id: "z3-sat-or-unsat",
  css: `
    .z3-solve { display: grid; grid-template-columns: 1.1fr 120px 1fr; gap: 28px; align-items: center; }
    .z3-arrow { font: 700 80px/1 var(--display); color: var(--ac); text-align: center; }
    .z3-ans { margin-top: 14px; font: 800 120px/1.1 var(--display); color: var(--ac); letter-spacing: .02em; }
    .z3-model { margin-top: 18px; }
  `,
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h(
      "section",
      { class: "slide ct product" },
      head("What Z3 does", ["Ask a question in logic, ", em("get an answer and a witness")], "Z3 decides whether constraints can all hold at once (sat), cannot (unsat), and shows a model when they can."),
      h("div", { class: "ct-body" },
        h("div", { class: "z3-solve" },
          h("pre", { class: "ct-code" }, "(declare-const x Int)\n(declare-const y Int)\n(assert (> x 2))\n(assert (< y 10))\n(assert (= (+ x (* 2 y)) 7))\n(check-sat)\n(get-model)"),
          at(1, h("div", { class: "z3-arrow", "aria-hidden": "true" }, "→")),
          at(1, card("Z3 answers", null, h("div", { class: "z3-ans" }, "sat"), at(2, h("pre", { class: "ct-code z3-model" }, "x = 7\ny = 0"))))
        )
      )
    );
    const st = steps(el, 2);
    return {
      id: "z3-sat-or-unsat", group: "product", el,
      notes: "What: An SMT-LIB query with two integers and three constraints; Z3 answers sat and returns a model (x = 7, y = 0) that satisfies all of them. Run it with `z3 -in`.\nWhy: Every Z3 user story, from verifiers to test generators, reduces to this exchange: constraints in, sat or unsat out, with a witness.\nWhen: Press → to show the answer, then the model; next comes what the constraints may talk about.",
      ...stepped(st),
    };
  },
});
