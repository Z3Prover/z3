// Quality: tactics versus simplifiers, and the modern wrapper the agent proposes.
window.CracktroDeck.slide({
  id: "tactic-to-simplifier",
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h("section", { class: "slide ct quality" },
      head("tactic-to-simplifier", ["Old layer, new layer, ", em("one weekly diff")], "Z3 has two ways to transform formulas; the agent finds tactics that could move to the newer one."),
      h("div", { class: "ct-cols" },
        card("Tactic", "Works on whole goals", h("p", {}, "Base class in src/tactic/tactic.h, registered with ADD_TACTIC.")),
        card("Simplifier", "Works on one expression", h("p", {}, "dependent_expr_simplifier in src/ast/simplifiers, registered with ADD_SIMPLIFIER."))
      ),
      at(1, h("pre", { class: "ct-code", innerHTML: "<i>// the pattern the agent proposes (src/tactic/core/propagate_values2_tactic.h)</i>\nreturn alloc(<b>dependent_expr_state_tactic</b>, m, p,\n    [](auto&amp; m, auto&amp; p, auto &amp;s) { return alloc(propagate_values, m, p, s); });" }))
    );
    const st = steps(el, 1);
    return {
      id: "tactic-to-simplifier", group: "quality", el,
      notes: "What: Weekly, the agent lists every ADD_TACTIC and ADD_SIMPLIFIER registration, finds tactics without a simplifier counterpart, and files an issue with the proposed wrapper, modelled on propagate_values2.\nWhy: A migration nobody schedules can be scheduled by an agent: one issue at a time, each with the code a maintainer would write.\nWhen: Compare the two layers, then press → for the wrapper pattern.",
      ...stepped(st),
    };
  },
});
