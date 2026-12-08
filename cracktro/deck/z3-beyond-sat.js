// Product: beyond yes/no, Z3 optimises and lets users compose tactics.
window.CracktroDeck.slide({
  id: "z3-beyond-sat",
  build: ({ h, head, em, card }) => ({
    id: "z3-beyond-sat", group: "product",
    notes: "What: Two capabilities beyond a sat/unsat answer: the optimisation engine (minimize, maximize, soft constraints) and tactics, composable strategies such as simplify then solve-eqs then smt. The Python snippets use the standard z3 package API.\nWhy: Optimisation and tactics are how teams turn Z3 into schedulers, planners and custom decision procedures, so they matter to the agents later: one workflow migrates tactics to the newer simplifier layer.\nWhen: The last product slide; next, the repository and its agents.",
    el: h("section", { class: "slide ct product" },
      head("Beyond yes or no", ["Find the ", em("best"), " answer, your way"], "Optimise an objective, or compose tactics into a custom strategy."),
      h("div", { class: "ct-cols" },
        card("Optimize", "Best answer, not just any", h("pre", { class: "ct-code" }, "o = Optimize()\no.add(x + y <= 10, x >= 0, y >= 0)\no.maximize(3 * x + 2 * y)\no.check()   # sat\no.model()   # [x = 10, y = 0]")),
        card("Tactics", "Your own strategy", h("pre", { class: "ct-code" }, "t = Then('simplify',\n         'solve-eqs',\n         'smt')\nt(goal)"))
      )
    ),
  }),
});
