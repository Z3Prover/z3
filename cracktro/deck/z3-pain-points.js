// Intro: the recurring work that does not need a human first.
window.CracktroDeck.slide({
  id: "z3-pain-points",
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h("section", { class: "slide ct agents" },
      head("The chores", ["Soundness work ", em("never runs out")], "Recurring jobs that need judgement, but not a maintainer's first hour."),
      h("div", { class: "ct-grid3" },
        at(0, card("Read", "Logs nobody opens", h("p", {}, "Sanitizer runs, static analyzer reports and nightly benchmark stats pile up faster than anyone reads them."))),
        at(1, card("Align", "Code that drifts", h("p", {}, "Conventions, nine language bindings and two abstraction layers slowly drift apart."))),
        at(2, card("Prove", "Changes that need evidence", h("p", {}, "A pull request to a prover deserves more than a green build: it deserves formal evidence.")))
      )
    );
    const st = steps(el, 2);
    return {
      id: "z3-pain-points", group: "agents", el,
      notes: "What: Three kinds of recurring work: reading output nobody opens (sanitizers, the Clang Static Analyzer, benchmark statistics), keeping drift in check (conventions, bindings, tactics versus simplifiers) and bringing formal evidence to pull requests.\nWhy: Each one maps to a band later in the talk, so this slide is the agenda in disguise.\nWhen: Press → twice to add the cards, then see the full inventory.",
      ...stepped(st),
    };
  },
});
