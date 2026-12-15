// Title: Z3, and the thesis of the talk.
window.CracktroDeck.slide({
  id: "title",
  css: `
    .ct-title-slogan { max-width: 1500px; margin: 0; color: #e6edf3; font: 500 44px/1.3 var(--sans); text-wrap: balance; }
    .ct-title-repo { display: inline-flex; align-items: center; gap: 16px; margin-top: 28px; padding: 14px 28px 14px 20px; border: 1px solid #3d444d; border-radius: 999px; background: #0d1117e8; color: #f0f6fc; font: 600 32px/1 var(--mono); text-decoration: none; transition: border-color .16s ease, background .16s ease, transform .16s ease; }
    .ct-title-repo svg { width: 48px; height: 48px; fill: currentColor; flex: none; }
    .ct-title-repo:hover { border-color: #5fed83; background: #21262d; transform: translateY(-2px); }
    .ct-title-repo:focus-visible { outline: 3px solid #8cf2a6; outline-offset: 3px; }
    @media (prefers-reduced-motion: reduce) { .ct-title-repo { transition: none; } .ct-title-repo:hover { transform: none; } }
  `,
  build: ({ h, letters, resetIndex }) => {
    resetIndex();
    const mona = window.CracktroDeck.s("svg", { viewBox: "0 0 24 24", "aria-hidden": "true", focusable: "false" },
      window.CracktroDeck.aw.icons.github.map(d => window.CracktroDeck.s("path", { d })));
    const repo = h(
      "a",
      { class: "ct-title-repo", href: "https://github.com/Z3Prover/z3", target: "_blank", rel: "noopener noreferrer", "aria-label": "Z3Prover/z3 on GitHub" },
      mona,
      "Z3Prover/z3"
    );
    return {
      id: "title",
      group: "title",
      notes:
        "What: Z3 is Microsoft Research's SMT solver; this talk covers the solver first, then the 18 agentic workflows that run beside it in the repository.\nWhy: The workflows only make sense once you know what they protect: a prover people trust with their correctness arguments.\nWhen: Open here; press → for the product band, or G for the map.",
      el: h(
        "section",
        { class: "slide ct ct-title home" },
        h("div", { class: "kicker" }, "THE Z3 THEOREM PROVER"),
        h("h1", {}, letters("Z3", "l-grad")),
        h("p", { class: "ct-title-slogan" }, "A solver people trust with their proofs, and the agents that help keep it worth that trust."),
        repo
      ),
    };
  },
});
