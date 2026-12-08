// Finale: who checks Z3? Agents propose, maintainers decide.
window.CracktroDeck.slide({
  id: "finale",
  css: `
    .z3-fin { display: grid; place-items: center; text-align: center; gap: 34px; height: 100%; }
    .z3-fin h1 { margin: 0; font: 700 104px/1.05 var(--sans); color: #f0f6fc; }
    .z3-fin h1 em { font-style: normal; color: var(--ac); }
    .z3-fin p { margin: 0; font-size: 32px; color: #c9d1d9; }
    .z3-fin .ks { display: flex; gap: 18px; justify-content: center; flex-wrap: wrap; }
    .z3-fin .ks span { padding: 10px 22px; border-radius: 999px; border: 1px solid #30363d; font: 500 24px var(--mono); color: #c9d1d9; }
    .z3-fin a { color: var(--ac); font: 500 30px var(--mono); }
  `,
  build: ({ h, em }) => ({
    id: "finale", group: "finale",
    notes: "What: The recap. Who checks the checker? A solver is checked by agents that simplify, hunt bugs, write proofs and keep the community informed; each one only proposes, and maintainers decide.\nWhy: The one line to remember: read-only agents, safe outputs, a human merge.\nWhen: End here; leave the repo link up for questions.",
    el: h("section", { class: "slide ct finale" },
      h("div", { class: "z3-fin" },
        h("h1", {}, "Who checks Z3?", h("br"), em("Agents propose."), " Maintainers decide."),
        h("div", { class: "ks" }, ["simplify", "hunt bugs", "check proofs", "inform the community"].map(t => h("span", {}, t))),
        h("p", {}, "Read-only agents · safe outputs · a human at every merge"),
        h("a", { href: "https://github.com/Z3Prover/z3/tree/master/.github/workflows", target: "_blank", rel: "noopener" }, "github.com/Z3Prover/z3 · .github/workflows")))
  }),
});
