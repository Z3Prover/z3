// Community: one pass over the backlog fans out into one discussion and many short comments.
window.CracktroDeck.slide({
  id: "issue-backlog-processor",
  css: `
    .z3-fan { display: grid; grid-template-columns: 1fr 1.3fr; gap: 40px; align-items: center; }
    .z3-big { font: 700 150px/1 var(--sans); color: var(--ac); }
    .z3-big small { display: block; font: 500 28px/1.3 var(--sans); color: #c9d1d9; margin-top: 12px; }
    .z3-rule { margin-top: 26px; padding: 20px 26px; border-left: 6px solid var(--ac); background: #151b23cc; font-size: 26px; color: #f0f6fc; border-radius: 0 14px 14px 0; }
  `,
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h("section", { class: "slide ct community" },
      head("issue-backlog-processor", ["Read the backlog, ", em("answer in place")], "Every two days: one summary for maintainers, short comments where they help."),
      h("div", { class: "z3-fan" },
        h("div", {}, h("div", { class: "z3-big" }, "≤ 20", h("small", {}, "comments per run, on the issues where a note helps"))),
        h("div", { class: "ct-body" },
          card("Output · discussion", "[Issue Backlog] findings", h("p", {}, "Duplicates, stale reports and likely fixes, in one place.")),
          at(1, h("div", { class: "z3-rule" }, "\u201cYou MUST call either create-discussion or noop before finishing.\u201d"))))
    );
    const st = steps(el, 1);
    return {
      id: "issue-backlog-processor", group: "community", el,
      notes: "What: Every two days the agent reads open issues, posts one [Issue Backlog] discussion and may add up to 20 comments (add-comment max: 20). Its prompt insists it always ends with create-discussion or noop, so every run leaves a trace.\nWhy: Backlog triage is the most human-facing agent: caps keep it from flooding contributors' inboxes.\nWhen: Press → for the rule quoted from the prompt.",
      ...stepped(st),
    };
  },
});
