// Bugs: monthly, look outside the official SMT-LIB set for new test inputs.
window.CracktroDeck.slide({
  id: "smtlib-benchmark-finder",
  build: ({ h, head, em, card }) => ({
    id: "smtlib-benchmark-finder", group: "bugs",
    notes: "What: On the 1st of each month at 08:00 UTC the agent searches for community SMT-LIB benchmark collections that are not in the official set on smtlib.org and Zenodo, remembers what it already reported using cache memory, and posts a discussion.\nWhy: New benchmarks find new bugs; this agent looks for inputs instead of looking at code.\nWhen: Use it to close the band: bugs are found by better tests as well as better tools.",
    el: h("section", { class: "slide ct bugs" },
      head("smtlib-benchmark-finder", ["Find ", em("new inputs"), ", not new code"], "Monthly: look beyond the official SMT-LIB benchmarks."),
      h("div", { class: "ct-grid3" },
        card("Known", "Official SMT-LIB", h("p", {}, "smtlib.org and its Zenodo releases: the baseline to skip.")),
        card("Searched", "Community repos", h("p", {}, "Collections people publish elsewhere, not yet in the official set.")),
        card("Output · discussion", "What's new this month", h("p", {}, "Cache memory stops it reporting the same collection twice.")))
    ),
  }),
});
