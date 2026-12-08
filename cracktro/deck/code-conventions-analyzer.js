// Quality: the conventions analyzer keeps a checklist and leaves two kinds of output.
window.CracktroDeck.slide({
  id: "code-conventions-analyzer",
  css: `
    .z3-split { display: grid; grid-template-columns: 1fr 1fr; gap: 32px; }
    .z3-check { display: grid; gap: 12px; margin: 0; padding: 0; list-style: none; }
    .z3-check li { display: flex; gap: 14px; align-items: baseline; font-size: 27px; color: #c9d1d9; }
    .z3-check li::before { content: "▸"; color: var(--ac); }
  `,
  build: ({ h, head, em, card }) => ({
    id: "code-conventions-analyzer", group: "quality",
    notes: "What: code-conventions-analyzer runs daily. Its prompt lists what to check: naming, .clang-format formatting, include patterns, error handling and modern C++ (C++20) opportunities. Its primary output is an issue proposing one std::initializer_list refactoring; everything else goes into a discussion report.\nWhy: Splitting outputs keeps the issue tracker actionable (one concrete change) while the broader findings stay in a discussion people can skim.\nWhen: Read the checklist on the left, the two outputs on the right.",
    el: h("section", { class: "slide ct quality" },
      head("code-conventions-analyzer", ["One concrete issue, ", em("one long report")], "Daily, with a checklist written in the prompt."),
      h("div", { class: "z3-split" },
        card("The checklist", null, h("ul", { class: "z3-check" }, ["Naming: snake_case, m_ members", ".clang-format: 4 spaces, 120 columns", "Include order and guards", "Exceptions versus return codes", "C++20: auto, ranges, nullptr, override"].map(t => h("li", {}, t)))),
        h("div", { class: "ct-body" },
          card("Primary · issue", "Refactor to std::initializer_list", h("p", {}, "One refactoring, with benefits, changes and testing sections.")),
          card("Secondary · discussion", "Code Conventions Analysis Report", h("p", {}, "Everything else, grouped by area, for maintainers to skim.")))
      )
    ),
  }),
});
