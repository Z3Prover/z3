// Bugs: a weekly Clang Static Analyzer build, shown as the commands the agent runs.
window.CracktroDeck.slide({
  id: "csa-analysis",
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h("section", { class: "slide ct bugs" },
      head("csa-analysis", ["The agent ", em("runs the analyzer")], "Weekly, up to three hours: build Z3 under scan-build and write up the findings."),
      h("div", { class: "ct-cols wide" },
        h("pre", { class: "ct-code", innerHTML: "<i># configure under the analyzer</i>\n<b>scan-build</b> cmake -G Ninja -S . -B build \\\n  -DCMAKE_BUILD_TYPE=Debug\n\n<i># build, keep the HTML report</i>\n<b>scan-build</b> -o /tmp/csa-report \\\n  --html-title \"Z3 CSA Report\" ..." }),
        h("div", { class: "ct-body" },
          at(1, card("Fallback", "No scan-build?", h("p", {}, "Try clang --analyze through CMake flags, or report what is missing."))),
          at(2, card("Output · discussion", "Findings by checker", h("p", {}, "With the exact command to reproduce locally."))))
      )
    );
    const st = steps(el, 2);
    return {
      id: "csa-analysis", group: "bugs", el,
      notes: "What: csa-analysis runs weekly with a 180-minute timeout. The agent wraps CMake configure and build in scan-build, parses the HTML report, and posts a discussion of findings including the command to reproduce them.\nWhy: Static analysis of a large C++ codebase is slow and noisy; an agent can run it unattended and summarise.\nWhen: Press → for the fallback and the output.",
      ...stepped(st),
    };
  },
});
