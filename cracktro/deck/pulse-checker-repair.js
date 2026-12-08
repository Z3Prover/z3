// Proof: a repair loop driven by Pulse CI runs; PARTIAL is debt, not a pass.
window.CracktroDeck.slide({
  id: "pulse-checker-repair",
  css: `
    .z3-loop { width: 100%; height: auto; }
    .z3-loop .n { fill: #151b23; stroke: var(--ac); stroke-width: 3; }
    .z3-loop .t { fill: #f0f6fc; font: 500 30px var(--sans); text-anchor: middle; }
    .z3-loop .s { fill: #9198a1; font: 500 22px var(--mono); text-anchor: middle; }
    .z3-loop .a { fill: none; stroke: var(--ac); stroke-width: 4; stroke-dasharray: 12 10; animation: z3dash 1.4s linear infinite; }
    @keyframes z3dash { to { stroke-dashoffset: -44; } }
    .z3-badges { display: flex; gap: 18px; justify-content: center; }
    .z3-badges span { padding: 10px 22px; border-radius: 999px; font: 600 24px var(--mono); border: 2px solid; }
  `,
  build: ({ h, head, em, at, steps, stepped }) => {
    const N = [[340, 190, "Pulse CI run", "regressions, builds"], [840, 70, "Agent", "reads run evidence"], [1340, 190, "Issue", "artifact-backed fix"], [840, 330, "Checker", "next run re-tests"]];
    let g = `<defs><marker id="plA" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0 0L10 5L0 10z" fill="currentColor"/></marker></defs>`;
    g += `<path class="a" d="M470 150 Q640 70 700 70 M980 70 Q1180 70 1240 150 M1240 240 Q1180 330 980 330 M700 330 Q500 330 470 240" marker-end="url(#plA)"/>`;
    N.forEach(([x, y, t, s], i) => g += `<g data-step="${i}"><rect class="n" x="${x - 140}" y="${y - 55}" width="280" height="110" rx="18"/><text class="t" x="${x}" y="${y - 5}">${t}</text><text class="s" x="${x}" y="${y + 30}">${s}</text></g>`);
    const el = h("section", { class: "slide ct proof" },
      head("pulse-checker-repair", ["A loop that ", em("refuses half-proofs")], "Pulse CI evidence in, sound F* checker fixes out."),
      h("svg", { class: "z3-loop", viewBox: "0 0 1680 400", role: "img", "aria-label": "Loop: Pulse CI run, agent reads evidence, files an artifact-backed issue, checker is re-tested on the next run.", innerHTML: g }),
      at(4, h("div", { class: "z3-badges" }, h("span", { style: { color: "#56d364" } }, "ACCEPT · obligation-free"), h("span", { style: { color: "#e3b341" } }, "PARTIAL · coverage debt")))
    );
    const st = steps(el, 4);
    return {
      id: "pulse-checker-repair", group: "proof", el,
      notes: "What: pulse-checker-repair starts on workflow_run after the Pulse regression workflow, or after a failed native-checker build or full verification. The agent (timeout 180 minutes) develops sound F* checker improvements and files artifact-backed issues. Its prompt is strict: only ACCEPT means obligation-free; PARTIAL is coverage debt and must never be relabelled.\nWhy: In proof work, a confident partial answer is worse than none; the loop is built to say so.\nWhen: Press → around the loop, then once more for the two verdicts.",
      ...stepped(st),
    };
  },
});
