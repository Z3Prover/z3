// Proof: nested boundaries around the NFV reviewer, from the read-only context session inward.
window.CracktroDeck.slide({
  id: "nfv-pr-review",
  css: `
    .z3-nest { display: grid; place-items: stretch; }
    .z3-nest > div { padding: 22px 28px 26px; border-radius: 22px; border: 2px solid color-mix(in srgb, var(--ac) 55%, transparent);
      background: color-mix(in srgb, var(--ac) 7%, transparent); display: grid; gap: 14px; }
    .z3-nest .lb { font: 600 20px var(--mono); letter-spacing: .08em; color: var(--ac); }
    .z3-nest p { margin: 0; font-size: 24px; color: #c9d1d9; }
    .z3-core { display: flex; gap: 18px; }
    .z3-core span { padding: 12px 26px; border-radius: 12px; background: #0d1117; border: 1px solid #30363d; font: 500 26px var(--mono); color: #f0f6fc; }
  `,
  build: ({ h, head, em, at, steps, stepped }) => {
    const ring = (i, lb, p, inner) => at(i, h("div", {}, h("div", { class: "lb" }, lb), h("p", {}, p), inner));
    const el = h("section", { class: "slide ct proof" },
      head("nfv-pr-review", ["A prover ", em("inside a sandbox")], "Prototype: Dafny or Lean on the PR, posted as one comment."),
      h("div", { class: "z3-nest", role: "img", "aria-label": "Nested boundaries: read-only context session, then the agent sandbox, then pinned Dafny or Lean." },
        ring(0, "NFV-SOURCE-CONTEXT · WORKFLOW_CALL", "A read-only session gathers repository context first, with its own threat detection.",
          ring(1, "AGENT SANDBOX · SANDBOX_DRIVER.PY", "Copilot SDK driver, up to 500 turns and 360 minutes; tool installs mounted read-only.",
            ring(2, "PINNED PROVERS", "Never a Dafny fallback for Lean, and the reverse.", h("div", { class: "z3-core" }, h("span", {}, "Dafny"), h("span", {}, "Lean 4.19.0"))))))
    );
    const st = steps(el, 2);
    return {
      id: "nfv-pr-review", group: "proof", el,
      notes: "What: nfv-pr-review is a prototype. It first calls nfv-source-context, a read-only workflow_call session with threat detection. The agent then runs through nfv-plugin/workflow/sandbox_driver.py (max-turns 500, timeout 360 minutes) with pinned Dafny or Lean 4.19.0, and the result goes out as an add-comment safe output.\nWhy: Running provers on untrusted PR content needs layered boundaries; each ring removes one kind of risk.\nWhen: Press → to open each ring.",
      ...stepped(st),
    };
  },
});
