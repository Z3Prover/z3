# Cracktro data-slide refresh plans (nseq-progress deck)

Load when adding, changing or refreshing a slide that shows measured data. Load only the plan for the slide you are
refreshing; find the slide id in `slides.md` and edit `deck/<id>.js` with its section in `slides/<id>.md`.

- Convention: the installed skill's `data-refresh.md` (plan format and sections, `## Story` last) and the layout in
  `.github/cracktro.md`. Plans live in `refresh/<slug>.md` beside `slides.md`; the slug is the kebab-case slide
  heading. A heading change renames the plan: update this table in the same commit.
- Every measured value names its pin (a Z3Prover/z3 commit and a source build), its inputs (public formulas, public
  benchmark families or the pinned source itself) and its snapshot date; the slide shows them in its `MEASURED` strip
  and Show evidence.
- Publication follows the layout's Public-content policy (aggregate counts, times, audit and proof statistics are
  approved), so plans need no per-slide exception bullets. Never name files from private benchmark collections.
- Illustrative slides (no measured values) have no plan. Show evidence excerpts are not measured data: check and
  re-pin them with the installed skill's `refresh/evidence.md` (`refresh/evidence.mjs check`).

Paths below are relative to the folder holding the layout's `slides` file (`doc/nseq-progress/deck`).

| Slide | Refresh skill |
|---|---|
| nseq: Z3's sequence solver | `refresh/nseq-z3s-sequence-solver.md` |
| One cut reaches seven of twelve facets; arithmetic gets only its length | `refresh/one-cut-reaches-seven-of-twelve-facets-arithmetic-gets-only-its-length.md` |
| One derivative per letter: ∅ refutes, a variable halts the scan | `refresh/one-derivative-per-letter-refutes-a-variable-halts-the-scan.md` |
| Each proof step yields one obligation: an audit found none invalid, and Lean's walk proof assumes each holds | `refresh/each-proof-step-yields-one-obligation-an-audit-found-none-invalid-and-leans-walk-proof-assumes-each-holds.md` |
