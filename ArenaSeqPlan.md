# Sequence proof-checker gap plan

The measured starting point is 359 whole-matrix ACCEPTs, including 14
sequence/regex rows (eleven added by Seq-5). Producer certification is a separate
track (66 Seq/regex schemas); a producer tick does not discharge a checker leaf.

## Executable milestones

| Milestone | Target new ACCEPT rows | Implementation and proof foundation | Status |
|---|---:|---|---|
| Seq-6: regex Boolean algebra | At least 10 | Extend canonical typed AST transport and `Z3.Regex.RewriteDispatch` for union, intersection, complement, difference and XOR. Prove language equivalence from primitive meanings, including malformed-declaration and wrong-target controls. | Complete: 19 new ACCEPT rows |
| Seq-7: sequence construction and boundaries | At least 10 | Add independent typed sequence checking for empty/unary concatenation, empty/negative/full-window/unit extraction and empty/negative/unit access. Reuse list semantics and established boundary lemmas; do not constrain out-of-bounds element access. Target r0584-r0585, r0607-r0608, r0613-r0615, r0638-r0641 and r0644-r0645. | Planned |

For each milestone, count newly ACCEPTed matrix rows against the preceding
published measurement, not test instances, operand orientations or producer
schemas. Verify the complete local proof closure and affected checker clients,
build the native exporter with the available core budget, then run a complete
matching native/Pulse campaign. Require at least ten new ACCEPT rows and no
coverage regressions. Update `ArenaCertified.md`, its dated history and all
SVG/GIF/HTML visualizations before committing and pushing. Preserve external
checker results and historical rounds. Trigger and check the bench publisher
after every successful arena push.

### Seq-6 evidence

The first full native/Pulse campaign independently ACCEPTed nineteen new regex
rows: r0851-r0856, r0858, r0868-r0871, r0874-r0875, r0877 and r0879-r0883.
There were no lost ACCEPTs. Whole-matrix coverage increased 359 -> 387; the
other nine gains (r0205-r0213) are previously landed arithmetic work.
All 451 compiled controls passed, including 50 new Boolean-regex positives
and eight negatives. The complete 18-source semantic closure and 231-source
production checker closure passed strict verification. The artifact suite
passed 1,618 tests with four unsupported-input skips. The matching integrated
replay retains the concurrent array-producer milestone and all historical rounds.
Sequence/regex coverage increases 14 -> 33 of 418 matrix rows.

## Remaining dependency-ordered backlog

| Gap | Required semantic work before acceptance |
|---|---|
| Length and in-bounds element access | Typed integer/element projections, literal and concat length normalization, explicit bounds; keep `nth_u` uninterpreted. |
| Contains, prefix, suffix and membership | Typed Boolean results, equality reflection and singleton-language membership; distinguish String from arbitrary element sorts. |
| General n-ary normalization and literal folding | Certified flattening/folding, String code-point transport, associativity and ordering evidence. |
| Nested slicing, compact powers and concat traversal | Length arithmetic, clipping, exact/minimum/maximum bounds and overflow-free host-side indices. |
| Regex loops, ranges and reverse | Repetition bounds, alphabet/code-point limits and congruence with complete language semantics. |
| Nullability, derivatives, inclusion and ground matching | Certified recursive algorithms and termination/budget evidence, not assumed analysis answers. |
| Replacement, conversion, map and folds | Typed higher-order/array semantics and all empty-pattern/boundary conventions. |
| Contextual rewriting | Explicit checked premises and context dependencies, then discrimination-tree indexing; never certify an ambient-context assumption as an unconditional rewrite. |

These are not counted as complete or ACCEPTed merely by appearing in the plan.
