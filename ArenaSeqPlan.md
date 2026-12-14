# Sequence proof-checker gap plan

The measured starting point is 359 whole-matrix ACCEPTs, including eleven
sequence/regex rows. Producer certification is a separate track (66 Seq/regex
schemas); a producer tick does not discharge a checker leaf.

## Executable milestones

| Milestone | Target new ACCEPT rows | Implementation and proof foundation | Status |
|---|---:|---|---|
| Seq-6: regex Boolean algebra | At least 10 | Extend canonical typed AST transport and `Z3.Regex.RewriteDispatch` for union, intersection, complement, difference and XOR. Prove language equivalence from primitive meanings, including malformed-declaration and wrong-target controls. Target r0851-r0858 and r0868-r0883 where applicable. | In progress |
| Seq-7: sequence construction and boundaries | At least 10 | Add independent typed sequence checking for empty/unary concatenation, empty/negative/full-window/unit extraction and empty/negative/unit access. Reuse list semantics and established boundary lemmas; do not constrain out-of-bounds element access. Target r0584-r0585, r0607-r0608, r0614-r0615 and r0638-r0641. | Planned |

For each milestone, count newly ACCEPTed matrix rows against the preceding
published measurement, not test instances, operand orientations or producer
schemas. Verify the complete local proof closure and affected checker clients,
build the native exporter with the available core budget, then run a complete
matching native/Pulse campaign. Require at least ten new ACCEPT rows and no
coverage regressions. Update `ArenaCertified.md`, its dated history and all
SVG/GIF/HTML visualizations before committing and pushing. Preserve external
checker results and historical rounds. Trigger and check the bench publisher
after every successful arena push.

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
