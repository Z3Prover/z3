# Assurance for the arena in z3

Draft, 2026-12-09.

The checks a z3 implementation of the arena needs, why we think so, and how to
build them. The why comes from the bugs we hit building the arena in sea-mlir.
The design is in sea-mlir `docs/design/Arena.md`, `ArenaFormat.md` and `SolveEqs.md`.

## 1. Why: what went wrong in sea-mlir, and what caught it

We went through about 66 bugs in the sea-mlir arena and its checkers and recorded
the check that found each one first.

| first catcher | bugs |
|---|---|
| code review, including attack logs and reproducers | ~27 |
| corpus differentials: re-run on own output, comparison with the old rewriter | ~11 |
| profiling and counters | ~8 |
| the Python checker rejecting a log | ~6 |
| check mode (recompute a cached value from scratch and compare) | ~5 |
| benchmark runs (timeout, fire limit) | ~5 |
| unit tests and fuzzing | ~5 |
| crashes and assertions | ~4 |
| the Lean checker rejecting an unsound step | 0 |

| class | bugs |
|---|---|
| stale cache, stale id, speculation rollback | 10 |
| engine performance blowup (quadratic walks, memory) | 10 |
| missed wake: output not a fixpoint | 8 |
| fanout and refcount accounting | 5 |
| checker rejects a sound log | 5 |
| checker accepts a bad log | 4 |
| termination, cycling until the fire limit | 4 |
| front end and converters | 4 |

What this says:

1. **A trace checker guards soundness, and most engine bugs were sound.** A stale
   cache usually makes a wrong decision, not a wrong rewrite: a missed rewrite, an
   output that is not a fixpoint, a cycle, a blowup. Every logged step is still
   true, so the certificate passes. Validating traces is necessary and catches the
   unsound tail (constants compared without sorts, orphan nodes in the log, wrong
   rule ids, converter errors). Bad caches need their own checks.
2. **Late catches had one shape.** A derived set, such as the probe cache or the
   set of definitions about to be dropped, was not updated by some mutation. Only a
   generator that builds the triggering structure (nested shared sums) found them;
   our corpus never did. One hazard was noted as latent five days before it fired.
3. **Certification gates do not see lost optimization.** A round cap far too low
   passed every gate. The Lean checker's SAT fallback decided 523 steps that a
   class procedure should have decided, and every verdict stayed correct.
4. **A differential test that shares a component cannot find that component's
   bugs.** A converter error (n-ary xnor) passed a 435-file comparison because both
   sides used the same converter.
5. **Small samples mislead.** A 15-job sample showed no regression against the old
   rewriter; the full corpus showed 283 of 1612 runs worse.
6. **Termination needs an argument, not a limit.** Before a potential function
   existed, only the fire limit stopped loops; later, two rules that disagreed
   with the cost model alternated until the limit.

## 2. What: the checks, and the failure each one guards

| check | guards against | in sea-mlir |
|---|---|---|
| A1 certificate log, checked by both checkers | unsound rewrites, wrong logs, converter errors on the output side | yes |
| A2 check-mode oracle per cache, index and derived set | stale caches, stale ids, missed invalidation | added cache by cache, after bugs |
| A3 `verify()` of the whole arena (fanout, refcounts, derived sets, potential) | accounting errors | partial, late |
| A4 fixpoint gate: re-run on own output fires nothing; whole-cone sweep after incremental phases | missed wakes, order dependence | yes, found 5 bugs |
| A5 termination measure checked for every committed step | cycling | yes, after review |
| A6 rollback mutants: one mutant per restore site of a speculation | incomplete rollback | yes |
| A7 model validation: original assertions true in the reconstructed model | wrong eliminations, wrong model trail | no |
| A8 independent oracles: exporter checked against the checker's evaluator | shared-component blind spots | no |
| A9 quality counters as gates (capped rounds, negative-gain rules, pending drops, fallback steps, CNF size) | lost optimization | counters yes, gates partly |
| A10 sanitizers (ASan, UBSan) | memory errors | never run |
| A11 scaling tests with time and memory bounds | quadratic walks, memory blowup | no; found by profiling |
| A12 differential against the sea-mlir arena on the same input and rules | policy and scheduler divergence | new |
| A13 targeted generators (sec. 4) | bugs the corpus never triggers | one fuzz group, late |

The rule for the z3 implementation: each cache, index or derived set ships with
its A2 oracle in the same commit, and each mechanism ships with a generator that
reaches it (A13). In sea-mlir both came after the first bug.

## 3. How: the harness, and when each check becomes a gate

The harness comes before any rewriting:
- an exporter from z3 ASTs to our term files, and an identity pass whose log has
  only d and q steps;
- a runner over the workload tiers that runs the pass, both checkers, the fixpoint
  re-run, model validation and the counters, and fails on any of them.

The certificate log follows ArenaFormat.md, so `utils/arena-check.py` and
`sea-arena-vcheck --arena` read it unchanged. The Lean direct path enforces the
log contract (every equality the log relies on is logged before use), so meeting
it is part of the gate. The pass records eliminations in z3's model trail with the
same (variable, term) pairs as the log's subst and w steps, so A1 and A7 check the
same eliminations from two sides.

Gates as the implementation grows:

| step | gates |
|---|---|
| harness + identity pass | A1 on the gate tier; A8 on random terms |
| core and size phase, small rule set | A1 (no fallback steps), A2, A3, A4, A5, A6, A10, A13 families 1-4 and 6 |
| DAG policy (cost, speculation, lookahead) | the above, A11, A12 |
| phases (root elimination, solve-eqs, lin-eqs, drop-def) | the above, A7 on every sat answer, A13 families 5 and 8 |
| in the qfbv pipeline | the above, A9 against stock qfbv on the full tier |

Check mode stays in the build as a flag, not a separate build, so the full tier
can run with it.

## 4. Workload

Tiers:
- Smoke (seconds, every commit): unit tests, 200 seeds per generator family, the
  examples of Arena.md, sanitizers.
- Gate (minutes): about 300 pure-BV queries from our verifier, a few hundred small
  verifier queries, a 435-file QF_BV sample (10 per family).
- Full (hours): about 1600 verifier runs, SMT-LIB QF_BV, stress queries that need
  hundreds of rounds or are tens of MB, all with check mode on.

What our corpora do not reach: arrays; producers other than our verifier, apart
from the SMT-LIB sample; solve-eqs candidates with arithmetic sides; nested shared
sums; very large logs; many rejected speculations.

Generator families, one per mechanism that broke. Each has a size knob and a seed;
failures are minimized with z3's `expr_delta`.
1. Nested shared sums and products with controlled fanout (the dying view, groups, cycles between rules).
2. Losing candidates: many sites whose best rewrite is rejected (rows given back, waits, ties).
3. Guard chains of ites over numerals (rounds of root elimination, comparisons with numerals).
4. Wide nodes: `and`, `or`, `bvadd` with 10^3 to 10^5 arguments.
5. Definition forests: x = t, T = c, chains of definitions, solved terms shared between definitions.
6. Width edge cases: widths 1, 63-65 and 128, zero-width extract and extend,
   shifts by the width or more, division and remainder by zero.
7. Front-end shapes: n-ary xor and xnor, distinct, bvcomp, rotates, repeat, deep lets.
8. Real queries with subterms replaced by generator output.

Each run records checker verdicts and fallback steps, fixpoint firings, check-mode
stops, quality counters, rewrite time and memory, and CNF size. Solve time is
measured only on the full tier, with z3 under rlimit and several seeds: single
SAT timings moved by search-order luck more than by our changes.
