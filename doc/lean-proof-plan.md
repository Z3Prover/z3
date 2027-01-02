# Z3 native certificates and Lean verification

## Goal and boundary

The goal is unsat results from Z3 that an independent Lean checker accepts
without trusting the solver. Z3's proof format is a means to that end, not
something to preserve. The current low-level proof terms and clause logs are
prone to regressions, because every simplifier and solver path has to thread
proof evidence through by hand. The regression matrix below and the Lean checks
exist to expose those regressions, and the format is free to change wherever a
change makes the evidence more complete or easier to check. The exporter is a
thin adapter over whatever evidence Z3 emits, so a format change is a change to
the adapter, not to the Lean rules, which are tied to the meaning of each
inference rather than to its encoding. Missing native proof evidence and
checker correctness are separate obligations. Proof certification is opt-in,
so users who do not request proofs see no change while the integration is
developed.

## Current integration status (2026-10-02)

`lean/python/proof_certificate.py` saves a native Z3 proof as JSON.
`lean/python/proof_to_lean.py` translates that proof into Lean source and
checks it. `lean/python/proof_preprocessing.py` checks that simplification
steps preserve proof evidence connecting the result to the original assertions.
`scripts/check_lean.sh` invokes the Lean version specified in
`lean/lean-toolchain`. These tools currently support selected proofs over
Boolean variables and operators, not arbitrary SMT inputs.

The Python script `scripts/proofs/proof_matrix.py` in
[Z3Prover/z3test](https://github.com/Z3Prover/z3test/tree/master/scripts/proofs)
runs input files through Z3 with different proof-generation and checking
settings, then reports the results. Its automated tests and sample input files
also live in that repository. With `--lean`, the script uses
`lean/python/proof_certificate.py` to save a native Z3 proof and
`lean/python/proof_to_lean.py` to check it with Lean.

The `releaseClang` job in `.github/workflows/ci.yml` requires Lean to accept the
proof for every Boolean example, reported as `lean-verified`. It saves the
native JSON proof certificates and the checked Lean source files.
These Lean checks and the other tests share the `z3test/` checkout from its
default branch.
`proof_certificate.py` and `proof_to_lean.py` can also be used directly,
without `proof_matrix.py`.

### Input files checked now

The automated Lean checks use these six files in `z3test/regressions/proofs/lean/`:

- `unit_resolution.smt2`
- `boolean_branching.smt2`
- `boolean_def_axiom.smt2`
- `boolean_rewrite.smt2`
- `boolean_structural.smt2`
- `boolean_solve_eqs.smt2`

### Additional input files: future plan

**Planned only; these files are not included in the current automated Lean
checks.** Add the seven `.smt2` examples from
[jreeves3/SMT-Skeleton-Check/formulas](https://github.com/jreeves3/SMT-Skeleton-Check/tree/main/formulas):

| Logic | Input file |
| --- | --- |
| QF_UF | `simple-cong.smt2` |
| QF_UF | `QG-classification-qg5-gensys_icl634.smt2` |
| QF_LIA | `cut_lemmas-20-vars-cut_lemma_01_003.smt2` |
| QF_LRA | `LassoRanker-CooperatingT2-efegp.t2.c_Iteration1_Lasso_3-pieceTemplate.smt2` |
| QF_UFLIA | `wisas-xs_10_20.smt2` |
| UF | `20170428-Barrett-cdt-cade2015-nada-afp-abstract_completeness-x2015_09_10_16_59_39_090_1045351.smt_in.smt2` |
| UFLIA | `boogie-AdditiveMethods_AdditiveMethods..ctor.smt2` |

The LassoRanker QF_LRA example is now available as the optional, manual
certification benchmark described below; the other six examples remain
planned extensions. It is not run by PR CI or scheduled/nightly builds.

These examples require support beyond Boolean variables: equality and
uninterpreted functions, linear real or integer arithmetic, and, for UF and
UFLIA, quantifiers. Before enabling each file, check that Z3 can read it,
review cvc5-specific options such as `:simplification` without changing the
assertions, and add the proof translation needed for Lean to check it.
Keep these additional external test inputs in `Z3Prover/z3test`.

### Larger collections of input files: future plan

**Planned only; these collections are not included in the current automated
Lean checks.** Obtain additional `.smt2` inputs using the benchmark names in
the following CSV files in
[jreeves3/SMT-Skeleton-Check/data/ijcar26](https://github.com/jreeves3/SMT-Skeleton-Check/tree/main/data/ijcar26):

| Logic | CSV file containing benchmark names | Distinct names | Recorded as `unsat` |
| --- | --- | ---: | ---: |
| QF_UF | `QF_UF_cvc5-no-proof-rt.csv` | 7,503 | 4,356 |
| QF_LIA | `QF_LIA_cvc5-no-proof-rt.csv` | 13,306 | 3,545 |
| QF_LRA | `QF_LRA_cvc5-no-proof-rt.csv` | 1,753 | 696 |
| QF_UFLIA | `QF_UFLIA_cvc5-no-proof-rt.csv` | 190 | 190 |
| UF | `UF_cvc5-no-proof-rt.csv` | 2,857 | 702 |
| UFLIA | `UFLIA_cvc5-no-proof-rt.csv` | 2,849 | 1,518 |

The counts above describe the published CSV files inspected on 2026-10-02.
Their `Name` columns identify benchmarks, not ready-to-use file paths. The
repository provides only the seven example `.smt2` files listed above, not
the complete collections. Obtain the remaining inputs separately.
The recorded `unsat` results come from cvc5 runs; they are not Lean-checked
results.

Start with the entries recorded as `unsat`. Locate the original inputs,
record their source and expected result, and store the selected test inputs
and file lists in `Z3Prover/z3test`. Add them to automated Lean checking
gradually as `proof_certificate.py` and `proof_to_lean.py` support their
formulas and proof steps. Missing proof support must remain an explicit
failure, not an accepted proof.

The dated findings below describe earlier runs and retain their historical
file paths. The Boolean-negation and arithmetic-coefficient fixes have since
merged as Z3Prover/z3#10952, Z3Prover/z3#10954, and Z3Prover/z3#10955.

## Regression methodology

Proof checking in Z3 is currently disjointed, and the remaining work is larger
than a handful of PRs. Before extending Lean coverage further, establish one
regression methodology and suite that covers every proof-producing path:

- The `sat.smt=true` core has a modular self-checker (`euf_proof_checker` with
  theory plugins for arithmetic `farkas`/`bound`/`implied-eq`/`cut`,
  bit-vectors, quantifiers, Tseitin, and `distinct`). It falls back to calling
  the SMT solver for lemmas it does not handle; such a fallback is not a check.
- The legacy core (`sat.smt=false`) produces proof objects with
  `produce-proofs` and clause proofs with `smt.clause_proof` /
  `solver.proof.log`, checked by `solver.proof.check` and
  `solver.proof.check_rup`, optionally saved via `solver.proof.save` or
  `solver.proof.trim`. The clause-proof logging is not yet rock solid.
- `theory_lra` has ad hoc self-validation behind `smt.arith.validate`, and the
  SMT context validates cores behind `smt.core.validate`.

The suite is a matrix of benchmarks x parameters x checking method.

**Benchmarks.** QF_UF, QF_LIA, QF_LRA, QF_NIA, QF_AUFLIA from the SMT-LIB
release archives, plus the z3test regressions and the generated propositional
families from the scaling survey. Curate per logic a small canary set (seconds,
mixed sat/unsat) for PR CI and a larger set for nightly runs. Record the
expected result of every instance from a proof-free run.

**Parameters.**
1. `sat.smt=true` with clause-proof checking enabled (`solver.proof.check`,
   `solver.proof.check_rup`) and `solver.proof.log` written for external replay.
2. `sat.smt=false` with `produce-proofs=true` (legacy proof objects).
3. `sat.smt=false` with `smt.clause_proof=true` (legacy clause proofs).
4. Self-validation oracles: `smt.arith.validate=true`, `smt.core.validate=true`.
   These use the solver to check itself and only count as diagnostics.

**Checking method.** Self checker (the built-in checkers above) and external
checker (the C++ `proof_checker` for proof objects, DRAT tools for pure clause
trails, and Lean reconstruction for the fragments it supports).

**Recorded per cell.** Result agreement with the proof-free run, time, proof
size, checker verdict, number of self-checker fallbacks, and a failure class:
`verified`, `unverified-fallback`, `checker-rejected`, `no-proof`, `crash`,
`timeout`. A cell that passes only through fallback is never reported as
verified. Every `checker-rejected` and `crash` instance is minimized and added
as a regression test with its parameter cell.

**Coverage tracking.** For each logic and parameter cell, tabulate the proof
rules and theory-lemma kinds that occur and which checkers accept each kind.
This replaces guessing which rule to support next; the Boolean survey below is
the first instance of this method.

**Implemented infrastructure.** The runner is now
`Z3Prover/z3test/scripts/proofs/proof_matrix.py`. It takes a benchmark
list and emits one JSON record per cell, together with a summary table;
canary lists live in `Z3Prover/z3test/regressions/proofs/canaries/`. The runner must
exit nonzero on `checker-rejected` and `crash`, and must report fallbacks
separately from verified results.

### First matrix run (2026-09-25)

`examples/python/proof_matrix.py` implements the runner. A canary of 86
single-query benchmarks (z3test regressions plus small local SMT-LIB samples in
QF_UF, QF_LIA, QF_LRA/QF_RDL, QF_NIA, QF_AUFLIA/QF_ALIA) produced these
findings:

- **Crash (fixed in PR).** `sat.smt=true` with `solver.proof.log` segfaulted on
  13 array-logic instances that solve fine without logging (for example z3test
  `t168.smt2`). The array solver justified its unconditional axiom merges with
  a bare `sat::constraint_base` index, which `log_justifications` reinterpreted
  as a `th_explain`. The fix (branch `array-proof-log`) uses a `th_explain`
  with an `array` hint carrying the derived equality. A four-line reproducer
  is in the PR description and should become the first canary regression.
- **Checker rejection exposed by the fix.** With logging working on arrays,
  z3test `t8.smt2` (array `default`, `map`, and `array-ext`) replays with
  `tseitin` and `euf` steps whose derived units are not RUP-derivable
  (`unit (not (default s1)) is not rup`). This is a logging or checker defect
  in the array/euf interplay, not a solver result error.
- **Preprocessing is outside the clause log.** Every QF_UF unsat instance and
  some QF_LIA ones are closed by `solve-eqs` or value propagation before the
  core runs, so the clause log is empty and the run is classed `no-proof`. The
  `smt-clause-log-nopp` cell disables those simplifiers to measure the core
  alone. Preprocessing proofs exist only in the legacy proof objects.
- **Self-checker fallbacks in linear arithmetic.** On the QF_LIA canary the
  checker fell back to the SMT solver for 262 `smt` hints, 41 failed `rup`
  checks, and all 16 `bound` hints in one bignum instance; one `farkas` hint in
  QF_RDL was also rejected and recovered by fallback. `bound` and `farkas`
  misses are the coefficient defects described below; `smt` hints carry no
  checkable justification at all; `rup` misses mean the logged clause is not
  reverse-unit-propagation derivable from the logged state.
- **Nonlinear lemmas always fall back.** `nla` and `cut` hints were never
  accepted by the checker.
- **Legacy proof objects have no external checker.** Every unsat legacy proof
  is classed `no-checker` outside the propositional fragment. Their theory
  lemma kinds on this canary are `arith`, `arith farkas`,
  `arith assign-bounds`, and `arith triangle-eq`, which is the inventory for
  milestone 3. The built-in `context::check_proof` runs `proof_checker` but
  discards the verdict and is not exposed as an option.
- **Legacy clause proofs** (`smt.clause_proof`) record only assumptions and the
  final `proof-trail`, so there is nothing to check.

### Canary lists and known failures (2026-09-25)

The array proof-logging fix merged as Z3Prover/z3#10922 without a test, and the
canary set of the first run existed only as session files. Both are now in the
repository under `examples/python/proof_canaries/`:

- `array_axiom_log.smt2` is the four-line reproducer from the PR. The
  end-to-end test in `test_proof_matrix.py` asserts that both clause-log cells
  classify it as `unverified-fallback` with `array` hints, so a return of the
  crash fails the test, and so does a silent change to `verified` once an array
  checker plugin exists. CI runs the matrix tests against the built binary in
  the Lean-enabled job.
- One list per logic (`QF_UF`, `QF_LIA`, `QF_LRA` with `QF_RDL`, `QF_NIA`,
  `QF_AUFLIA` with `QF_ALIA` and the z3test array regressions, plus the
  propositional Lean examples). Entries resolve next to the list first and then
  against `--benchmark-root`, so the z3test checkout and the SMT-LIB samples
  are expected under one root outside the repository. The two z3test array
  files whose proof-free run itself reports an error are excluded.
- List entries may carry `cell=status` annotations for known failures in the
  `checker-rejected`, `disagree`, and `crash` classes. A known failure that
  reproduces is reported but does not fail the run; one that stops reproducing
  is reported as stale so the annotation is removed deliberately. `t8.smt2`
  carries the first annotation, for both clause-log cells, until the
  array/euf replay defect is fixed. This is how every future minimized
  `checker-rejected` or `crash` instance is recorded: the instance goes into
  the canary directory or its list, its expected class is annotated, and the
  fix removes the annotation.

**t8 diagnosed (2026-09-28).** The rejection is two checker defects, not a
logging gap. The array `default` axiom for `(_ map not)` over a Bool array
introduces the term `(not (default s))` as its own literal. The clause log
prints the negation of that literal as `(not (not x))`, while the `tseitin`
and `euf` hints, built through `literal2expr`, collapse it to `x`;
`theory_checker::check` compared the two syntactically, saw a spurious extra
hint literal, and demanded a unit that is not RUP-derivable. Separately, the
`euf` plugin treated `(not x)` inside an equality as uninterpreted and found no
conflict in `x = true, (not x) = y, y = true`. The fix (branch
`proof-log-double-negation`) compares literals modulo double negation and makes
the `euf` plugin reject a class where `x` and `(not x)` coincide or share a
truth value. On t8 the replay goes from four rejected `tseitin` and two
rejected `euf` steps to all accepted, leaving only the `array` fallbacks. The
one-assertion reproducer `array_default_not.smt2` is in the canary directory
with a known-failure annotation; the annotations for it and t8 go stale, and
are removed, when the fix merges.

Rerunning the 115-entry canary set on the merged fix exits zero: the 13 former
crash cells now log and replay (`unverified-fallback` or `not-applicable`), the
`t8.smt2` annotation reproduces, and the six propositional examples are
Lean-verified through `legacy-proof-object`. New observation: proof logging
slows the larger `QF_ALIA_SAT` instances (`qlock-bug-10`, `qlock-bug2-10`,
`qlock.induction.10`) past the 30-second budget although they solve within it
without logging, so the array log volume on sat instances is itself a cost to
measure.

## Milestones

1. **Native Boolean proof exporter (implemented).** Use the existing proof API
   with proof generation enabled before solving. Export one propositional
   refutation together with its original source, assertion roots, typed native
   declarations, shared proof/term DAG, and rule inventory. Reject unsupported
   script semantics, nonpropositional assertions, missing proofs, and unsupported
   native shapes. Never present the artifact as independently verified.
2. **Kernel-checked Boolean vertical slice (basic, structural, scoped, and gate-clause rules implemented).**
   Extend the initial reconstructor with more Boolean proof rules and formalize
   the frontend encoding boundary. Account for preprocessing, fresh definitions,
   hypothesis scope, and the
   connection to the original assertions. Produce a theorem that the assertions
   imply False, with no sorry or solver-oracle axioms. Reject malformed/tampered
   certificates and unsupported inference rules.
3. **Equality and linear arithmetic.** Add uninterpreted functions and equality
   reasoning, then real/integer linear arithmetic with checked side conditions
   and certificates. Extend native evidence only where replay needs it. Complete
   each fragment end-to-end before adding another.
4. **Broader theories and integration.** Treat bit-vectors, arrays, quantifiers,
   strings, and nonlinear arithmetic as distinct extensions. Introduce a
   proof-required frontend that publishes certified unsat only after successful
   checking, preserves exact incremental/assumption contexts, and explicitly
   rejects unsupported configurations. Keep the C++ checker for diagnostics.
5. **External consumers as gradual milestones.** Each is one end-to-end test in
   the regression matrix: the Rutgers project consuming Z3 certificates
   end-to-end; a Z3-native path in Lean-smt, which currently only supports
   CVC5; and a certifying mode for F*, whose infrastructure is not yet set up
   here. Start with the consumer whose fragment the checkers already cover.

The regression methodology above is the current top priority and gates the
order in which milestones 3 to 5 proceed.

## First milestone deliverables

- `lean/python/proof_certificate.py`: opt-in CLI and Python exporter using
  existing APIs; no solver algorithm or public API changes.
- Versioned, topologically ordered JSON encoding of native ASTs, preserving
  declaration identity and complete arguments.
- Documentation in `lean/python/README.md`.
- `lean/python/test_proof_certificate.py`: focused coverage of exact native
  DAG preservation, source/assertion binding,
  sharing, Boolean operators, named assertions, lexer/query restrictions, CLI
  behavior, and error paths. Run this in the existing Python-wheel CI job,
  separately from the dependency-free build-script tests.

## Acceptance boundary

For a supported unsat snapshot, produce a complete native proof bundle with
explicit unverified status. For sat, unknown, unsupported inputs, or missing
proof evidence, fail explicitly without a success-shaped certificate.
The exporter itself still makes no independent verification claim. The new
reconstruction slice publishes a Lean artifact only after checking succeeds,
and rejects unsupported proof rules rather than treating them as axioms.

## Lean environment

The `lean/` workspace pins Lean 4.34.0 and contains a small example proof library.
Run `./scripts/check_lean.sh` to build/check it, or
`./scripts/check_lean.sh /tmp/l.txt` to check a Lean source file. Both `.lean` and
`.txt` inputs are accepted, and files may import `Z3Proofs`.

The helper rechecks imported modules and enables warnings as errors. It checks
Lean source, not JSON. The separate `lean/python/proof_to_lean.py` consumer
validates JSON and invokes the helper before publishing generated Lean source.
Installation and usage are documented in `lean/README.md`.

2026-11-14: `./scripts/check_lean.sh --chain FILE...` checks one certificate
split into modules, one `lean` process per file under the same flags; each
file but the last is compiled to an `.olean` that the later files of the run
import (see "Certificates above 8 MB of Lean are checked as a chain of
modules"). Measured there: `--trust=0` makes the kernel check every
declaration of the file being elaborated; a module that is imported is read
from its `.olean` and not checked again (a later module of a chain takes no
longer than an earlier one of the same text). So "rechecks imported modules"
above holds for the modules of a chain only in that each was checked by the
process that compiled it, in the same run.

The reconstruction tests (`lean/python/test_proof_to_lean*.py`) check
Lean through `lean/python/lean_test_support.py`. Most of their
certificates check in a tenth of a second, while each run of the helper
spends about half a second starting Lean, so the tests check each
certificate once, with its `#print axioms` report in the same run; build
the project once per process (`Z3_LEAN_SKIP_BUILD=1` makes the helper skip
`lake build`); and check the documented inputs of a test in a few
concatenated files (`prefetch`). The verified checker `z3check` is not among
the project's default targets: `lean_proof_checker.build_z3check` builds it in each
test class that runs it, one process at a time under a lock on
`lean/.lake/z3check.lock`, because two lake builds in one project directory
overwrite each other's outputs. Five stress tests, whose inputs exercise
the size and memory limits of the reconstruction (QF_LIA
cut_lemma_02_002, QF_UF NEQ004_size4, the 13,000-node BubbleSort circuit,
and two wide random division instances), run only with
`Z3_LEAN_SLOW_TESTS=1`. On a 16-core Darwin arm64 machine these
changes took the suite from 30 minutes to under 10.

## Current reconstruction slice

- Require the original SMT-LIB input separately from the certificate. Match
  source text and the exact parsed assertion structures; validate declaration
  signatures, topological node references, sorts, and proof conclusions.
- Reconstruct `asserted`, `unit-resolution`, `mp`, and Boolean `rewrite`,
  including derived clauses, both complement orientations, factoring, shared
  intermediate proofs, and ordered implication/equivalence elimination.
- Reconstruct Boolean equivalence `refl`, `symm`, and `trans`, as well as
  `monotonicity` for the supported Boolean connectives. Match application heads,
  arities, and oriented argument equivalences, including omitted reflexive
  premises and shared evidence. Use direct Lean proof terms, not truth tables.
- Reconstruct condensed Boolean transitivity (`trans*`) by finding a path
  through the supplied equivalences, reversing edges as needed. Support
  reordered, repeated, cyclic, and redundant evidence, and reflexive empty
  paths. Validate every premise, preserve the hypotheses of all supplied
  premises, and reject disconnected endpoints. Balance the generated
  `Iff.trans` terms so long paths do not require deeply nested compositions.
- Reconstruct `and-elim` and `not-or-elim` for immediate operands, including
  singleton/n-ary connectives and native double-negation cancellation.
- Reconstruct `iff-true` and `iff-false` from their exact Boolean premises and
  ordered endpoints, using axiom-free logical terms and preserving scope.
- Reconstruct `hypothesis` and `lemma` with explicit open-hypothesis tracking.
  Represent open proof DAG nodes as functions of their structural hypothesis
  sets, preserving sharing without closing a shared node globally. A lemma must
  consume a proof of false and discharge every open hypothesis into a
  complementary conclusion literal. Support nested lemmas, both complement
  orientations, compound literals, clause reordering, duplicates, and weakening.
  Reject a root with any undischarged hypotheses.
- Reconstruct Boolean `def-axiom` clauses as independent Lean theorems, never
  as trusted axioms. Support the gate schemas for not, n-ary and/or, implication,
  Boolean equivalence, xor, and Boolean ite, plus complementary literals and
  constant tautologies. Handle negated/compound operands and reordered,
  duplicated, or weakened clauses using direct proof terms over one gate's
  immediate operands, not truth tables over nested atoms. Reject invalid or
  unsupported clauses, including unused ones. Fresh definitions remain separate.
- Check each rewrite independently of the assertions by exhaustive cases over
  its own atoms and kernel reduction using `of_decide_eq_true rfl`. Rewrites and
  double-negation cancellation, gate clauses, and classical lemma steps use
  temporary decidability witnesses, which are eliminated constructively from
  the refutation:
  `k (isFalse (fun hp => k (isTrue hp))) : False` for
  `k : Decidable p -> False`. The final theorem keeps arbitrary `Nat -> Prop`
  valuations, the original hypotheses, and no axiom dependencies.
- Generate shared Lean proposition definitions and explicit proof terms using
  Lean core logical rules. Do not introduce axioms, sorry, or solver calls to
  justify missing reasoning.
- Check with the pinned Lean toolchain before atomically publishing a `.lean`
  artifact. Fail explicitly for malformed certificates, changed assumptions,
  unsupported rules, and Lean errors.
- Exercise complete examples using `z3test/regressions/proofs/lean/unit_resolution.smt2`,
  `z3test/regressions/proofs/lean/boolean_rewrite.smt2`, and
  `z3test/regressions/proofs/lean/boolean_structural.smt2`, plus scoped learning in
  `z3test/regressions/proofs/lean/boolean_branching.smt2` and gate clauses in
  `z3test/regressions/proofs/lean/boolean_def_axiom.smt2`. Cover Boolean truth tables, chained
  and shared proof steps, all Boolean congruence operators, both elimination
  orientations, large congruences without truth tables, forged structural
  premises/conclusions, false or unused rewrites, nested and shared hypothesis
  scopes, malformed lemmas, leaked hypotheses, forged/unused gate clauses, and
  large gate and learned clauses without truth tables. Cover condensed
  transitivity with reversed/cyclic paths, structural sharing, scoped premises,
  disconnected endpoints, and long equivalence chains.

Z3's SMT-LIB parser and the Python statement encoder remain part of the trusted
frontend. The source digest identifies the generated namespace; it is not the
input-binding check or a formal proof of parsing/encoding correctness.

Rewrite truth tables are exponential in the number of atoms in an individual
rewrite; large valid rewrites may exceed Lean's normal resource limits. A
checking failure never publishes an artifact.

Definition introduction and other native rules remain unsupported. These and
a formalized encoding connection must be addressed before claiming general
Boolean proof support. Arithmetic and other theories remain later milestones.

### Scaling survey (2026-09-25)

A survey of export, reconstruction, and Lean checking over generated
propositional families (pigeonhole, xor cycles, implication chains, wide de
Morgan, nested equivalences, random 3-SAT) shows that rule coverage is no longer
the bottleneck: every rule the default pipeline emits on propositional inputs is
supported. Two resource cliffs remain, both on the Lean side:

- The main theorem is one nested `let` chain. Lean's elaborator hits its
  recursion limit at roughly 500 bindings (about 1000 proof nodes). Raising
  `maxRecDepth` inside the theorem recovers chains and random 3-SAT, but the
  chain is superlinear to elaborate; pigeonhole with five holes emits 5391
  steps for 1939 nodes because shared lemma nodes are re-instantiated per
  hypothesis scope. Emit steps as top-level lemmas parameterized by the
  assertion hypotheses, or as a tactic `have` chain, and share instantiations.
- Rewrites are checked by truth tables, exponential in the atom count: eight
  atoms take seconds, twelve exceed the heartbeat limit. The large rewrites seen
  are structural: identity, and/or flattening, de Morgan, and reordering.
  Prove these schemas directly and keep truth tables only for small rewrites.
  Z3 should also stop emitting identity rewrites from the simplify pass.
  (Done 2026-10-16: see "Propositional rewrites as direct proof terms" below.)
- Wide n-ary connectives (2026-10-20). A conjunction or disjunction of a few
  hundred operands (z3test's QF_UF `NEQ004_size4` asserts one of 338
  literals) renders as a right-nested `And`/`Or` chain whose `def` exceeded
  the default `maxRecDepth` (512); only the main theorem raised it. The
  generated file now raises it once for its whole namespace, so definitions,
  lemmas, and steps are no longer cut off by the limit (not a trust setting).
  and-elim projects by field notation (`_step_N.2.2.1`), which elaborates
  inside out from the known type, and unit resolution cuts eliminated
  literals with `(h.resolve_left n)` instead of one `Or.elim` case split per
  literal; the old forms created metavariables per level and took 36 s
  (200-operand clause-log and-elim) and 9 s (260-literal resolution), now
  about 7 s and under a second. `lean/python/test_proof_to_lean_wide.py`
  covers 200-260 operands through both cores. Still open: at 600 operands the
  outlined proof steps (more than 500 proof nodes) exceed the heartbeat limit
  on a step with a hundred quadratic `_inputs` projections, and
  `NEQ004_size4` itself fails at export (the clause-log trimming step rejects
  `declare-sort`; fixed 2026-10-27, see "Trimmed QF_UF logs" below).

The z3test corpus has almost no single-query propositional files, so generated
families are the benchmark for this fragment.

## Preprocessing evidence audit

Before expanding the checker further, exercise native simplifiers explicitly.
`lean/python/proof_preprocessing.py` compares the simplifier API
(`solve-eqs` wrapping `SimpleSolver`) with the `solve-eqs`/`smt` tactic chain,
each with proof generation off and on. It records elimination and search
statistics separately from proof validity and checks every available native
refutation against the original input using the existing Lean consumer.

`z3test/regressions/proofs/lean/boolean_solve_eqs.smt2` requires its equality for unsatisfiability:
elimination leaves four clauses and search still makes decisions and conflicts.
Use `--require-search` for this case. The existing unit-resolution example
covers contradictions closed by preprocessing alone; a search step is not
required in that case.

Both examples now run `solve-eqs` and reconstruct their refutations successfully
through both interfaces with proof generation enabled. The native producer
changes were merged upstream in Z3Prover/z3#10915. The native producer
carries equality evidence through extraction and substitution normalization,
composes substitution congruences with subsequent rewrites, and preserves proofs
when flattening conjunctions or replaying eliminated definitions. Tracked
assertions keep their original labels instead of introducing unbound proxy
assumptions in the final proof.

Proof support currently covers direct variable equalities and Boolean units.
Theory-specific isolation, conditional and nested-equation extraction, and
guarded array definitions remain disabled in proof mode until their own
certificates are implemented. The actual goal's proof setting is respected;
proof-disabled goals keep the existing extraction behavior.

Native checks validate proof conclusions, original assertion leaves, and rewrite
side conditions. Lean coverage checks complete Boolean refutations, axiom
dependencies, incremental additions, push/pop, query assumptions, context
translation, and tracked assertions against explicit original-input snapshots.
The exporter certifies one query of a script at a time: the certificate names
the query and the reconstructor rebuilds that query's snapshot (scoped
declarations and assertions plus the query's assumptions) from the original
script (see the 2026-10-16 note on incremental scripts below).

Preprocessing-only proofs and preprocessing followed by search must both
preserve the original assertion boundary; checking a SAT proof of an unrelated
or unverified CNF is insufficient. The audit continues to report failure when
required execution evidence or checked proofs are absent.

## QF_LRA slice through the clause log (2026-10-06)

Milestone 3 now has a working linear real arithmetic slice. It deliberately
uses the `sat.smt` clause log rather than the smt core's proof objects, because
`theory_lra` records its arithmetic conflicts there as `(_ th-lemma arith)`
with no Farkas coefficients: `set_conflict_or_lemma` passes a parameter vector
that is only ever reset. The clause log carries them, for example
`(farkas 1 $11 2 $17 1 $21)`, and its hints are already validated by the C++
checker in the matrix. `proof_clause_log.py` rebuilds the log into the
existing certificate format, so the Boolean reconstruction is reused
unchanged: theory hints become `th-lemma` nodes, Tseitin hints become
`def-axiom` nodes, and reverse-unit-propagation steps become explicit
hypothesis/unit-resolution/lemma chains. Lean proves each theory lemma and each
arithmetic rewrite with `grind` over a `Rat` encoding of the Real variables,
after the reconstructor has re-derived the recorded Farkas combination with
exact rationals.

Findings from building and running it:

- **`bound_simplifier` defeats the no-preprocessing cell.** With `solve_eqs`,
  `propagate_values`, and `elim_unconstrained` disabled, `bound_simplifier`
  (on by default) still runs `solve_eqs` and `propagate_values` internally,
  so assumed clauses can combine several assertions. The exporter disables it
  too; the companion matrix update disables it in `smt-clause-log-nopp` as well.
- **Equality coefficients in `farkas` hints are placeholders.** A hint
  listing an equality with coefficient 1 may need multiplier 15 to cancel;
  Z3's checker solves for equality multipliers rather than reading them, and
  the exporter and reconstructor now do the same by Gaussian elimination.
- **Hint conventions differ.** `farkas`, `bound`, `implied-eq`, and `euf` list
  jointly contradictory literals; `tseitin` lists the gate clause itself;
  `smt` carries no literals. A clause-log consumer must know which is which.
  An `implied-eq` ends in a disequality: Python checks the shape and Lean
  proves the implied equality, rather than summing the disequality as a
  Farkas constraint. An `alldiff` clause of gate shape (a `distinct` below
  the root against the disjunction of its pairwise equalities) is a
  `def-axiom` that Lean proves from the pairs; any other `alldiff` clause
  must be tied to the original `distinct` assertion, never trusted as an
  unconditional theory lemma.
- **Z3's RUP check is Tseitin-aware.** `rup` steps may rely on the definitions
  of compound Boolean atoms that are never logged as clauses; the replayer
  adds those gate clauses as `def-axiom` nodes.
- **Preprocessing splits assertions.** An `xor` or Boolean equality becomes
  several clauses, and a contradiction found while asserting produces an
  empty or truncated log. Such clauses are tied to the assertions by a `cnf`
  theory lemma that Lean proves, which keeps the theorem's hypotheses equal to
  the original assertions.
- **`grind` and fractional equalities.** Lean 4.34's `grind` proves the lemmas
  once denominators are cleared but not always with fractional constants in
  equalities; stating each fractional atom's scaled form as a helper
  implication restores completeness on every instance tried.
- **Real as Rat.** Lean core has no `Real`; the encoding is sound for linear
  constraints with rational coefficients and is stated at the trust boundary.
  Lean core's own `Rat` lemmas depend on the three standard axioms, so the
  arithmetic slice cannot be axiom-free regardless of the tactic used.
- **Scaling.** Random QF_LRA instances up to 24 variables and 140 constraints
  (about 2,400 DAG nodes, 525 proof steps) export in under a second and check
  in about three seconds once `maxRecDepth` is raised; the earlier ~500-step
  elaboration cliff was the default recursion limit, not the kernel.

The companion matrix update is
[Z3Prover/z3test#77](https://github.com/Z3Prover/z3test/pull/77): it adds the
clause-log `--lean` cell and eight QF_LRA inputs, including implied equality,
n-ary `distinct`, and fractional unary-negation regressions.

Still open for this slice: real SMT-LIB QF_LRA benchmarks (the canary list has
two unsat instances, both trivial), `smt` hints have not been observed on the
inputs tried, and QF_LIA needs `cut` hints that the C++ checker never accepts
(QF_LIA certified since 2026-10-15 with Lean proving the cuts; see below).

**Real `ite` terms and congruence claims (2026-10-11).** The exporter rejected
every QF_LRA input with a Real-valued `ite`, although the clause log handles
them cleanly: `theory_lra` treats the `ite` as an opaque variable and the
`euf` core records `(not c) ∨ (ite c a b) = a` and `c ∨ (ite c a b) = b` as
`tseitin` inferences. The replay now does the same, adds those gate clauses
as `def-axiom` nodes, and Lean proves them from a decidability witness for
`c` with `ite_eq_left`/`ite_eq_right`; the term is Lean's `ite` over `Rat`
with the classical instance, so the term definitions containing one are
`noncomputable`. Z3 normalizes `abs`/`max`-shaped `ite` terms by swapping
branches, so the assumption is bridged by a `rewrite` that `grind` proves by
splitting on the condition. The same inputs exposed `euf` hints that carry
congruence claims `(cc (= a b))` and `(comm (= a b))` as `Proof`-sorted
arguments; Z3's checker uses them as guidance and builds the clause from the
Boolean arguments only, and the replay now drops them after a shape check.
Review of this slice found that a comparison applied directly to an `ite`
with a fractional branch, such as `(>= (ite p x (/ 1.0 2.0)) 1.0)`, exported
a certificate that `grind` could not close: Z3's rewriter pushes the
comparison through the `ite`, so no gate clause is recorded, and `grind`
splits on the `ite` but, as with fractional atoms, does not combine the
resulting equality `ite = 1/2` with its linear facts. Each `grind` lemma now
states the two branch equalities of every reachable `ite` first, scaled to
integer coefficients when a branch has fractions, proved by `ite_eq_left` and
`ite_eq_right`. Random instances with `ite` terms verify end to end; integer
`ite` and `ite` with nonlinear branches stay rejected.

**QF_UF through the clause log (2026-10-11).** Inputs over one uninterpreted
sort with constants, functions, and predicates are now certified end to end.
The clause log needs nothing new: the sort and the functions it uses are
declared in the log (and must be the input's own, with the input's arities),
equality conflicts arrive as `euf` hints with `cc` claims, `distinct` as
`alldiff` clauses, and the Boolean structure as `tseitin` and `rup` steps.
In Lean the sort is a type variable `_U` and the symbols are indexed families
`_elems : Nat -> _U`, `_funs : Nat -> List _U -> _U`, and
`_preds : Nat -> List _U -> Prop`, so one theorem signature serves every
arity; the theorem quantifies over all such interpretations, which include
every model of the input, so it is sound for unsatisfiability. `grind`'s
congruence closure proves every `euf` lemma and every rewrite over the sort
tried, including through `List.cons` applications, in well under a second
each, and reports the three standard axioms. Python checks only shapes for
`euf` hints, so a false `euf` lemma is rejected by Lean alone (covered by a
tampering test). Still rejected: a second uninterpreted sort, mixing the sort
with arithmetic (QF_UFLRA), functions with Bool or Real arguments or results,
and `ite` over the sort (a second sort, `ite`, and Bool accepted since
2026-10-12, QF_UFLRA and Real since 2026-10-15, see below).

**Long refutations in every fragment (2026-10-12).** The lemma outlining
added for LassoRanker applied only to arithmetic certificates with more than
2,000 steps, and only at shared subproofs. A 7-level QF_UF equality diamond
(1,606 steps) and the propositional pigeonhole principle for five holes
(1,644 steps) both failed in `theorem unsat` with `maximum number of
heartbeats (200000)`: one nested term of `let`-bound steps elaborates
superlinearly, and the `maxHeartbeats` raise covers only the `grind` lemmas.
Outlining now applies to every fragment above 500 steps, cuts a chain at
every 500 nested steps even without sharing, and ignores steps the root never
uses. The arithmetic and uninterpreted slices keep their classical witnesses
inside the lemmas; propositional lemmas take their decidability witnesses as
parameters, introduced constructively by the main theorem, so the
propositional slice reports no axioms at any size. The 7-level diamond now
checks in 3 s (the 8-level one, 3,827 nodes, in 5 s; previously a failure),
the 6-level one drops from 15 s to 2 s, and pigeonhole-5 checks in 3 s;
pigeonhole-6 (8,693 steps, 3,071 lemmas) checks in about 90 s. Covered by
`test_proof_to_lean_uf.py` and `test_proof_to_lean_integration.py`.

**`ite` over the uninterpreted sort (2026-10-12).** The QF_UF slice rejected
every input with an `ite` whose branches have the uninterpreted sort, although
the clause log treats it exactly like a Real `ite`: the `euf` core keeps the
term opaque and records `(not c) ∨ (ite c a b) = a` and `c ∨ (ite c a b) = b`
as `tseitin` inferences. The exporter now classifies such inputs as `qf_uf`,
the replay adds the gate clauses as `def-axiom` nodes for `ite` terms found
inside equalities, `distinct`, and predicate applications, and the
reconstructor renders the term as Lean's `ite` over `_U` with the classical
instance and proves the gates with `ite_eq_left`/`ite_eq_right` as before.
`grind` splits on the `ite` inside `euf` lemmas and rewrites without help.
Random instances with nested `ite` terms exposed two older gaps that the new
inputs hit often: Z3 also records the two condition-free Boolean `ite` gate
clauses (`(or (not (ite p q r)) q r)` and `(or (ite p q r) (not q) (not r))`),
which the def-axiom checker rejected; and when `q` is asserted, Z3
internalizes a later `distinct` with `(ite (not q) b a)` already replaced by
`a`, so its `alldiff` clauses follow only from the `distinct` together with
`q`. The replay's last-resort `cnf` lemma now negates an unsat core of the
assertions instead of all of them, and keeps a clause literal that is already
the negation of a source as a literal (resolving it away produced a
unit-resolution the reconstructor rejected). 20 of 400 random stress
instances failed before these fixes, none after. Still rejected: a second
sort (accepted since 2026-10-12, see below), QF_UFLRA, and Bool or Real
arguments or results of uninterpreted functions (Bool accepted since
2026-10-12, QF_UFLRA and Real since 2026-10-15, see below).

**Several uninterpreted sorts (2026-10-12).** Inputs over more than one
uninterpreted sort were rejected at the exporter, although Z3's clause log
declares every sort and treats functions between sorts like any other. The
exporter now classifies any number of sorts as `qf_uf` and the certificate
keeps every sort name, so the reconstructor checks the proof graph is
well-sorted (functions and predicates take uninterpreted-sort arguments
only, equality and `distinct` compare one sort, every application matches
its declaration) and `_bind_input` checks the sort set against the input.
Lean renders all sorts as the one type `_U` (since 2026-11-12 the index
sort of a map, a set operator, or a subset can be a type of its own, since
2026-11-13 that of a constant array too; see
"Index sorts of maps and set operators as Lean types of their own"): a
many-sorted model is an instance of the theorem over the disjoint union of
its carriers, every
ground term keeps its value, and well-sorted inputs only compare terms of
one sort, so the collapsed theorem implies unsatisfiability of the
many-sorted input. The two documented two-sort inputs and 19 random
three-sort instances with `ite` terms (unsat cores of 3 to 5 assertions)
verify end to end under the standard axioms; three are pinned in
`test_proof_to_lean_uf.py`. Review of this change found that the binder
matched symbols by name alone while Z3 accepts one name declared with several
signatures (`(declare-fun c () A) (declare-fun c () B)`, applied as
`(as c A)`): the honest refutation of a one-sort input could be rebound to a
satisfiable two-sort input whose assertions print identically, once an
unused declaration padded the certificate's sort set. Overloaded names are
now rejected by `classify_fragment` (so by the exporter and, since the
reconstructor parses the input itself, by the binder), the binder requires
every bound declaration to carry the input's full signature and interns
terms with their sort, and a declaration over an uninterpreted sort that no
node uses is rejected. Still rejected: QF_UFLRA and Bool or Real arguments
or results of uninterpreted functions (Bool accepted since 2026-10-12,
QF_UFLRA and Real since 2026-10-15, see below).

**Bool arguments of uninterpreted functions (2026-10-12).** Functions and
predicates with Bool arguments (`(declare-fun f (Bool) U)`, `(declare-fun r
(Bool U) Bool)`, `(declare-fun p (Bool) Bool)`) were rejected at the
exporter; they are common in hardware-derived QF_UF benchmarks. The clause
log treats a Boolean argument like any other enode: once the SAT solver
assigns it, the egraph merges it with `true` or `false`, and the `euf` hint
lists the Boolean literal among its premises, so `(f q) = (f r)` follows from
`q`, `r`, and congruence. Lean renders a Boolean argument `p` as `_bool p`
for one more quantified map `_bool : Prop -> _U`: Bool is one more sort in
the disjoint-union instance, and `grind` proves the lemmas through the
congruence `p <-> q -> _bool p = _bool q` (via `propext`); nothing states
that `_bool True` and `_bool False` differ, and no inference needs it. The
egraph does know that every Boolean argument is `true` or `false` once the
SAT solver assigns it, and `cnf` lemmas combining preprocessed assertions
rest on that without naming the literal, so each `grind` lemma first states
excluded middle for every Boolean argument it reaches (5 of 40 random
instances failed in `grind` before this, none after). Two
findings about Z3's sat.smt core shaped the slice: (1) a unit asserted at
level 0 is substituted into the arguments before internalization (`(f q)`
is logged as `(f true)`), which the replay's existing `cnf` fallback ties to
the unit and the assertion; and (2) a Boolean unit makes goal2sat log its
internal `true` variable, which has no expression, as a fresh constant
`k!0` assumed as a unit clause. The second affected plain QF_UF inputs with
a negated unit assertion as well (`(assert (not s))` with `s` elsewhere),
which the exporter rejected as a fresh symbol; empirically the phantom
appears for inputs without a `set-logic` line and not for the same
assertions under `(set-logic QF_UF)`, so the inputs that test it carry no
`set-logic` line and the live tests check the raw log for `k!0` before
checking that the certificate has none. The replay now drops assumed
or deleted clauses over such phantom constants (sound: dropping a clause
only removes support for later propagation) and still rejects any inference
or definition mentioning one. Functions whose arguments are all Bool are
accepted only together with an uninterpreted sort: without one the sat.smt
core Ackermannizes them with fresh symbols the log cannot be tied to the
input, so the exporter rejects that case explicitly. Two documented inputs
and five pinned random instances verify end to end under the standard
axioms. Still rejected: QF_UFLRA and Real arguments or results (accepted
since 2026-10-15, see below).

**Legacy core proof objects (2026-10-13).** The theory slices above all read
the `sat.smt=true` clause log. The legacy smt core (`sat.smt=false`) is the
default and the one most users run, and with `produce-proofs` it emits a
complete proof object for every logic, so it has to be a supported proof
producer for theories too, not only for propositional input as today
(`--core legacy` rejects anything else). What the legacy proof object has
that the log does not: complete equality proofs (`congruence`,
`transitivity`, `symmetry`, `monotonicity` built by conflict resolution) and
the preprocessing steps (`rewrite`, `solve-eqs`), which the log starts
after. What it lacks: `theory_lra` reports an arithmetic conflict as a bare
`th-lemma arith` because `set_conflict_or_lemma` resets its parameter vector
and never fills it, so there are no Farkas coefficients to check; the older
`theory_arith` (`smt.arith.solver=2`) does record them. Decision: both cores
are in scope, and the regression matrix keeps a `legacy-proof-object` cell
per fragment next to the clause-log cell. Two backlog items follow: a QF_UF
slice over legacy proof objects (Python and Lean only: lift the
propositional restriction, extend `trans`/`symm`/`monotonicity` from Boolean
equivalences to sort-valued equalities), and a C++ change so `theory_lra`
fills the `th-lemma` parameters with Farkas coefficients from the LP
explanation, after which the exporter's existing `th-lemma` node and
`_check_th_lemma` verify them unchanged. The "inventory for milestone 3"
noted in the first matrix run (`arith`, `arith farkas`, `arith
assign-bounds`, `arith triangle-eq`) is the list of legacy lemma kinds that
second item must map or reject explicitly.

**QF_UF over legacy proof objects (2026-10-14).** The first of the two items
is done, in Python and Lean only. `export_certificate` (`--core legacy`)
accepts QF_UF input and keeps the input's sort names in the certificate;
`--core auto` still picks the clause log for anything but propositional
input, so the matrix compares both cores on the same inputs. Scanning the
legacy proofs of 348 unsat QF_UF instances (the documented inputs, equality
diamonds, and the four random generators) gave the rule inventory the
reconstructor had to learn: `trans`, `symm`, `trans*`, and `monotonicity`
over sort-valued equalities (860 monotonicity steps, with heads `not`, `=`,
`ite` over a sort, `distinct`, `or`, `and`, `=>`, functions, and predicates),
`commutativity` (new rule), rewrites between terms (`(ite true a b)` to `a`,
branch swaps under a negated condition), 234 identity rewrites, and
`def-axiom` clauses pairing `distinct` with its conjunction of disequalities.
Every premise of every monotonicity step was forward-oriented, so the
Boolean rule's orientation requirement is kept. The equality rules are
explicit Lean terms (`Eq.trans`, `Eq.symm`, `congrArg` over argument lists,
`propext` for `_bool` arguments, a per-file `ite_congr_classical` lemma for
`ite` terms); only the non-identity rewrites go to `grind`, and refutations
without one depend on `propext` alone. One elaboration pitfall: `congr`
against a `formula_N` application unifies its metavariable head with the
definition's last argument instead of unfolding, so equality congruence is
composed from `Eq.trans` like the Boolean `Iff` congruence. All ten
documented QF_UF inputs, 109 random instances with unsat cores of at least
three assertions, and the 5- and 7-level diamonds (the latter outlined,
1,230 steps) verify under the standard axioms. Not done: the C++ Farkas item
for `theory_lra`, and a `uf_*.smt2` set in z3test for a legacy QF_UF matrix
cell.

**QF_LRA over legacy proof objects (2026-10-14).** The second item is done.
`theory_lra` now fills the `th-lemma` parameters it used to reset: an LP
conflict carries `farkas` with the explanation's multipliers, one per
premise in the order the justification lists them (literals, then
equalities); a bound propagation from the LP carries `bound` with the same
multipliers and 1 for the consequent, mirroring the sat.smt `bound` hint
(the fresh bound literals of `smt.arith.propagation_mode=2` included); an
equality propagation is labelled `implied-eq`. Scanning the proofs showed
two more producers on the same inputs: `arith_eq_adapter`'s `triangle-eq`
axioms, and the older `theory_arith`, which the smt core still selects for
difference-logic-shaped input and whose `assign-bounds` steps weight the
antecedents only with signed coefficients. The exporter accepts `qf_lra` on
the legacy path, maps these conventions to the certificate's `farkas`,
`bound`, `implied-eq`, and `triangle-eq` hints (premises first, then clause
literals, magnitudes only), and rejects a bare `(_ th-lemma arith)` or an
integer rule. The reconstructor re-derives each combination with the
premises as held constraints, states a `th-lemma` with premises as the
implication from them, proved by `grind`, and proves congruence through
arithmetic operators and comparisons (new in legacy proofs, since the smt
core rewrites atoms inside assertions) by `grind` over the argument
equalities. All eight documented QF_LRA inputs, 188 random instances (up to
571 steps, 4.4 s), ten difference-logic inputs, and the three rewritten-ite
inputs verify under the standard axioms from the legacy proof object. Still
rejected on this path: Real `ite` terms, which the smt core names by
`intro-def` (a fresh definition; the first candidate for the next legacy
item), so `--core auto` keeps the clause log for arithmetic and the matrix
compares both cores. No input tried produced a legacy `implied-eq` step, so
that shape is covered by the exporter's mapping and the reconstructor's
shape check only.

**Uninterpreted predicates over Bool without a sort (2026-10-14).** The
Bool-argument note of 2026-10-12 left `(declare-fun r (Bool) Bool)` with no
uninterpreted sort in the assertions rejected on every path, because the
sat.smt core Ackermannizes such predicates: its log declares fresh symbols
(`r!1`, `k!2`) for the applications, or is empty when the input is decided
before search. The legacy proof object has no such gap: `(= (r p) (r q))`
is a `monotonicity` step from `(= p q)`, with `iff-true`/`iff-false` under a
`hypothesis` when it splits on an argument, all rules the reconstructor
already checks. The exporter now classifies these inputs as `qf_uf` (an
input mixing them with arithmetic stays rejected), `--core auto` selects the
legacy proof object for them (`requires_legacy_core`), and `--core
clause-log` rejects them explicitly instead of failing on the fresh symbols.
The reconstructor keys the qf_uf encoding on "uses a sort or an
uninterpreted predicate" rather than on the sort set: the theorem takes the
same `_U`, `_elems`, `_funs`, `_preds`, `_bool` binders with no sort name in
the certificate, `_U` carries nothing but the injected Boolean arguments,
and the header says so. Five documented inputs (congruence, a binary
predicate, a split on `true`/`false`, nested applications with `xor`, a
Boolean `ite` argument) and 247 random instances of a new generator (129
small, 118 with five variables, twenty constraints, and depth-3 arguments)
verify under `propext` alone with no failure; three seeds with 33
to 41 monotonicity steps are pinned in `test_proof_to_lean_uf.py`, and
`test_proof_certificate.py` checks the classification, the routing, and the
clause-log rejection. Still rejected: Bool-only predicates together with
arithmetic (the qf_lra encoding has no predicate family; accepted since
2026-10-15, see below).

**QF_UFLRA: uninterpreted functions mixed with arithmetic (2026-10-15).**
Every slice so far rejected an input combining an uninterpreted sort or
function with linear real arithmetic, although the clause log treats the
combination like its parts: an application with a Real result is an opaque
variable of the `farkas`, `bound`, and `implied-eq` hints (as a Real `ite`
already was), `euf` hints carry the congruences between applications, and
`implied-eq` hints supply the equalities between Real terms they rest on;
the legacy proof object proves the same congruences by `monotonicity`
through Real arguments. The exporter now classifies such inputs as a fourth
fragment `qf_uflra` (functions and predicates may take and return Real), both
cores export it, and the reconstructor's Lean theorem takes the Rat
valuation and the carrier binders together plus `_real : Rat -> _U`, which
injects Real arguments into the disjoint-union carrier as `_bool` injects
Boolean ones, and `_rfuns : Nat -> List _U -> Rat` for functions with a Real
result. One `grind` gap appeared on random instances: congruence closure
compares function arguments as terms, so `(f (- x y))` and `(f (+ x (* -1
y)))`, one term to Z3's rewriter, stayed apart (3 of 130 random instances
failed); each `grind` lemma now states the equality of every pair of
reachable Real arguments with the same linear form, proved by `grind` as an
atom first, and none fails. Also fixed on the way: the replay's canonical
formula keys identified all numerals in function arguments, and the
atom-normalizing rewrite shape indexed linear forms by variable, which an
`ite` or application atom does not have (it now falls back to the plain
`grind` lemma). Nine documented inputs and 131 random instances (65 with an
uninterpreted sort next to the Real functions) verify through both cores
under the standard axioms; `test_proof_to_lean_uflra.py` pins seven seeds.
The mixed inputs also produced the legacy `implied-eq` step that the
2026-10-14 note had mapped without observing it: `theory_lra` propagates
`x = y` from `x <= y` and `x >= y` when the egraph needs the equality for a
congruence `(h x) = (h y)`, as a `th-lemma` with the two bound premises, no
coefficients, and the equality as conclusion; the reconstructor's existing
shape check and `grind` lemma accept it, and `test_proof_certificate.py`
pins the shape. Two limits, both rejected explicitly: predicates over Bool alone applied to
Real atoms are Ackermannized by the sat.smt core like in QF_UF (`--core
auto` routes them to the legacy proof object, which certifies them), and a
Real variable occurring in a single function argument is eliminated by the
sat.smt path's unconstrained-variable simplifier regardless of
`smt.elim_unconstrained=false`, so the log declares a fresh `k!N` constant
(the legacy core names the term by `intro-def`); plumbing that option
through `simplifier_solver` is a C++ follow-up.

**The frontend's tactic preamble is bypassed (2026-10-15).** Both limits of
the previous note had the same cause, and it was not `smt.elim_unconstrained`:
for a non-incremental `check-sat` Z3's combined solver first runs the tactic
of the input's logic (`mk_tactic_for_logic`; for QF_UFLRA and for input
without `set-logic` that is `mk_default_tactic`, whose `mk_preamble_tactic`
chains `simplify`, `propagate-values`, `ctx-simplify`, `solve-eqs`,
`lia2card`, and `elim-uncnstr`) and only then the sat.smt core wrapped in
`simplifier_solver`, which is where the `smt.*` options are read. The
tactic's `elim-uncnstr` is what replaced `(- x y)` by `k!0` (and, with
proofs, named it by `intro-def` in the legacy proof object), and the same
preamble Ackermannized predicates over Bool alone (`r!1`, `k!2`) or decided
the input before the core logged a clause. Both exporters now set
`combined_solver.ignore_solver1=true` (the clause-log run through
`_NO_PREPROCESSING`, the legacy run on its `z3.Solver`), so the assertions
reach the core directly. Consequences: inputs with a variable in a single
function argument certify through both cores (`uflra_single_occurrence`),
predicates over Bool alone certify through the clause log as well as the
legacy proof object (the `requires_legacy_core` routing and the explicit
`--core clause-log` rejection of 2026-10-14 are gone; `--core auto` is now
"legacy for propositional, clause log otherwise"), and inputs the preamble
used to decide outright have a proof. Every existing documented input, the
pinned seeds, both matrix cells, 24 random Bool-only predicate instances,
and random QF_UF and QF_UFLRA instances verify unchanged or newly through
both cores; `test_proof_certificate.py` pins the mechanism by running the
log once without the option (fresh symbol or no inference) and once with
it. The clause log's assumptions now stay closer to the input: the core's
own `rewriter_simplifier` and `flatten_clauses` still run, but the level-0
substitution into Boolean arguments and the phantom `k!0` of the 2026-10-12
note were the preamble's doing and are gone (the replay keeps its phantom
handling). One new bridge appeared: the core logs a Real `ite` argument in
the rewriter's normal form (`(ite (<= x 0) (* -1 x) x)` for `(ite (> x 0) x
(- x))`), which `grind` cannot identify under a function application, so the
Real-argument helpers of each `grind` lemma key `ite` atoms up to that
normalization (`_real_argument_key`) and state the equality, which `grind`
proves on its own (an `ite` whose condition is no linear atom stays an
opaque atom, `uflra_opaque_ite_conditions`). On the legacy side the proofs changed more: the smt core
reached directly keeps Real `ite` terms (no `intro-def`), so all seven
`ite` inputs of `test_proof_to_lean_arith.py` now verify through the legacy
core too; difference-logic inputs are proved by `theory_lra`'s bound
propagations rather than `theory_arith`'s `assign-bounds` (the mapping stays,
exercised on constructed declarations only); and the documented QF_UF
proofs lost the `trans` and `ite`-congruence steps the preamble's
simplifier used to cause, so a legacy-only input (`uf_rewritten_ite`) keeps
those shapes covered.

**QF_LIA through the clause log (2026-10-15).** Linear integer arithmetic
was rejected at the exporter ("unsupported sort: Int") although Z3's
clause log for it differs from the Real case in three conventions only,
all taken from Z3's own clause-log checker (`arith_theory_checker.h`): the
numerals are printed without a sort, a strict bound over Int is tightened to
its non-strict form (`(< t 5)` and `(not (<= 5 t))` both mean `(<= t 4)`),
and a `bound` combination may be rounded to the integer lattice before the
propagated literal cancels it. What the C++ checker never accepts, the
`cut` hints of Gomory cuts and gcd conflicts, needs no certificate in Lean:
`omega` decides linear integer arithmetic. The exporter now classifies
Int-only input as a fifth fragment `qf_lia` (Int mixed with Real, with
uninterpreted sorts or functions, and `div`/`mod`/`abs`/`to_real` stay
rejected explicitly; the legacy proof object rejects integer input before
producing a proof, and `parse_assertions` accepts the fragment only when
the consumer opts in, since z3test's harness expects integer input to stay
"unsupported" until it adds `lia_*.smt2` inputs), the replay values
numerals in Int, tightens integer
constraints in the Farkas checks and in the canonical assumption keys, and
re-derives `bound` hints with the rounding; the reconstructor values
`_vars` in `Int`, renders Int numerals and `ite`, and proves every integer
lemma and rewrite by `first | omega | grind`: grind's `lia` module ran out
of steps (`liaSteps := 10000`) on Farkas lemmas with several equalities and
on `ite` splits that `omega` closes in under a second. One policy decision:
Z3's LP explanations over Int can rest on cuts it made along the way, so a
`farkas` or `bound` whose coefficients do not refute the tightened literals
(2 of 1,382 lemmas in a 400-seed sample; Z3's checker fails on them too,
"maybe follows from a cut") is kept without coefficients, which marks it in
the certificate as proved by Lean alone like a `cut`; over Real such a hint
is still rejected, and coefficients that are present must re-derive the
lemma on both paths. Nine documented inputs (gcd conflict, rounded bounds,
tightened strict bounds, branch-and-bound shape, a four-literal Gomory cut,
Boolean structure, Int `ite`, `distinct`, equality elimination), three
pinned seeds, and 520 random instances (4 to 6 variables, 10 to 16
constraints, with and without `ite`) verify under the standard axioms; the
first pass had 2 export rejections and 5 Lean failures, all of the two
kinds above and none after. Review of the iteration found the
normalized-rewrite path (more than 16 linear atoms in one rewrite) broken
over Int, because a tightened strict atom and the bound it contradicts got
two unrelated names; the atoms are now keyed up to complement as in the
replay's `_Normalizer`, with a nine-variable, 18-literal input in the test
module. Not done: QF_LIRA and QF_UFLIA (no mixed encoding), the legacy
core's integer steps, the `bound` rounding path is exercised by unit tests
and a pinned log only (no random instance needed it), and an Int `ite`
nested inside another `ite`'s condition can push `omega` and `grind` past
the heartbeat budget (one such instance in the reviewer's stress run; the
certificate is rejected, not misproved).

**QF_UFLIA through the clause log (2026-10-15).** Int next to uninterpreted
sorts or functions was the one combination of certified fragments still
rejected at the exporter ("integer arithmetic with uninterpreted sorts or
functions is not supported"; z3test's `regressions/smt2` has Int-only files
that fail for exactly this reason). The clause log needs nothing new: an
application with an Int result is an opaque integer atom of the `farkas`,
`bound`, `implied-eq`, and `cut` hints (a strict bound on it is tightened, a
gcd conflict runs through it), `euf` carries the congruences, and a 150-seed
probe in three shapes showed no other hint kind. The exporter classifies
the input as a sixth fragment `qf_uflia` (opt-in and clause-log-only like
`qf_lia`; a signature mixing Int and Real, such as `(Int) Real`, is rejected
as QF_LIRA), the replay already valued numerals in Int and keyed
applications by identity, and the reconstructor renders the QF_UFLRA
encoding over Int: `(_vars : Nat -> Int)`, `(_int : Int -> _U)`,
`(_ifuns : Nat -> List _U -> Int)`, with `first | omega | grind` for every
lemma, rewrite, and argument-equality helper (`omega` reads applications as
atoms; a Lean probe of six shapes, Farkas over applications, congruence
through `_int`, rounding, tightening, normalized arguments, and `ite`
arguments, passed before any code changed). The stress runs found one
reconstructor gap that is not integer-specific: an `ite` whose branches are
one term, `(ite c a a)`, which Z3 keeps inside a product or an application
and for which it logs both gate clauses and the bare equality
`(ite c a a) = a` as a tseitin step; the gate lemma tried only the
then-branch orientation (so the else gate `c or (ite c a a) = a` was
rejected) and had no case for the unit clause. Both are now proved by a
case split on `c` with `ite_eq_left` and `ite_eq_right`; the lemma is
fragment-independent, though Z3 was observed to log these clauses only for
Int input (over Real and the uninterpreted sorts it simplified the `ite`
away in every input tried; a hand-added sort-valued unit gate on a QF_UF
certificate is accepted and Lean-verified). 6 of 38 random `ite` instances
failed before, none after; the shape is pinned by a documented input and a
random seed. Twelve documented inputs
(the Int twins of the QF_UFLRA set, a gcd conflict and tightened and
rounded bounds through an application, the same-branch `ite`, a Bool-only
predicate over Int atoms, and one input showing all five hint kinds), eight
pinned seeds, and 124 random instances (plain, with a sort, with `ite`,
both) verify under the standard axioms; the QF_LRA and Boolean matrix
cells and every earlier module verify unchanged. Not done: QF_LIRA, the
legacy core's integer steps (`--core legacy` rejects both integer
fragments), and a z3test `uflia_*.smt2` matrix cell.

**Integer `div`, `mod`, and `abs` (2026-10-15).** Both integer fragments
rejected `div`, `mod`, and `abs` at the exporter ("unsupported arithmetic
operator"), although QF_LIA benchmarks use `div` and `mod` by numerals
routinely. A clause-log probe showed what the sat.smt arithmetic solver
emits for them: nothing new in the Farkas machinery, since `(div t k)` and
`(mod t k)` are opaque atoms of the `farkas`, `bound`, `cut`, and
`implied-eq` hints, plus the solver's own defining clauses `k (div t k) +
(mod t k) = t`, `(mod t k) >= 0`, `(mod t k) <= |k| - 1` under a hint
`arith` whose arguments are the negated clause literals (the `name()` of
the theory solver, which `th_euf_solver::add_clause` records for every
axiom it adds without a hint of its own; the three clauses appear even when
the input mentions `div` alone, and for negative `k` too). `abs` never
reaches the log: the rewriter replaces it by `(ite (>= t 0) t (- t))`, and
an assertion the rewriter folds outright (`(>= (mod x 5) 5)` becomes
`false`) is assumed as the empty clause. A Lean probe confirmed that Lean's
Int `/` and `%` follow SMT-LIB's Euclidean convention, negative divisors
included, and that `first | omega | grind` proves the axioms and the folded
facts (`omega` alone reads `/` and `%` by a positive numeral and leaves a
negative divisor's `t % -3` as an atom, where `grind` closes the goal). Now:
the exporter accepts `div` and `mod` by a nonzero numeral constant and
`abs` as atoms of the linear forms (`integer_divisor`; a zero or term
divisor and `rem` stay rejected), the replay builds the log's `div`, `mod`,
and `abs` terms, keeps the atoms opaque, and shape-checks `arith` hints
like `cut` (`check_arith_hint`), and the reconstructor declares `div`,
`mod`, and `abs` in Int certificates only, renders them as `/`, `%`, and
the classical `ite` of SMT-LIB's definition, treats them as atoms in the
Farkas re-derivation, accepts an `arith` th-lemma without premises or
coefficients whose literals are linear arithmetic atoms (Real certificates
too, where `grind` proves it), and rejects every `div` or `mod` node whose
divisor is not a nonzero constant wherever it occurs, because Lean's `x /
0 = 0` would prove unsatisfiability under one interpretation of SMT-LIB's
uninterpreted division by zero only. Six documented QF_LIA inputs (`div`
in a bound conflict, a gcd conflict through `mod`, the folded assertion, a
negative divisor, `abs`, division of a sum), one QF_UFLIA input, five
pinned seeds of a new `random_division_instance` generator, and 151 random
instances (89 QF_LIA, 62 QF_UFLIA, every hint kind observed) verify under
the standard axioms; the tampering tests cover coefficients on an `arith`
lemma, a Boolean literal, the empty clause, a zero or variable divisor, a
Real `div` declaration, a swapped operator in the input, and a false
`arith` unit lemma that Lean rejects without publishing a proof. Not done:
`div` and `mod` by a term (nonlinear; Z3 axiomatizes them with `abs` of
the divisor), `rem`, `to_real`/`to_int`, and the legacy core's integer
steps.

**Harmless front matter is ignored instead of rejected (2026-10-15).** The
exporter accepted `(set-option :produce-proofs true)` and nothing else, and
only `check-sat`, `get-proof`, and `exit` as queries, so z3test regressions
such as `core.smt2` (`:auto-config`, `:produce-unsat-cores`, a named
assertion, `get-unsat-core`), `3220.smt2` (`:sat.local_search`,
`:model_validate`), `z3.4`/`z3.5.smt2` (`:produce-models`), and
`strategy-par-or-2.smt2` (`check-sat-using (par-or smt ...)`) were rejected
at the frontend although Z3 solves them and their assertions are in the
certified fragments; a scan of the 951 `regressions/smt2` inputs (828 of
them rejected at the frontend) found 36 that pass it once such front matter
is ignored, 28 of them satisfiable, and 7 unsat ones that export. The
certificate is a statement about the parsed assertions that
Lean checks, so an option that only configures Z3's output, model
production, resource limits, or search cannot change what is certified.
The exporter now ignores an allowlist of such options (`_IGNORED_OPTIONS`,
by Z3's parameter name with `-` and `_` identified, plus the `pp.*` and
`model.*` families), accepts `check-sat-using` with any tactic as the one
query, the output queries `get-model`, `get-unsat-core`, `get-assignment`
after it, and `get-info`, `get-option`, `echo` anywhere; none of them reach
the solver run or the certificate, whose `source_smt2` stays verbatim. It
still rejects, with messages naming the reason, options that change how
the input is read (`numeral-as-real`, `int-real-coercions`,
`smtlib2_compliant`, under which Z3's scanner reads `-1.0` as a symbol and
Int/Real coercions are off, so a file declaring `|-1.0|` is `sat` for Z3
and `unsat` for the exporter's reading; and `rewriter.*`), the proof-production
and preprocessing options the exporter sets itself (`sat.smt`,
`solver.proof.*`, `smt.clause_proof`, `smt.solve_eqs`,
`combined_solver.*`; z3test's harness pins the `sat.smt` rejection), and
every option not on the allowlist. The five regressions above now verify
through the clause log and the propositional ones through the legacy core
too (kept verbatim as `CONFIGURED_INPUTS` in the test modules); `3282.smt2`
stays rejected for `rewriter.flat`, `3626.smt2` for
`combined_solver.ignore_solver1`, and `3732.smt2` for its second query.

**Commands that only print, define-const, and exit (2026-11-07).** A rescan
of the 959 `regressions/smt2` inputs (the export classification of every
query, with the reason for each rejection) found 35 unsat queries in the
certified fragments, all of which export and verify in Lean, and frontend
rejections for commands that do not touch the assertion stack: `simplify`
(43 files), `apply` (25), `get-value` (16), `eval` (11), `display` (6),
`get-assertions`, commands after `exit` (14), `define-const`, the debug
option `:trace` (12), and `:global-decls false` (Z3's default). The
exporter now drops the printing commands (`_OUTPUT_COMMANDS`) unless one
contains a `:named` label: Z3 keeps the label even when the command fails,
and a later `define-fun` of the same name is then an error in Z3 but the
definition in the snapshot, so dropping it could certify a script that Z3
answers sat. It reads `define-const` as a definition, ends the
script at `exit` without reading further (Z3's parser throws
`stop_parser_exception` there, so text after it need not even parse),
ignores `trace`/`trace_file_name`, and accepts `:global-decls` and
`:global-declarations` with `false` only. Four more unsat queries verify
through the clause log: `abs.smt2`, `t119.smt2` (no check-sat, so the
certified statement is that its final state, after two resets and with
`apply` between assertions, is unsat), `3570.smt2` (a
unary `+` and a chained `<`), and `z3.29.smt2` query 1
(`OUTPUT_COMMAND_INPUTS`). Still rejected: `minimize`, `maximize`,
`assert-soft` and `:opt.*` options (they change what check-sat answers),
`get-consequences` (a query of its own), `include`, `:error-behavior`, and
`:global-decls true`; the other newly parsed files are satisfiable or
leave the fragments (quantifiers, nonlinear arithmetic, strings). (Since
2026-11-07 the optimization commands are accepted; see the next note.)

**Optimization commands; distincts of Booleans (2026-11-07).** With a soft
assertion or an objective in scope, Z3's `check-sat` runs the optimization
context with the assertions and assumptions as hard constraints
(`cmd_context::check_sat`), and its first check of them is the unsat
answer (`opt::context::optimize`). The exporter now drops `assert-soft`,
`minimize`, `maximize`, and `get-objectives` like the output commands
(`:named` inside one is rejected) and ignores the `opt.*` options, so the
certificate states that the hard assertions are contradictory. A later
unsat that only reports an exhausted Pareto front or box (hard constraints
satisfiable) gets no certificate: the exporter's own solver answers sat
(tested). Of the 90 z3test files with optimization commands, the frontend
rejects 9 now (input-reading or unknown options), and the two unsat
queries in the fragments, `3402.smt2` and `3524.smt2` (QF_LIA with
`assert-soft`), verify (`OPTIMIZATION_INPUTS`). `3524` also needed a Lean
change: its rewrite folds distincts of 8 and 13 Booleans, false by
pigeonhole, and `omega`, tried before `grind` over Int, ran out of
heartbeats on their unfolded pairs (a heartbeat timeout escapes `first`).
Each distinct of three or more Booleans a grind lemma reaches is now
stated false from its first three arguments' pairs (`_bool_distinct3`,
`_boolean_distinct_facts`) and rewritten away by a pre-order `simp only`
before the tactic, also in the attempt that first generalizes div, mod,
and abs atoms (the facts then name them); the minimized QF_LIA input took
80 s and failed, its variant over mod atoms 66 s, both now 1 s
(`test_distincts_of_three_or_more_booleans_are_false`).

**One-argument `+`, `*`, and `distinct` in the clause log (2026-11-07).**
Z3's parser keeps `(+ t)`, `(* t)`, and `(distinct t)` as applications of
one argument. Once an assertion folds to false, sat.smt logs an empty
`(assume)` and then the later assertions unsimplified, so these terms reach
the clause-log replay, which rejected them ("unsupported operator in the
clause log": 8 of 89 unsat inputs of a random QF_LIA generator with Boolean
structure, and LRA, LIRA, UFLIA, array, and UF variants). The replay now
rebuilds them through the API with one argument (`_ONE_ARGUMENT_HEADS`),
which yields the input's own terms; the certificate and Lean already
handled them, since the assertions come from the input. A zero-argument sum
or a sum of a Boolean is still rejected. Division by a zero numeral in such
a tail stays rejected by the fragment check. Tests:
`test_one_argument_sums_products_and_distincts_after_a_false_assertion` in
`test_proof_certificate.py` and its Lean counterpart in
`test_proof_to_lean_arith.py` (`ONE_ARGUMENT_INPUTS`).

**Division-by-zero clauses and decided ites in the clause log
(2026-11-12).** Two more rejections of the same unsimplified assertions,
on 27 of 244 unsat inputs of the random QF_UFLIA generator with zero forms
(`random_instance` in `test_proof_to_lean_uflia.py`, the general and the
simplifier forms with and without a sort); all 27 verify now.

- An Int `div`, `mod`, or `rem` whose divisor the input writes as a
  constant expression, `(- 3)` or `(+ 1 2)`. The rewriter makes it a
  numeral; unsimplified it is none when the arithmetic solver meets the
  term (`found_underspecified` in `sat/smt/arith_internalize.cpp`), which
  then states `(= (div t d) (div0 t d))`, `(= (mod t 0) (mod0 t 0))`, and
  the rem axioms of `(rem t 0)` next to the axioms of the division guarded
  by `(= d 0)`. `div0` and `mod0` are Z3's functions for a division by
  zero, and the replay rejected them ("unsupported operator in the clause
  log: div0"; 25 inputs). The certificate has no term for a division by
  zero (Lean's is total, SMT-LIB's uninterpreted), and no assertion has
  one, so the replay now leaves out the inferred and deleted clauses over
  such a term: an application of `/0`, `div0`, or `mod0`, a `/`, `div`,
  `mod`, or `rem` by a zero numeral, or a definition over one
  (`_Terms.divides_by_zero`). A function the input declares under one of
  those names stays its own: Z3 accepts the declaration only over other
  argument sorts than two arithmetic ones, the log prints both by the bare
  name, and the sorts of an application's arguments tell them apart
  (`ZERO_DIVISION_NAMESAKE_INPUTS`). As with the phantom literals, leaving a
  clause out only removes support for later steps: an inference that needs
  it is not derivable by unit propagation and the log is rejected. An
  assumed clause over such a term is rejected ("the clause log assumes a
  clause over a division by zero"). The guarded axioms stay, over the
  input's own `div` and its `mod`, and Lean proves them. A Real division
  is not affected (the solver simplifies its divisor itself).
- An ite whose condition is the constant true under its negations, `(ite
  true a b)` or `(ite (not (not true)) a b)`. Z3 logs the gate with the
  guard, the negation of a constant, stated as false: `(tseitin false (=
  (ite true a b) a))`. The reconstructor looked for the guard among the
  literals and took the clause for an invalid def-axiom (2 inputs, and 3
  of the 25 above once their logs replay). `_ite_gate_lemma` now proves
  the gate of a condition whose negand is a constant from the equation of
  the case that holds, without a split or a decidability witness
  (`_ite_gate_decided`); the gate of the other branch stays rejected. An
  `(ite false a b)` proved before: its guard is the condition itself.

Only a log short enough to be replayed untrimmed (under 4,096 characters)
shows either: a trimmed log keeps the folded assertion alone. Of the 435
documented inputs of the earlier tests, each put behind a false assertion,
16 that were rejected verify, and the texts of the others are unchanged
(and verify in that form);
still rejected there are `is-A` recognizers written the old way
("unsupported operator in the clause log") and an Int `abs` nested in a
Real term without a logic ("cannot mix Int and Real arithmetic"). Tests:
`ZERO_DIVISION_INPUTS` and `DECIDED_ITE_INPUTS` in
`test_proof_certificate.py` (the pinned log, what is left out and what
stays rejected, symbols of the input named `mod0` and `div0`, the
reconstruction of the decided gates without a Lean run), their Lean
counterparts and `test_decided_ite_gates_without_a_guard_literal` in
`test_proof_to_lean_arith.py`, and `UNSIMPLIFIED_SEEDS` in
`test_proof_to_lean_uflia.py`.

**Integer input through the legacy proof object (2026-10-16).** `--core
legacy` rejected `qf_lia` and `qf_uflia` ("certified through the clause log
only") because theory_lra's integer steps were not inventoried. A probe over
the documented inputs and 200 random instances found no integer rule names:
the legacy core emits the Real hints (`farkas`, `bound`, `implied-eq`,
`triangle-eq`) over Int, plus three shapes of its own. A bare `(_ th-lemma
arith)` with premises is a cut (`lia_move::cut` assigns the derived bound
literal with an empty parameter vector), a bare one without premises is a
div or mod axiom stated as `(or false l)` and resolved with the unit `true`
(the `true-axiom` rule), and a lattice conflict (`lia_move::conflict`, for
example `x + y = 1`, `2x - y = 1`) is labelled `farkas` with coefficients
that do not refute its premises rationally. The exporter now accepts the
integer fragments on this path (opt-in as for the clause log,
`parse_legacy_assertions(..., integer=True)`), keeps the bare steps as the
`arith` hint, strips the coefficients of a `farkas` or `bound` step over Int
that do not re-derive (`_integer_coefficients_certify`, the decision the
clause-log replay makes), and declares Int sorts; the reconstructor accepts
`arith` lemmas with premises and coefficient-free Int `farkas`/`bound`
steps with premises (shape-checked, Lean proves them), renders `true-axiom`
as `True.intro` and lets the unit `true` resolve `false` literals, proves
congruence through `div`, `mod`, and `abs` as a grind lemma, and checks the
nonzero-constant-divisor rule on the nodes the theorem states (the
assertions and their subterms) rather than on every node: Z3's rewriter
cancels the common factor of `(div (* 2 x) (- 2))` through `(ite (= 0 (-
2)) (div (* 2 x) 0) (div (* x 1) (- 1)))`, whose dead branch divides by
zero without reaching the statement (the ite gate helper skips a branch
without a linear form). All 15 documented QF_LIA and 12 QF_UFLIA inputs
verify through the legacy core under the standard axioms, as do the random
instances of every integer generator (see the iteration summary for
counts). Tests: `test_proof_certificate.py` (legacy integer export,
coefficient stripping, parameter validation), `test_proof_to_lean_lia.py`
(`TestLegacyIntegerLeanIntegration`, the `true-axiom` and dead-branch
validation), `test_proof_to_lean_uflia.py`
(`TestLegacyIntegerMixedLeanIntegration`). Still open: the matrix runner's
legacy cell remains propositional-only (z3test change), and no integer
rule name other than the bare `arith` was observed, so `gomory-cut` and
`gcd-test` labels stay rejected until an input emits them.

**Incremental scripts, one query at a time (2026-10-16).** The frontend
accepted exactly one `check-sat` and rejected `push`, `pop`, `reset`,
`reset-assertions`, `check-sat-assuming`, a second query, and any assertion
after the query; 175 of z3test's 951 `regressions/smt2` files are
incremental. Now `proof_certificate.query_snapshot(source, query)` replays
the script with Z3's default scoped declarations (a declaration inside a
popped scope is gone with its assertions; `reset-assertions` is modelled as
Z3's `cmd_context::reset_assertions` does it, removing every assertion but
keeping the declarations and the open scopes, not as SMT-LIB's "pop every
scope") and returns the
declarations, definitions, and assertions in scope at the selected query,
with the query's assumptions (`check-sat-assuming`'s list, or Z3's
`check-sat` with literal arguments) appended as assertions. A script with
one query needs no index; several need `--query N` (or `query=` in the
Python API), and a script without any query is query 0 over its final
state. Both exporters solve the snapshot non-incrementally and record the
index as the certificate field `query` (bundle format version 2); the
reconstructor validates the field, rebuilds the same snapshot from the
original script, binds the certificate's assertions to it as before, and
writes the query into the Lean file's header, so the theorem is a
statement about that query of the script and a certificate pointed at a
different query is rejected. Verbatim z3test inputs now certified:
`incsat` (query 2, propositional, BitVec constants in a later scope),
`t143` (query 1, assumptions through `define-fun`), `3632` (a query inside
`push 1`), `3732` (both queries, QF_UF), `unsatcore` (both queries,
QF_UFLIA, an assumption literal). Tests: `test_proof_certificate.py`
(`_INCREMENTAL`, snapshots, scoping, rejections, CLI), `test_proof_to_lean.py`
(`INCREMENTAL_INPUTS`, the tampered query index), and the Lean integration
tests of `test_proof_to_lean_integration.py`, `test_proof_to_lean_uf.py`,
`test_proof_to_lean_uflia.py`. Still open: `define-sort` (61 of the
incremental corpus files are rejected for it first; accepted since
2026-10-19, see below) and the `global-declarations` option (rejected).

**Propositional rewrites as direct proof terms (2026-10-16).** A Boolean
`rewrite` step was proved by a truth table (a `cases` on every atom's
decidability witness and `decide` per assignment), exponential in the number
of atoms: the legacy core's proof of z3test `3632.smt2` flattens conjunctions
over 13 to 14 atoms and failed on `maxHeartbeats`, so the input was certified
through the clause log only, and the scaling survey above had listed this
cliff since 2026-09-25. `proof_to_lean._PropositionalProver` now proves the
equivalence directly: both sides are read as gates over the atoms (xor, Boolean
`ite`, and `distinct` expanded exactly as the Lean rendering does), each
direction assumes one side, propagates truth values through the gates (one
typed `have` per step, each justified by the immediate operands as the
def-axiom gate proofs are), and where propagation does not settle the other
side it splits on an atom with `Decidable.em` until each branch proves the
side or reaches a contradiction. Double negations are cancelled by
`Decidable.byContradiction` on atoms only (instance synthesis for a compound
proposition of 24 atoms fails), so the lemma takes as parameters exactly the
atoms whose decidability the term uses, the proof stays axiom-free, and the
refutation keeps eliminating the witnesses constructively. The truth table is
the fallback for an equivalence the prover cannot settle (a false one, more
than `_STRUCTURAL_REWRITE_STEPS` steps, or more than
`_STRUCTURAL_REWRITE_CHARS` rendered characters, or up to twice those when a
normalized rewrite's links use their allowance, see "Link allowance of
normalized rewrites": each `have` states its full
proposition, and a parity rewrite over seven atoms renders 2.8 MB that Lean
rejects on heartbeats only after 25 s, whereas its truth table fails in 4 s),
and Lean rejects it as before.
3632 through the legacy core now checks in under a second, axiom-free, as do
flattening, duplicate removal, de Morgan, implication chains, and
distributivity over 24 atoms, a Boolean `distinct` over 8, and xor and ite
nests (`test_wide_boolean_rewrites_are_proved_structurally`). Tests:
`test_proof_to_lean.py` (needed witnesses, the fallback, the structure
expansion) and `test_proof_to_lean_integration.py`.

**Two rejections found by a scaled random stress (2026-10-16).** Random
instances larger than the pinned seeds (six to seven variables or constants,
18 to 24 constraints, nesting depth 3, 40 seeds per generator, both cores,
Lean-checked) found two rejections of inputs Z3 solves; QF_LRA, QF_LIA,
QF_UFLIA, and QF_UF without `ite` had none. (1) The sat.smt arithmetic
solver logs its axiom for a Real division by a numeral, `q = 0 or q * (p / q)
= p`, with its first literal as the constant `true` (the negation of the
false disequality `(= q 0)`, elided from the clause) when a numeral quotient
such as `(/ 1.0 2.0)` inside a ground atom is internalized as a term next to
a conflict at level zero; the replay rejected the hint ("hint literal is not
an arithmetic atom") on 10 of 23 unsat QF_UFLRA instances through the clause
log (the legacy core certified them). `infer` now drops `true` literals from
theory hints before the shape checks (a hint of nothing else stays rejected,
and `false` is still not an arithmetic atom), and Lean proves the unit
equality `2 * (1 / 2) = 1` as any `arith` lemma. (2) The gates of an `ite`
over the uninterpreted sort whose condition is a negation, `(ite (not q) a
b)`, reach the log with the double negation collapsed, `q or (ite (not q) a
b) = a`, which `_ite_gate_lemma` did not recognize ("unsupported or invalid
def-axiom clause") on 5 of 24 unsat QF_UF instances with `ite` terms. The
gate lemma now splits on the condition's innermost negand and proves the
condition and its negation by lifting through the negations (`fun _n0 => _n0
_hc`), so it stays axiom-free and the equally collapsed guards of deeper
negations are covered too. Tests: `test_proof_certificate.py`
(`_LRA_DIV_LOG`, the `true` literal of a coefficient hint),
`test_proof_to_lean_arith.py` (`REAL_DIVISION_AXIOM`, both cores),
`test_proof_to_lean_uflra.py` (`uflra_division_axiom`),
`test_proof_to_lean_uf.py` (`UF_NEGATED_ITE_CONDITION`, both cores,
nested negations, and rejection of a gate with its guard reversed).

**define-sort aliases (2026-10-19).** `proof_certificate.query_snapshot`
accepts `(define-sort name (parameters) sort)` and keeps it in the scope it
is made in, like a declaration. Z3's parser expands every use of the alias
(substituting the parameters) both when the exporter parses the snapshot and
when the z3 executable writes the clause log, so the certificate, the
reconstructor's rebuilt snapshot, and the Lean statement mention only the
expanded sorts, which pass the usual sort checks; no Lean change was needed.
The exporter rejects a malformed definition (no parameter list, a body of
other than one sort, a non-symbol name or parameter) and a repeated
parameter; Z3 rejects an unknown body sort and a name already declared or
defined. Tests: `test_proof_certificate.py`
(`test_define_sort_aliases_are_expanded_and_malformed_ones_rejected`) and
`test_proof_to_lean_uf.py` (`TestDefineSort`: a plain and a parametric
alias checked in Lean, an alias in a popped scope).

**Int theory lemmas over generalized atoms (2026-10-21).** The iter-027
stress input `div` seed 67 (QF_LIA, 547 theory lemmas over `div`, `mod`,
and `abs` by the numerals -3, -2, 2, 3, 4) was the one clause-log
certificate still failing in Lean: a `farkas` step and four `cut` steps
whose literals sum a dozen such atoms hit `maxHeartbeats` in `first |
omega | grind (splits := 64)`. The cause is not the lemma size: `omega`
reads `t / -3` but leaves `t % -3` as an unbounded atom, so every lemma
over a negative divisor fell to `grind`, which splits each `abs` ite and
took 105 s on one cut when given no limit. The atoms are opaque to the
step anyway: a `farkas` or `bound` with coefficients is a combination the
reconstructor re-derived over them (`_check_th_lemma`), and a cut lists
the bounds and the div and mod rows it rests on as literals. So `_grind_lemma`
now proves an Int th-lemma under those hints in two attempts: first the
definitions outside the atoms are unfolded, every `mod` atom gets its
bounds `0 <= m < |k|` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`, through
`Int.emod_neg` for a negative divisor, since 2026-11-12 `Int.emod_lt` with
`decide`, see "Int negations rendered as differences"; the solver fixes these at base level
and omits them from the lemmas it explains, which left one cut unprovable
without them) stated and reverted, the atoms are `generalize`d to fresh
integers, and `omega` (farkas, bound: it closes the linear goal at once)
or `grind (splits := 64)` (cut and the coefficient-free Int farkas or
bound: cutsat proved a twenty-atom cut in a second where omega took two
and a half minutes) decides the linear goal; if that fails, the atoms are
unfolded and the previous proof (gate helpers, `first | omega | grind`)
runs unchanged. `arith` axioms, `euf`, `implied-eq`, and every Real lemma
keep the old proof. Nothing is trusted: `generalize` and the reverted
library facts are ordinary tactics, and a false cut over a `mod` atom
fails both attempts (tested). Seed 67 now verifies in 11 s of Lean; the
other division seeds and the documented inputs are unchanged in time.
Tests: `test_proof_to_lean_lia.py`
(`test_integer_theory_lemmas_generalize_their_opaque_atoms`: the two-branch
text per hint and per atom kind on four documented inputs and seed 67, Real
untouched; `test_wide_division_instance_verifies_over_generalized_atoms`;
the `cut` case of
`test_false_integer_lemmas_without_coefficients_never_publish_a_proof`;
`test_generalized_attempt_falls_through_to_the_unfolded_proof`: the unit
`x >= 3 * (div x 3)` under the `cut` hint, false over the generalized atom
and proved by the fallback, Lean accepting; the `mod` axioms would not do,
the stated bounds prove them generalized).
Not done: a rewrite whose assertion sums a dozen `abs` terms still splits
every ite (`(assert (<= (+ (abs x0) ... (abs x11)) 11))` times out in the
rewrite lemma, not in the theory lemma; done 2026-10-22, next note), and
the fallback itself would still benefit from the `mod` facts (`omega`
would then replace `grind` on negative divisors).

**Lattice lemmas: two million heartbeats (2026-10-23).** The upstream
pull request carrying iterations 26 to 33 (Z3Prover/z3#11276) failed its
Lean step on `test_wide_division_instance_verifies_over_generalized_atoms`:
GitHub tests the branch merged with upstream `master`, and the simplex
changes merged there since the fork's base (pivot-cost and redundant-bound
handling, #11253 and #11256) make the solver search seed 67 differently.
The clause-log proof has 1,032 theory lemmas instead of 547, and one `cut`
of 47 literals (25 distinct) over thirteen `div`, `mod`, and `abs` atoms
with six `mod` bounds exhausted the million heartbeats under
`grind (splits := 64)` in its generalized attempt; the same text verifies
at 1.5 million, and `omega` proves that generalized goal in under a second.
Neither procedure dominates on lattice goals (the note above has the
opposite case, a twenty-atom cut where `omega` took minutes), and trying
one before the other is not an option: a heartbeat timeout is a runtime
exception that Lean's `first` does not catch, so an attempt
`first | (set_option maxHeartbeats 400000 in omega) | grind` failed six
lemmas of this file that `grind` alone proves (observed; the timeout fails
the whole lemma). So `_grind_lemma` now gives a cut or a coefficient-free
Int farkas or bound over generalized atoms (`_lattice_step`) two million
heartbeats (`_LATTICE_LEMMA_HEARTBEATS`); lemmas with coefficients
(`omega`), the unfolded fallback, and every other lemma keep the million.
Nothing is trusted: a heartbeat budget bounds work, and a false
generalized goal still fails and falls through to the unfolded proof
(tested). Checked against a local merge of the fork with upstream
`ac62f5a6a`: seed 67 verifies, and the division seeds, the documented
QF_LIA inputs, and the QF_UFLIA seed-75 file keep their proofs. Tests:
`test_proof_to_lean_lia.py` (the lemma-shape test expects the budget per
hint; the wide seed-67 test asserts it), `test_proof_to_lean_uflia.py`.
Still open: a tactic that races `omega` and `grind` by budget would need an
elaborator catching runtime exceptions (`Lean.Core.tryCatchRuntimeEx`),
hence `import Lean` in every generated file; and the loop's local gate
tests fork `master` alone, so a solver change upstream shows only in
upstream CI.

**Theory rewrites over bridged atoms (2026-10-22).** Z3's rewriter logs
`(abs x)` as `(ite (<= 0 x) x (* -1 x))`, so the `rewrite` step relating
an assertion over twelve `abs` terms to its normal form is a tautology
over 24 ite atoms (the SMT-LIB renderings of `abs`, `ite (x >= 0) x (-x)`,
against the rewriter's form); `omega` splits ite terms, as `grind` does,
so the lemma `first | omega | grind (splits := 64)` hit `maxHeartbeats`
after 30 s while the Farkas lemma over the same atoms verified
generalized (previous note). Theory rewrites now take the same two
attempts as the Int theory lemmas (`_grind_lemma` with
`_opaque_rewrite_tactic`: `omega` over Int, `grind` over Rat), with one
addition: `abs` is keyed as its defining ite (`_real_atom_key`), and
every two atoms of one key among those to be generalized are first
bridged by an equality `have _eA_B : term_A = term_B := by unfold ...;
first | omega | grind` (a two-way split), reverted into the goal so that it
survives as an equation between the fresh variables
(`_atom_bridge_facts`, also applied to the theory lemmas' attempt). A
rewrite that uses an atom's definition (`(ite c t t)` to `t`, a `mod`
folded by its bounds) fails the attempt fast on the small linear goal and
is proved unfolded as before. The 12-`abs` input verifies in 1.3 s of Lean
through the clause log and in 0.9 s through the legacy core (which
rewrites each `abs` to its ite on its own, bridged the same way); the
variant writing `(ite (>= x 0) x (- x))` out verifies too. The condition
of an ite is keyed canonically (`_condition_key`): the atom with its
leading coefficient positive, over Int primitive with the constant
rounded (as the rewriter divides `0 <= 2x` to `0 <= x`), choosing the
complement (over Int `-t + 1 <= 0` for `t <= 0`, over Real the strict
`-t < 0`) with the branches swapped when the leading coefficient is
negative. Before, the strict `(ite (> x 0) x (- x))` was keyed apart from
the rewriter's `(ite (<= x 0) (* -1 x) x)` over Int, because
`_polarity_constraint` tightens `x > 0` to `x - 1 >= 0` before the key
saw a strict relation to flip (review of this change), and `(abs (* 2 x))`
from its ite with the divided condition; both 12-wide variants hit
`maxHeartbeats`, both verify in about a second now, and the Int ite under
an application (`uflia_ite_argument`) gets its argument helper as over
Real. `(ite (<= x 0) -x x)` and `abs x` still have different keys: equal
in value (the branches agree at zero), different atoms. Nothing is
trusted: a forged rewrite `|x| >= 3 <-> 2 <= ite` fails both attempts
(tested), and a wrong key could only cost a bridge the theory tactic
cannot prove. An ite with a branch outside the linear forms (the dead
`div` by zero of seed 77) is opaque to the key, as it was. Tests:
`test_proof_to_lean_lia.py`
(`test_rewrites_bridge_atoms_with_one_key_before_generalizing`: keys and
lemma text on `wide_abs_instance` with and without the ite spelled out,
the strict and the `(* 2 x)` variants bridged, the Int complement keyed
with a swap; `test_wide_abs_sum_verifies_over_bridged_atoms`, both cores
and the strict and scaled variants;
`test_false_bridged_rewrites_are_rejected_by_lean`),
`test_proof_to_lean_uflia.py` (the ite argument helper over Int). All
QF_LRA, QF_UFLRA, QF_UF, QF_UFLIA and Boolean suites and both CI matrix
cells are unchanged in outcome.

**Wide Farkas lemmas over `mod` atoms without the redundant bounds
(2026-10-22).** A random stress run at twice the usual size (seeds 70 to
89 of every generator, both cores) found no rejection but one slow
certificate: `random_division_instance(75, variables=12, constraints=36,
functions=True)` (QF_UFLIA, 2,815 steps) took 48 s of Lean on an idle
machine (140 s under the load of the stress run), of which one `farkas`
lemma of 33 literals (15 of them the div/mod definitional equalities Z3
lists as literals) over 26 `div`, `mod`, `abs`, and application atoms took
27 s (40 to 134 s under load) in its generalized attempt. The cause
was not the width: `omega` proved the same generalized goal in under two
seconds once the 28 `mod` bounds (`_mod_bound_facts`, 0 <= m < |k| for
each of the 14 `mod` atoms) were left out of its context, and `grind`
proved it in two seconds with them. `omega` eliminates a bounded variable
by case analysis over its range, so bounded, redundant facts multiply its
work. The bounds exist for cuts and coefficient-free Int lemmas, which
are shape-checked only and may rest on the base-level bounds Z3 omits;
a `farkas` or `bound` step with coefficients is re-derived over the atoms
alone by `_check_th_lemma` (rounding included), so its generalized goal
holds without them. `_grind_lemma` now states no `mod` bounds for such a
step (`_combination_certified`); cuts, coefficient-free lemmas, and
theory rewrites keep them. The seed-75 certificate verifies in 22 s on an
idle machine (its longest `omega` call 3 s); the lemma text of every other input is
unchanged except for the dropped `have _m`/`revert` lines on coefficient
steps, and the wide seed-67 input and the documented QF_LIA inputs still
verify. Nothing is trusted: the facts were ordinary `have`s and their
absence can only make a proof fail, never succeed wrongly. Tests:
`test_proof_to_lean_uflia.py`
(`test_wide_farkas_lemmas_over_mod_atoms_omit_the_redundant_bounds`:
seed 75 through z3, certificate, Lean kernel; every generalized lemma's
text checked by hint), `test_proof_to_lean_lia.py` (the lemma-shape test
now expects no bounds on coefficient steps). Still open: a direct
Farkas-combination proof term from the coefficients the reconstructor
already holds would make these lemmas independent of `omega`'s
elimination order altogether; the remaining 22 s of the seed-75 file are
spread over its 587 theory lemmas, none above 3 s.

**`cnf` bridges by propagation over opaque atoms (2026-10-23).** The
iter-032 scan left `mathsat/Wisa/xs-05-12-1-4-2-1.smt2` (QF_UFLIA, 720
steps) timing out in Lean with nine theory lemmas failing. All of them
were the exporter's `cnf` bridges: the input is one 3,500-character
assertion (a conjunction of equalities, a 40-way disjunction, and ten
Boolean `ite` terms over Int applications) whose root `ite` terms Z3
clausifies without the `ite` literal, so the 30 assumed gate clauses
(`(not c) or t`, and `c`'s conjuncts distributed over `e`) match no
conjunct and are tied to the assertion by `cnf` lemmas, which
`_grind_lemma` proved by unfolding everything and calling `omega` then
`grind`, both of which split every `ite` and disjunction. Such a clause
follows from its sources propositionally with the theory atoms opaque,
up to Z3's normalization of the atoms themselves (an equality's sides
reordered, a sum's operands reordered, a strict comparison written as
the negation of its complement). `_cnf_lemma` now proves it first by
`Classical.byContradiction` and the gate propagation of
`_PropositionalProver` (iter-018) in a classical mode over the Boolean
structure with every theory atom a leaf rendered by its definition name
(`_boolean_structure(..., leaves=...)`), after stating, as `have`
equivalences the theory tactic proves on its own, a chain of bridges
through the leaves of one constraint key and one bridge between two
complementary keys (`_leaf_bridges`, `_leaf_key`: coprime integer
coefficients, Int bounds rounded, equality sides unordered); the unfolded
`grind` proof stays as the second alternative of `first` and alone when
the prover finds no refutation (the `alldiff` clauses of `uf_ite_alldiff`
need the `ite`'s value). The fallback unfolds what the attempt did not,
and again a formula shared between the clause and the inside of a leaf (a
predicate's Boolean argument), which occurs folded once more when the
leaf is unfolded. Nothing is trusted: the term, the bridges, and
the fallback are checked by Lean. The Wisa file verifies in 13 s of Lean
(was a timeout after 900 s); its text grows from 0.75 MB to 2.7 MB (each
propagation step restates its proposition over the leaf names). Tests:
`test_proof_to_lean.py` (classical prover: bridges, `Classical.em`
splits, no instances), `test_proof_to_lean_lia.py` (`_leaf_key` up to
orientation, scaling, and complement), `test_proof_to_lean_uflia.py`
(documented input `uflia_root_ite_gates`: lemma shape, Lean, and the
fallback forced by a rejected structural term), `test_proof_to_lean_uf.py`
(the `alldiff` bridges stay with `grind`). Through the legacy core the same
input produced the first live `(_ th-lemma smt)` steps: `theory_lra`
restating a held bound in its own normal form (`(>= (+ (* -1 (cnt 1))
(* 1 (cnt 0))) -1)` from `(>= (+ (cnt 0) (* -1 (cnt 1))) -1)`), one
premise each, which the existing path proves as the implication by
`omega`; the legacy test now expects the hint.

**Balanced `Inputs` and normalized rewrites over opaque terms
(2026-10-22).** An end-to-end pass over z3test's `smtlib-sample`
QF_LIA and QF_UFLIA files found two reconstructor limits on inputs Z3
solves in seconds. (1) The outlined proof hands every chunk lemma the
assertions as one conjunction, `Inputs`, and projects assertion k by
field notation; right-nested, assertion k sat under k projections, and
on `20220307-SMPT/BART-PT-002/RF-00.smt2` (1,211 assertions) and
`BART-PT-005/RC-11.smt2` elaborating the chain exhausted `maxHeartbeats`
(a 601-assertion disjunction reproduces it). `Inputs` and its
`And.intro` term are now balanced trees (`_balanced`,
`_balanced_select`), so no assertion is more than log2(count)
projections deep; RF-00 verifies in 7 s of Lean, RC-11 in 33 s.
(2026-11-16: `Inputs` is a structure whose field is that tree, over chunks
of 32 assertions; see "`Inputs` is a structure over chunks of the
assertions".) (2) A
theory rewrite over more than 16 arithmetic atoms is proved atom by atom
and then propositionally over the atoms' names (`_normalized_rewrite`)
only when its linear forms range over variables; `mathsat/Wisa/
xs-05-11-2-5-3-2.smt2` rewrites an `Iff` between two disjunctions of 20
Int equalities over applications of uninterpreted functions, differing in
flattening, order, and orientation, and `grind` on the whole equivalence
split exponentially. The linear forms may now also range over opaque
terms without a formula inside (applications, `div`, `mod`), keyed by
node, provided every atom whose canonical key occurs on one side of the
rewrite only ranges over variables alone (`_normalizable_rewrite`,
`_normalized_atom`). An atom over an opaque term that disappears from
one side means Z3's rewriter reasoned about the term, which the
propositional lemma over abstract atoms cannot: it decides
`(< (mod x 10) 0)` from the bounds of `mod`, and it simplifies inside a
function's arguments, so that the atoms differ by more than their linear
form; such a rewrite goes to `grind` as before. The Boolean structure
above the atoms must consist of connectives and Boolean variables alone,
which the propositional lemma can bind; an `ite` term (the logged form
of `abs`) stays excluded and keeps the iter-030 bridging. The Wisa file
verifies in 5 s. Nothing is trusted: every atom equivalence is a
`grind`-proved `have`, and the propositional lemma is checked by Lean.
Tests: `test_proof_to_lean.py` (`_balanced_select` follows `_balanced`
within its height for every count up to 69), `test_proof_to_lean_wide.py`
(the 601-assertion disjunction outlined, every assertion at most ten
projections deep), `test_proof_to_lean_lia.py` and
`test_proof_to_lean_uflia.py` (wide rewrites over `mod` and over
applications through the normalized path; a wide rewrite deciding a
`mod`-bound atom and a rewrite inside an application's argument stay
with `grind`, all through Lean).

**Normalized rewrites proved by propagation; let-named structures
(2026-10-27).** z3test's `smtlib-sample` QF_LRA
`clock_synchro/clocksynchro_3clocks.main_invar.base.smt2` (the last QF_LRA
Lean failure of the iter-032 scan) failed on one lemma: the propositional
part of a normalized rewrite relating a 74-way left-nested disjunction over
85 atoms (three symmetric groups of conjunctions sharing atoms, 15 copies of
one literal, three conjuncts false by a constant atom, a re-nested
conjunction) to Z3's flattened 48-way form. The projection-only search
(`_propositional_implication`) found no term, since it knew nothing of the
constant atoms, and `grind (splits := 64)` failed on the whole equivalence.
`_normalized_rewrite` now builds the two sides as `_boolean_structure`
structures (a leaf per normalized atom name, a constant for a constant atom)
and proves the lemma with `_PropositionalProver` in classical mode, `grind`
staying as the `first` fallback; `_propositional_implication` is gone. Two
changes to the prover made that term fit: (1) it names every and, or, implies
and iff structure by a `let` inside the term (`_bind`, children first) and
states propositions over the names, with the steps through conjunctions and
disjunctions written so that Lean infers their types (projections,
`And.intro`, `mt` over `And.left`/`And.right`/`Or.inl`/`Or.inr` with the
other operand named, `not_or.mpr`, `Or.elim` over the disjunction's proof),
where a `have` stating its proposition at every level was quadratic in a
nested gate and exhausted the character budget after a thousand steps; (2)
before splitting on an atom it does case analysis on a true disjunction with
two or more undetermined disjuncts (`_case_split`, `Or.elim`), where
splitting on the atoms the 74 disjuncts share branched on every atom before
a case closed and exhausted the step budget. The same term shape serves the
propositional rewrites and the cnf bridges: the parity rewrite over eight
atoms is a 380 KB direct term Lean checks in 3 s (it rendered ten megabytes
and fell back to the truth table), and the clocksynchro cnf lemmas shrink
from 4.8 MB to 2.2 MB. Nothing is trusted: the term is checked by Lean, and
the fallbacks (grind, the truth table) are unchanged. The clocksynchro file
verifies in 23 s of Lean (was `grind` failed after 97 s); a generated input
with its exact Boolean skeleton over fresh bounds fails under the previous
reconstructor and verifies in 9 s now. Tests: `test_proof_to_lean_arith.py`
(`flattening_rewrite_instance`: the direct term with `(Not True)` and the
forced grind fallback, both through Lean; `clock_shaped_rewrite_instance`
through Lean), `test_proof_to_lean.py` (let-named classical prover,
disjunction cases without excluded middle, atom splits where no disjunction
is assumed, parity thresholds), `test_proof_to_lean_uflia.py` (cnf lemma
shape).

**Propagation proofs as tactic scripts over named gates (2026-10-27).**
The iter-032 scan's one QF_IDL Lean failure, z3test's `smtlib-sample`
`Averest/buble_sort/BubbleSort_safe_bgmc007.smt2` (one assertion, a
13,000-node bounded model checking circuit of and, or, not and iff over
Boolean variables with a few difference bounds; 890 steps, one `cnf` lemma),
exhausted its heartbeats three times over. The lemma's head unfolded the
13,000 definitions outside the leaves (`unfold` rewrites the whole goal once
per name: quadratic, the "timeout at `transform`"); without the unfold, the
1.6 MB propagation term of 9,500 `have` steps under 11,000 `let` names timed
out at `whnf` after 400 s, because Lean elaborates a term of nested binders
in time quadratic in their number (every binder abstracts the rest of the
term: a synthetic chain of 1,000 type-free `have`s took nine minutes as one
term and five seconds as tactic lines); and the export itself spent 134 s in
`_Normalizer._compute_key`, sorting nested keys by `repr`. Three changes,
none touching the trust boundary: (1) `_PropositionalProver` emits a tactic
script (`have` lines, `refine` over `Or.elim`/`Iff.intro` with one hole per
case and a bullet each, `exact`; `equivalence`, `implication` and
`refutation` return lines), (2) the cnf lemmas and the propositional rewrites
name the gates by the nodes' own definitions (the `names` of `_structure_names`), so
the proof binds no `let` and the lemma unfolds nothing before the attempt
(Lean unfolds a definition when a step unifies with it, one level per step),
and the steps through conjunctions and disjunctions leave their operands to
unification (`mt (@And.left _ _)`, `Or.inr`, ...) under a `have` typed by
the gate's name, where writing the operands out was O(n) characters per step
through an n-ary gate; the normalized rewrites keep tactic `let`s for their
structures over the abstracted atoms, (3) the replay's assumption keys are
interned forms over child keys (`_Normalizer.ids`/`forms`), linear in the
DAG. The BubbleSort file now exports in 10 s and verifies in about a minute
of Lean (standard axioms); the lemma is a 1.1 MB script of 9,841 steps.
Tests: `test_proof_to_lean_lia.py`
(`test_bounded_model_checking_circuit_verifies_through_one_cnf_lemma`, the
file itself under `lean/python/data`, through Lean),
`test_proof_certificate.py` (interned keys), and the shape tests of
`test_proof_to_lean.py`, `test_proof_to_lean_uf.py`,
`test_proof_to_lean_uflia.py`, `test_proof_to_lean_arith.py` updated to the
script form. Still open: a tactic `let` per structure is itself about 3 ms
in a chain of thousands (8,000 lets and 8,000 steps: 25 s against 9.5 s
without the lets), so a normalized rewrite over thousands of gates would
want definitions too; and the `unfold` of the grind fallback is still one
pass per name (`delta` is one pass for all, tested on the same file).

**Legacy `(_ th-lemma arith unsupported)` over Int (2026-10-21).**
`theory_lra::set_proof_params` labels an LP conflict `unsupported` instead
of `farkas` with coefficients when its own `check_farkas_conflict` fails or
the explanation does not linearize, which is what a lattice conflict (no
integer point on a rationally feasible region) looks like from inside the
solver; the iter-027 stress run found five Int instances rejected for it
("th-lemma without a replayable theory hint: arith unsupported"), and about
one in seventy small random QF_LIA instances carries the label. The step
lists the held literals and concludes `false`, the shape of the
coefficient-free Int `farkas` the exporter already produces when it strips
coefficients that do not re-derive, so `_th_lemma_parameters` now maps the
label to that step over Int (it must list at least one premise and conclude
`false`; otherwise rejected). Nothing is trusted: the reconstructor's shape
check and Lean's `first | omega | grind` prove the refutation as before, and
a tampered variant with unit coefficients is rejected before Lean ("do not
refute"). Over Real the label stays rejected (a Real Farkas step Z3 could
not check is suspect), as does `unsupported nla`. All five stress inputs now
verify through the legacy core, including the `div`/`mod` one whose
clause-log certificate still hits `maxHeartbeats` (BACKLOG). Tests:
`test_proof_certificate.py`
(`test_legacy_unsupported_conflicts_are_left_to_lean_over_int`: parameter
mapping and rejections, the live label on `_LIA_LATTICE`),
`test_proof_to_lean_lia.py` (documented inputs `lia_lattice_conflict` and
`lia_lattice_bounds` through both cores,
`test_legacy_unsupported_label_is_a_coefficient_free_farkas`).

## Boolean and EUF proof infrastructure

### The steps of one unit-propagation lemma's derivation are bound inside it (2026-12-09)

Scale, not breadth: `_Replay.rup` derives a learned clause under the
negations of its literals and discharges them by a `lemma` step, and a step
used twice was an outlined lemma, which restated those hypotheses in its
statement, in a `fun _hyp... =>`, and in every importer's re-application.
Since upstream 1d1e75344 (#11737) that was 45% of QF_IDL plan-21's 86 MB
(28% of DTP_k2_n35_c245_s9's 33.4 MB), and 82% of plan-21's outlined lemmas
under hypotheses serve one `lemma` step's derivation alone. Such a step
(reached by one derivation, every consumer in it: `_derivation_candidates`)
is now bound once inside the block of the lemma step's premise, where the
hypotheses are bound (`_absorbed_steps`, `_step_blocks`): no binders, no
re-application. Chunking still bounds every lemma (`_outline_boundaries`
counts such a shared step once, and a chunk end among them stays an
outlined lemma), and the premise's block counts as one level of
`_NESTED_STEP_DEPTH`. Every step is still a let Lean checks. plan-21:
85,968,907 -> 49,070,895 bytes (hypothesis plumbing 38.8 -> 7.6 MB); DTP:
33,414,610 -> 24,340,600 bytes; `disjunctive_temporal_instance(2)`:
975,486 -> 830,647 bytes. Lean (chains of modules, one Lean at a time):
plan-21 86 modules, 371.5 s, 3.21 GB -> 50 modules, 338.9 s, 3.21 GB
(with its export of about 63 s, still too close to the 10-minute limit for
a test); DTP 34 modules, 165.8 s, 1.87 GB -> 25 modules, 145.0 s, 1.89 GB.
What remains of plan-21's growth (41.5 MB besides the hypotheses, against
16.7 MB in iter-136's 20.4 MB text) is steps. Tests:
`test_proof_to_lean_hypotheses.py`.

### A long unfold is written over lines of 256 names (2026-12-06)

Scale, not breadth: Lean parses a line that is a list of names in time
quadratic in its length, and the fallback of a cnf or theory lemma
(`_grind_lemma`) unfolded every definition its statement reaches on one
line, thousands of names when the statement reaches a circuit asserted as
one formula or a wide or. An unfold of more than 256 names
(`_UNFOLD_LINE_NAMES`) is now written 256 names to a line
(`_unfold_tactic`), the lines after the first at a column past the tactic
block's: column 9 in `_grind_lemma`'s attempts (written at column 7 under
`first`, at column 2 alone), column 4 at the top of the pseudo-Boolean,
rewrite, and opaque-atom lemmas. The same names in the same order, so the
same proofs; shorter lists stay on one line. Unfolds and deltas written
where the column depends on the context (`_linear_unfold`,
`_unfolded_theory_tactic`, the `delta` of a Farkas side, the sign split's
unfold, which is also a theory clause's proof inside a fact's `(by ...)`)
are unchanged; the longest measured, a `delta` of 407 names on the
25,317-character line of a Farkas side in QF_LIA ex2360_2400_100, is part
of 1.3 s of parsing (those writers would need the enclosing block's column
passed down). One Lean at a time with
`-Dprofiler=true`, before -> after (cumulative parsing in parentheses):
QF_IDL MinMax_live_blmc002 (11 lists of 10,015 to 10,027 names) 12.2 s
(9.19 s) -> 4.0 s (0.95 s), 1.08 GB both; BubbleSort_safe_bgmc007 8.4 s
(2.60 s) -> 7.1 s (1.27 s); `denied_disjunction_of_a_true_last_atom(n)`
8,000 3.5 -> 3.0 s, 16,000 8.2 -> 6.0 s, 32,000 23.2 s (11.00 s) -> 14.1 s
(1.72 s), 3.18 GB both; QF_LRA clocksynchro_8clocks.main_invar 14.9 ->
15.6 s (parsing 3.38 -> 2.14 s, the rest within the noise) and
simple_startup_15nodes 18.5 -> 18.6 s. With 32 or 64 names a line
MinMax_live_blmc002 takes 3.9 s (parsing 0.75 s): 256 keeps the lists the
tests grep on one line. Tests: `test_proof_to_lean_long_lines.py`.

### A classical lemma naming many witnesses writes them in place (2026-12-06)

Scale, not breadth: two costs of a wide and gate refuted in the arithmetic
or uninterpreted slice. An outlined lemma there took each decidability
witness it names by its own `let _dfN := Classical.propDecidable F`, one
under the other, so the lemma applying the def_axiom of an and over n
operands (whose chain decides each operand by its witness) nested n lets.
A lemma naming more than 64 witnesses (`_CLASSICAL_WITNESS_LETS`) now
writes each use as `(Classical.propDecidable F)`; below that the lets stay.
The same axioms as before (those the classical slices already report). A
witness used k times is written k times, but it is nearly always used once
in its lemma (54,340 of 54,491 lets in 150 sample texts), and each of the
10 lemmas rewritten in them shrank, one using a witness 26 times. A lemma
binding a name of a witness's shape itself (`have _dN`, an array default
fact) keeps its lets. Separately, `_resolution` compared
every literal of a clause with every unit (quadratic in Python); it now
indexes the units, with the same eliminations, so byte-identical texts.
One Lean at a time, before -> after (as the tests check, a chain of modules
above 8 MB), `denied_conjunction_of_true_equalities(n)` (qf_uf): 3,200
equalities 3.15 -> 3.08 MB, 30.3 s, 3.73 GB -> 8.9 s, 2.08 GB; 6,400 6.38 ->
6.23 MB, failing after 131 s out of heartbeats in that lemma -> 32.0 s, 3.86
GB; 12,800 12.88 -> 12.57 MB (14 modules), failing after 270 s -> 105.4 s,
2.32 GB; reconstruction 14.4 -> 2.2 s at 6,400 and 53.3 -> 4.8 s at 12,800
(export 4.9 and 9.7 s).
`false_conjunction_of_true_atoms(n)` (propositional, texts unchanged):
reconstruction 12.3 -> 0.8 s at 6,400 atoms, 47.8 -> 1.7 s at 12,800. Six
sample texts change (a lemma with 67 to 240 witnesses), and verify in the
same time as before (qlock-4-10-9 226.4 -> 224.8 s as 74 modules,
simple_startup_15nodes 19.5 -> 19.3 s). Tests:
`test_proof_to_lean_wide_and.py`.

### A propositional certificate's decidability witnesses are one bundle (2026-12-06)

Scale, not breadth: costs that grew with the square of the witnesses. The
outlined lemmas of the propositional slice took each decidability witness as
a parameter, `(_dfN : Decidable ...)`, restated those of every lemma they
imported, and the theorem `unsat` introduced each by its own nested
`refute_with_decidable ... fun _dfN =>`; a circuit has witnesses in
proportion to its gates. Now the witnesses are fields of structures of 32
(`Witnesses_cK`, numbered where a lemma first uses them), those of one
structure `Witnesses`; a lemma that needs any takes `(_witnesses : Witnesses
_atoms)`, uses a witness as its projection `_witnesses.cK.dfN`, and imports
another as `proof_step_N _inputs _witnesses`. A theorem per chunk,
`refute_with_witnesses_cK`, nests the chunk's 32 `refute_with_decidable`, and
the theorem `unsat` nests one `fun _wK` a chunk. Still constructive: no
`Classical.choice` is added, and the inline path (below 500 steps) is
unchanged. One Lean at a time, before -> after (as the tests check, a chain
of modules above 8 MB): `and_gate_chain(n)` (`q(i) = (and q(i-1) a(i))`, every
`a(i)`, `(not q(n))`, three witnesses a gate) 400 gates 1.56 -> 1.40 MB,
4.1 s, 1.31 GB -> 3.9 s, 1.11 GB; 1,600 gates 8.70 -> 5.74 MB, 63.6 s, 4.36
GB -> 35.3 s, 2.80 GB; 3,200 gates 24.12 -> 11.57 MB, failing after 218 s out
of heartbeats in the theorem -> 88.0 s, 1.85 GB as 12 modules (about 3,600
bytes a gate at every size). `false_conjunction_of_true_atoms(n)` 3,200 atoms
16.6 s, 3.23 GB -> 8.3 s, 1.71 GB; 6,400 atoms 5.36 -> 4.77 MB, failing after
67.5 s on kernel memory in the theorem -> 20.4 s, 3.31 GB. No sample text has
an outlined lemma with witnesses. Tests: `test_proof_to_lean_witnesses.py`.

### An or of more than 256 disjuncts is defined in chunks (2026-12-05)

Scale, not breadth: a cost that grew with the square of a disjunct's
position. An or was one flat definition at any width, so a proof of it from
its disjunct k, `Or.inr (... (Or.inl d))` k deep (the or gate's short clause
`(or S (not d))`, a cnf lemma's prover, the short gate clause of a
distinct's some_eq), had Lean assign each step's metavariable the rest of
the or. Above `_CHUNKED_OPERANDS` (256) disjuncts an or is now defined as a
wide conjunction is, in chunks of 32 (`formula_N_cK`), each ending in the
next one's name, without tail theorems; `_formula_names` lists the chunks,
so every `unfold` of the or reaches its disjuncts (a cnf lemma's unfolded
fallback alone is rejected without them). The proofs are unchanged. One
Lean at a time, before -> after: `false_disjunction_of_a_true_last_atom(n)`
(`(= q (or a0 ... a(n-1)))`, `(not q)`, `a(n-1)`) 4,000 atoms 2.7 s, 0.75
GB -> 1.6 s, 0.71 GB; 8,000 failing after 7.6 s out of heartbeats -> 3.1 s,
1.05 GB; 32,000 failing after 22.0 s -> 21.6 s, 3.10 GB.
`denied_disjunction_of_a_true_last_atom(n)` (`(or p (not (or a0 ...)))`,
`(not p)`, `a(n-1)`, a cnf lemma) 8,000 atoms 8.1 -> 3.5 s; 32,000 failing
after 49.9 s -> 23.4 s, 3.18 GB. `distinct_under_an_or(120)` failing after
9.8 s -> 5.0 s, 1.48 GB. Texts 1.4 to 2.3% larger (the chunks' names). One
sample text has such an or, QF_LIA ex2360_2400_100 (303 disjuncts): 14.2 ->
12.5 s at 2.90 GB. Tests: `test_proof_to_lean_wide.py`
(`TestDeepDisjunctInjection`, `TestChunkedDisjunctionDefinitions`).

### The and gate's clause is proved by one chain over its operands (2026-12-05)

Scale, not breadth: a cost that grew with the square of an and's width. The
and gate's clause `(or S (not a1) ... (not an))` of an and S below the root
("S holds once each operand does", which the sat.smt core adds) was proved
like every def-axiom clause, a `let _litK` binding each literal's
refutation (an injection K deep into the clause), then S built by
`And.intro` over the operands by contradiction from them. When the literals
after S are the negations of S's arguments in order, as Z3 writes the
clause, `_and_gate_lemma` now proves it by `_not_clause (Or.inl ((chain : _
-> S) (fun _tail => _not_clause (Or.inr _tail))))`, the chain
`and_gate_step _df1 (... (and_gate_last _dfn))` one step an operand, each
proving its operand by its own decidability from the head of the clause's
tail the step before passed on (two helper theorems written once per file
when named, no axioms). The chain is ascribed its S side only, as the
distinct chains are, and Lean unfolds a wide S through its chunks. Nothing
is bound a literal; any other clause keeps the former proof. One Lean at a
time, before -> after: `false_conjunction_of_true_atoms(n)` (`(= q (and a0
... a(n-1)))`, `(not q)`, every `ai` asserted) 300 atoms 0.59 MB, 11.2 s,
1.06 GB -> 0.15 MB, 0.9 s, 0.49 GB; 400 atoms 0.97 MB failing after 6.9 s
out of heartbeats -> 0.19 MB, 1.2 s, 0.54 GB; 3,200 atoms (49.19 MB before)
2.64 MB, 16.6 s, 3.24 GB (8.4 s of it the theorem `unsat`, BACKLOG).
`denied_conjunction_of_true_equalities(n)` (`(or p (not (and (= x0 y0)
...)))`, `(not p)`, every equality asserted) 300 equalities 0.68 MB, 12.2
s -> 0.23 MB, 1.1 s; 400 failing after 7.0 s -> 0.31 MB, 1.5 s, 0.61 GB;
1,600 (13.32 MB before) 1.56 MB, 7.0 s, 1.67 GB. The clause with S last
(which Z3 also writes for small ands, in nodes no refutation seen reaches)
still binds its literals. No sample text has a def-axiom clause over 30
literals, but the chain applies from 2 operands up: it rewrote 219 lemmas
(2 to 29 operands) in 20 sample texts, each 0 to 0.3% smaller (one 2-operand
text 64 bytes larger, the helpers outweighing the lemma), all verified
before and after at the same Lean time and memory (ckt_PROP3_tf_30 18.11 ->
18.05 MB, 19 -> 18 chained modules, 58.6 -> 57.9 s). Tests:
`test_proof_to_lean_wide.py` (`TestWideAndGateClauses`:
400 atoms and 400 equalities, 3,200 atoms and 1,600 equalities slow, within
1,500 bytes an operand and verified; which clauses take the chain).

### The or gate's clause is proved without a binder a disjunct (2026-12-05)

Scale, not breadth: a cost that grew with the square of an or's width in
text and about its cube in Lean. The or gate's clause `(or (not S) d1 ...
dn)` of an or S below the root ("S implies one of its disjuncts", which the
sat.smt core adds) was proved like every def-axiom clause: a `let _litK`
binding each literal's refutation, an injection K deep into the clause, and
then S refuted by one `Or.elim` a disjunct, each under a `fun _tail =>`
nested in the one before. When the literals after `(not S)` are S's
arguments in order, as Z3 writes the clause, `_or_gate_lemma` now proves it
by `_not_clause (Or.inr s)`, s being S by contradiction from `_not_clause
(Or.inl _)`: the clause's tail is S's body, which Lean unfolds once. Nothing
is bound a disjunct, the lemma is about 400 characters whatever the width,
and no axiom is used; any other clause keeps the former proof. One Lean at a
time: `true_disjunction_of_false_atoms(n)` (`(= q (or a0 ... a(n-1)))`, `q`,
every `ai` denied) 300 atoms 0.54 MB, 17.2 s, 1.05 GB -> 0.10 MB, 0.7 s,
0.45 GB; 400 atoms 0.91 MB failing after 6.3 s out of heartbeats -> 0.14 MB,
0.9 s, 0.47 GB; 3,200 atoms (46.5 MB of lemma before) 1.63 MB, 5.1 s, 1.31
GB. `distinct_denied_before_its_pairs(n)` (the or of a distinct's pairs'
equalities, every pair denied) 24 constants 0.52 MB, 15.2 s, 1.02 GB -> 0.14
MB, 0.8 s, 0.48 GB; 30 constants failing after 6.4 s -> 0.21 MB, 1.1 s; 80
constants (3,160 pairs) 2.16 MB, 6.5 s, 1.60 GB. The or gate's other
clauses, `(or S (not dk))`, still inject dk k deep into S, and the and
gate's clause `(or (and a0 ... an) (not a0) ... (not an))` still binds its
literals (BACKLOG; a chain since, see the note above). No sample text has a
def-axiom clause over 30 literals.
Tests: `test_proof_to_lean_wide.py` (`TestWideOrGateClauses`: 400 atoms and
30 constants, 3,200 atoms and 80 constants slow, within 1,200 bytes a
disjunct and verified).

### A distinct's gate clauses are proved by one chain over its pairs (2026-12-05)

Scale, not breadth: a cost that grew with the square of a distinct's pairs.
The alldiff gate clauses of a `distinct` d below the root, `(or d some_eq)`
and `(or (not d) (not some_eq))` (see "`distinct` gate clauses as
def-axioms" below), were proved one disjunct of `some_eq` at a time: with
both held, an `Or.elim` a disjunct, each under a `fun _tail =>` nested in
the one before and refuted by its pair projected from d's root; with both
denied, d built by `And.intro` over each pair's equality injected into
`some_eq`. When `some_eq`'s disjuncts are d's pairs in order, as Z3 writes
it (either orientation each), `_distinct_pairs_chain` now writes either
proof point-free, one helper step a pair (`distinct_or_step` and
`distinct_or_symm`, `distinct_and_step` and `distinct_and_symm`, the last
pair by `id` or `distinct_ne_symm`, written once per file when named; no
axioms), each step taking the pair at the head of the tails of d and
`some_eq` the step before passed on, over the chunks of a wide d. The chain
is ascribed the type of its d side only (`d -> _`, `_ -> d`), so `some_eq` is
matched once, at the end: unascribed, every step's implicit arguments were
metavariables for the next step's (the lemma of 3,160 pairs 10 s); with
`some_eq`'s side ascribed too, every step assigned a metavariable its tail of
`some_eq` (1.2 s, and 6.0 s at 7,140 pairs); now 0.3 s, 0.7 s at 7,140 and
2.4 s at 21,736. Any other `some_eq` keeps the former proofs. On
`distinct_under_an_or(n)` (`(or p (distinct c0 ... c(n-1)))`, `(not p)`, the
last two equal; one Lean at a time): 20 constants 0.28 MB, 10.4 s, 0.78 GB
-> 0.05 MB, 0.5 s, 0.42 GB; 30 constants 1.29 MB failing after 21.4 s out of
heartbeats -> 0.11 MB, 0.7 s; 80 constants (3,160 pairs) 60.98 MB -> 0.77
MB, 3.1 s, 0.89 GB. From 120 constants the text (1.73 MB at 120, 5.32 MB at
209) fails in another lemma, quadratic in the disjuncts of `some_eq`: its or
gate's clause `(or some_eq (not e))` for the last pair, which injects `e`
into `some_eq` by as many `Or.inr` as pairs (`_gate_contradiction`; 1.0 s at
80 constants, 5.2 s and out of heartbeats at 120). No sample text changes
(none has a `distinct` below the root). The covering clause's inputs (every
pair refuted) also go through the tseitin clause of `some_eq`, whose `_litK`
bindings and nested `Or.elim` were quadratic (linear since "The or gate's
clause is proved without a binder a disjunct" above). Tests:
`test_proof_to_lean_wide.py` (`TestDistinctGateClauses`: 30 and 80
constants within 600 bytes a pair and verified, and each helper verified on
inputs that write the pairs' equalities first, flipped or not).

### An euf lemma is proved by the path of its congruence closure (2026-12-05)

Scale, not breadth: a cost that grew with the square of a conflict. An euf
th-lemma is a conflict of Z3's egraph (its clause negates the equalities
the egraph merged and states one equality they imply), and `_grind_lemma`
proved it by `unfold` of everything the clause reaches, a `_t` fact per
store, and `grind`, in heartbeats about the square of its literals (a chain
of n stores between two reads, `store_chain_source(n)`: 5,000 thousand at 83
literals, 50,000 at 243, beyond the lemma's 1,000,000 at 963). Now
`_congruence_proof` computes the congruence closure in Python first: a
union-find with a proof forest over the clause's terms and the arguments of
their reads, stores, function applications, sums, differences, and
products, the refuted equalities merged, then every two applications of one
function whose arguments are merged. When a positive equality's sides end
in one class, the lemma's first alternative is the forest's path between
them: `Eq.trans` over the edges, a refuted equality its binder, a
congruence one `congrArg` per changed argument over an explicit function of
it (binder typed), ascribed with the two folded names. The clause is the
`classical_or_intro` chain of the `lemma` steps (in pieces above 256
literals, `congruence_N_*`), where a refuted equality is bound as the
equality (`classical_not_intro`, by cases on the classical witness, so the
same axioms). Nothing is unfolded but by unification, and the grind proof
stays the fallback: it is taken when there is no such equality (a conflict
over Booleans, a distinct, or two values; 2,090 of the 22,345 euf lemmas of
the 84 sample texts up to 15 MB, QF_AX, QF_AUFLIA, QF_UF, QF_UFLIA) or when
the path passes 64 nested congruences or 1,000 characters a literal (none in
the sample: at most 9 and 308). Lean accepts all 20,255 attempts of those
texts with their fallbacks removed. The text grows (168.8 -> 187.6 MB over
the 84 files, the attempts next to the kept fallbacks), Lean's time falls:
`store_chain_source(480)` 1.46 MB failing after 200 s -> 1.64 MB in 4.4 s
at 1.20 GB; storecomm_t3_pp_sf_ai_00060_005 49.9 s at 3.60 GB -> 20.9 s at
2.37 GB; swap_t1_pp_sf_ai_00010_008 385.7 s at 2.66 GB -> 184.7 s at 0.80
GB (42.7 -> 57.4 MB); storecomm_t2_np_nf_ai_00050_007 122.6 -> 35.4 s; the
QF_UF and QF_UFLIA texts 15 to 22% (iso_brn043 22.5 -> 17.5 s). Dropping
the fallback where an attempt is written would take the 84 texts to 141.6
MB. Tests: `test_proof_to_lean_congruence.py` (`TestWideCongruenceLemmas`:
the 243- and 963-literal chains and the storecomm file's widest lemmas
within 40 thousand heartbeats a literal; `TestCongruenceProofs`: nested,
Int, and Boolean-argument congruences accepted without the fallback, and
the conflicts left to grind).

### A wide false disjunction's refutations are written in their use (2026-12-05)

Scale, not breadth: a cost that grew with the square of a clause. The
propositional prover refuted every disjunct of a false disjunction by a
`have` of its own, from a tail bound every 32 disjuncts by up to 31 steps of
`mt (@Or.inr _ _)` (`_refuted_tails`, the false-`or` branch of
`_PropositionalProver._consequences`). A tactic block's `have` is checked
under all those before it: on `wide_clause_under_a_unit(n)`, whose cnf
lemma refutes the n + 2 disjuncts of its negated clause and takes b out of
the true clause against them (see "A wide true disjunction is cut
point-free" below), the lemma bound 1.07 names a bound (1,704 at 1,600
bounds, 39 of the certificate's 44 s), and past about 2,450 bounds its
structural proof exceeded `_STRUCTURAL_REWRITE_CHARS` and the grind
fallback failed. Over more than `_AND_ELIM_STRIDE` disjuncts a tail is now
bound every `_REFUTED_STRIDE` (8) disjuncts, and each disjunct's refutation
(at most 8 steps of mt) is written in its use when the proof uses it once
(`_needed_lines`, which already dropped the unused steps); a refutation
used twice, or by a branch of a case split, keeps its `have`. The
point-free cuts of `_resolve_disjunct` take a `have` every 16 applications
when their refutations are written in place. The lemma binds 0.19 names a
bound and is 155 bytes a bound (was 400). Narrower disjunctions are
unchanged. Measured 2026-12-05, base and new texts one after the other
(`state/iter-146/scratch/run_slice.py`, one file, `--memory=8192`; the base
rows at 2,400 and 3,200 bounds are the test generator's of the same day):

| bounds | 400 | 800 | 1,600 | 2,400 | 3,200 |
| --- | --- | --- | --- | --- | --- |
| Lean text, before -> after | 0.72 -> 0.62 MB | 1.46 -> 1.26 MB | 2.94 -> 2.54 MB | 4.44 -> 3.83 MB | 4.70 -> 5.12 MB |
| cnf lemma's names, before -> after | 429 -> 77 | 854 -> 152 | 1,704 -> 302 | 2,554 -> 452 | grind alone -> 602 |
| Lean, before | 4.3 s, 0.95 GB | 11.6 s, 1.68 GB | 45.4 s, 3.63 GB | 102.5 s, 6.25 GB | FAILS after 100.0 s, 8.01 GB |
| Lean, after | 2.7 s, 0.73 GB | 5.1 s, 1.12 GB | 11.6 s, 2.04 GB | 21.4 s, 3.05 GB | 51.3 s, 2.97 GB |

Seven of the 152 sample texts change, each a little shorter (QF_LRA
clocksynchro_3clocks and _8clocks, simple_startup_15nodes; QF_UF iso_brn043;
QF_IDL PO4-10-PO4, qlock-4-10-8 and -9: one to 29 rewrites, cnf lemmas, or
sweep links each, the largest change 171 kB of PO4-10-PO4's 20.9 MB); each
verifies as before with the grind fallbacks of its changed declarations
dropped, in the same time and memory as the base text. Tests:
`TestWideClauseRefutation` in
`test_proof_to_lean_wide.py` (at most a name for every two bounds at 100 and
400 bounds, the 100-bound lemma checked without its fallback; 3,200 bounds
verify, slow tier), `test_disjuncts_of_a_wide_false_disjunction_are_refuted_from_tails`
in `test_proof_to_lean_arith.py`, and the `_needed_lines` cases of
`test_prover_drops_splits_and_steps_the_proof_does_not_use`.

### A wide `lemma` step's clause is proved in pieces of 32 literals (2026-12-05)

Scale, not breadth: a cost that grew faster than the clause. A `lemma` step
of an outlined classical lemma proves its clause as one chain of
`classical_or_intro` (`_cases_lemma`, see "A lemma step proves its clause
literal by literal" below), and each level's implicit arguments are the rest
of the clause and of the refutation's type, so Lean assigns terms the
clause's size at every level. On `pinned_negated_distinct_source(n)`
(QF_LIA; its widest learned clause has n(n-1)/2 - 1 literals) the widest
step's own declarations needed 6.7, 9.4, and 16.3 thousand heartbeats a
literal at 779, 1,539, and 3,159 literals, and at 100 terms (4,949 literals)
the kernel stopped at its memory cap, "(kernel) excessive memory consumption
detected". Over more than `_CHUNKED_OPERANDS` (256) literals the clause is
now proved in pieces of `_AND_ELIM_STRIDE` (`_cases_lemma_pieces`):

    private def clause_N_rK (_atoms ..) : Prop := (Not L32K) -> ... -> (Not L32K+31) -> (clause_N_r(K+1) _atoms ..)
    private def clause_N_tK (_atoms ..) : Prop := (Or L32K (... (Or L32K+31 (clause_N_t(K+1) _atoms ..))))
    private theorem clause_N_pK (_atoms ..) : (clause_N_rK _atoms ..) -> (clause_N_tK _atoms ..) :=
      (classical_or_intro ... (classical_or_intro (clause_N_p(K+1) _atoms ..)) ...)

the last piece ending in False, the clause's last literal, and
`classical_by_contradiction`. The step is `(clause_N_p0 _atoms ..
(fun _n0 ... => (_step_P ...)))`, the refutation it applied the chain to
before, whose binders now take their types from `clause_N_r0`; unfolded,
`clause_N_t0` is the clause's own definition. The step's statement, its
premise, and every other declaration stay as they were, and no implicit
argument holds more than a piece. The pieces' declarations are about 102
bytes a literal (the chain was 33). The widest step's own declarations now
need 2.2 thousand heartbeats a literal: 3,297 to 3,385 at 1,539 literals
(14,140 to 14,901 before) and 10,405 to 10,945 at 4,949, whose cut verifies
in 13.0 s (before: rejected after 186.6 s at 10.88 GB). Measured 2026-12-05, base and new texts
one after the other (`scripts/check_lean.sh` through
`state/iter-137/scratch/chain_one.py`, texts above 8 MB as chains of 1 MB
modules; the base row at 100 terms is the test generator's of the same day):

| terms (widest step) | 40 (779) | 56 (1,539) | 80 (3,159) | 100 (4,949) |
| --- | --- | --- | --- | --- |
| Lean text, before -> after | 1.36 -> 1.49 MB | 2.71 -> 2.97 MB | 5.58 -> 6.14 MB | 8.83 -> 9.70 MB |
| Lean, before | 5.1 s, 1.41 GB | 20.2 s, 3.06 GB | 134.8 s, 5.79 GB | FAILS after 205.8 s, 10.02 GB (kernel memory) |
| Lean, after | 3.3 s, 1.02 GB | 6.2 s, 1.62 GB | 27.1 s, 2.54 GB | verifies as 10 modules, 49.2 s, 1.06 GB |

Narrower clauses keep the one chain: the widest `lemma` step of the sample
texts saved on 2026-12-04 has 146 literals (154 in the sample of
2026-11-17, below), so no sample text changes. Tests:
`test_proof_to_lean_wide_lemma.py` (the widest step's own declarations
within 8 thousand heartbeats a literal at 1,539 and 4,949 literals, each
declaration of its pieces within 400 thousand at 1,539 literals, the
100-term certificate, the pieces over clauses of 257, 288, and 319
literals). Each piece's declarations need 137 to 143 thousand heartbeats at
779 literals, 140 to 144 at 1,539, and 135 to 146 at 4,949: the per-literal
budget alone, set on each declaration, bounds only the heaviest (the step's
theorem or the clause's definition), and would pass pieces whose cost grew
with the clause; with the tails written out instead of named, the
per-piece budget fails and the per-literal one passes.

### The De Morgan rewrite of a negated distinct, one theorem per chunk (2026-12-04)

Scale, not breadth. The rewrite of `(not (distinct x0 ... xn-1))` into the
disjunction of its pairs (`_negated_distinct_rewrite`) was one tactic block,
one `refine` per pair, each over the rest of the unfolded goal: linear text,
but Lean's cost was the square of the pairs, and at 80 terms (3,160 pairs)
it ran out of the default 200,000 heartbeats, the only error of the
certificate. Over a distinct defined in chunks (more than 256 pairs) the
disjunction's tails are now defined at the same pairs (`rewrite_N_dK`, each
ending in the next one's name) and each chunk's steps are a theorem of their
own, `rewrite_N_pK : (Not chunk K) iff rewrite_N_dK`, proved from the next
one; `rewrite_N` is `rewrite_N_p0`, as `rewrite_N_d0` unfolds to the right
side's own flat definition (since 2026-12-05 itself defined in the same
chunks, see "An or of more than 256 disjuncts is defined in chunks").
Narrower distincts keep the single block.
`pinned_negated_distinct_source(n)`, the rewrite cut out with the
definitions it names (`declaration_closure`): its own declarations need 231
to 239 thousand heartbeats at 40 terms (about 23,000 before) and 631 to 662
at 80 (the definitional unfolding of `rewrite_N`); the costliest
declaration of the cut is now the right side's flat definition (1,056 to
1,094 at 40 terms, 4,184 to 4,300 at 80). The whole 80-term certificate
(5.58 MB, was 5.45) verifies in 128.1 s at 5.79 GB (failed after 131.9 s at
5.77 GB). No sample text has a negated-distinct rewrite. Tests
(`test_proof_to_lean_lia.py`): `test_negated_distinct_rewrite_stays_within_a_linear_heartbeat_budget`,
`test_negated_distinct_rewrite_with_a_one_pair_last_chunk_verifies`,
`test_a_negated_eighty_term_distinct_verifies` (slow tier).

### A wide true disjunction is cut point-free, a stride to a `have` (2026-12-04)

Scale, not breadth: a cost that grew faster than the text. The
propositional prover's step "a true or with every disjunct but one refuted"
(`_PropositionalProver._consequences`) was one Or.elim chain,

    (Or.elim _f829 (fun _g => _g) (fun _tail => Or.elim _tail (fun _g => absurd _g _f29)
      (fun _tail => ... (fun _g => absurd _g _f828))))

a `fun _tail =>` per disjunct, each binder under all the ones before it.
On `wide_clause_under_a_unit(n)` (`(and (not b) (or b (<= 1 x0) ...) (< x0 1)
...)`, whose cnf lemma takes b out of the clause with every bound refuted)
Lean took 6.4, 34.9, and 357.0 s at 400, 800, and 1,600 bounds, though the
text is linear (0.74, 1.49, 3.00 MB). Over more than `_AND_ELIM_STRIDE`
disjuncts the step is now `_resolve_disjunct`: one application per refuted
disjunct, `Or.resolve_left` for those before the true one,
`resolve_second` (`p \/ (q \/ r) -> Not q -> p \/ r`, a helper theorem
written once before the lemmas when one names it, no axiom) for those after
it, and `Or.resolve_right` for the last, a `have` every 32 applications.
With the applications in one term (a scratch rewrite) the 1,600-bound
certificate still took 90.5 s: each application's implicit arguments are
the tails left. In pieces it verifies in 4.0, 11.0, and 42.9 s at 400, 800,
and 1,600 bounds (0.95, 1.69, 3.61 GB, was 1.06, 2.12, 5.30). Narrower
disjunctions keep the chain: one sample text changes (QF_UF iso_brn043, a
49-disjunct step in a rewrite lemma; 22.5 s at 2.15 GB as before). Heartbeats
do not see this cost, so the tests pin the text's shape (`fun_nesting`, at
most 64 binders nested in a line) and the 1,600-bound certificate within
180 s (`TestWideDisjunctionElimination` in `test_proof_to_lean_wide.py`).

### A wide unit resolution keeps its literals where they are (2026-11-17)

Scale, not breadth: a cost that grew with the square of a clause's width. A
unit resolution that keeps literals of its clause (Z3 logs a clause it
simplified under units; the replay ties it to its source by one such step)
was a case split per kept literal, each injected at its position in the
conclusion:

    (Or.elim (_step_8.resolve_left _step_5) (fun _literal => (Or.inl _literal))
      (fun _tail => (Or.elim _tail (fun _literal => (Or.inr (Or.inl _literal)))
        (fun _tail => (Or.elim _tail (fun _literal => (Or.inr (Or.inr (Or.inl _literal)))) ...

one `Or.inr` per literal before it, 8 bytes times half the square of the
kept literals, for a proof that is the identity on each of them. Measured
before changing anything, on one assertion `(and (not b) (or b (<= 1 x0) ...
(<= 1 x399)) (< x0 1) ... (< x399 1))`: the step that cuts `b` is a line of
745 kB in a text of 1.57 MB, and the outlined lemma that holds it runs out
of the default 200,000 heartbeats at `isDefEq` (Lean rejects the file after
17 s); at 200 bounds the line is 192 kB and the file verifies in 8.1 s.

When the conclusion is the clause without the cut literals, in the same
order, and keeps more than eight of them, the step is now written by
`_ordered_resolution`, and no literal moves:

    (_step_8.resolve_left _step_5)
    ((Or.imp_right (Or.imp_right (resolve_first _step_5 id))) _step_8)
    ((Or.imp_right (resolve_rest (resolve_first _step_5 _step_6))) _step_8)

for `b` cut off `(or b l1 ... ln)`, off `(or l1 l2 b l3 ... ln)`, and `b`
and `c` cut off `(or l1 l2 b c)`. Literals cut in front are resolved away
by field notation, as they were, and with no cut left the proof at hand is
the conclusion as it stands. Cuts further on are one function applied to
that proof, composed literal by literal without a binder: `Or.imp_right`
passes over a kept literal, `resolve_first` cuts one and hands the rest to
its second argument (`id` after the last cut), and `resolve_rest` cuts
everything after the last kept literal by a refutation of those literals.
The two helpers are theorems written once in a text that names them,

    private theorem resolve_first {p q r : Prop} (n : Not p) (f : q -> r) : p \/ q -> r :=
      fun h => f (h.resolve_left n)
    private theorem resolve_rest {p q : Prop} (n : Not q) : p \/ q -> p :=
      fun h => h.resolve_right n

and depend on no axiom (the propositional slice stays axiom-free). A cut
literal `(not p)` whose unit proves `p` is refuted by `(not_not_intro u)`,
a false literal by `not_false`. The text is 14 bytes and a parenthesis for
a kept literal that is passed over and about 25 bytes for a cut.

A function per cut was tried first (`(fun _tail => ...)`, each under the
ones before it): Lean elaborates such a function only once the proof it is
applied to is known, and a 200-literal clause with every other literal cut
ran out of heartbeats after 12 s at 3.1 GB, where the case splits verify in
2 s. Composed without binders the same step takes 0.7 s.

Resolutions that keep at most eight literals (nearly all: of the 5,200
case-split resolutions in the 73 sample texts with outlined `lemma` steps,
5,164 keep two literals and 14 keep nine or more) or
keep them in another order (a reordered or factored conclusion, a double
negation read through) are case splits as before, so that the texts of the
sample change in six files only. The limit is `_RESOLUTION_SPLITS`. (Over
all 152 sample texts that export, a larger set than the 73 surveyed, the
resolutions rewritten are 15, keeping 10 to 76 literals; see below.)

Measured on 2026-11-17 (`scripts/check_lean.sh`, `--memory=8192`, one
`lean` process at a time; wall time, largest resident size of one process;
texts above 8 MB as chains of 1 MB modules; "before" is the exporter of
fork master 336498c4c on the same certificate).

The generated family above, n bounds kept (Z3's clause log; the cut is in
front, so the step is the clause's tail, a line of 43 to 57 bytes):

| bounds kept | 200 | 400 | 800 | 1,600 |
| --- | --- | --- | --- | --- |
| line of the step, before | 192 kB | 745 kB | 2.93 MB | 11.62 MB |
| text, before -> after | 0.63 -> 0.44 MB | 1.57 -> 0.82 MB | 4.59 -> 1.66 MB | 14.97 -> 3.35 MB |
| Lean, before | verifies in 8.1 s at 0.98 GB | FAILS after 16.7 s at 1.47 GB: the step's lemma out of heartbeats | FAILS after 60.7 s at 3.01 GB: the same | not checked |
| Lean, after | verifies in 4.5 s at 0.75 GB | **verifies in 10.4 s at 1.13 GB** | **verifies in 48.7 s at 2.26 GB** | **verifies in 408.0 s at 5.55 GB** |

What is left grows faster than the clause: the cnf lemma that ties the
simplified clause to the assertion states a bridge per bound (800 facts at
800 bounds; the `refine` that takes them is 20 s of the 49). Not part of
this change.

Hand-made certificates over `(or p0 ... p(n-1))` (the generator of the
tests, `wide_resolution`: cuts anywhere, so the function form):

| clause | cut | before | after |
| --- | --- | --- | --- |
| 400 literals | the middle one | 0.87 MB; FAILS after 7.4 s at 1.12 GB (heartbeats) | 0.13 MB; verifies in 1.0 s at 0.47 GB |
| 800 | the middle one | 3.31 MB; FAILS after 8.9 s at 1.95 GB | 0.39 MB; verifies in 1.3 s at 0.61 GB |
| 1,600 | the middle one | 12.39 MB; not checked | 0.80 MB; verifies in 2.5 s at 0.86 GB |
| 200 | every other one | 0.11 MB; verifies in 1.9 s at 0.49 GB | 0.06 MB; verifies in 0.6 s at 0.43 GB |
| 400 | every other one | 0.32 MB; verifies in 13.5 s at 0.73 GB | 0.13 MB; verifies in 1.0 s at 0.47 GB |
| 800 | every other one | 1.10 MB; FAILS after 7.0 s at 1.25 GB | 0.37 MB; verifies in 1.6 s at 0.62 GB |
| 1,600 | every other one | 3.69 MB; not checked | 0.78 MB; verifies in 3.3 s at 0.85 GB |

Sample files. All 152 files of z3test's `smtlib-sample` that export were
exported again and reconstructed with both exporters: 146 texts are the
same byte for byte, and six differ, only in 15 resolutions that cut in
front and keep 10 to 76 literals (332 kB before and 1.1 kB after; no sample
step needs the function form). All six were checked with both texts, back
to back:

| file | steps rewritten; most literals kept | before | after |
| --- | --- | --- | --- |
| QF_IDL `ckt_PROP1_tf_10` | 1; 10 | 0.85 MB; verifies in 2.7 s at 0.95 GB | 0.85 MB; verifies in 2.6 s at 0.96 GB |
| QF_IDL `ckt_PROP1_tf_20` | 1; 20 | 9.64 MB; verifies as 10 modules in 30.5 s at 0.88 GB | 9.64 MB; verifies as 10 modules in 30.6 s at 0.88 GB |
| QF_IDL `ckt_PROP3_tf_30` | 1; 30 | 18.16 MB; verifies as 19 modules in 58.4 s at 0.92 GB | 18.16 MB; verifies as 19 modules in 58.2 s at 0.92 GB |
| QF_IDL `PO4-10-PO4` | 10; 76 | 23.52 MB; verifies as 24 modules in 78.7 s at 0.95 GB | 23.21 MB; verifies as 24 modules in 75.9 s at 0.95 GB |
| QF_IDL `qlock-4-10-8` | 1; 32 | 38.82 MB; verifies as 39 modules in 135.7 s at 0.99 GB | 38.81 MB; verifies as 39 modules in 135.2 s at 0.99 GB |
| QF_IDL `qlock-4-10-9` | 1; 36 | 77.83 MB; verifies as 78 modules in 252.2 s at 1.14 GB | 77.83 MB; verifies as 78 modules in 251.7 s at 1.14 GB |

Their cost does not move: the lines were 0.3 MB of 169 MB.

### A lemma step proves its clause literal by literal (2026-11-17)

Scale, not breadth: the largest texts of z3test's `smtlib-sample` that
verify (QF_IDL `vlsat3_c27`, 141 MB; the QF_UF `gensys_*` files, 32 to 195
MB; the QF_AUFLIA swap files, 36 to 124 MB) take Lean 3 to 10 s per MB, as
chains of 1 MB modules, so their cost is their text.

What dominated, measured before changing anything on the texts of
2026-11-16: the lines of the `lemma` steps, which discharge the hypotheses
of a subproof into the clause of their negations. A step was a proof by
contradiction with the negated clause, each hypothesis refuted through it:

    (classical_by_contradiction (fun _not_clause => (_step_4439
      (classical_by_contradiction (fun _literal => _not_clause (Or.inl _literal)))
      (fun _literal => _not_clause (Or.inr (Or.inr (Or.inr (Or.inl _literal)))))
      ...)))

with one `Or.inr` per literal before the hypothesis's own: the square of the
clause's width up to 32 literals, and about 200 bytes a literal above (the
refutations start from tails of the negated clause bound every 32
literals). Over all 152 sample files that export these lines were 316.6 of
2,149 MB of Lean: 38.8 of the 141.4 MB of `vlsat3_c27` (7,539 steps, clauses
of up to 110 literals), 13 to 21% of the `gensys_*` texts, 16 to 18% of the
three largest swap texts.

In the outlined lemmas of the arithmetic and uninterpreted slices, which
are classical already, a step is now one chain (`_cases_lemma`):

    (classical_or_intro (classical_or_intro classical_by_contradiction)
      (fun _n0 _n1 _n2 => (_step_7 _n2 (classical_by_contradiction _n0) _n1)))

One function takes a refutation of every literal to False: the premise
applied to them in the order of its hypotheses, `_nK` itself for a
hypothesis `(not l)`, the proof by contradiction from `_nK : Not (Not h)`
for a hypothesis h whose literal is `(not h)`; a literal that discharges no
hypothesis is bound as `_`. One helper theorem,

    private theorem classical_or_intro {p q r : Prop} (g : r -> q) (f : Not p -> r) : p \/ q :=
      @Decidable.byCases p (p \/ q) (Classical.propDecidable p) (fun _p => Or.inl _p) (fun _n => Or.inr (g (f _n)))

turns the function's first binder into the clause's first literal and
leaves the rest to g, the chain of the remaining literals, which ends in
`classical_by_contradiction` for the last. The chain names no formula
(each follows from the clause the step states) and nests no binder. A
literal costs about 33 bytes when its hypothesis is its negation and 29
more when it negates its hypothesis (the proof by contradiction): over the
158,787 chains of the sample, 42.5 bytes a literal (32.6 on `vlsat3_c27`,
37.2 on `gensys_icl1079`, 58.7 on `swap_t1_pp_sf_ai_00010_008`). Nesting a
binder was tried first (`classical_or_intro (fun _n0
=> classical_or_intro (fun _n1 => ...))`, each literal's refutation bound
under the ones before): the two lemmas over 779 and 512 literals of a
negated 40-term distinct took Lean 22 s more that way (27.8 s for the file
against 5.2 s; 5.6 s through the negated clause).

Lemmas that are not classical keep the proof through the negated clause,
which needs one decidability witness, the clause's: the propositional
slice, whose lemmas take their witnesses as parameters so that it stays
axiom-free, and refutations of at most 500 proof steps, which are not
outlined. The helper depends on the axioms `classical_by_contradiction`
depends on (those of `Classical.propDecidable`) and no other. Nothing else
changes: the same premise is applied to refutations of the same literals,
and Lean checks each chain against the clause its step states.

Measured on 2026-11-17 (`scripts/check_lean.sh`, `--memory=8192`, one
`lean` process at a time; wall time, largest resident size of one process;
texts above 8 MB as chains of 1 MB modules). All 152 sample files that
export were exported again and reconstructed with the exporter before and
after on the same certificate: 79 texts are the same byte for byte, and 73
differ only in the lines of the `lemma` steps and the helper theorem.
Together the 152 texts go from 2,149 to 1,930 MB (the lemma lines from
316.6 to 97.1 MB) and their reconstruction from 389 to 361 s. Checked with
both exporters the same day:

| file | `lemma` steps; widest clause | their lines | before | after |
| --- | --- | --- | --- | --- |
| QF_IDL `vlsat3_c27` | 7,539; 110 | 38.84 -> 7.39 MB | 141.38 MB; verifies as 142 modules in 534.1 s at 1.15 GB | 109.93 MB; verifies as 110 modules in 353.6 s at 1.14 GB |
| QF_AUFLIA `swap_t1_pp_sf_ai_00010_008` | 2,369; 41 | 4.48 -> 1.78 MB | 35.69 MB; verifies as 36 modules in 332.2 s at 2.66 GB | 32.99 MB; verifies as 33 modules in 318.1 s at 2.66 GB |
| QF_UF `gensys_icl1079` | 3,335; 48 | 4.75 -> 1.50 MB | 31.73 MB; verifies as 32 modules in 111.3 s at 0.95 GB | 28.48 MB; verifies as 29 modules in 94.7 s at 0.95 GB |
| QF_UFLIA `xs-11-18-3-3-4-1` | 908; 17 | 1.16 -> 0.54 MB | 6.99 MB; verifies in 27.8 s at 2.49 GB | 6.38 MB; verifies in 26.0 s at 2.26 GB |

The 55 changed texts of at most 25 MB were all checked after the change:
54 verify, in 1,541 s together where their last measurements (2026-11-13
to 2026-11-17) sum to 1,562 s, and QF_AUFLIA `dlx-regfile` fails in its cnf
lemma as before (7.52 MB where it was 8.54, so it is one file now and not
a chain: the failure is reported after 73 s at 3.04 GB). Of the 18 changed
texts above 25 MB six were checked: the three in the table and, after the
change only, QF_IDL `qlock-4-10-8` (38.8 MB, 145.2 s as 39 modules; 159.0
s on 2026-11-17 before it), QF_UF `gensys_brn023` (29.4 MB, 104.0 s; 127.8
s on 2026-11-14), and `gensys_icl388` (40.6 MB, 148.6 s; 175.5 s on
2026-11-14). Review and integration checked five more, again after the
change only and against their last measurements: `gensys_icl665` (46.3
MB, 154.6 s as 47 modules; 214.1 s on 2026-11-14), `gensys_brn1262` (55.0
MB, 181.9 s as 55 modules at 1.17 GB; 233.5 s on 2026-11-14),
`qlock-4-10-9` (77.8 MB, 251.5 s as 78 modules at 1.14 GB; 321.8 s on
2026-11-17 before the change), QF_AUFLIA `swap_t3_pp_sf_ai_00009_006`
(68.3 MB, 590.5 s as 69 modules at 2.76 GB; 676.3 s on 2026-11-14), and
`gensys_icl565`, which had not been checked in Lean before: 105.5 MB (125.4
before the change), it verifies as 106 modules in 320.9 s at 1.11 GB. The
other 7 (five `gensys_*` files, two swap files) are 9 to 12% shorter and
were not checked again. The sample: 152 of 175 files export, 146 verify
(145 before, and `gensys_icl565`), 1 fails, 5 were not checked.

Generated: `(not (distinct x0 ... xn-1))` with every `xi` pinned, whose
proof refutes each pair (`pinned_negated_distinct_source`; three `lemma`
steps, the widest over all pairs but one):

| terms; pairs | 20; 190 | 40; 780 | 56; 1,540 | 80; 3,160 |
| --- | --- | --- | --- | --- |
| line of the widest step, before -> after | 38.4 -> 6.0 kB | 161.1 -> 25.5 kB | 321.0 -> 51.7 kB | 659.6 -> 108.4 kB |
| text, before -> after | 0.35 -> 0.30 MB | 1.56 -> 1.31 MB | 3.00 -> 2.55 MB | 6.04 -> 5.20 MB |
| Lean, before | not checked | verifies in 5.6 s at 1.23 GB | FAILS after 12.9 s at 1.96 GB: the step over 1,539 literals out of the default 200,000 heartbeats | FAILS after 52.8 s at 2.49 GB: the two widest steps and the De Morgan rewrite of the distinct out of heartbeats |
| Lean, after | not checked | verifies in 5.2 s at 1.38 GB | verifies in 19.8 s at 2.88 GB | FAILS after 110.1 s at 5.75 GB: the rewrite alone |

The chain's text is linear in the clause; Lean's time and memory on it are
not, above a few hundred literals, and nothing bounds or splits a chain. A
file of one chain, every second hypothesis discharged by a literal that
negates it (0.6 to 0.8 s with the chain left out):

| literals | 100 | 200 | 400 | 800 | 1,600 | 3,200 | 4,800 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Lean | 0.5 s | 0.6 s | 0.8 s | 2.0 s at 0.72 GB | 12.0 s at 1.56 GB | 56.9 s at 4.89 GB | FAILS after 130.4 s: `(kernel) excessive memory consumption` at the 8 GB cap |

Above 800 literals a doubling costs about five times the time and three
times the memory, so one `lemma` step over about 4,000 literals or more is
rejected for memory inside one declaration, after two minutes. That is not
a regression in what verifies: through the negated clause a step ran out
of heartbeats between 780 and 1,539 literals, after seconds (the 80-term
distinct fails with both exporters, after 110 s at 5.75 GB now against 53
s at 2.49 GB; since 2026-12-04 it verifies, see "The De Morgan rewrite of a
negated distinct, one theorem per chunk"). The widest clause of a `lemma`
step in the sample has 154 literals (QF_IDL `PO4-10-PO4`). Where the time and the memory go was not
traced, beyond that the memory is the kernel's; a chain in pieces of 32
literals, each over the tail of the clause, would bound both, and is not
done. (Done on 2026-12-05 for clauses over 256 literals: see "A wide
`lemma` step's clause is proved in pieces of 32 literals" above. A step
over 4,949 literals now verifies.)

Tests: `test_proof_to_lean.py`
(`test_a_lemma_step_is_one_chain_linear_in_its_clause`: the layout, the
length), `test_proof_to_lean_uf.py`
(`test_lemma_step_chains_prove_their_clause_and_nothing_else`: chains over
four propositions accepted by Lean, with an unused literal, a literal
discharging two hypotheses, and clauses of one literal, and seven wrong ones
rejected; `test_long_refutations_are_outlined_into_bounded_lemmas`: the 136
chains of the 7-level equality diamond, at most 70 bytes a literal),
`test_proof_to_lean_lia.py`
(`test_negated_wide_distincts_are_reconstructed_linearly`, `..._verify`: the
chains over 779, 512, and 139 literals, under 40 bytes a literal, and the 66
pairs of a refutation that is not outlined, still through the negated
clause's tails), and the slow
`test_a_lemma_step_over_fifteen_hundred_literals_verifies` (the 56-term
distinct) and
`test_a_certificate_above_the_memory_of_one_lean_process_verifies_as_modules`
(`gensys_icl1079` under 29.5 MB).

### The facts of a cnf lemma are proved apart from one another (2026-11-17)

Scale, not breadth: QF_LRA `tta_startup/simple_startup_15nodes.synchro.base`
of z3test's `smtlib-sample` verified on 2026-11-13 and failed since some
change of its certificate after that: its one cnf lemma (`th_lemma_17023`,
recorded as "a theory lemma") ran out of its 1,000,000 thousand heartbeats
after 33 s.

What dominated, measured before changing anything on the text of
2026-11-16 (4.85 MB), cut after the lemma: the text before the lemma checks
in 17.7 s, with the lemma it fails after 50.4 s. The lemma's structural
attempt states 694 facts, 665 bridges between two comparisons denoting one
constraint (Z3 logged its clause over the rewriter's form of the
assertion) and 29 theory clauses, each `have _fK : T := by unfold ...;
grind (splits := 64)`, and then refutes the clause in 2,300 lines of
propagation steps, which name 32 of the facts. With each `have` moved into a
theorem of its own (by text substitution) the same cut checks in 18.4 s:
the 694 proofs and the refutation take under a second together. The cost
was the context: `grind` (and `omega`) take every hypothesis of the goal
they are run on, so the k-th fact was proved over the k-1 before it, and
the facts of a lemma cost their number squared. The lemma had 311 facts
when the file verified.

The facts are now the binders of one function that the goal is refined by,
and their proofs are its arguments (`_stated_facts`):

    refine (fun
            (_f1 : (Iff (formula_265 _atoms _vars) (formula_14560 _atoms _vars)))
            ...
            => (?_ : (formula_17022 _atoms _vars)))
          (by first | ((unfold formula_14560 formula_265 term_237 term_222; grind (splits := 64)); done) | fail)
          ...
    refine Classical.byContradiction ?_

Each proof is elaborated in the lemma's own context, and the refutation
that follows has every fact under the name it had. The statements, the
tactics that prove them, and the refutation are the same text as before;
the lemma keeps its one heartbeat limit, and no limit of the check moved.
A sweep's bridges were theorems of their own already (`th_lemma_N_bK`).

A fact that Lean cannot prove must fail the `refine`, so that the lemma's
`first` takes the unfolded fallback, as it did when a `have` failed. A
`have`'s tactics were tactics of the lemma's own block, where a failure
under `first` is an exception. The tactics of an argument `(by ...)` are
run by the term elaborator, which recovers from errors whatever block the
term is in: a tactic that fails under a bullet, a `case`, or braces, or a
block that ends with its goal open, is logged and the fact admitted; the
`refine` succeeds, the fallback is never tried, and Lean rejects a
certificate its fallback would have proved (never an acceptance: the error
is reported and `sorryAx` is among the axioms). The proofs written today
do not get there (a single line `unfold ...; grind` throws, and the sign
split was a non-last alternative of a `first`, which turns recovery off),
but the next shape of proof could. So a fact's tactics are the
alternatives of a `first` that ends in `fail`, each closed by `done`
(`_fact_tactics`): one line as above, or, for a theory clause with a sign
split,

          (by
                first
                  | (have _i0 : ...
                     ...
                     done)
                  | (unfold ...; first | omega | grind (splits := 64)
                     done)
                  | fail)

A fact that is not proved fails the `refine`, whatever the shape of its
proof.

Measured on 2026-11-17 (`scripts/check_lean.sh`, `--memory=8192`, one
`lean` process at a time; wall time, largest resident size of one process;
texts above 8 MB as chains of 1 MB modules). All 152 sample files that
export were exported again and reconstructed with the exporter before and
after on the same certificate: 116 texts are the same byte for byte, and
the 36 that state a fact differ only in how the facts are stated (the new
text with each fact written back as a `have` is the old text, byte for
byte). All 36 new texts were checked in Lean and verify; the old texts of
the eight files with the most facts in one lemma were checked the same
day:

| file | cnf lemmas with facts; facts; most in one lemma | before | after |
| --- | --- | --- | --- |
| QF_LRA `simple_startup_15nodes.synchro.base` | 1; 694; 694 | 4.85 MB; FAILS after 51.5 s at 3.35 GB (`th_lemma_17023` out of 1,000,000 heartbeats) | 4.88 MB; **verifies** in 19.4 s at 3.50 GB |
| QF_LRA `simple_startup_11nodes.synchro.base` | 1; 446; 446 | 3.03 MB; verifies in 24.9 s at 2.30 GB | 3.05 MB; verifies in 10.9 s at 2.17 GB |
| QF_IDL `BubbleSort_safe_bgmc007` | 1; 342; 342 | 2.96 MB; verifies in 9.6 s at 1.61 GB | 2.97 MB; verifies in 9.0 s at 1.60 GB |
| QF_LRA `clocksynchro_8clocks.main_invar.base` | 19; 791; 203 | 4.27 MB; verifies in 23.1 s at 2.31 GB | 4.30 MB; verifies in 21.7 s at 2.32 GB |
| QF_LRA `clocksynchro_3clocks.main_invar.base` | 8; 143; 63 | 1.00 MB; verifies in 6.9 s at 0.99 GB | 1.01 MB; verifies in 6.9 s at 0.98 GB |
| QF_IDL `FISCHER6-4-ninc` | 7; 378; 54 | 2.25 MB; verifies in 5.4 s at 1.14 GB | 2.26 MB; verifies in 5.4 s at 1.14 GB |
| QF_LRA `current_frame.base` | 13; 415; 35 | 1.81 MB; verifies in 4.0 s at 1.06 GB | 1.82 MB; verifies in 4.0 s at 1.08 GB |
| QF_IDL `ckt_PROP1_tf_10` | 4; 50; 47 | 0.85 MB; verifies in 2.9 s at 0.95 GB | 0.85 MB; verifies in 2.9 s at 0.96 GB |

The other 28 have at most 28 facts in a lemma (QF_IDL `qlock-4-10-8` and
`-9`: 101 and 123 lemmas of up to 24 facts) and all verify. The old texts
of three of the larger ones were checked the same day: QF_UF
`NEQ004_size4` 38.7 s before and 39.6 s after, QF_IDL `ckt_PROP1_tf_20`
31.7 s and 32.5 s, `plan-21` 88.0 s and 88.8 s (chains of 10 to 21
modules; 1 to 3% apart, not looked into). The other 25 against their last
measurements (2026-11-13 to 2026-11-16; their old texts were not checked
again): none is slower by more than 0.3 s but `ckt_PROP3_tf_30` (62.1 s;
59.7 s) and `qlock-4-10-9` (87.1 MB, 88 modules, 321.8 s; 313.5 s), by 4
and 3%, about what the old texts above lost against their own last
measurements (`plan-21` 88.0 s against 85.1 s, `NEQ004_size4` 38.7 s
against 37.2 s); `qlock-4-10-8` takes 159.0 s (159.0 s). Sample: 152 of
175 export, 145 verify, 1 fails in Lean (QF_AUFLIA `dlx-regfile`), 6 not
checked.

The text grows by two lines per lemma and 36 bytes per fact (a line
break, the indentation, two parentheses, and the 25 bytes of the guard):
25,055 bytes over the 694 facts of `simple_startup_15nodes`, 0.5% of its
text. The guard itself costs nothing measurable: the 36 texts were
checked without it as well, 867 s of Lean in all against 861 s with it
(no file apart by more than 0.4 s but `qlock-4-10-9`, 329.3 s without
and 321.8 s with). The bound on an attempt kept after the search over
theory clauses (`_STRUCTURAL_REWRITE_CHARS`, 1,000,000 characters) counts
the attempt as written, 43 characters more for a fact than the `have` it
was: an attempt within 30 kB of the bound at 694 facts is now left to
the fallback alone. No sample lemma is (every changed text is the old one
but for how its facts are stated).

Generated family `bridged_comparisons(n)` (`test_proof_to_lean_arith.py`):
one assertion, `(not b)`, `(or b (<= 1 x))`, `(< x 1)`, and n conjuncts
`(or (<= 1 yi) (< yi 1))` the refutation does not need; each of its two
cnf lemmas bridges the n + 1 pairs of comparisons. "Heartbeats" is the
least limit, of those tried, under which both lemmas are accepted
(thousands; the exporter gives a lemma 1,000,000):

| pairs | 100 | 200 | 400 | 800 | 1,600 |
| --- | --- | --- | --- | --- | --- |
| before | 0.09 MB: 2.3 s | 0.19 MB: 5.9 s | 0.38 MB: 19.6 s (19.8 s) | 0.76 MB: FAILS after 41.6 s, both lemmas out of heartbeats | 1.53 MB: not checked |
| after | 0.10 MB: 1.4 s | 0.20 MB: 2.1 s | 0.41 MB: 3.8 s | 0.82 MB: 7.1 s | 1.64 MB: 14.0 s at 1.28 GB |
| heartbeats, before | not measured | fails at 100,000 | fails at 400,000; passes at 600,000 | above 1,000,000 | not measured |
| heartbeats, after | not measured | not measured | fails at 40,000; passes at 80,000 | fails at 80,000; passes at 160,000 | within 1,000,000 |

Tests: `test_proof_to_lean.py`
(`test_facts_of_a_cnf_lemma_are_the_binders_and_arguments_of_one_function`,
no Lean: the layout), `test_proof_to_lean_arith.py`
(`test_facts_of_a_cnf_lemma_are_proved_apart_from_one_another`: 400 pairs,
both lemmas under 200,000 thousand heartbeats, a fifth of their limit,
where the old text needs more than 400,000;
`test_a_fact_of_a_cnf_lemma_that_fails_is_caught_or_rejected`: a false
fact leaves the lemma to its fallback, and without the fallback, with a
proof dropped, or with two proofs exchanged Lean rejects the certificate;
slow: 1,600 pairs under the exporter's limit, and
`simple_startup_15nodes` itself, copied to `lean/python/data`;
`test_a_fact_that_fails_under_a_bullet_or_is_left_open_is_caught`: a
false fact whose tactic fails under a bullet and a fact whose proof stops
with its goal open leave the lemma to its fallback when written by
`_fact_tactics`, and as a bare `by` Lean rejects the same text), and
`test_proof_to_lean.py`
(`test_tactics_of_a_fact_fail_when_they_do_not_prove_it`, no Lean: the
guard's layout).

Still open:

- A refutation names few of the facts its lemma states (32 of 694 in
  `simple_startup_15nodes`, 12 of 415 in `current_frame`, none of the 23 of
  `BinarySearch_safe_bgmc002`): the bridges are found over every pair of
  leaves, before the search. Stating only the facts used would shorten the
  lemmas (a line and a proof per fact, about 3 ms of Lean each).
- The unfolded fallback of a lemma states its scaled-gate facts the old
  way, `have _sN : ... := by unfold ...; grind` after the gate hypotheses
  (QF_LRA `clocksynchro_8clocks`: 3,338 of them, up to 184 in one lemma).
  Not measured.
- `bridged_comparisons(n)` with the comparisons in one clause (`(or b (<= 1
  x0) ... (<= 1 xn))`, every `xi < 1`) fails at 400 on another declaration
  with both exporters: the unit resolution over the 401-literal clause
  runs out of the default 200,000 heartbeats (770 kB in one proof step).

### `Inputs` is a structure over chunks of the assertions (2026-11-16)

Scale, not breadth: QF_IDL `20210312-Bouvier/vlsat3_c27` of z3test's
`smtlib-sample` (15,332 assertions, 119,722 certificate nodes) exports to 141 MB
of Lean, and its chain of 143 modules had no verdict in the 40 minutes its
measurement of 2026-11-14 gave it: 92 modules checked, 14 to 45 s each
after the definitions, 26 s of Lean per MB where the other large files take
4 to 10.

What dominated, measured before changing anything (the profile of the 15th
module, 1 MB of 666 outlined lemmas, 37.4 s: elaboration 26.2 s, linting
6.5 s, type checking 2.5 s; then `trace.profiler` on its first twelve
lemmas): every `proof_step_N _inputs`, a lemma naming another, took 12 ms,
8.7 of them in two `whnf` of `Inputs _atoms _vars` at 4.1 ms each. `Inputs`
was a definition, the balanced conjunction of all assertions (531 kB
here). Lean's elaborator weak-head-normalizes the type expected of an
argument (to see whether it is a function type with implicit binders) and
the type of an applied head (to see whether it is a function type at all),
and unfolding the definition copies the conjunction with the
interpretation put in. The 2,470 references of that module were 25 of its
26 s of elaboration, and the file has 316,556 of them: the cost of the
lemmas was their number times the number of assertions. A projection of
an assertion, `_inputs.1.2...`, unfolded the definition as well, and
carried the conjunction in its proof term: the 14th module (the
definition, 459 lemmas with 169 projections) took 27.7 s, 7.0 of them
writing its `.olean` and 6.0 type checking.

`Inputs` is now a structure with one field, `all` (`_input_definitions`):
`whnf` of a structure type does nothing. Up to 32 assertions the field is
their balanced conjunction; above, it is the balanced conjunction of
chunks of 32 assertions, each a definition `Inputs_cK` that is such a
conjunction, so a projection `_inputs.all.<path to the chunk>.<path inside
it>` (`_input_select`) copies the chunks' names and one chunk. The theorem
`unsat` is stated as before, over one hypothesis per assertion, and builds
`Inputs.mk` of the same tree from them (`_input_term`). Nothing about the
trust boundary changes: `Inputs` is a private declaration of the
certificate, a projection that names another assertion than its step's
type says is a type error, and no limit of the check moved.

Measured on 2026-11-16 (`scripts/check_lean.sh`, `--memory=8192`, one
`lean` process at a time; wall time, largest resident size of one process;
texts above 8 MB as chains of 1 MB modules). All 152 sample files that
export were exported again and reconstructed with the exporter before and
after on the same certificate: 74 texts are the same byte for byte (not
outlined), and the 78 outlined ones differ only in the definitions of
`Inputs`, the projection paths, and the last line of the theorem (checked
by comparing the texts with those taken out). The 60 changed texts of at
most 25 MB and `vlsat3_c27` were checked in Lean:

| file | assertions; references; projections | before | after |
| --- | --- | --- | --- |
| QF_IDL `vlsat3_c27` | 15,332; 316,556; 579 | 141.33 MB; in the 517 s the new chain takes, the chain of 143 modules had 33 checked, without an error (13.4 to 39.7 s for a module of lemmas, 2.21 GB) | 141.38 MB; **verifies** as 142 modules in 516.7 s at 1.15 GB (3.2 to 5.0 s for a module of lemmas, 13.8 s for the theorem's) |
| QF_UF `sokoban.3.prop1_ab_br_max` | 7,643; 2,313; 1,384 | 8.52 MB; verifies as 9 modules in 217.8 s at 5.11 GB (one module 179.5 s) | 8.55 MB; verifies as 9 modules in 38.2 s at 1.14 GB |
| QF_AUFLIA `storecomm_t3_pp_sf_ai_00060_005` | 1,894; 12,042; 1,247 | 5.37 MB; verifies in 72.2 s at 4.43 GB | 5.38 MB; verifies in 50.9 s at 3.67 GB |
| QF_AX `storecomm_t2_np_sf_ai_00050_005` | 1,326; 8,325; 849 | 3.71 MB; verifies in 20.1 s at 3.53 GB | 3.72 MB; verifies in 11.7 s at 2.57 GB |
| QF_AX `storecomm_t3_np_sf_ai_00040_001` | 861; 6,460; 679 | 2.63 MB; verifies in 11.0 s at 2.41 GB | 2.63 MB; verifies in 7.3 s at 1.82 GB |

The other 56: 54 verify, none slower than its last measurement by more
than a second (most have one assertion or a few dozen, where a reference
cost little: QF_AX `storecomm_t2_np_nf_ai_00050_007`, 1,226 assertions,
138.5 s to 122.4 s; QF_UF `gensys_icl1228`, 136 assertions and 26,654
references, 24.5 s to 22.6 s). Two fail, both with the exporter before and
after: QF_AUFLIA `dlx-regfile` (its cnf lemma, as recorded), and QF_LRA
`tta_startup/simple_startup_15nodes.synchro.base`, a theory lemma
(`th_lemma_17023`) out of its 1,000,000 heartbeats at `whnf`: its text is
4.85 MB today and was 5.20 MB when it verified on 2026-11-13, so the
certificate changed in between; recorded in BACKLOG, not looked at here.
(2026-11-17: it is the file's cnf lemma, whose 694 facts were each proved
over the ones before; it verifies, see "The facts of a cnf lemma are
proved apart from one another".)
Of the 17 changed texts above 25 MB (QF_UF `gensys_*`, the QF_AUFLIA swap
files, the two qlock files; 73 to 142 assertions or one), QF_UF
`gensys_icl1079` (verifies as 32 modules in 110.4 s at 0.95 GB; 121.9 s on
2026-11-14) and QF_IDL `qlock-4-10-8` (as 42 modules in 159.0 s at 1.01 GB;
157.5 s) were checked, and in the review and the integration of the change
seven more, which all verify: QF_UF `gensys_brn023` (33 modules, 119.7 s
at 1.04 GB), `gensys_icl388` (45 modules, 165.7 s at 1.10 GB),
`gensys_icl665` (55 modules, 199.6 s at 1.10 GB) and `gensys_brn1262` (60
modules, 222.4 s at 1.18 GB), QF_AUFLIA `swap_t1_pp_sf_ai_00010_008` (36
modules, 333.3 s at 2.66 GB) and `swap_t3_pp_sf_ai_00009_006` (77 modules,
651.9 s at 2.76 GB), and QF_IDL `qlock-4-10-9` (88 modules, 321.6 s at
1.16 GB; 305.7 s before). The other eight (92.6 to 194.8 MB: six
`gensys_*` and two swap files, 73 to 140 assertions) were not checked
again.

Generated family `shared_units_among_assertions(unused)`
(`test_proof_to_lean_wide.py`): a chain of 150 clauses in which every unit
derived is used by the next six clauses (154 lemmas that name one another
893 times and project 157 assertions), among `unused` further assertions
that the refutation does not use. "Heartbeats" is the least limit, of the
values tried, under which every lemma is accepted (`set_option
maxHeartbeats` before each, in thousands):

| assertions | 157 | 1,157 | 4,157 | 16,157 |
| --- | --- | --- | --- | --- |
| before: Lean | 0.21 MB: 0.9 s, 0.48 GB | 0.37 MB: 2.1 s, 0.62 GB | 0.88 MB: 6.0 s, 1.00 GB | 2.95 MB: 25.1 s, 2.61 GB |
| after: Lean | 0.21 MB: 0.9 s, 0.47 GB | 0.38 MB: 1.3 s, 0.56 GB | 0.89 MB: 3.1 s, 0.83 GB | 2.99 MB: 18.6 s, 1.91 GB |
| before: heartbeats of a lemma | not measured | not measured | over 240 for more than 100 lemmas, 640 for all | over 800 for more than 100 lemmas, 3,200 for all |
| after | not measured | not measured | 100 | 200 |

What is left at 16,157 assertions is the theorem itself (one binder per
assertion) and the definitions of the assertions' formulas.

Tests: `test_proof_to_lean.py`
(`test_inputs_are_a_structure_over_chunks_of_the_assertions`: the paths of
`_input_select` end at their assertion in the trees `_input_definitions`
writes and at their hypothesis in `_input_term`'s, for 1 to 1,281
assertions; no Lean), `test_proof_to_lean_wide.py`
(`test_lemmas_naming_one_another_do_not_pay_for_the_assertions`: the family
at 4,157 assertions verifies with every lemma under 160 thousand
heartbeats; `test_projection_of_another_assertion_is_rejected`: a
projection through another chunk or to another assertion of its chunk, and
two hypotheses exchanged in the theorem's term, are type mismatches in
Lean, in a text that is accepted without them; slow:
`test_lemmas_among_sixteen_thousand_assertions_stay_within_their_heartbeats`,
under 400 thousand; the 601-assertion test pins the 19 chunks).

Still open:

- A projection still copies the chunks' names, a 32nd of the assertions.
  Chunks of chunks would make it logarithmic; no input measured needs it
  (the family's root lemma, with three projections the one that needs the
  most, is within 100 thousand heartbeats at 4,157 assertions and within
  200 at 16,157).
- The theorem `unsat` takes one hypothesis per assertion: 13.8 s for the
  15,332 of `vlsat3_c27`, and most of the 18.6 s of the family at 16,157.
  It is the statement being certified.
- QF_LRA `simple_startup_15nodes.synchro.base` fails in a theory lemma
  since some change after 2026-11-13 (see above). (2026-11-17: verifies,
  see "The facts of a cnf lemma are proved apart from one another".)

### A sweep reads through nested gates and refutes further below the clause (2026-11-16)

Scale, not breadth: QF_IDL `qlock/qlock-4-10-8.base.cvc` and
`qlock-4-10-9.base.cvc` of z3test's `smtlib-sample` (eight and nine steps
of a queuing lock; one assertion of 395 and 434 conjuncts in binary ands
nested 378 and 417 deep) export
since the leaf cores, to 45.96 and 93.77 MB of Lean, and failed in Lean
after 70 s: a lemma that unfolds 1,194 definitions for `first | omega |
grind` ran out of its 1,000,000 heartbeats. It was taken for an arithmetic
lemma; it is a cnf lemma whose two searches and whose sweep ("A cnf lemma
the search gives up on is swept gate by gate" below) had all given up, so
that only the unfolded fallback was left. Of the 125 cnf lemmas of
qlock-4-10-8 the searches prove 118; the other seven were swept, five in
1.33 MB each, and two not at all, for two reasons.

**A chain of nested conjunctions was quadratic.** Every named and/or was
linked to the canonical gate of its class, the flat set of its operands'
classes. Each prefix of a conjunction nested n deep is such a class: n
canonical gates of 2 to n operands, and n links, each proved by projecting
every operand of the gate below and building the next. This was the limit
recorded under "Still open" on 2026-11-14. The lemma over the whole
assertion of qlock-4-10-8 (`th_lemma_18377`: 4,042 links) had written 13.6
MB when it reached what the sweeps of the file may still write
(`_SWEEP_CHARS`, 16 million less the two sweeps before it), after 316 of
the 395 nested ands; without the limit it writes 23.7 MB. The five lemmas
that were swept paid the same for the nested ands of one step: 532 links
and 972 declarations kept each, against 94 and 97 now.

An and whose parents are all ands (an or whose parents are all ors) is now
*inner* (`_swept_structures`): its class is flattened into the class of
every parent, what is outside those parents meets it through its operands
(a structure of its class elsewhere is tied to the class's canonical gate,
not to it), and it gets neither a link nor a canonical gate. A search reads through it (`_local`)
down to the operands of the parent's class, which are tied as before. The
outermost gate of a chain keeps its link, proved through the chain in one
search; when the chain is longer than a link's search may be (1,000 steps,
50,000 characters: from about 400 levels on) the link is dropped as any
unproved link is, and the refutation reads the chain itself.

**The refutation stopped three rounds below the clause.** The clause of a
swept lemma is refuted over the gates above the links, the operands of the
canonical gates it meets tied `_SWEEP_ROUNDS[-1]` = 3 rounds down; what is
below is an input of the search. Z3 logs a clause of a formula as the
units asserted before it leave it, and the exporter ties that clause to
the units and the formula as written. The two forms then share no class
above the atoms the units decide: in `th_lemma_9887` of qlock-4-10-8 the
clause is the transition relation, a disjunction over the four processes
of conjunctions of disjunctions of conjunctions, with the 32 state bits of
the step before put in. Every link was proved, and the refutation ended,
after four searches, in an assignment of the gates at the cut. Such a
search is now repeated a round further down, with its openings, up to
`_SWEEP_DEPTH` = 8 rounds, unless it ran out of its own limits (then more
gates do not help): `th_lemma_9887` is refuted five rounds down, at the
seventh search, and so is the one lemma of qlock-4-10-9 that had no proof.
A round that reads no gate and no fact the search before did not read is
not searched again, only what it opens is: a clause that does not hold
(`swept_frames(100, extra=True)` of the tests) ran eight searches, the last
six the same one, and runs three; over 1,000 frames that was 14.1 s and is
3.3 s.

Both are heuristics of the exporter's search. What they find is a tactic
proof that Lean checks as before; a link or a refutation that does not
hold is an error there. No heartbeat, memory, or time limit of the check
changes, and nothing is added to the trusted base.

Measured on 2026-11-16, before (the exporter of fork master `c233f1e7f`)
and after on the same certificate; Lean as chains of 1 MB modules under
`--memory=8192`, wall time and the largest resident size of one process:

| file (QF_IDL) | before | after |
| --- | --- | --- |
| qlock-4-10-8 | 45.96 MB; 5 lemmas swept (6.68 MB), 2 without a structural proof; text stage 11.9 s; Lean FAILS as 47 modules after 69.6 s at 1.13 GB (fifth module, heartbeats) | 41.50 MB; 7 swept (2.22 MB), none without; text stage 10.5 s; Lean verifies as 42 modules in 157.5 s at 1.01 GB (150.5 s in a run of the same text with nothing beside it) |
| qlock-4-10-9 | 93.77 MB; 7 swept (9.36 MB), 1 without; Lean FAILS as 95 modules after 72.7 s at 1.06 GB (seventh module, heartbeats) | 86.95 MB; 8 swept (2.53 MB), none without; Lean verifies as 88 modules in 313.5 s at 1.16 GB |
| RTCL ckt_PROP1_tf_20 | 10.00 MB; 5,463 links over 1,469 canonical gates; verifies as 10 modules in 32.8 s at 0.87 GB | 9.64 MB; 5,001 links over 1,434 gates; verifies as 10 modules in 31.8 s at 0.88 GB |
| RTCL ckt_PROP3_tf_30 | 18.69 MB; 9,786 links over 2,586 gates; verifies as 19 modules in 60.9 s at 0.91 GB | 18.19 MB; 9,088 links over 2,541 gates; verifies as 19 modules in 60.2 s at 0.92 GB |

The other 148 sample files that export keep their Lean text byte for byte
(all 152 were exported with both exporters), so 144 of the 175 sample files
verify (142 before) and one fails in Lean (QF_AUFLIA dlx-regfile).

Generated families. `nested_conjunction(n)` of `test_proof_to_lean.py`, a
conjunction nested n deep against the flat one, swept at the prover's
level and written out with its definitions as a Lean file:

| n | 100 | 200 | 400 | 600 |
| --- | --- | --- | --- | --- |
| characters the sweep writes, before | 881,432 | 3,636,223 | 14,854,384 | gives up at 16.0 million (385 of 599 links, 2.0 s) |
| after | 19,665 | 39,043 | 79,585 | 276,604 (the link is beyond its limits; the refutation, 40 kB, reads the chain) |
| the Lean file, before | 0.93 MB: 2.1 s, 1.42 GB | 3.78 MB: 9.0 s, 5.05 GB | 15.3 MB as one file: stopped by the loop's watchdog at 16.2 GB after 26 s | no proof |
| after | 37 kB: 0.6 s, 0.43 GB | 74 kB: 0.8 s, 0.49 GB | 150 kB: 1.4 s, 0.62 GB | 145 kB: 0.9 s, 0.55 GB |

At 1,000 levels neither sweeps: the classes themselves, kept as sets, have
half a million members (`_SWEEP_MEMBERS`). `simplified_under_a_unit(d)`, a
formula nested d levels of `(or (and .. p) r)` deep against its form under
a unit: swept for d = 1 before, for d up to 4 now (the limit is
`_SWEEP_DEPTH`); `nested_under_units(d)` of `test_proof_to_lean_lia.py` is
the same through the pipeline, with the searches made to give up.

Tests: `test_proof_to_lean.py`
(`test_sweep_reads_through_the_gates_inside_a_nested_conjunction`: one
link and no canonical gate at 50, 100, and 200 levels, the characters
linear; an and that is also under an or keeps its link;
`test_sweep_refutes_a_clause_simplified_under_a_unit_rounds_further_down`:
the depths found, the number of searches bounded, no two searches of a
sweep over the same gates and facts, no repetition after a search out of
its limits; `test_sweep_gives_up_beyond_its_limits` now
takes its character limit on `swept_frames(30)`),
`test_proof_to_lean_integration.py`
(`test_sweep_declarations_check_in_lean`: Lean checks the nested
conjunction at 64 levels, one link, and at 600, none, and the formula
under a unit at depth 4; `test_sweep_gives_up_on_a_thousand_nested_conjunctions_before_any_search`:
400 levels in under 100,000 characters),
`test_proof_to_lean_lia.py`
(`test_cnf_lemma_over_a_formula_simplified_under_units_is_swept_rounds_down`:
`nested_under_units(4)`, the lemma not swept with three rounds, Lean on
the sweep's refutation alone; the slow
`test_queuing_lock_transition_lemmas_verify_by_the_sweep`,
`data/QF_IDL_qlock-4-10-8.base.cvc.smt2`).

Still open: the classes of the inner gates are still computed and kept
(sets of 2 to n members for a chain of n), so a chain above about 630
levels is not swept at all; a link's search is bounded, so the outermost
gate of a chain above about 400 levels is read through rather than
linked; an untied `iff` or implication that stands for its class is an
input of every search and is never read through (no input measured needs
it). What is left of Lean's time on the two qlock files is linear in the
text: 3 to 9 s per 1 MB module.

### and-elim out of a chunked conjunction starts from its tail theorems (2026-11-16)

Scale, not breadth: QF_IDL `parity/10.700.graph` of z3test's
`smtlib-sample` is one assertion of 115,040 operands. Since the leaf cores
(next section) it exports, to 45.73 MB of Lean, and 43 of its 44 modules
check; the last one, the main theorem, ran out of the default 200,000
heartbeats at `whnf`. The theorem was 386 kB, of which 370 kB were 3,339
lets: an and-elim step projects its operand from a tail of the conjunction,
and the tails were bound by a let every 32 operands
(`let _tail_P_K := _tail_P_(K-32).2...2`, see "and-elim from shared
conjunction tails" below) up to the last operand eliminated, in every proof
that eliminates one. The refutation has 36 and-elims; the lets reached
operand 106,848 and Lean gave up at operand 52,832. `parity/13.400.graph`
(36,440 operands) verified, but its 253 outlined proof-step lemmas each
bound the tails up to their operands again: 25,553 lets, 2.8 of the 17.2
MB, and four modules that took 34 to 65 s each of a chain of 264 s.

A conjunction of more than 256 operands is defined in chunks, with a
theorem per chunk that proves the chunk from the conjunction
(`formula_N_tk`, "Wide conjunctions are defined in chunks" below); the
prover of the cnf lemmas projects from those. and-elim did not ("the tails
it binds every 32 operands are the chunks"): each let was cheap, but their
number is the operand's position, per proof, and Lean's time for them grew
faster than their number. Now `_and_elim` starts the projection of operand
i of a chunked conjunction, i >= 32, from the theorem of chunk i / 32
applied to the premise:

    let _step_315283 : (formula_123334 _atoms _vars) :=
      (formula_315163_t1212 _atoms _vars _step_315170).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

Nothing is bound, a premise under hypotheses is projected the same way, and
an outlined lemma imported once is applied in place there
(`_merge_single_imports` kept a let for a lemma whose tails were bound). A
conjunction of at most 256 operands keeps its lets. No limit, heartbeat
budget, or axiom changes; the tail theorems are 32 projections each of the
one before and the kernel checks them like everything else. A projection
from the theorem of another chunk, or of another operand, is a type error
(a test mutates a text both ways).

Measured on 2026-11-16, before (the exporter of fork master `c805a240c`)
and after, through `proof_to_lean.write_modules` and
`scripts/check_lean.sh` (`--memory=8192`; wall time, largest resident size
of one `lean` process; texts above 8 MB as chains of 1 MB modules). All 152
sample files that export were exported again, counting the and-elims that
start from a tail theorem (past operand 31 of a chunked conjunction), the
one place where the text can differ. Six files have any; their texts were
written by both exporters and checked. The other 146 have none, so their
texts cannot differ and were not compared:

| file | and-elims (from a tail theorem) | before | after |
| --- | --- | --- | --- |
| QF_IDL `parity/10.700.graph` (115,040 operands) | 36 (34) | 45.73 MB, 3,339 lets; FAILS as 44 modules after 189.6 s at 1.58 GB (`whnf` out of heartbeats in the main theorem) | 45.36 MB; **verifies** as 43 modules in 162.7 s at 1.16 GB |
| QF_IDL `parity/13.400.graph` (36,440) | 160 (155) | 17.23 MB, 25,553 lets; verifies as 17 modules in 264.2 s at 1.39 GB | 14.42 MB; verifies as 14 modules in 49.9 s at 1.13 GB |
| QF_IDL `parity/24.100.graph` (2,942) | 32 (31) | 1.243 MB, 75 lets; verifies, 4.0 s, 0.99 GB | 1.236 MB; verifies, 3.8 s, 0.97 GB |
| QF_LIA `bofill-scheduling/SMT_real_LIA/ex2360_2400_100` (1,537) | 304 (282) | 1.77 MB, 3,140 lets; verifies, 15.4 s, 3.17 GB | 1.45 MB; verifies, 14.8 s, 2.97 GB |
| QF_LIA `bofill-scheduling/SMT_random_LIA/ex11200_2600_100` (2,009) | 202 (187) | 1.51 MB, 1,621 lets; verifies, 10.9 s, 2.63 GB | 1.34 MB; verifies, 10.2 s, 2.48 GB |
| QF_UF `NEQ/NEQ004_size4` (338) | 162 (150) | 10.14 MB, 867 lets; verifies as 11 modules, 40.0 s, 1.02 GB | 10.05 MB; verifies as 10 modules, 38.6 s, 1.02 GB |

The exports are otherwise unchanged (10.700: solve 7.5 s, trim 0.9 s,
replay 45.3 s, Lean text 29.2 s, 2.07 GB of Python; 13.400: 1.3, 0.2, 14.4,
9.3 s, 0.81 GB). So 142 of the 175 sample files verify (141 before).

Generated family: `(and b1 ... bn)` refuted by a clause over its last two
operands (`last_operands_conjunction` of `test_proof_to_lean_wide.py`, two
and-elims), Lean's time for the whole file:

| n | 8,000 | 16,000 | 32,000 | 64,000 | 128,000 |
| --- | --- | --- | --- | --- | --- |
| lets in the theorem before | 249 | 499 | 999 | 1,999 | 3,999 |
| theorem text before / after | 26.8 / 0.8 kB | 54.5 / 0.8 kB | 109 / 0.8 kB | 218 / 0.8 kB | 446 / 0.9 kB |
| Lean before | 3.3 s, 0.90 GB | 7.6 s, 1.42 GB | 23.7 s, 2.49 GB | 68.5 s, 1.27 GB (7 modules) | FAILS after 78.7 s at 1.70 GB (`whnf` out of heartbeats in the theorem; 14 modules) |
| Lean after | 2.7 s, 0.83 GB | 5.2 s, 1.28 GB | 13.4 s, 2.18 GB | 23.0 s, 1.14 GB | verifies, 46.6 s, 1.15 GB |

Each and-elim names the theorem's application, about 40 characters more
than a let's name, so a proof with many and-elims per chunk repeats it
where it shared one let. With every operand eliminated (the implication
chain of `test_proof_to_lean_wide.py`, legacy core) the text grows by 0.7%
at 600 operands (1,139,147 to 1,147,361 bytes), 0.6% at 1,200, and 0.2% at
2,400, and Lean's time does not (2.7 s and 5.2 s before and after, 27.7 s
before and 26.1 s after). No sample text grows.

Tests: `lean/python/test_proof_to_lean_wide.py`:
`test_and_elim_out_of_a_chunked_conjunction_starts_from_its_tail_theorems`
(checked by Lean; 257 operands: the last operand alone in the last chunk,
the one before it the last of its chunk; 288: both in a full last chunk),
`test_and_elim_from_another_chunk_or_of_another_operand_is_rejected` (the
257-operand text with the theorem of the chunk before, or one projection
fewer: Lean reports a type mismatch),
`test_and_elim_far_into_a_conjunction_binds_nothing` (the theorem's text
at 1,000 to 4,000 operands),
`test_outlined_conjunction_with_every_operand_eliminated_is_checked` (600
operands through the legacy core, every chunk's theorem used, no let),
`test_outlined_lemmas_bind_the_tails_of_a_conjunction_that_is_not_chunked`
(256 operands, the lets as before),
`test_and_elim_under_a_hypothesis_starts_from_the_tail_theorems` (steps
written by hand, since no proof of Z3's in the tests has such a step: the
conjunction a hypothesis, a step that follows from one, or such a step
eliminated twice, which each and-elim applies to the hypothesis inside the
theorem's application, inline and as an outlined lemma),
`test_a_conjunction_above_the_limit_is_defined_in_chunks_that_unfold_to_it`
(the and-elim is the one line that differs from the conjunction written
out); slow: `test_last_operands_of_a_conjunction_of_128000_are_eliminated`.

What is left of Lean's time on the two parity files is their definitions:
2.2 to 5.8 s for each of the 42 and 13 modules of formula and term
definitions; the last module, with the proof steps and the theorem, takes
4.4 and 2.7 s.

### Deeply nested conjunctions: linear replay tables, clauses tied by leaf cores (2026-11-16)

Scale, not breadth: QF_IDL `mathsat/post_office/PO4-10-PO4` of z3test's
`smtlib-sample` is one assertion of 41,822 nested binary ands over 41,823
leaf conjuncts (a CVC Lite translation). Z3 answers it in 0.5 s and the
clause log is trimmed in 0.4 s, but the Python replay grew past 17 GB
without reading the first line of the log (3.4 GB after 6 s, inside
`_Replay.__init__`, when the measurement of this change stopped it). Four
costs were quadratic in the nesting depth, measured one after the other:

- **And-elim paths.** `_conjuncts` gave every conjunct the tuple of its
  and-elim steps: 1.75e9 steps for PO4 (about 14 GB). A source now holds
  its position; `source_parents` gives the and above it, and
  `_derive_assumption` walks up to the nearest source an earlier clause
  reached and makes each and-elim step once (`and_elim_nodes`). The nodes
  and their order are those of walking each path from the assertion.
- **Canonical keys.** The form of an and (or an or) held the keys of its
  flattened operands as a sorted tuple, so the and at level k repeated the
  operands of all levels below it (8.7e8 keys for PO4, about 7 GB). The
  operands are now a set named by one integer (`_KeySets`): a search tree
  over the keys whose
  shape the keys alone determine (each key's priority is a fixed
  permutation of it), with interned nodes, so equal sets built in any order
  are one node and a set that extends another shares all but a path of it.
  Two formulas still get one key exactly when their flattened operand sets
  are equal; nothing about the matching is approximate.
- **The search index.** `sources_by_symbol` listed every and under each of
  its symbols, and a symbol set was kept per and while the index was built
  (with the two tables above fixed PO4's replay still peaked at 3.7 GB, and
  at 0.5 GB without these). The index lists leaf conjuncts only; an and
  shares a symbol with a clause exactly when a leaf below it does, so the
  ands are
  found from the leaves by `source_parents`. The hash of an and's symbol
  set (`symbol_signatures`, for the equivalence candidates) is a sum over
  its symbols, updated while the symbol sets of its conjuncts are merged
  small into large.
- **Solver checks of the whole and.** One implication check from PO4's
  assertion took 24 s and 10 GB inside `Z3_solver_assert`, whatever the
  resource limit of the check (presumably the rewriter flattening the
  nested ands a level at a time; the cause inside Z3 was not traced; the
  next two checks, of the ands one and two levels down, took 23 s each). An
  and with more than `_CHECKED_CONJUNCTS` =
  8192 sources at and below it is never handed to a solver, in an
  equivalence check, an implication check, or as a tracked assertion of the
  unsat-core fallback; of such ands only the assertion is listed as a
  candidate.

With the ands undecided the implication pass used to walk on, one solver
call per and and per leaf below (QF_IDL qlock-4-10-8: 7,751 undecided
checks in 116 s when profiled on 2026-11-13; its replay took 137.2 s
today). Now the first and that is not decided, because it is above the
limit or because its check is cut off, sends the clause to
`_implying_leaves`: an unsat core of the negated clause with the leaf
conjuncts that share a symbol with it, or, when those do not imply it, with
all leaf conjuncts (one solver for the replay; a clause Z3 simplified under
a unit conjunct shares no symbol with that unit, as PO4's `(not
AT4_PO4_WAIT)` and a disjunction of 40 atoms). The core is checked again on
its own while that shrinks it. The clause is then derived by a cnf lemma
over the core's leaves, each and-eliminated from its assertion, or over
the assertions themselves when the core is more than a quarter of their
sources (the empty clause of a chain of implications needs every conjunct,
and keeps the lemma over the assertion it had). When no core is found the
search goes on as before, and the last resort (`_implying_assertions`)
uses the leaves too when an assertion is above the limit. Nothing is
trusted: Z3's core only chooses the sources of the lemma, and Lean proves
the lemma from them or the certificate fails.

Measured 2026-11-16 (exports with 300 s per stage, `lean` under `--memory=8192`
as chains of 1 MB modules; before is the exporter of fork master 7abc8fabe):

| file (QF_IDL) | before | after |
| --- | --- | --- |
| PO4-10-PO4 | no export: replay above 17 GB (2026-11-13), 3.4 GB after 6 s | replay 15.7 s at 0.70 GB, 24.36 MB of Lean, verifies as 25 modules in 88.3 s at 0.95 GB |
| qlock-4-10-8 | replay 137.2 s, 78,004 nodes | replay 16.9 s, 78,160 nodes, 45.96 MB of Lean; Lean FAILS as 47 modules after 67.9 s at 1.13 GB, on `th_lemma_9887`, then taken for an arithmetic lemma (`first | omega | grind`; it is a cnf lemma left to its unfolded fallback, see "A sweep reads through nested gates" above) out of heartbeats at `isDefEq`: the Lean side of this file was open before (iter-119, iter-120) |
| qlock-4-10-9 | not measured (above 120 s on 2026-11-13) | replay 23.1 s, 93.77 MB of Lean; Lean FAILS as 95 modules after 71.1 s at 1.06 GB, a lemma of the same kind in the seventh module |
| parity 13.400.graph | no export: resource limit while tying an assumed clause | replay 14.3 s at 0.81 GB, 17.23 MB of Lean, verifies as 17 modules in 267.3 s at 1.39 GB |
| parity 10.700.graph | no export: the same | replay 46.0 s at 2.08 GB, 45.73 MB of Lean; Lean FAILS as 44 modules after 193.1 s at 1.58 GB: the main theorem (386 kB, under the default 200,000 heartbeats) times out at `whnf` where it binds the tail of the assertion at operand 52,832 of 115,040 |
| planning/plan-21 | 20.37 MB, 297 and-elim steps, verifies in 88.8 s (2026-11-14) | some clauses tied by leaf cores (300 and-elim steps): 20.28 MB, verifies as 21 modules in 89.4 s at 0.95 GB |

The two parity files are one flat and of 36,440 and 115,040 conjuncts:
above the limit, so the last resort ties their clauses by leaf cores
instead of tracking the whole assertion. So five more sample files export
(152 of 175) and two more verify (PO4-10-PO4, parity 13.400); the three
others fail in Lean on costs this change does not touch (a lemma of the
qlock files that was taken for an arithmetic one and is a cnf lemma left
to its fallback, and-elim far into a conjunction of 115,040 operands: both
closed the same day, see the two sections above). Of the 147 sample
files that
exported before, 146 give the same certificate byte for byte (plan-21 is
the one that differs); their replays take 345.7 s in all against 345.3 s.

Generated families (`test_proof_to_lean_deep.py`), export time and the
resident size of the exporter:

| input | before | after |
| --- | --- | --- |
| `deep_implication_chain`, 2,000 / 4,000 / 8,000 levels | 2.1 / 4.9 / 12.2 s; 261 / 795 / 2,818 MB | 1.9 / 3.9 / 7.9 s; 112 / 190 / 371 MB, the same certificates |
| the same, 16,000 / 32,000 levels | stopped at 6 GB after 17.7 s / not run | 15.5 / 32.6 s; 617 / 1,073 MB |
| `guarded_chain`, 2,500 / 5,000 links (10,007 / 20,007 sources) | stopped at 300 s and 1,279 MB / not run | 14.3 / 47.8 s; 200 / 338 MB; 7.25 / 14.57 MB of Lean |

Limits. Below `_CHECKED_CONJUNCTS` nothing changes while every check is
decided, and that is not always the cheap side: `guarded_chain` at 500 and
1,000 links (2,007 and 4,007 sources) ties every clause to the first and
that implies it, 30.7 and 122.2 MB of Lean after 11 and 79 s of export, with
either exporter, and at 2,000 links (8,007 sources) neither exports in 300 s;
above the limit the lemmas are over two leaves each and 2,500 links write
7.25 MB in 14 s. Preferring leaf cores to and sources below the limit too
(or lowering the limit) would change certificates that verify today, and
was not done.
A clause that needs the core over all leaves costs one check of a solver
holding every leaf, so `guarded_chain`, where every clause does, still
grows faster than linearly (14 s at 2,500 links, 48 s at 5,000).

Tests: `test_proof_certificate.py` (`test_key_sets_name_equal_sets_alike`,
`test_assumption_sources_of_a_deep_conjunction_are_linear`,
`test_and_above_the_solver_limit_is_tied_through_its_leaves`, and the cut-off
cases of `test_implication_search_skips_conjuncts_a_model_refutes`),
`test_proof_to_lean_deep.py` (`test_conjunction_above_the_solver_limit_is_checked`,
the reduced PO4 checked by Lean with the limit lowered;
`test_clause_needing_every_conjunct_keeps_the_assertion_as_its_source`; slow:
`test_conjunction_of_20000_levels_is_checked`, 5,000 links above the limit as
it is, 102 s).

2026-12-04: below the limit the leaves now come first. Before an and of
more than `_LEAF_FIRST_SOURCES` (64) sources is checked, `assume` looks
for the leaf core (`_implying_leaves`, with the same quarter rule for
keeping the assertion); without one the search goes on as before, its own
try of the leaves included. A clause whose leaves that try has already
taken (an and above the limit, or a cut-off check, came first) skips the
step, so an assertion above the limit is searched as before.
`guarded_chain` at 100, 200, and 1,000 links: 0.28, 0.57, and 2.88 MB of
Lean (1.33, 5.01, and 122.2 MB before), every lemma about 1 kB; 2,000
links export in about 10 s (none in 600 s before) to 5.79 MB. The step
has a solver over all leaves of its own. Sharing the search's changed
that solver's history, and on QF_IDL qlock-4-10-9 a check
of all leaves for one clause, which the search decides without the step,
was cut off at the resource limit, so the file no longer exported (a
check near the limit is decided or not depending on what the solver
checked before; a retry did not decide it either). Lowering
`_CHECKED_CONJUNCTS` to 64 instead loses qlock-4-10-8 and -9 the same way
in `_implying_assertions`. On the sample (same build, base and new
exporter) 13 small and 5 large texts shrink and every other text is the
same byte for byte: QF_LRA current_frame 1.71 -> 1.11 MB, QF_IDL
FISCHER6-4-ninc 2.24 -> 1.57 MB (5.1 -> 3.0 s of Lean), qlock-4-10-8 28.4
-> 24.7 MB, qlock-4-10-9 77.4 -> 73.4 MB, plan-21 79.8 -> 76.9 MB; all
verify. At 200 links Lean takes 1.6 s at 0.66 GB (9.6 s at 1.54 GB
before). Tests whose point is a lemma over a whole and (the facts of a cnf
lemma, the core-guided search over FISCHER6-4-ninc's assertion, the
resolution after `wide_clause_under_a_unit`'s lemma) export with the ands
checked first (`_LEAF_FIRST_SOURCES` patched to `_CHECKED_CONJUNCTS`).
Tests: `test_proof_to_lean_deep.py`
(`test_a_clause_its_link_and_guard_imply_gets_a_lemma_of_its_own_size_below_the_limit`,
slow `test_chain_of_2000_links_just_below_the_limit_is_checked`),
`test_proof_certificate.py`
(`test_leaves_first_step_has_its_own_solver_and_falls_back_to_the_and`).

### Wide conjunctions are defined in chunks (2026-11-16)

Scale, not breadth: QF_UF `2018-Goel-hwbench/QF_UF_sokoban.3.prop1_ab_br_max`
of z3test's `smtlib-sample` exported to 40.1 MB of Lean and did not verify:
71 of its 1,422 theory lemmas were 430 to 480 kB each, and the first ran out
of 1,000,000 heartbeats at `whnf`. Each is the clause `(or (not (distinct c1
... c209)) (not (= ci cj)))` that Z3 logs for a distinct too wide to expand,
and its proof refuted the distinct, a right-nested conjunction of 21,736
pairs written out in its definition, from one pair by up to 21,735 steps of
`mt (@And.right _ _)`.

What dominates (measured first, on hand-written conjunctions of pairs,
`Not (elems i = elems (i + 1))`): the time Lean takes for such a chain grows
with the product of the operand reached and the operands of the
conjunction, 1.2, 3.3, and 13.0 s for the last of 1,000, 2,000, and 4,000
pairs. Spelling the steps as projections (`_h.2.2...` in one term, or bound
every 64 steps in the term or in tactic lines) does not help: 5.0 to 7.7 s
at 4,000 pairs. `And.right` takes the two sides as implicit arguments
however it is written, and each step is given what is left of the
conjunction as one of them; which part of the elaborator walks it was not
profiled. What helps is a type that is not written out: with the
conjunction defined in chunks, the same projection takes 1.3 s at 4,000
pairs and 5.1 s at 22,000.

So a conjunction of more than 256 operands (`_CHUNKED_OPERANDS`: an `and`,
or the pairs of a `distinct` over terms or over Booleans, that is 24
arguments or more) is defined in chunks of 32 operands
(`_formula_definitions`): `formula_N_ck` holds operands 32k to 32k + 31 and
then the next chunk by its name, the first chunk being `formula_N` itself.
Unfolded, the chunks are the conjunction as it was written before, so every
statement about it holds as before, and wherever a tactic unfolds
`formula_N` it unfolds the chunks after it (`_formula_names`). One theorem
per chunk, `formula_N_tk : formula_N -> formula_N_ck`, is 32 projections of
the theorem before it, and the propositional prover of the cnf and theory
lemmas reaches an operand through them (`_structure_names`,
`_PropositionalProver._tails` and the refutation of a conjunction from one
conjunct): at most 31 projections from a chunk whose type is 32 operands
and a name. and-elim needs no change: the tails it binds every 32 operands
are the chunks (it starts from the chunks' theorems too since later that
day, see "and-elim out of a chunked conjunction starts from its tail
theorems": the lets were restated in every proof up to the operand
eliminated). No trust setting, limit, or axiom changes: the chunks are
definitions, the theorems are proved by projections, and Lean's kernel
checks all of it as before.

Measured on 2026-11-16, before (the exporter of fork master `9d3e01240`)
and after, both through `proof_to_lean.write_modules` and
`scripts/check_lean.sh` (wall time, largest resident size of one `lean`
process). The benchmark files are those of z3test's `smtlib-sample` whose
Lean text defines a conjunction above the limit (a scan of the 129 texts
of at most 30 MB, and sokoban):

| input | before | after |
| --- | --- | --- |
| QF_UF `sokoban.3.prop1_ab_br_max` (a distinct over 209 constants, 21,736 pairs) | 40.11 MB in 44 modules, FAILS in its sixth module (`whnf` out of heartbeats), 81.2 s, 1.57 GB; Lean text written in 10.9 s | 8.52 MB in 9 modules, verifies, 213.0 s, 5.11 GB; Lean text written in 5.5 s |
| QF_IDL `parity/24.100.graph` (an `and` of 2,942 operands) | 1.21 MB, verifies, 9.1 s, 1.21 GB | 1.24 MB, verifies, 3.9 s, 0.99 GB |
| QF_LIA `bofill-scheduling/SMT_random_LIA/ex11200_2600_100` (2,009 operands) | 1.49 MB, verifies, 32.5 s, 3.20 GB | 1.51 MB, verifies, 10.6 s, 2.61 GB |
| QF_LIA `bofill-scheduling/SMT_real_LIA/ex2360_2400_100` (1,537 operands) | 1.75 MB, verifies, 40.9 s, 3.79 GB | 1.77 MB, verifies, 14.9 s, 3.18 GB |
| QF_UF `NEQ/NEQ004_size4` (338 operands) | 10.13 MB in 11 modules, verifies, 46.6 s, 1.03 GB | 10.14 MB in 11 modules, verifies, 38.6 s, 1.01 GB |
| distinct over 209 constants refuted from single pairs (the reduced sokoban, `distinct_through_ites`) | 1.76 MB, FAILS (`whnf` out of heartbeats), 37.5 s, 1.68 GB | 1.53 MB, verifies, 4.0 s, 0.98 GB |
| the same over 100 constants | 13.6 s, 0.84 GB | 1.3 s, 0.54 GB |
| `(or p (and b1 ... bn))` refuted from its last operand (`guarded_conjunction`), n = 2,000, 4,000, 8,000, 16,000 | 1.9, 5.1, 17.6 s (1.23 GB), FAILS (`whnf` out of heartbeats, 33.5 s) | 1.0, 1.6, 3.2, 7.5 s (1.28 GB) |
| and-elim of the last operands of `(and b1 ... bn)` (`last_operands_conjunction`), n = 2,000, 4,000, 8,000 | 1.6, 5.6 s, FAILS (`isDefEq` out of heartbeats, 7.4 s) | 1.0, 1.7, 3.2 s (0.90 GB) |
| a true distinct over 50, 100, 150 constants in one cnf lemma (`distinct_with_equalities`) | 1.0, 8.2, 49.8 s (2.77 GB) | 0.7, 1.3, 2.3 s (0.70 GB) |
| the same over 190 constants (17,955 pairs) | FAILS (`grind` over the unfolded pairs), 50.6 s, 2.84 GB | FAILS the same way, 74.6 s, 5.10 GB |

Sokoban's export is otherwise unchanged (solve 0.7 s, trim 1.2 s, replay
33.2 s). The texts of the four files that verified before grow by 0.04 to
2.7% (the chunk names and theorems); Lean takes 17 to 67% less time on them.

Tests: `lean/python/test_proof_to_lean_wide.py`
(`TestChunkedConjunctionDefinitions`, `TestChunkedConjunctionsClauseLog`;
the 16,000-operand conjunction and the 8,000-operand and-elim are slow
tests). They include the chunks of a term and of a Boolean distinct
unfolding to its pairs in order, and a distinct and the conjunction of its
pairs written out meeting as one structure in one lemma, which must take
the tail theorems of the definition that names it.

Still open:

- Sokoban's remaining time is one module of nine, 177.6 of the 213 s: eight
  outlined proof-step lemmas of about 345 steps and 43 kB each (a profile
  of the module on 2026-11-15: elaboration 9.6 to 14.4 s, type checking
  1.3 to 1.5 s, and pre-definitions 1.6 to 2.2 s apiece). They do not
  mention the distinct; each takes about 75 projections out of `Inputs`,
  the balanced conjunction of the file's 7,643 assertions. Not traced
  further. Its replay is 33 of the 42 s of its export. (2026-11-16: the
  cost was the definition of `Inputs`, unfolded at every projection and
  at every reference to a lemma; the file verifies in 38.2 s at 1.14 GB,
  see "`Inputs` is a structure over chunks of the assertions".)
- A true conjunction of 17,955 operands in a cnf lemma (the last row
  above): the prover states every operand before it prunes the ones it did
  not use, 1.44 million characters against its budget of 1 million
  (`_STRUCTURAL_REWRITE_CHARS`; 17,965 of 20,000 steps), and gives up; the
  lemma then rests on `grind` over the unfolded pairs, which fails as it
  did before. The failure now takes 24 s and 2.3 GB more: `unfold` takes
  the 561 chunk names one at a time, a pass over the goal each. Measured
  on hand-written conjunctions of 2,000, 4,000, and 8,000 atoms, a file
  that only unfolds one takes 0.6, 0.8, 1.2 s written out and 0.8, 1.6,
  5.5 s in chunks; with one `delta` over the chunk names instead, 1.0 s at
  8,000 and 1.7 s at 16,000 (not adopted here: every `unfold` the exporter
  writes would have to be split). A lemma that verifies only by its
  unfolded fallback pays this, under a second below about 4,000 operands;
  the four files above that verified before all take less time.
- `_negated_distinct_rewrite`, `_distinct_gate_contradiction`, and
  `_boolean_distinct_facts` still step through the conjunction written
  out; no input at this width was measured for them.

### Certificates above 8 MB of Lean are checked as a chain of modules (2026-11-14)

Scale, not breadth: the largest class of files of z3test's `smtlib-sample`
that are inside the supported fragments, export in under two minutes, and
did not certify, seventeen files of 31 to 195 MB of Lean (eleven QF_UF
`gensys_*`, four QF_AUFLIA `swap_t*_pp`, QF_UF sokoban, QF_IDL
`vlsat3_c27`), plus the eleven files of 8 to 23 MB that verified at 3 to
7.6 GB of the 8 GB cap.

What dominates (measured first): Lean's command line keeps what it
elaborated of every command, the info trees, until the end of its file
(`Lean/Language/Lean.lean`, `infoTree? := infoTree` in the command's
snapshot, which `runFrontend` holds to the end; no option of a file that
imports only `Init` turns it off, see "Ite gates stated over folded
definitions" below). So the memory
of one `lean` process grows with the text it has read, not with the
largest proof: about 0.25 GB per MB of proof steps written as terms, 0.5
GB per MB of QF_AX files, and about 2 GB per MB of the tactic lemmas of
the QF_AUFLIA swap files. `gensys_icl1079` (31.7 MB) stops with `(kernel)
excessive memory consumption` at the cap after 94 s, at line 229,170 of
275,409; `swap_t1_pp_sf_ai_00010_008` (35.7 MB) after 123 s, at line
38,148 of 170,990, inside its array lemmas.

A certificate of more than 8 MB (`_MODULE_CHARS`) is now checked as a chain
of modules, one `lean` process each (`proof_to_lean.modules`,
`write_modules`, `check_command`; `scripts/check_lean.sh --chain`):

- `modules(text)` splits the one text `reconstruct` returns at its
  top-level declarations into modules of at most 1 MB of declarations
  (`_MODULE_SIZE`; one declaration that is longer is a module of its own).
  Every module is the text's namespace under the text's options, and
  imports the module before it, so transitively all earlier ones. The last
  module is the published file: it keeps the header comments and holds the
  theorem `unsat`. The others are named
  `Z3Certificate_<16 hex digits of the text's SHA-256>_<k>`, `k` zero-padded
  to one width: sorted by name they are in checking order, so
  `check_lean.sh --chain DIR/Z3Certificate_<digest>_*.lean DIR/proof.lean`
  re-checks a published chain (unpadded, a shell lists `_10` before `_2`
  and a valid chain of eleven modules or more is rejected).
- The only rewriting is that `private` is dropped from the declarations
  (later modules name them; the namespace is the certificate's own). A text
  that is not laid out as `reconstruct` writes one (one namespace; options;
  then `def`, `theorem`, `structure` declarations with their own
  `set_option .. in` and comment lines) is rejected, not split: any other
  command at column 0, anything but imports and comments before the
  namespace, a block comment, a second namespace. `/-` inside a line
  comment opens no block comment and is not one: the header names the SMT
  symbols, and `a/-b` is a symbol.
- `check_lean.sh --chain FILE...` checks the files in order, each with its
  own `lean --trust=0 -DwarningAsError=true --memory=8192`, the flags of a
  single file. Each file but the last is also compiled (`-o`) to an
  `.olean` in a fresh temporary directory that is put on `LEAN_PATH` for
  the later files and removed when the run ends. The run stops at the
  first file Lean rejects.
- Disk: the `.olean` files of a chain take 5 to 9 MB per MB of Lean text
  while it runs (176 MB for the 31.7 MB of `gensys_icl1079`, 190 MB for the
  23.2 MB of DTP, 706 MB for the first 92 modules of `vlsat3_c27`); that is
  not in the memory columns below, and it is memory where the temporary
  directory is a tmpfs. A run killed with SIGKILL cannot remove the
  directory (the `vlsat3_c27` measurement, stopped by its deadline, left
  those 706 MB in the system's temporary directory). So the fresh
  directory is made inside the one `Z3_LEAN_CHAIN_DIR` names, if set, and
  the caller removes that: `check_and_write` names its staging directory,
  `lean_test_support.run_check_lean` the directory of the chain's files.
- `check_and_write` stages the modules in a temporary directory next to
  the output, checks the chain, and only then moves the modules and, last,
  the output file into place; it returns the published files.
  `lean_test_support.check` checks a text the same way, so every test of a
  large certificate goes through the chain.
- (2026-12-11) The modules of a chain are elaborated in parallel again:
  `modules` drops `set_option Elab.async false`, which `reconstruct` sets
  on every text above 5 MB for the memory of one process reading all of
  it, from every module that is not itself above 5 MB. Until then every
  chain ran on one core: QF_IDL DTP_k2_n35_c245_s9 144.6 s, plan-21
  343.7 s; in parallel 88.3 s and 200.2 s, peaks within 15% (1.75 -> 1.89
  GB, 2.99 -> 3.07 GB). The text `reconstruct` returns, and a single file
  between 5 and 8 MB, keep the option. Test:
  `test_proof_to_lean_chain_time` (slow tier).

Trust boundary: every declaration is still checked by Lean's kernel under
`--trust=0`, once, in the process of its module; a `sorry` or an error in
any module fails the chain there (the tests corrupt a middle module), and
an axiom declared in an earlier module is in the `#print axioms` report of
the theorem. What is new on the path of a certificate above 8 MB is Lean's
own module mechanism: a later process reads the `.olean` files the earlier
processes of the same run wrote, as every Lean file reads the `.olean`
files of `Init`. They are not checked again on import (the time of a
module does not grow along the chain). No limit is raised: the cap per
process is the same 8 GB, and the processes run one after another.

Measured on 2026-11-14 (`scripts/check_lean.sh`, wall time and the largest
resident size of a `lean` process of the run). Files that verified as one
file (the texts of the 2026-11-14 scan):

| input | Lean text | one file | chain of 1 MB modules |
| --- | --- | --- | --- |
| QF_UF `qg7/iso_brn043` | 8.8 MB | 36.1 s, 3.10 GB | 9 modules, 38.3 s, 1.09 GB |
| QF_AX `storecomm_t2_np_nf_ai_00040_006` | 9.0 MB | 74.1 s, 4.82 GB | 9 modules, 74.1 s, 1.03 GB |
| QF_AX `storecomm_t1_np_nf_ai_00040_005` | 9.5 MB | 81.3 s, 5.19 GB | 10 modules, 81.0 s, 1.04 GB |
| QF_UFLIA `hard20` | 9.5 MB | 60.4 s, 3.94 GB | 10 modules, 66.9 s, 1.24 GB |
| QF_IDL `ckt_PROP1_tf_20` | 10.0 MB | 29.2 s, 4.20 GB | 10 modules, 32.8 s, 0.87 GB |
| QF_UF `NEQ004_size4` | 10.1 MB | 42.3 s, 3.31 GB | 11 modules, 48.6 s, 1.03 GB |
| QF_AX `storecomm_t2_np_nf_ai_00050_007` | 14.3 MB | 137.0 s, 7.64 GB | 15 modules, 138.5 s, 1.13 GB |
| QF_AX `swap_t2_np_sf_ai_00009_002` | 15.2 MB | 109.0 s, 7.27 GB | 16 modules, 118.9 s, 2.23 GB |
| QF_IDL `ckt_PROP3_tf_30` | 18.7 MB | 55.6 s, 7.14 GB | 19 modules, 63.1 s, 0.91 GB |
| QF_IDL `plan-21` | 20.4 MB | 81.2 s, 6.47 GB | 21 modules, 88.8 s, 0.96 GB |
| QF_IDL `DTP_k2_n35_c245_s9` | 23.2 MB | 122.2 s, 7.45 GB | 24 modules, 142.8 s, 1.75 GB |

Files that did not verify as one file:

| input | Lean text | one file | chain of 1 MB modules |
| --- | --- | --- | --- |
| QF_UF `gensys_icl1079` | 31.7 MB | kernel memory at the cap, 93.8 s, 8.04 GB | 32 modules, verifies, 121.9 s, 0.95 GB |
| QF_UF `gensys_brn023` | 33.0 MB | kernel memory at the cap, 96.0 s, 8.05 GB | 33 modules, verifies, 127.8 s, 1.03 GB |
| QF_AUFLIA `swap_t1_pp_sf_ai_00010_008` | 35.7 MB | kernel memory at the cap, 123.1 s, 8.26 GB | 36 modules, verifies, 348.7 s, 2.66 GB |
| QF_UF `sokoban.3.prop1_ab_br_max` | 40.1 MB | no verdict in 30 minutes (5.19 GB) | 44 modules, fails in the sixth: a lemma out of heartbeats, 84.7 s, 1.57 GB |
| QF_UF `gensys_icl388` | 44.5 MB | not tried | 45 modules, verifies, 175.5 s, 1.10 GB |
| QF_UF `gensys_icl665` | 54.2 MB | not tried | 55 modules, verifies, 214.1 s, 1.10 GB |
| QF_UF `gensys_brn1262` | 60.0 MB | not tried | 60 modules, verifies, 233.5 s, 1.18 GB |
| QF_AUFLIA `swap_t3_pp_sf_ai_00009_006` | 76.5 MB | not tried | 77 modules, verifies, 676.3 s, 2.76 GB |
| QF_AUFLIA `swap_t3_pp_sf_ai_00010_007` | 92.6 MB | not tried | 93 modules, verifies, 912.0 s, 2.99 GB |
| QF_UF `gensys_icl588` | 194.8 MB | not tried | 195 modules, verifies, 745.4 s, 1.41 GB |

The time is that of the whole chain; no module of the quasigroup files takes
more than 16 s, none of the array files more than 34 s. QF_AUFLIA
`dlx-regfile` (8.5 MB) is a chain too and fails on the cnf lemma it failed
on as one file, after 55.4 s at 0.88 GB instead of 82.7 s at 3.45 GB.

The module size was chosen on `swap_t1_pp_sf_ai_00010_008`: with 8 MB
modules the module of its array lemmas still stops at the cap (8.39 GB);
with 2 MB modules the file verifies in 346 s at 4.85 GB; with 1 MB modules
in 348 s at 2.66 GB. `modules` itself takes 0.9 s on the 195 MB of
`gensys_icl588`, next to the 27 s of its reconstruction.

Tests: `test_proof_to_lean.py` (`TestCertificateModules`, no Lean: the
split of a generated text `chained_text(count)`, its linear growth, what is
rejected, publication only after the chain is checked),
`scripts/tests/test_check_lean.py` (the `--chain` commands, with a fake
`elan`), `test_proof_to_lean_integration.py`
(`test_certificates_split_into_modules_verify_as_chains`: one small
certificate per kind of text, split into four modules or more, with the
axioms of the one file; `test_a_chain_is_rejected_with_any_module_lean_rejects`;
`test_a_split_certificate_is_published_with_the_modules_it_imports`;
`test_check_requires_every_reconstructed_text_to_split_into_modules`:
`lean_test_support.check` splits every text it reconstructs, of any size,
so a top-level command the splitter does not know fails the fast tier and
not only a certificate above 8 MB; the 1,632 distinct texts the tests
reconstruct all split),
`test_proof_to_lean_uf.py`
(`test_quasigroup_certificate_verifies_as_a_chain_of_modules`:
`iso_brn041` in four modules; the slow
`test_a_certificate_above_the_memory_of_one_lean_process_verifies_as_modules`,
`data/QF_UF_QG_gensys_icl1079.smt2`).

Still open:

- QF_UF `sokoban.3.prop1_ab_br_max`: 71 of its 1,422 theory lemmas are 430
  to 480 kB each and hold 32.8 of the 40 MB. Each reaches one conjunct of a
  4.3 MB right-nested conjunction (a `distinct` as pairwise disequalities)
  through one term of 21,735 nested `mt (@And.right _ _)`, and the first of
  them runs out of 1,000,000 heartbeats at `whnf`. As a chain that is
  reported after 85 s; the size of the text was never the obstacle.
  (2026-11-16: verifies, 8.5 MB in 9 modules, see "Wide conjunctions are
  defined in chunks".)
- Not measured as chains: QF_UF `gensys_icl565`, `icl551`, `brn805`,
  `brn420`, `icl766` (125 to 177 MB; at the 3.8 s per MB of the six
  measured `gensys_*` files, 8 to 11 minutes each) and QF_AUFLIA
  `swap_t3_pp_sf_ai_00010_003` (124 MB).
- QF_IDL `vlsat3_c27` (141 MB, 143 modules): no verdict in the 40 minutes
  the measurement gave it. 92 modules were checked without an error at up
  to 2.2 GB, 14 to 45 s each after the definitions (one 67 s), so the
  whole chain would take about an hour: 26 s of Lean per MB of its text.
  (2026-11-16: verifies as 142 modules in 517 s, see "`Inputs` is a
  structure over chunks of the assertions".)
- The modules of a chain are checked one after another, 4 to 10 s per MB.
  A module imports the one before it; checking modules in parallel would
  need each to import only what it uses.
- The array lemmas of the swap files cost about 30 s and up to 3 GB per
  MB of text even in 1 MB modules: the lemma text is the lever there.

### A cnf lemma the search gives up on is swept gate by gate (2026-11-14)

Scale, not breadth: the two RTCL circuits of z3test's `smtlib-sample`
QF_IDL that were exported and then failed in Lean on one lemma (open since
2026-11-07, see "Propositional proofs keep the steps they use" below).
`ckt_PROP1_tf_20` and `ckt_PROP3_tf_30` assert one formula, a circuit of
Boolean ite chains unrolled over 20 and 30 frames. Z3 logs its clauses over
the rewriter's form of it: `(ite c false e)` as `(and (not c) e)`,
`(ite c true e)` as `(or c e)`, conjunctions flattened, the difference
atoms normalized. One clause, the property over all frames (19 or 29
cases), is tied to the assertion by a cnf lemma whose two sides are two
forms of the whole circuit, about 4,000 gates each way. The search of
`_PropositionalProver` relates them only by case splits on the leaves they
share: it ran out of its budget, over z3's unsat core too (3,123 of 12,943
gates), and the unfolded fallback ran out of heartbeats (and, on `tf_30`,
memory: 10.5 GB).

When both searches give up, the lemma is now swept, as an equivalence
checker sweeps two circuits (`_PropositionalProver.sweep`, called by
`_cnf_refutation`):

- Every structure gets a class: what the rewriter makes of it
  (`_swept_structures`). Bridged leaves share a class, and/or are flat
  sets of member classes (false with a member and its negation), negations
  cancel, an iff is keyed by its sides up to negation, and a Boolean ite
  follows `mk_ite_core`. The classes are computed bottom up in one pass.
- A named gate (a node's definition) is linked to the representative of
  its class, the first structure of the class, or to the class's canonical
  gate when the class is flattened into another: the flat and/or of the
  members' representatives, a definition of its own, where two structures
  that group one conjunction differently meet.
- Each link is proved by the prover's search restricted to the few gates
  between its two ends and the links below them (`_local`), and written as
  a theorem of its own before the lemma (`th_lemma_N_sK`, the canonical
  gates `th_lemma_N_kK`, the leaf bridges `th_lemma_N_bK`): a tactic block
  counts against the heartbeats of its declaration, and the links of a
  circuit take megabytes. A link whose search fails is retried once with
  the structures it met tied to their canonical gates, then dropped.
- The lemma refutes the clause through the links, in a few hundred steps.

The classes are hints, like z3's unsat core: a link is stated only with a
proof found for it, Lean checks every theorem, and the lemma keeps its
unfolded fallback. No axiom is added and no limit is raised (a link over
5,000 characters gets the `maxHeartbeats 1000000` every lemma has).

The sweep is bounded as a whole, where a link's search is bounded by itself
(1,000 steps, 50,000 characters). Two forms of a conjunction nested n deep
have classes of 2 to n members and n canonical gates of as many operands,
each a parent of its operands in every search. The and/or classes of one
sweep may have 200,000 members in all (`_SWEEP_MEMBERS`: `tf_30` has 21
thousand, a 400-deep conjunction 81 thousand and 1.4 s, the thousand nested
ands of QF_IDL `FISCHER6-4-ninc` 2 million); a wider formula is not swept,
and that is known before any link is searched. The canonical gates, the
links proved, and the searches that failed count their characters while the
sweep runs, and it stops at `_SWEEP_CHARS` (16 million; `tf_30` counts
11.4), which the sweeps of one file share (`_Graph.swept`): Lean's memory
grows with the file, not with the lemma. A lemma whose sweep gives up keeps
the text it has without it. No file of the sample reaches either bound by
itself; with both searches made to give up, `FISCHER6-4-ninc` reconstructs
in 3.5 s where its sweep had not ended after 1,700 s, and the swept lemmas
of QF_LRA `current_frame.base` stop at 16.7 MB of text where twelve wrote
27 MB. A sweep that refutes the clause over the gates as they are writes no
declaration at all, and its lemma then states no bridge either: the
refutation names the bridges as theorems.

Measured on 2026-11-14 (`lake env lean --trust=0 -DwarningAsError=true
--memory=8192`, wall time and peak resident memory):

| input | Lean text | reconstruction | Lean before | Lean after |
| --- | --- | --- | --- | --- |
| `ckt_PROP1_tf_20` | 2.22 to 10.00 MB | 6.1 to 3.0 s | fails (heartbeats), 30.5 s, 4.45 GB | verifies, 29.1 s, 4.20 GB |
| `ckt_PROP3_tf_30` | 5.23 to 18.69 MB | 12.2 to 4.8 s | fails (heartbeats, kernel memory), 139.0 s, 10.54 GB | verifies, 55.5 s, 7.14 GB |

`tf_20` takes 5,463 links over 1,469 canonical gates and 77 bridges (0.8 s
of sweep), `tf_30` 9,786 over 2,586 and 53 (1.4 s). The text grows because
the proof is now written out, about 1.2 kB a link; the reconstruction is
faster because the search over a relevant set no longer walks every
structure at each split. The other 128 sample files that export to at most
30 MB of Lean keep their text byte for byte. `tf_10` verifies by the
search as before, and by the sweep when the search's limit is lowered
(2.1 MB, 3.2 s, 1.3 GB). Tests: `test_proof_to_lean.py`
(`test_sweep_relates_two_forms_of_a_formula_gate_by_gate`: the generated
family `swept_frames(count)`, linear in the frames;
`test_sweep_ties_a_named_gate_a_link_reads_through`: `opened_frames(count)`,
whose links need a named gate tied on demand;
`test_sweep_gives_up_beyond_its_limits`: `nested_conjunction(count)`;
`test_sweep_classes_follow_the_rewriter`),
`test_proof_to_lean_integration.py`
(`test_sweep_declarations_check_in_lean`, both families),
`test_proof_to_lean_lia.py`
(`test_circuit_cnf_lemma_is_swept_when_the_search_gives_up`: `tf_10` with
the fallback removed;
`test_cnf_lemma_swept_without_a_declaration_states_no_bridge` and
`test_sweeps_of_a_file_share_their_characters`: small inputs whose searches
are made to give up; the slow
`test_twenty_frame_circuit_verifies_by_the_sweep`,
`data/QF_IDL_ckt_PROP1_tf_20.smt2`).

Still open: the sweep is linear in the gates but a chain of n nested
conjunctions has n canonical gates of up to n operands, quadratic in all
(the RTCL chains have at most 30), so a deep chain is given up on by the
bounds above, not swept: canonical gates nested like the class's first
structure would make it linear (closed on 2026-11-16 another way: the
nested gates are read through and only the outermost is linked, see "A
sweep reads through nested gates and refutes further below the clause"
above). `tf_30` is at 7.1 GB of the 8 GB cap (0.9 GB since it is checked
as a chain of modules).
The rules read here are those these circuits needed; a rewriter step the
classes miss costs links, never soundness. Theory clauses
(`_theory_clauses`) are not combined with a sweep.

### Regrouping rewrites over theory atoms proved by their structure (2026-11-13)

Scale, not breadth: a QF_UF family inside the supported fragment whose
certificates were exported and then failed in Lean on one kind of lemma.
The quasigroup inputs of SMT-LIB's QF_UF `QG-classification` (z3test's
`smtlib-sample`, `qg5/iso_*` and `gensys_*`) assert five-way disjunctions
of conjunctions of 20 or 25 clauses `(or (not A) B)` over the equalities
`(= (op ei ej) ek)` of a 5 by 5 operation table, written as binary gates.
Z3 logs such an assertion flattened and without its tautologous clauses
`(or (not A) A)`, and the replay ties the logged clause to the assertion
by a rewrite. A rewrite over theory atoms that are not arithmetic went to
`grind` over the unfolded sides, which case-splits the disjunctions and
ran out of the lemma's heartbeats: five of the seven `iso_*` files of the
sample (0.5 to 3 MB of Lean) failed after 20 to 85 s, and `gensys_icl1228`
(6 MB) after 180 s.

- `_leaf_equivalence` (`proof_to_lean.py`): a rewrite between two formulas
  over more than 16 theory atoms (`_NORMALIZED_REWRITE_ATOMS`, the size
  from which arithmetic rewrites leave grind) is first proved by the
  Boolean structure of its sides, every atom an opaque leaf shared by node
  and the goal folded, with the prover and the links of the normalized
  rewrites and the cnf lemmas. The unfolded theory tactic stays the
  fallback of the `first`; a rewrite the structure does not prove (an
  equality reoriented or decided) gets no attempt.
- `_PropositionalProver`: a disjunction holding a disjunct and its
  negation is a fact of every implication it proves (classical mode), by
  `Classical.em`, and is not a case split of that proof. Without it the
  search split on a leaf for every dropped tautology, 2^k cases for k of
  them, and gave up from seven. Refutations (the cnf lemmas) are searched
  as before.

Nothing is trusted: the structural proof is one more alternative that Lean
checks, and no limit was raised.

Measured (Lean text, wall time and peak memory of `lean`, before to after):

| input | Lean text | before | after |
| --- | --- | --- | --- |
| `qg5/iso_brn041` | 0.49 to 0.54 MB | fails, 20.7 s, 2.22 GB | 1.4 s, 0.67 GB |
| `qg5/iso_icl478` | 0.90 to 1.03 MB | fails, 37.8 s, 1.81 GB | 2.2 s, 0.91 GB |
| `qg5/iso_brn085` | 1.31 to 1.49 MB | fails, 82.4 s, 4.90 GB | 2.7 s, 0.98 GB |
| `qg5/iso_icl093` | 1.53 to 1.70 MB | fails, 80.8 s, 4.59 GB | 3.0 s, 1.05 GB |
| `qg5/iso_icl701` | 2.97 to 3.28 MB | fails, 84.8 s, 3.88 GB | 5.1 s, 1.56 GB |
| `qg5/gensys_icl1228` | 6.01 to 6.15 MB | fails, 179.7 s, 3.40 GB | 24.5 s, 2.31 GB |
| `qg5/iso_icl484`, `iso_icl458`, `qg7/iso_brn043` | +0.03 MB each | verify | verify, same time |

The other 121 sample files that export to at most 30 MB of Lean keep their
text byte for byte. On the generated family
`regrouped_gates_instance(disjuncts, clauses)` (`test_proof_to_lean_uf.py`)
grind alone verifies 3 by 10 in 2.8 s and fails from 5 by 15 (heartbeats
after 48 s; `grind` failed at 5 by 40), while the structural proof grows
linearly: 5 by 40, 5 by 80, 8 by 80, 8 by 160 are 0.15, 0.26, 0.41, 0.74
MB and verify in 0.9, 1.2, 1.7, 3.3 s. Tests: `test_proof_to_lean_uf.py`
(`test_regrouping_rewrites_are_proved_by_their_structure`,
`test_tautological_disjunctions_are_facts_of_the_prover`, the two Lean
tests with the grind fallback dropped, and the slow `gensys_icl1228`) and
`test_proof_to_lean_arith.py`
(`test_normalized_regrouping_rewrite_verifies_by_its_tautology_facts`: the
same gates over bounds on sums of Reals, `regrouped_gates_instance(...,
logic="QF_LRA")`, where the tautology facts reach the propositional lemma
of a normalized rewrite, checked in Lean without its grind fallback).

Still open in the family: the other `gensys_*` files are 31 to 195 MB of
Lean (80,000 to 440,000 proof nodes), beyond the memory cap whatever their
rewrites cost: the smallest, `gensys_icl1079` (31.7 MB), now gets through
its rewrites and runs out of kernel memory at the 8 GB cap after 93 s.
(2026-11-14: as chains of modules `gensys_icl1079`, `brn023`, `icl388`,
`icl665`, and `brn1262`, 31.7 to 60 MB, verify at about 1 GB; see
"Certificates above 8 MB of Lean are checked as a chain of modules".)

Still open for the rewrite: leaves are shared by node, so a regrouping
whose equalities Z3 also reorients gets no structural proof. The same
gates over `(= (f xi xj) k)` in QF_UFLIA (5 by 15) are logged with the
numeral first: 77 leaves on the assertion's side, 149 over both, no proof
found, and Lean rejects the certificate after 36 s on the heartbeats of
that rewrite, as before this change. The `eq_comm` bridges of the cnf
lemmas (`_leaf_bridges`) are the natural next step.

### Int negations rendered as differences (2026-11-11, every negation and negative quotients 2026-11-12)

An Int input with a term Lean evaluates to the negation of zero in an
argument of a function, predicate, read, or store, `(f (- 0))`, `(p (- (* 0
x)) x)`, `(select a (- (mod 6 3)))`, reconstructed through the clause log
and then failed in Lean, not in a tactic but in the kernel: `(kernel)
application type mismatch ... decide (-0 = 0) = false`. The pinned
toolchain's `grind` takes the Int term `-0` for a numeral other than `0` (a
negated literal is its normal form of a negative numeral) and builds a
disequality proof by evaluation that the kernel rejects. The error comes
after the tactic block, so no alternative of a step's `first` catches it.
`grind` meets the literal whenever its simplifier evaluates the negated
term to `0`: a numeral expression, a linear form whose variables cancel by
a zero factor, a `div` or `mod` of numerals, a remainder by 1, an ite whose
condition it decides. The same happened where a map identity applies an
Int negation map to a stored or constant `0` (`((_ map -) (store a i 0))`:
`grind` beta-reduces `(fun v => -v) 0`), the kernel error the iteration
123 review found on stores over negation maps, and where the simplifier
introduces the negation itself, from a quotient by a negative numeral (`t
/ -k` becomes `-(t / k)`, the literal `-0` once `t / k` is evaluated to 0:
`(f (div 2 (- 5)))`).

The reconstructor renders such terms as differences, which are the same
numbers and which the simplifier evaluates with their operands:

- `_negation`: every Int negation is `0 - t`, for a unary minus, the
  negative branch of `abs`, and `rem` by a negative constant. Which terms
  the simplifier evaluates to 0 is not for the reconstructor to predict
  (the first version, iteration 124, rendered the difference only where
  its own evaluation of the term gave zero, and missed `(- (mod x 1))`,
  `(rem x (- 1))`, and `(- (ite true 0 1))`). Only the negation of a
  positive numeral keeps the form `-k`, so `(- 2)` is still the numeral
  `-2`. Where `t` does not evaluate, the simplifier normalizes `0 - t` to
  the form it gives `-t`;
- `_negative_quotient`: a `div` by a negative constant `d` (a negated
  numeral, or a constant expression such as `(* 5 (- 1))` or `(- (- (-
  5)))`, read by `_linear_term`) is `0 - t / (0 -
  d)`. The definition is followed by a theorem `term_N_quotient` that it
  equals `t / d` over the operands' definitions, proved by the file's
  `_div_neg` (`Int.ediv_neg`), so the kernel checks the identity the
  rendering rests on and the definition is Lean's Euclidean quotient, as
  the header states for every other `div`;
- `_INT_MAP_NEGATION`: the Int negation map is `fun v => 0 - v`, in the
  lambda and in the read facts.

Real negations keep `-t`: `Rat` has no such defect. The theorem's
statement changes only in those definitions, to terms equal to the old
ones. The legacy core's certificates of these inputs verified before (no
step of theirs gives `grind` the literal) and verify with the differences.

One proof read the old form: the upper bound `m < |k|` that
`_mod_bound_facts` states for a mod atom under a negative divisor was
`rw [Int.emod_neg]`, which needs the divisor to be a negation in the
text. A divisor `(- (- (- 3)))` or `(- (+ 1 2))` is a difference now, so
the bound is `Int.emod_lt` (by the divisor's absolute value) compared with
`|k|` by `decide`, whatever the constant divisor looks like (`(* 3 (- 1))`
never was a negation). The generalized attempts of the rewrites that
normalize such a divisor fail all the same, before and after: they relate
the mod by the written divisor with the mod by `-3`, two atoms once
generalized, and the unfolded fallback proves them
(`test_mod_bounds_prove_however_a_negative_divisor_is_written` in
`test_proof_to_lean_lia.py` has Lean check each stated bound as a theorem
of its own, since the fallback would hide a bound that fails).

Tests: `ZERO_NEGATION_INPUTS` (24 inputs, 21 of which the kernel rejected
with the old renderings, two of them quotients by `(* 5 (- 1))` and `(- (-
(- 5)))`), `NONZERO_NEGATION_INPUTS`, `ZERO_SEEDS`, and
`SIMPLIFIER_SEEDS` (random instances over the terms the simplifier takes to
`-0` on its own) in `test_proof_to_lean_uflia.py` (both cores;
`test_int_negations_are_rendered_as_differences` pins the forms and the
quotient theorems, `test_negated_zero_literals_fail_in_the_kernel` pins
the defect and tells when a later toolchain no longer has it), and the
three `read_at_a_*` inputs and the four `negation_map*` inputs in
`test_proof_to_lean_array.py`.

Still failing, with `grind` failed instead of the kernel error: a map of a
two-store chain (the rewriter's store chain of maps has an identity for
the outer level only). `to_int` of a numeral expression under a function,
a predicate, a read, or one store verifies since 2026-11-12, see "Floors
under applications"; a read past a store at such a floor under another
store still fails (the limits listed there).

The two `test_negated_zero_literals_fail_in_the_kernel` tests are expected
to fail when `lean/lean-toolchain` moves to a toolchain whose `grind` no
longer has the defect; they are then to be removed (the renderings stay
valid, and may be dropped with them).

### Assumption search skips conjuncts a model refutes (2026-11-11)

`assume` ties an assumed clause no key matches to the first candidate
conjunct (sharing a symbol with it) that implies it, one bounded solver
check per candidate, and falls back to an unsat core of the assertions
when none does. On QF_IDL `qlock-4-10-8` (one assertion of a thousand
nested ands, 196 assumed clauses) a clause took up to 680 checks, ten
clauses needed the fallback after all of them, and the replay took 259 s
(the iter-096 scan stopped it at 120 s). A model of a conjunct and
the clause's negation now refutes that conjunct and every conjunct below
it (`_refute_conjuncts`), so those are skipped; the model comes from a
failed implication check, or from a failed equivalence check whose model
makes the clause false. The order of the checks, so the source chosen, is
unchanged: the certificates of the large data inputs and of qlock-4-10-8
are identical, and qlock-4-10-8 exports in 141 s with 8,251 checks. Lean
still fails on it (38 MB; a theory lemma's `first | omega | grind` times
out at `whnf`, then the 8 GB cap). Trying the equivalence candidates first
for the implication too took the export to 28 s, but it picks deeper
conjuncts as sources, and on tta_startup 11 nodes the propositional search
then fails over the smaller cnf lemma (Lean would fall back to grind,
which fails); not done. Test:
`test_implication_search_skips_conjuncts_a_model_refutes`
(`test_proof_certificate.py`), which also pins that a model of a failed
equivalence check refutes and an undecided check refutes nothing.

### Theory clauses over uninterpreted functions and sorts (2026-11-11)

The oracle of `_theory_clauses` (see "Theory clauses for cnf lemmas over
rewritten ites") read only arithmetic and Boolean nodes, so a leaf that is
an application or a term of an uninterpreted sort was free in it. A cnf
lemma whose clause Z3 logged over the rewriter's form of applications
(`(ite c (f 0) (f 0))` as `(f 0)`, `(+ 0 (f z))` as `(f z)`) or that rests
on congruence (`(= (f a) e)` makes `(ite (= (f a) e) (f e) ...)` equal
`(f e)`) ended in a model of the leaves and kept the unfolded fallback
alone. `_theory_expression` now declares each uninterpreted function,
predicate, and constant of an uninterpreted sort in the oracle's context
(`_theory_function`; terms over an array sort and datatype constructors
stay free), and the clauses it finds are proved like the others by the
theory tactic over the unfolded definitions, under `first` with the
fallback. Nothing new is trusted. The alldiff clauses Z3 simplifies under
a unit (`uf_ite_alldiff`, the value of an ite of the sort under the
distinct) and the cnf lemmas of the predicate cast chains
(`cast_chains_instance(8, "predicate")`) now have structural proofs that
check with the fallback removed. In the z3test smtlib-sample QF_UFLIA
`wisas` files `xs_5_5`, `xs_6_11`, and `xs_8_18`, one cnf lemma each
took the fallback alone before and now has a structural proof through one
such clause (`xs_8_18` checks with that lemma's fallback removed); the
fallback proved them too, so no file changes status. Tests:
`test_cnf_lemmas_over_applications_are_refuted_with_theory_clauses`
(QF_UF, QF_UFLRA, QF_UFLIA inputs, checked with the fallback removed; with
`_theory_function` disabled the lemmas are the fallback alone) and
`test_theory_expressions_declare_uninterpreted_symbols`
(`test_proof_to_lean_uflra.py`).

### Link allowance of normalized rewrites (2026-11-11)

QF_LRA `tta_startup/simple_startup_15nodes` (z3test smtlib-sample) failed
in `normalized_rewrite_15304`, the propositional lemma relating the
assertion's left-nested binary conjunctions and disjunctions over 480
normalized atoms to the rewriter's flattened form; `grind (splits := 64)`
fails on it. The prover links the two sides' structures equal up to
flattening before searching (`_equivalent_structures`), and its 481 links
took 22,000 steps and 960,000 characters (46 and 2,000 each, mostly
projections and re-associations), more than the whole budget
(`_STRUCTURAL_REWRITE_STEPS`, `_STRUCTURAL_REWRITE_CHARS`): the search over
the sides gave up at once. Each link now has an allowance of its own
(`_LINK_STEPS`, `_LINK_CHARS`, 100 and 5,000) on top of the budget, which
the search does not inherit, so the budget grows linearly with the
structures the rewrite relates and the search keeps all of it. The
allowance is capped at the budget itself, so a rewrite's proof is at most
twice the old limits: uncapped, the same shape at 30 nodes (931 links)
became a 1.8 MB structural lemma Lean checked in 116 s instead of grind's
25 s, and at 40 nodes Lean ran out of memory where grind alone verifies;
capped, both are grind alone again, byte for byte the earlier certificates.
tta15's links take 22,000 steps and 960,000 characters, within the capped
allowance of 20,000 and 1,000,000 but for 2,000 steps the search can
spare. The rewrite
is proved in 1,000 search steps after the links, and the whole 5.2 MB file
verifies in 42 s at a 2.9 GB peak. Nothing new is trusted: links and
search are `have` steps Lean checks, with grind still the `first`
fallback. Test: `test_links_do_not_use_up_the_search_budget`
(`test_proof_to_lean_arith.py`, `startup_shaped_rewrite_instance`: 6 nodes,
43 links, the step limit scaled down to 1,000, checked with the fallback
removed; without the allowance the lemma is grind alone) and
`test_link_allowance_is_capped_at_the_budget` (30 nodes, grind alone).

### Theory clauses for cnf lemmas over rewritten ites (2026-11-11)

QF_LRA `tta_startup/simple_startup_11nodes` (z3test smtlib-sample) failed
in every scan since 2026-10-29 in its one cnf lemma: Z3 logs a clause over
the rewriter's form of the assertion's Real ites (an 11-way conjunction
condition flattened, `(+ 0 x)` as `x`, `(ite c 0 0)` as `0`) and of modular
counters (`(= 10 x)` makes `(ite (= x 11) 1 (+ x 1))` equal 11), so the
clause does not follow from the Boolean structure with every theory atom a
leaf and the one-constraint bridges (`_leaf_bridges`); the propositional
search ended in a model, and the unfolded grind fallback (227 ites) ran out
of heartbeats. When both searches of `_cnf_lemma` fail now,
`_theory_clauses` finds the missing theory facts as a lazy SMT solver
does: z3 (an untrusted oracle, as for `_relevant_structures`) takes a model
of the abstraction, checks the leaves' and atoms' values in it against
what the leaves denote (`_theory_expression`, arithmetic and Boolean nodes
only; uninterpreted ones since the same day, see "Theory clauses over
uninterpreted functions and sorts"), and a shrunk unsat core of those
literals is a clause excluding the model, until the abstraction is
unsatisfiable (at most 256 clauses). A clause over every leaf of the lemma would restate it as one theory fact,
without the fallback's helpers (scaled ite gates), so then the search
stops and the fallback stays alone, as before. Each
clause is a `have` the theory tactic proves over the leaves' unfolded
definitions and a fact for one more search, with ten times the prover's
limits (`_THEORY_CLAUSE_BUDGET`; the fallback stays under `first`), while
the proof kept stays within `_STRUCTURAL_REWRITE_CHARS` as before. Lean
checks every clause and step, so a wrong clause is a rejection. A clause
that does not hold is an elaboration error, which `first` catches; a
theory tactic that runs out of heartbeats is not caught and fails the
whole lemma, so the size bound and the every-leaf rule are heuristics
against that, not a guarantee (no input of the z3test smtlib-sample sweep
hit it). The 11-node
input takes 45 clauses (1.4 s), the search 36,000 steps and keeps a
0.45 MB proof, and the whole file verifies in 24 s at a 2.6 GB peak. The
15-node input's cnf lemma now checks too; the file then failed in a
propositional normalized rewrite that grind cannot prove (verified since
the same day, see "Link allowance of normalized rewrites"). Tests:
`test_cnf_lemmas_over_rewritten_ites_are_refuted_with_theory_clauses`
(two small inputs, checked with the fallback removed),
`test_theory_clause_search_stops_at_a_model_the_leaves_allow`, and the slow
`test_time_triggered_startup_verifies_through_theory_clauses`
(`test_proof_to_lean_arith.py`, data
`QF_LRA_tta_startup_simple_startup_11nodes.smt2`).

### Resolution types inferred; re-applications applied in place (2026-11-10)

Two parts of the outlined lemmas' text restated what Lean already knows. In
the 26.1 MB of Lean of QF_IDL `DTP_k2_n35_c245_s9` (which verified at
7.86 GB of the 8 GB cap), 46,002 of the 49,550 steps bound inside other steps
were unit resolutions keeping one literal, the clause's proof cut down by
`Or.resolve_*` and `Or.neg_resolve_*`, whose type those lemmas infer from the
clause's; their lets stated it again (`let _step_N : (formula_M _atoms
_vars) :=`). Such a let now states no type (`_INFERRED_TYPE`); every other
term (an injection into a wider conclusion, a case split, a proof by
contradiction) keeps it. 49,236 lets bound a step's or an imported lemma's
application to its hypotheses (`let _step_N := proof_step_N _inputs
_hyp...`) for one use in the term on the next line; that use is now the
application (`_reapplications_in_place`). Lean checks every term as before,
so a wrongly inferred type is a rejection, not a gap. DTP goes from 26.1 to
23.2 MB and verifies in 114 s at a 7.45 GB peak; plan-21 from 21.4 to
20.4 MB (78 s, 6.47 GB; 6.60 GB before), NEQ004 from 11.1 to 10.1 MB,
`swap_t2_np_sf_ai_00009_002` from 16.0 to 15.2 MB (104 s, 7.27 GB; 7.39 GB
before). Tests:
`test_resolution_types_are_inferred_and_reapplications_applied_in_place`,
`test_reapplications_used_once_are_applied_in_place`
(`test_proof_to_lean_lia.py`). A rescan of the earlier QF_AX/QF_AUFLIA
memory failures: `storecomm_t2_np_nf_ai_00050_007` (14.3 MB) verifies in
129 s at 7.64 GB, as it already did before this change;
`swap_t1_pp_sf_ai_00010_008` (35.7 MB) still fails at the cap, after 1,928
of its 12,176 declarations, in its theory lemmas rather than its proof
steps.

### Single imports, negated eliminations, and classical contradictions in place (2026-11-10)

Three parts of the outlined lemmas' text bound or wrapped what one
application states. In DTP's 32.2 MB of Lean, 70,817 eliminations of a
literal `(not p)` by a proof of p were `.resolve_left (fun _literal =>
_literal _step_N)` (2.6 MB); they are now `Or.neg_resolve_left` and
`Or.neg_resolve_right` on the proof itself (Lean core, no axioms). 92,491 of
its 100,549 imported lemmas were used once in the lemma importing them;
such a lemma is now applied at that use, by name or in the line that
re-applies it to its hypotheses (`_merge_single_imports`). 15,068 proofs by
contradiction named their formula and a witness `let _dfN :=
Classical.propDecidable ...` (1.9 MB); classical lemmas now use one helper,
`classical_by_contradiction`, which is `Decidable.byContradiction` at
`Classical.propDecidable` (the same axiom as before;
`Classical.byContradiction` would add `propext` and `Quot.sound`) and takes the
formula from the expected type. QF_IDL `DTP_k2_n35_c245_s9` goes from 32.2
to 26.1 MB and verifies for the first time, in 117 s at a 7.86 GB peak;
`swap_t2_np_sf_ai_00009_002` (QF_AX) from 20.6 to 16.0 MB and verifies
(105 s, 7.39 GB); plan-21 from 23.4 to 21.4 MB (79 s, 6.60 GB; 87 s and
7.0 GB before); NEQ004 from 13.9 to 11.1 MB. Tests:
`test_single_imports_and_negated_eliminations_are_applied_in_place`, slow
`test_disjunctive_temporal_refutation_verifies_under_the_memory_cap`
(`test_proof_to_lean_lia.py`). Still open: DTP is close to the cap; its
largest remaining parts are the nested step headers (`let _step_N :
(formula_M _atoms _vars) :=`, 2.6 MB) and the lemma statements'
hypothesis chains.

### Hypotheses named by their binders; resolutions closed on the right (2026-11-10)

A `hypothesis` step was bound like any other step: a function of its own
binder `_hypN`, re-applied by each user, and, used by several steps, an
outlined lemma `fun _hypN => _hypN` imported by every lemma using it. In
DTP's 36.9 MB of Lean that was 3.3 MB. Its users now name the binder
itself, which is in scope wherever the step's hypotheses are
(`_direct_hypotheses`); only the premise of a `lemma`, which discharges the
binder, keeps its step. A unit resolution whose literals after the last
kept one are all eliminated is closed by `Or.resolve_right` on that tail
instead of an `Or.elim` case split; in DTP most resolutions keep one literal
of a two-literal clause. DTP goes from 36.9 to 32.2 MB and still fails at
the 8 GB cap, after 13,579 of its 16,557 outlined lemmas (11,991 of 17,084
before); plan-21 from 25.5 to 23.4 MB, NEQ004 from 16.5 to 13.9 MB,
`swap_t2_np_sf_ai_00009_002` from 22.7 to 20.6 MB. plan-21 verifies in 87 s
at a 7.0 GB peak (7.5 GB before); the swap file still fails at the cap.
Still open: imports of shared steps under hypotheses, each followed by its
re-application (about 1 MB of DTP), and the lemma statements' hypothesis
chains.

### Steps under hypotheses bound inside the step using them (2026-11-10)

A proof step under hypotheses (the clause log's lemmas and the legacy
core's `hypothesis` steps) was a let-bound function of them: its binders
restated every hypothesis formula, and each step using it re-applied it to
them. Outlined lemmas restated their own statement the same way and passed
the interpretation to every lemma they imported. In the 58 MB of Lean of
QF_IDL `DTP_k2_n35_c245_s9` this was 28 MB of the 54 MB of proof steps.
Lean's memory grows with the elaborated text, about 160 bytes per
character there (4,000 trivial theorems of the same signature cost only
0.2 GB), so plan-21 and DTP ran out of the 8 GB cap. Now (`_step_blocks`,
`_outline_steps`):

- a step under hypotheses that one other step uses is bound inside it,
  where its hypotheses are in scope, at most 32 such steps deep;
- an outlined lemma's own step is its statement: its hypotheses are the
  binders of a `fun`;
- the interpretation is implicit in outlined lemmas, determined by the type
  of `_inputs`, and the classical witnesses' types are inferred.

plan-21 goes from 33.2 to 25.5 MB and verifies in 92 s at a 7.5 GB peak
(it failed at 95 s before). DTP goes from 58.4 to 36.9 MB and still fails,
after 11,991 of its 17,084 outlined lemmas (7,921 before); NEQ004 goes from
21.6 to 16.5 MB, the QF_AX swap file `swap_t2_np_sf_ai_00009_002` from 27.1
to 22.7 MB (still failing). Still open: the shared steps (each its own
lemma, imported and re-applied by every user) and the `Or.elim` resolution
terms are most of what remains in DTP.

### euf lemmas without ite gates and array axiom instances (2026-11-10)

Every theory lemma proved by `_grind_lemma` got the gates of every
arithmetic ite it reaches and, with arrays, the instances of the array
axioms for every read it reaches. `euf` lemmas need neither. Z3's egraph
internalizes an ite term as a leaf without arguments
(`euf::solver::internalize`), and the ite's gates are tseitin clauses of
their own. The egraph applies no array axiom either: those are `array`
lemmas, and a theory's equality enters an `euf` hint as a literal. The C++
checker (`eq_theory_checker`) accepts an `euf` hint by union-find and
congruence alone. So an `euf` lemma now states only the bodies of the
folded array terms (`_t`), the map identities (`_map_identities`, with
`_mc` among them), and the commutativity of extensionality witnesses
(`_xc`), which its `comm` claims may use. Its tactic is
grind alone: omega, tried first over Int, ran out of heartbeats on several
dlx-regfile `euf` lemmas, and `first` does not catch that. A lemma that
reaches ites is first tried with them folded, unfolding only the
definitions outside them. The unfolded proof stays as the fallback, for
facts written out after the unfold that inline an ite. The other theory
lemmas are unchanged. Dropping hypotheses cannot make Lean accept more,
and a lemma that needed one fails.

| Input | Before | Now |
| --- | --- | --- |
| `register_file_instance(8)` (QF_AUFLIA shape, `qf_uflia`) | 6.0 MB, 136 s, 3.9 GB | 5.1 MB, 20 s, 1.8 GB |
| dlx-regfile, file without the proof steps | about 30 MB, not checked; without gates and read facts but unfolded with omega: 7.7 MB, 1,372 s, 10 GB, 101 error lines (heartbeats) | 8.0 MB, 255 s, 5.2 GB, one `cnf` lemma out of heartbeats |
| QF_UFLIA `EufLaArithmetic/hard16` | 12 MB, 76 s, 4.5 GB (2026-11-08) | 11.4 MB, 55 s, 3.9 GB |

Still open: dlx-regfile still does not verify. Its one `cnf` lemma
reaches 227 ites; the propositional prover gives up and the unfolded
grind fallback runs out of heartbeats. Its outlined proof steps are 14 MB
of the 22 MB file.

Tests: `test_congruence_lemmas_state_no_ite_gates_or_array_axioms` (fails
before: 346 of the 348 `euf` lemmas of `register_file_instance(8)` carried
facts) and `test_congruence_lemmas_over_ite_chains_verify`
(`test_proof_to_lean_array.py`).

Update (2026-11-10, later): the unfolded fallback under `first` is dropped
for `euf` lemmas, so the folded proof is their only one. (The attempt
normalized by the rewriter's store identities stays as before, over the
full unfold, since its simp cannot rewrite inside a folded ite; no `euf`
lemma of the documented inputs gets it.) With the
fallback removed, the whole Lean test suite still passed, so no `euf`
lemma in it needed the fallback. The fallback doubled the lemmas' text.
`maxHeartbeats` is per declaration, so a folded attempt that used up the
budget before failing would also have left the fallback none.

| Input | With the fallback | Folded proof only |
| --- | --- | --- |
| `register_file_instance(8)`, file | 5.12 MB, 20 s, 1.83 GB | 4.28 MB, 7 s, 2.52 GB |
| `register_file_instance(8)`, `euf` lemmas | 1.55 MB | 0.71 MB |
| dlx-regfile, file / `euf` lemmas | 22.3 MB / 5.56 MB | 18.6 MB / 1.80 MB |
| dlx-regfile, theory lemmas without the `cnf` one | 206 s, 5.0 GB | 206 s, 4.9 GB |

The dlx-regfile time does not change: Lean parses a fallback that is
never taken but does not elaborate it. The `cnf` lemma `th_lemma_1612`
still fails. Its clause relates the input's disequality (115 ites) to the
form sat.smt's preprocessing rewriter gave it (114 ites). The rewriter
merges nested ite conditions into disjunctions and pushes the `select`
into the ites, so no level-by-level correspondence pairs the two terms.

Update (2026-11-10, iteration 109): `array` th-lemmas keep their ites
folded too. Lean's profiler on dlx-regfile's theory lemmas (without the
`cnf` one) put about 150 of the 208 s in its 50 `array` lemmas: each
carried about 128 ite gates and 37 read facts, unfolded about 60 ites, and
went to `first | omega | grind`. An array lemma is one axiom instance over
the terms of its literals: `array::solver::assert_select_store_axiom`
builds it over the store it is given, and the array solver internalizes
no ite (an ite of arrays meets a store only through the egraph, by the
ite's tseitin gates). So an `array` lemma now gets no ite gates (nor the
Real scaling facts of `_folded_ite_gates`), unfolds only the definitions
outside its ites, and states the array facts of the nodes outside them,
without the rewriter's reads through ites of arrays (`_si`). The one ite
it unfolds is the select-map axiom's own over a map of ite, which equates
the read with the ite of the reads (`_map_read_values`); folded, grind
failed on `map_ite_symbolic`. The tactic is unchanged.

| Input | Before | Now |
| --- | --- | --- |
| dlx-regfile, theory lemmas without the `cnf` one | 208 s, 4.9 GB | 25 s, 2.2 GB |
| dlx-regfile, `array` lemmas / file | 0.90 MB / 18.6 MB | 0.03 MB / 17.7 MB |
| `register_file_instance(8)`, its 8 `array` lemmas | 64 gates, 40 read facts, 23,551 characters | 8 read facts, 3,951 characters |

dlx-regfile still fails on its `cnf` lemma `th_lemma_1612`. Tests:
`test_array_lemmas_keep_their_ites_folded` and
`test_array_lemmas_over_ite_chains_verify` (`test_proof_to_lean_array.py`).

Update (2026-11-10, iteration 110): `euf` lemmas that reach ites state
only the facts of the nodes outside them, as `array` lemmas do: the `_t`
body of a store, the excluded middle of a Boolean argument, a cast or
distinct fact about a term that only a folded ite reaches cannot meet the
goal. Their tactic and unfold are unchanged.

| Input | Before | Now |
| --- | --- | --- |
| dlx-regfile, `euf` lemmas (`_t` facts) / file | 1.75 MB (8,139) / 17.7 MB | 0.72 MB (1,122) / 16.7 MB |
| dlx-regfile, theory lemmas without the `cnf` one | 27 s, 2.23 GB | 19 s, 1.58 GB |
| `register_file_instance(8)`, `euf` lemmas (`_t` facts) | 0.69 MB (3,592) | 0.45 MB (1,817) |

Test: `test_congruence_lemmas_state_no_ite_gates_or_array_axioms` (fails
before: `_t` facts of stores only ites reach).

### Array facts stated over folded definitions (2026-11-10)

A rescan of z3test's `smtlib-sample` QF_AUFLIA files found that
`cvc/dlx-regfile` (z3 answers unsat in 0.04 s, export 7 s) never finished
reconstructing: after five minutes the reconstructor was still rendering
the facts of nine theory lemmas. The register file is read through shared
nested ites, and the array facts of `_array_helpers` (`_t` store bodies,
`_s` reads of stores, `_x`, `_d`, map facts) and, with arrays, the ite
gates were written out, with every definition expanded down to the
leaves. Text for a shared ite DAG grows exponentially with its depth.

Now the array facts name the definitions of the nodes they mention
(`_store_apply ((term_a ..)) (term_i ..) (term_v ..) (_vars 3)`), and the
ite gates and scaling facts of `_folded_ite_gates` are stated folded with
arrays too. `_grind_lemma` reverts them before its fallback's `unfold` and
introduces them after it, as it already did without arrays. Array terms,
constants, variables, and numerals are written as before. A node's facts
that mention nothing else are stated after the unfold as before, not
reverted. Reverting them anyway (the many facts of storecomm's stores
over variables) took Lean from 118 s and 5.6 GB to 155 s and 7.9 GB on
`storecomm_t3_pp_sf_ai_00060_005`. The unfold does not enter array terms
(`_definition_names`), and an index or a stored value may occur in the
goal only inside a folded store, so the nodes the facts mention are also
roots of that unfold. Without those roots, grind fails on the lemmas.

| Input | Before | Now |
| --- | --- | --- |
| `array_chain_instance(6)` (QF_ALIA) | 6.7 MB, 78 s, 3.9 GB | 0.36 MB, 3 s, 0.8 GB |
| `array_chain_instance(8)` | 57 MB, not checked | 0.74 MB, 17 s, 1.4 GB |
| `array_chain_instance(8, "index")` | 55 MB, not checked | 0.84 MB, 6 s, 1.7 GB |
| `array_chain_instance(8, "real")` (QF_AUFLIRA) | 57 MB, not checked | 0.81 MB, 4 s, 0.9 GB |
| dlx-regfile | no output after 5 min | 6.5 s, 44 MB of Lean (Lean: see below) |

The storecomm, storeinv, and swap files have shallow terms. Their text is
byte-identical or up to 3% smaller. Every array-free certificate of the
documented test inputs is byte-identical, and so are 124 of the 198 with
arrays. `_scaling_helpers` and `_ite_gate_helpers`, the
written-out forms, are no longer reachable and are removed.

Still open: dlx-regfile does not verify yet. Its 44 MB file reached 12 GB
in Lean and was stopped after 20 minutes. Of its 854 theory lemmas, 803
are `euf` lemmas, each reaching about 66 ites, and every reachable ite
gets two gates. Gates alone are about 80% of a lemma's text, and the
outlined proof steps add another 14 MB. The swap files of 66 to 250 MB
belong to the many-lemma memory class.

Tests: `test_array_facts_are_stated_over_folded_definitions` (fails before
on size and without the unfold roots on the unfold line) and
`test_nested_ite_chains_through_arrays_verify` (`test_proof_to_lean_array.py`).
The tests that drop facts to show they are needed now also drop the
dropped facts' names from the revert and intro lines (`_without_facts`).

### cnf lemmas searched again over an unsat core (2026-11-07)

QF_IDL `planning/plan-21` is one assertion with a disjunction of cases per
time step. One of its 33 cnf lemmas ties a clause Z3 derived from one step
to the assertion. `_PropositionalProver` split the true disjunction with
the fewest open disjuncts, earliest first, so it went through the cases of
about fifty earlier steps (about 150 propagation steps each) and ran out of
its budget (also at 20 times the budget). The unfolded fallback then failed
in Lean (`grind`: `simp` step limit).

When the search of a cnf lemma gives up, `_cnf_lemma` now asks z3 for an
unsat core of the propositional abstraction: every gate's definition under
a guard of its own (`_relevant_structures`). z3 is an untrusted oracle
here, and Lean checks the proof as before. The search is then repeated over
the gates in the core. Only those propagate and are split, and the gates
outside the core that feed them are split like atoms. On plan-21 the core
has 360 of 5,649 gates (0.24 s of z3, 0.4 million rlimit; minimizing the
core gave the same 360 at a hundred times the cost), and the lemma is proved
with two case splits and 18 KB of proof.

plan-21 as a whole still fails: its 33 MB Lean file peaks at 8.6 GB and
hits kernel memory errors in outlined proof steps (verifies since
2026-11-10, see "Steps under hypotheses bound inside the step using
them"). RTCL `tf_20`/`tf_30`
are unchanged (they verify since 2026-11-14, by the sweep): their cores
have about 3,000 gates, and the search over them still runs out of budget. That retry is not free: on `tf_20` the core
(3,123 of 12,943 gates, 0.6 s) and the second search raise reconstruction
from 0.7 s to 5.4 s for identical output. The cores that help are smaller
(plan-21 6%, the FISCHER6-4 lemmas under a 25,000-character budget 7%,
against 24% for `tf_20`), but three inputs are too few to pick a core-size
cutoff, so bounding the second search is left open.

### Propositional proofs keep the steps they use and drop unused splits (2026-11-07)

A first Lean status of z3test's `smtlib-sample` QF_IDL files (the files of
at most 160 KB) found 6 of 17 verified and 5 failing in Lean on
heartbeats or memory (`DTP_k2_n35`, `plan-21`, and three RTCL circuits).
The other 6 exceed Z3's 20 s limit (4) or the replay's 120 s limit (2,
`qlock`). The three RTCL
`ckt_PROP*_tf_*` circuits failed the same way. A cnf lemma ties a clause
Z3 derived from an ite chain (9, 19, or 30 cases) to the one assertion. The
search of `_PropositionalProver` gave up on it, and the unfolded fallback
ran out of heartbeats. The search split atoms in order of how many gates
read them, and on `tf_10` it went 31 atoms deep. It exhausted its
character budget on splits whose two branches both closed by facts found
before the split. `_prove` now tracks which `have` names each proof uses
(`_needed_lines`). A branch whose proof does not use its hypothesis proves
the goal before the split, so the split and its other branches are dropped
(backjumping). Every proof also keeps only the steps it uses.

Results:

- `tf_10` (now `lean/python/data/QF_IDL_ckt_PROP1_tf_10.smt2`) verifies
  in 3 s at 1 GB.
- BubbleSort's cnf proof shrinks from about ten thousand steps to 853, and
  the file checks in 9 s at 1.8 GB (about a minute at 4.5 GB before).

Still open (closed on 2026-11-14 by the sweep, see "A cnf lemma the search
gives up on is swept gate by gate"): `tf_20` and `tf_30` keep the
fallback. Their search explodes even with 100 times the budget. Restricting the search to the gates of a
z3 unsat core (about 2,600 of 13,000) did not help, nor did other split
orders. The search seems to need clause learning or proof guidance from
a SAT solver's refutation.

### Distincts over the same terms in other orders (2026-11-07)

`(distinct c0 ... c11)` with `(not (distinct c11 ... c0))` over Int exported
but failed Lean: Z3's rewriter sorts a distinct's arguments, so the two
assertions simplify to false before the log, and the exporter's cnf lemma
tying them had the two distincts as unrelated opaque leaves (the second has
no pair node of its order), so it went to omega over the unfolded pairs and
ran out of heartbeats from twelve arguments (33 arguments, iter-090's
repro, likewise). A distinct now becomes its pairs also when a pair is
logged the other way round or another distinct ranges over the same terms
(`_distinct_pair_leaves`, `distinct_term_sets`), and a synthetic pair leaf
`(a = b)` is bridged by `eq_comm` to the node `(= b a)` or the synthetic
leaf `(b, a)` of the other distinct (`_leaf_bridges`), so the propagation
proof covers it. Twelve and 33 Int terms, and 33 over U, check in 2 to 4 s
with the fallback dropped (`test_reordered_distincts_verify_by_propagation`
in `test_proof_to_lean_lia.py`,
`test_reordered_distincts_verify_by_propagation_alone` in
`test_proof_to_lean_uf.py`).
The cost grows faster than the bridges: 60 reversed Int terms (1770
bridges) took about 32 s with or without the fallback, so a reordered
distinct of about a hundred terms may reach the heartbeat limit; no size
cap guards it. The criterion is global to the certificate (a distinct
expands in every cnf lemma once another distinct over its terms exists
anywhere), as the pair-node criterion is; a per-clause criterion would
spare the prover the unbridged pairs.

### Negated distincts whose every pair is refuted (2026-11-07)

A negated distinct of 30 or 40 Int terms pinned to distinct values (435 or
780 pairs, each refuted by the proof) exported but failed Lean on three
counts. The rewrite of `(not (distinct ...))` into the disjunction of its
pairs went to grind over the unfolded sides and ran out of heartbeats; it
is now proved by one De Morgan step per pair
(`_negated_distinct_rewrite`: `Classical.not_and_iff_not_or_not`,
`Classical.not_not`, `eq_comm` for a pair written the other way round),
any other shape still goes to grind. The `lemma` steps discharging the
pairs' hypotheses projected each literal from the negated clause with its
own `Or.inr` chain, quadratic in the clause width (a 2.7 MB line); over a
clause wider than 32 literals they now start from tails of the negated
clause let-bound every 32 literals. And a step with hundreds of premises or
clause literals elaborated about ten times slower inside a 500-step outlined
chunk than alone, so outlining counts a step wider than 64 by its width
(`_outline_weight`). The 40-term input now checks in about 8 s
(`test_negated_wide_distincts_verify`, `test_proof_to_lean_lia.py`). Z3's
rewriter writes every pair `(= ai aj)`, so the `eq_comm` congruence is
checked on a certificate with reversed pairs
(`test_negated_distinct_rewrites_of_reversed_pairs_verify`); a
33-term strict order chain checks in 90 s, and 34 terms over U with distinct
f-images in 150 s (12.8 MB of Lean, mostly many small lemmas), neither in
CI.

### Distincts of more than 32 terms (2026-11-07)

Every input with a root `distinct` of more than 32 arguments, in any
fragment, failed to export through the clause log: the sat.smt core
encoded it over a fresh sort and function (`distinct-elems`, `dist-f`, and
an at-least-2 constraint for a negated one), which the replay rejects ("the
clause log declares a sort absent from the input"). With proofs
(`use_drat()`) `add_distinct_axiom` and `add_not_distinct_axiom` in
`src/sat/smt/euf_internalize.cpp` now log the pairwise clauses at any width,
as they did up to 32 arguments; without proofs nothing changes. Second, the
certificate keeps only the pair equalities the proof uses, and a distinct
with any pair missing was one opaque leaf in the cnf lemmas tying a logged
`(not (= a b))` to it, so those lemmas fell back to omega and grind over the
unfolded distinct, which ran out of heartbeats over Int from 30 arguments
(435 pairs). A missing pair is now a synthetic leaf rendered as the
distinct's conjunct (`_distinct_pair_leaves`), and the propagation proof
projects the logged pairs. Wide distincts over U and Int verify in about a
second. Tests: `test_wide_distincts_are_clausified_pairwise_under_proofs`
(`test_proof_certificate.py`), `test_cnf_lemmas_project_the_logged_pairs_of_a_wide_distinct`
and `test_wide_distincts_verify_through_their_logged_pairs`
(`test_proof_to_lean_lia.py`), `test_distincts_of_more_than_32_terms_verify`
(`test_proof_to_lean_uf.py`). Still open then (done since, see "Negated
distincts whose every pair is refuted"): a negated wide distinct whose
every pair the proof refutes exports, but its Lean text is quadratic (528
pairs under a strict order give 25 MB; the 528-literal clause is projected
by `Or.inr` chains, and over Int the rewrite of the negated distinct into
the disjunction goes to grind). Also open, and older than this change: a
wide distinct with an ite argument whose clauses Z3 simplified under a unit
(34 `f` applications, `(+ x 1)`, and `(ite (> x 0) (f 3) (f 4))` with
`x = 2`) still sends the cnf lemmas over the ite's value to grind over the
unfolded distinct, which runs out of heartbeats from about 30 arguments; the
base reconstructor emits the same text at 30 arguments. Clausifying pairwise
under proofs is quadratic in the width (1000 arguments: about 8 s and 34 MB
of clause log, against 0.02 s without a log); the encoding is not capped,
as the fresh-symbol encoding above the cap could not be certified anyway.

### Arrays of enumerations (2026-11-06)

Every array sort with an enumeration component was rejected ("unsupported
sort"). Arrays whose element sort is an enumeration, `(Array I Color)` over
Int, Real, Bool, uninterpreted, or array index sorts, are now certified
through the clause log: array constants, functions into and over them,
store, ite, select, equality, and extensionality. The datatype solver splits
on reads of such arrays, so Lean must know that every read is a constructor:
the interpretation gains a field per array constant (`enum_acases_i`, over
every index of the Lean index type) and per function into such arrays
(`enum_afcases_j`, over every argument list and index), sound because a
model's arrays embed with a constructor as their value outside the index
sort. A read of a store or of an ite over arrays is a constructor by the
cases of what it may evaluate to; each lemma reaching a read gets that fact
as a proof term built along the read's array (`_cases_store`,
`_cases_ite`, theorems of the prelude, down to the fields), so grind gets
the read's disjunction ready-made. Still rejected, explicitly: arrays
indexed by an enumeration (extensionality would have to range over its
finitely many values, which the Lean function type over `_m.U` does not
have), arrays of an enumeration nested in other arrays, constant arrays,
default values, and maps over them. Random sweeps
(`random_enum_array_instance`, seeds 1-150 over Int and over uninterpreted
indices, 1-100 of `variables=3, constraints=16, depth=3`): 200
unsatisfiable seeds, all verify. They are not complete: in the review's
sweep of `index="U", constraints=14, depth=3`, 4 of 37 unsatisfiable seeds
(200-259: 219, 223, 224, 251) fail Lean with grind errors. The cause
predates this section and affects `(Array Int Int)` alike: `_array_helpers`
states `_store_apply` only for a read whose array is itself a store, so a
read through an ite over a store, `(select (ite p (store a1 k c) a0) k)`,
which Z3's rewriter evaluates to `(ite p c (select a0 k))`, gets no value
(done 2026-11-06: the `_si` facts walk the ite branches, see "Constant
arrays of enumerations, and the rewriter's constant-array evaluations";
seeds 219 and 251 are pinned). The read cases are built on an explicit stack, so a
read through 1,100 nested stores is reconstructed without RecursionError
(`test_proof_to_lean_deep.py`, reconstruction only: its 1,100 enumeration
constants are 1,100 fields, a structure that alone runs out of heartbeats;
the same chain 200 levels deep passes Lean). Tests: `test_proof_to_lean_enum.py` (eight
documented inputs `ENUM_ARRAY_INPUTS`, four pinned seeds, the fields, the
rejections, the replay's constructors of element sorts, and the read cases
failing Lean when dropped).

### Store chains over two constant arrays compared (2026-11-06)

A random QF_ALIA sweep with constant arrays, default values, stores, and ite
of arrays over Int elements (`random_constant_array_instance` in
`test_proof_to_lean_array.py`) found two more of the rewriter's evaluations
Lean could not follow. `array_rewriter::mk_eq_core` decides `(= S T)`, for
store chains S and T over constant arrays `(const v)` and `(const w)` with an
infinite index sort, as the conjunction of `(= (select S i) (select T i))`
over the stored indices i and `(= v w)`, after dropping an ite of an array
with itself. The direction from S = T was already stated (`_e` facts of
`_constant_array_comparisons`); the converse is extensionality, which grind
does not do, and `_const_eq_store` covered only one store over one constant
array. `_constant_chain_extensionality` now states and proves the converse
per such equality (`_x` facts: funext, a case split on the stored indices,
and the new prelude theorem `_store_off` down to the constants). Second,
`(store (const c) i (ite p c c))` folds into `(const c)`: the array rewrite
alternative's simp set has `ite_self`, so simp drops the ite before
`_const_store_self` folds the store (rewrite steps with a store always get
that alternative; on the 528 seeds no other step needed it). Seeds 131, 139, and 246 failed Lean
before and are pinned (`CONSTANT_ARRAY_SEEDS`); 528 unsatisfiable seeds of
four sweep configurations verify, none rejected. Five documented inputs (one
over Real indices) fail Lean with grind errors only without the new facts
(`test_constant_chain_facts_are_needed`).

Long chains (2026-11-06, later). The read facts of
`_constant_array_comparisons` are every store and constant array of the sort
read at every index stored into it, quadratic; above `_COMPARISON_READS` (64)
they were all dropped, so the `_x` facts lost the evaluations of their
premises and two chains of five numeral stores already failed Lean. Above the
cap the facts are now the reads the rewriter evaluates in each comparison of
store chains over constant arrays (`_chain_comparison_reads`): each side read
at the indices stored into either side, down to the outermost store at that
index or to the constant. A random sweep of such comparisons
(`random_chain_comparison_instance`, three chains of 3 to 10 stores over Int
or Real indices) went from 20 of 45 unsat seeds verified to 145 of 145 (seeds
1-300, 91 above the cap, at most 122 targeted reads). Seeds 13 and 14 are
pinned, and the documented input `long_store_chains_over_two_constants` fails
Lean without its read facts. The targeted reads are still quadratic, about
n(n+2) for two n-store chains, and each is repeated in every case of the
rewrite's proof, so they have a cap of their own, `_CHAIN_COMPARISON_READS`
(640), above which no read facts are stated, as before. Two 24-store chains
(624 reads) check in 2.8 s and 1.5 GB; uncapped, 32 stores took 3.5 GB, 40
stores 7.6 GB, and two 64-store chains over `(const 0)` and `(const 1)`, which
checked in 1.2 s without read facts, exceeded the 12 GB watchdog
(`test_chain_comparison_reads_are_bounded`).

Real sorts (2026-11-06, iteration 86). `random_constant_array_instance` now
takes the index and element sorts (Real numerals are integers or halves in
lowest terms). Two gaps showed, neither specific to Real. First, a clause
the exporter ties to the assertions through an unsat core may get a cnf lemma
that reads an array equated to a constant array, with no read of the
constant array: for `(= a (const 1))` and `(distinct 3 (select a k) (select a
0))` the split clause `(not (= 3 (select a k)))` is implied by the equality
alone, so the lemma is `(not (= a (const 1))) \/ (not (= 3 (select a k)))`,
which grind cannot prove from the stored-index reads. Each store and constant
array a side of an array equality reaches now also gets its value at every
index read from the sort (`_compared_side_reads`, within
`_COMPARISON_READS`). Second, Z3's congruence closure takes `(_ array-ext 0)`
as commutative (a `comm` claim of an euf hint merges the witnesses of
`(= a b)` and `(= b a)`); `_array_diff` is an epsilon over a predicate that is
propositionally symmetric, so the new prelude theorem `_array_diff_comm`
proves it and each witness gets it as a fact. Over Real/Real, seeds 1-300
went from 188 to 190 of 190 unsat seeds verified; Int/Real and Real/Int seeds
1-150 verify, except one Real/Int seed rejected ("arithmetic step over both
Int and Real atoms"); Int/Int seeds 1-200 still verify (133 of 133). The
documented inputs `read_of_an_array_equated_to_a_constant` (Int and Real)
and `commuted_extensionality_witnesses` fail Lean without the new facts.
Still open: an index written as an unnormalized numeral expression, `(/ 2 2)`
next to `1.0`, which the rewriter evaluates before applying a store identity
while grind keeps `2 * 2⁻¹` and `1` apart as array indices.
Update (2026-11-07): closed. `_store_identity_instance` compares indices and
values as numeral expressions (`+ - * /` and `to_real` over numerals, no
division by zero), and the store-identity simp alternative first rewrites
each outermost numeral expression to its value with a grind-proved fact
(`_numeral_facts`, pre-order `↓`, so an expression shared with an enclosing
one cannot block it). With `random_constant_array_instance(unnormalized=0.8)`,
671 of 673 unsat seeds verified before and 672 after; six documented inputs
(`NUMERAL_EXPRESSION_INPUTS`) failed before. The remaining seed
compares an ite of store chains with a store chain over constant arrays,
which still fails Lean with plain numerals too.
Update (2026-11-07, iteration 89): closed. The sat.smt core logs an asserted
`(= (ite p S S') T)`, for store chains over constant arrays, as the outcome of
comparing each branch with T (`x0 = x1` for `(= (ite p (store (const x0) k
x1) (const x0)) (store (const x1) 1 x0))`), and the replay ties the two by a
rewrite step. grind splits the ite but `_x` facts existed only for sides that
are chains, so the branch comparisons had no converse. Each pair of a leaf of
one side's ite tree with a different leaf of the other now gets one
(`_ite_chain_extensionality`, over the leaves' terms, at most 16 pairs), and
the reads above the cap walk every leaf (`_chain_comparison_reads`). Seed 102
(Real/Int) now verifies and is pinned; three documented Int inputs (an ite on
one side, on both, nested) failed Lean before and fail with grind errors
without the new facts. The leaf walk visits each ite once (a shared ite DAG
took exponential time otherwise), and an equality above the 16-pair cap gets
no chain-comparison reads, so it cannot push the others over
`_CHAIN_COMPARISON_READS`.

### Constant arrays of enumerations, and the rewriter's constant-array evaluations (2026-11-06)

Constant arrays of an enumeration, `((as const (Array Int Color)) c)` over
Int or Real indices, are certified through the clause log, and so are default
values of arrays built from constant arrays by store and ite. A read of a
constant array is its value (`_cases_const`), the default value of one is
too (`_cases_default_const`), and the default value of a store is that of
the array below (`_cases_default_store`), so `_read_cases` walks on through
them. The default value of an array constant or application is rejected
explicitly by the exporter: `_default` of an array that is not constant
almost everywhere is an arbitrary value of `_m.U`, not provably a
constructor. Random sweeps of `random_enum_array_instance(constant=True)`
(seeds 1-300, 178 unsatisfiable) exposed four gaps that are not specific to
enumerations and fail `(Array Int Int)` inputs alike; each is closed:
the exporter's cnf th-lemmas now get the default and read facts of
constant-array comparisons that rewrites get (the old backlog item
"constant-array comparisons outside rewrites"); the array rewrite
alternative's simp set evaluates reads of constant arrays (`_select_const`),
folds `(store (const c) i c)` into `(const c)` (`_const_store_self`, moved
from the map prelude into the constant-array prelude), and decides `(= (const
c) (store (const c) i v))` as `(= c v)` either way round (`_const_eq_store`,
`_store_eq_const`); and a read of an ite over arrays gets the facts of a read
of each store or constant-array branch (`_si` facts), which also closes the
iter-082 review's failures of seeds 219, 223, 224, and 251 (all 37
unsatisfiable seeds of that sweep verify). All 178 unsatisfiable constant
seeds verify. Tests: `test_proof_to_lean_enum.py` (`ENUM_CONSTANT_INPUTS`,
`ENUM_CONSTANT_SEEDS`, seeds 219 and 251) and `test_proof_to_lean_array.py`
(five QF_ALIA inputs, one per gap).

### Nested arrays (2026-11-05)

Arrays of arrays, and arrays indexed by arrays, were rejected ("unsupported
array operator: select", "only arrays over uninterpreted sorts"); z3test
`3006`, `segfault2`, `3141`, `3529`, `3728` declare them (all sat, so none
certifies). The exporter, the clause-log replay (sort names `(Array Int
(Array Int Int))`, nested in constant arrays too), and the reconstructor
now admit an index or element sort that is itself a supported array sort,
at any depth. Lean renders it as a function type (`Int -> (Int -> Int)`,
family `arrs_iaii`); the extensionality witness over array indices is
chosen with a constant function. Reads, witnesses, and default values
whose values are arrays are unfolded in lemmas (`_folded_array`; the array
solver introduces the default row of a constant array of rows itself,
`const_rows_default`); only stores, ites, constants, maps, and
applications stay folded. Maps and set operators over sets indexed by
arrays are rejected: the embedding of a model's outer arrays is fixed off
the embedded indices, and a connective does not commute with it there.
The rewriter evaluates a
read through a stored row, `(select (select (store a i (store r j v)) i)
j)` to `v`, with no read term of the stored row, so each row stored along
the outer chain (recursively, three levels deep too) gets the read facts of
its own levels at the read's index (`_n` facts, `_stored_rows`; shown
necessary in Lean). A gap present before for
plain Int arrays showed up in a random sweep: a read that is both an opaque
Int atom of a lemma and the value of a folded store was never unfolded in
the generalization fallback, so grind failed (`stored_read_atom`, 7 lines
of QF_ALIA); `_definition_names` now takes the atoms as roots. Constant
arrays over array indices and array-valued default values stay rejected.
28 documented inputs (`NESTED_ARRAY_INPUTS`) verify in Lean, as do the 104
unsat seeds among 350 random two-dimensional Int array instances (stores,
reads, and ites of matrices and rows).

### Arrays over Bool indices (2026-11-05)

`(Array Bool E)` was rejected by the exporter ("only arrays over
uninterpreted sorts, Int, and Real") and the reconstructor ("unsupported
array sort"), which blocked z3test `5798.smt2`. Both now admit Bool as the
index sort over every element sort (uninterpreted, Int, Real, Bool), with
store, ite, extensionality, functions into and over such arrays, and maps
over sets of them; the clause-log replay needed no change. Lean's index type
is `Prop` (`_m.arrs_bi : Nat -> Prop -> Int`): an index is a formula, two
indices are equal as propositions, and the extensionality witness is a
formula chosen with `True`. A model's array over Bool embeds as `fun p => a
(decide p)` (injective, and commuting with select and store by propext), so
the generic array facts apply. Two gaps showed up: the rewriter skips a
store at `false` in a read at `true` as it skips stores at other numerals,
so `_distinct_values` now compares `true`/`false` too
(`bool_index_read_through_value_stores`, shown necessary in Lean); and the
gate clause `(or (not (= (not p) p)) (not (not p)) p)` of the index equality
of stores at `p` and `(not p)` is resolved by the SAT solver to `p` (the
double negation is one literal there), which the reconstructor rejected
("incorrect unit-resolution conclusion"). `_resolution` now concludes a kept
`(not (not x))` as `x` when `x` is kept or concluded, by
`Decidable.byContradiction` with `x`'s decidability witness
(`bool_index_negated_stores`). Constant arrays and default values over Bool
indices stay rejected (a finite index sort), as do arrays of arrays. z3test
`5798.smt2` and eleven synthetic inputs (`BOOL_INDEX_INPUTS` in
`test_proof_to_lean_array.py`) verify in Lean.

### Arrays with Bool elements (2026-11-04)

Sets, `(Array I Bool)`, were the commonest remaining array rejection
("unsupported propositional operator: select"). The exporter and the
reconstructor now admit Bool as an array's element sort over every
supported index sort (uninterpreted, Int, Real), with constant arrays,
default values, functions into and over such arrays, and ite; the clause-log
replay needed no change. Lean's element type is `Prop` (`Prop : Type`, so the
array definitions apply unchanged): an array is a predicate (`_m.arrs_ib :
Nat -> Int -> Prop`), a read `(_select a i)` is a formula, a stored or
constant value is a formula, and a Bool default value is `_default ... :
Prop`. The array solver's store axiom over a Boolean value, `(= v (select
(store a i v) i))`, is a Bool equality (Iff); an `array` lemma may compare
Bool terms only when some array has Bool elements. Bool indices and arrays
of arrays were still rejected then (Bool indices are admitted since
2026-11-05, above); `map` over sets is supported since 2026-11-05 (below).
Along the way a gap for every element sort was closed: Z3's rewriter
evaluates a read of a store over a constant array, `(select (store (const
v) y w) x)`, without any read of the constant array at `x` in the
certificate, so grind failed on the rewrite; a read of a store chain ending
at a constant array now gets `_store_apply` at every level and
`_select_const` at the bottom (`test_reads_down_to_constant_arrays_are_needed`).
On 2026-11-05 the same was found over plain arrays: the rewriter skips the
stores at numerals other than the read's, `(select (store (store a 1 5) 2 7)
3)` is `(select a 3)`, so those levels get their `_store_apply` facts too
(`read_through_numeral_stores`), and so does the store where the skip stops,
whose read at the read's own numeral the rewriter evaluates in the same step
(`(select (store (store a 3 5) 2 7) 3)` is `5`,
`read_through_numeral_stores_to_own_index`). Numerals are compared by value,
negative ones `(- n)` and Real fractions `(/ n d)` included
(`read_through_negative_numeral_stores`). Reads through stores at symbolic
indices keep one fact, so z3test's swap files are unaffected.
No z3test input is newly certified (its Bool-array files also need `map`,
nested arrays, quantifiers, or unsupported commands); sixteen synthetic
inputs (`BOOL_ELEMENT_INPUTS` in `test_proof_to_lean_array.py`) and the
Int-element `read_of_store_over_constant` verify in Lean.

### Reads through stores into maps, members of sets equated with stores (2026-11-11)

After "Default values read at a generic index" below, 4 of the 630
unsatisfiable `random_set_instance` seeds of 1-1600 still failed in Lean
(`grind`, in a rewrite or cnf lemma; seeds 1083, 1088, 1398, 1486). Two
causes, both a missing fact rather than a missing rule:

- **A read through a store into a map.** `(select (store (setminus s s) 1
  false) i)` is rewritten to false, and `(complement (store s j true))`
  under a difference to `(store (complement s) j false)`, whose read at 0 a
  cnf lemma compares with members of `s` and `t`. The read of the store had its
  `_store_apply` fact, which mentions the read of the map below, but that
  read is no term of the certificate and had no fact: only a store at a
  value index other than the read's (which the rewriter skips) led on to
  the map. Now a read goes on through up to `_MAP_STORE_LEVELS` (8) stores
  the rewriter does not skip to the map or set operator below them, and
  gets the fact of every store and the read facts of the map
  (`_read_levels`), also for the branches of an ite over arrays (`_sim`
  facts) and for stored rows (`_nm` facts). The limit counts such stores
  over all the stores and maps the facts of one read walk, so a read
  through stores alternating with maps is bounded too; below more of them a
  read keeps the levels the rewriter skips.
- **Members of a set equated with a store.** With `(= (store s j false)
  t)` asserted, Z3 evaluates `(select t j)` inside the maps of another
  assertion and logs a clause over members alone, which the replay ties to
  both assertions by a cnf lemma. That lemma reaches the store and no map,
  and `_pointwise_map_facts` stated its facts only next to a map. Now a cnf
  lemma that reaches a store of a Boolean set gets the `_pwr` facts (the
  members of each such equality's sides at the indices the lemma reads, by
  `congrFun`), and only those.

The facts of reads through stores the rewriter does not skip are stated in
attempts of their own, after the step's other attempts (`_grind_lemma`
builds its proof bodies twice, without and with them, when a read has such
a store). Each such store is a case split on its index for `grind`, and an
attempt that cannot close the goal with them may not fail but run out of
the heartbeats, which `first` does not catch. With the facts in every
attempt, a rewrite of seven reads of three stores alternating with
complements (`set_reads_through_stores_alternating_with_complements`),
which the pointwise facts prove in 0.5 s, ran out after 55 s in the attempt
made first, without the pointwise facts; with five reads it took 6.6 s. Now
the attempts before the added ones are exactly those of a text without such
facts, so a step that verified without them is proved by the same attempt
after the same failed ones (`test_reads_through_unskipped_stores_are_stated_last`
compares the attempts with those under `_MAP_STORE_LEVELS` 0). The added
attempts state every fact, the pointwise ones too. The members of a set
equated with a store are pointwise facts, and were after the attempt
without them already.

Nothing is trusted: the new facts are `rfl`, `_store_apply` instances, or
`congrFun` of the hypothesis, and Lean checks each. Tests: nine documented
inputs (`SET_COMBINATOR_INPUTS`, each failed at the previous commit),
`STORE_OVER_MAP_SEEDS`, `test_reads_through_stores_reach_maps`,
`test_reads_through_unskipped_stores_are_stated_last`, the cnf cases of
`test_sets_are_compared_member_by_member`, and four entries of
`test_map_facts_are_needed` (Lean rejects the text without the facts). All
630 unsat seeds of 1-1600 verify (626 before), 399 of the 401 of 1601-2600
(397 before), and 203 of the 205 of 2601-3100 (as before). Of these 1,236
texts and those of the 228 documented array inputs, 1,360 are the previous
reconstructor's byte for byte, and in the other 104 every step keeps its
previous attempts first, in order. Still open, among the four that fail: a
read through stores over a plain set at variable indices down to a store at
the read's own index (`(select (store (store s j true) i true) j)` in a cnf
lemma, seed 1701) gets one level only; and an equality the rewriter decides
false at a stored index (`(= (store s 1 true) ((_ map xor) t t))`, seed
2483) has no fact, the sides differing at 1 only and not at every index.
Seeds 2801 and 3083 are not analysed.

### Default values read at a generic index: the default-map axiom (2026-11-11)

The array solver's default-map axiom, `(= (default (map f a b)) (f (default
a) (default b)))`, was the last rejection of the random set sweep: 64 of
the 368 unsatisfiable `random_set_instance` seeds of 1-1000 (and 40 of the
262 of 1001-1600) name no member, so Z3 refutes them by default values,
e.g. `(= ((_ map =>) a b) full)` with `a` full and `b` empty. Lean's
`_default` is the value an array takes at all but finitely many indices
(any store-invariant value when there is none), and the axiom is not a
theorem of it: the arguments of a map need not be constant almost
everywhere.

None of these inputs names a default value. The default values are then
terms of the array solver alone, and the refutation uses three properties
of them: that of a constant array is its value, that of a store is the
array's, that of a map is the function of the arrays'. One function has all
three over the terms of a certificate, whatever the element sort: the read
at one index that no store of the certificate writes. So when

- an `array` th-lemma of the certificate states the default value of a map
  (`_default_map_axiom`),
- no assertion mentions a default value, and
- no index stored at mentions one,

the reconstructor reads every default value at such an index
(`_generic_defaults`, `_Graph.generic`):

- `_generic_i` (`_generic_r` over Real indices) is a definition over the
  interpretation, `Classical.choose (_int_unbounded [i1, ..., ik])` at the
  list of the index terms of the certificate's stores over that index
  sort; `_generic_i_fresh` is its specification and `_generic_i_ne_K :
  Not (_generic_i ... = term_K ...)` the fact for one stored index
  (`_generic_index_definitions`). The index terms are definitions written
  before it, the definitions that mention a default value after it.
- `_default g a` is `a g` (`_GENERIC_DEFAULT_DEFINITIONS`), with the
  generic index where the unboundedness proof stood; `_default_const` is
  `rfl`, `_default_store` takes the proof that the index is not the stored
  one (`_default_store_fact`), and the axiom itself is a fact by `rfl`, like
  a read of the map (`_default_map_fact`; over a map of `ite` the lemma
  unfolds the ite of the default values, `_map_read_values`). Rewrites and
  cnf lemmas that compare arrays get the facts of the maps they reach too:
  the replay may tie a logged equality to an assertion that is false of
  the default values alone (seed 67, a set equal to a store into its
  complement).

The theorem is unchanged: its hypotheses are the assertions, which do not
mention the index (they are defined before it), and nothing is assumed of
it (it is chosen, and Lean checks that it is off the stored indices:
`test_the_generic_index_is_proved_off_the_stored_indices` chooses it off the
empty list instead and expects the rejection). An input that names a
default value keeps Lean's `_default`, and a refutation of it through the
axiom is rejected as before, by the exporter (`_Replay._require_certified`,
which now asks whether an assertion names one) and by the reconstructor
(`_check_th_lemma`). A certificate that does not use the axiom is rendered
as before. Default values of arrays of an enumeration get no case facts at
a generic index (`_read_cases`).

After: all 368 unsatisfiable seeds of 1-1000 verify in Lean (304 before);
of the 262 of 1001-1600, 258 verify (218 before) and none is rejected. The
other four fail in Lean as they did before (`grind` in a rewrite or cnf
lemma, not through default values: 1083, 1088, 1398, 1486). Still
rejected: the axiom next to a default value the input names. Tests
(`test_proof_to_lean_array.py`): fifteen documented inputs
(`GENERIC_DEFAULT_INPUTS`: Int and Real indices, both at once, a
Real-indexed array that takes no default value next to sets over Int,
stores under and over the map, maps of `+`, `<=`, `ite`, and an
uninterpreted function, a row of nested arrays, a trimmed log, enumeration
arrays next to the sets; Lean), the pinned seeds `GENERIC_DEFAULT_SEEDS`
(Lean),
`test_default_values_are_read_at_a_generic_index`,
`test_default_values_of_maps_are_rejected` (now inputs that name a default
value), and `test_the_generic_index_is_proved_off_the_stored_indices`.

### Constant arrays over uninterpreted and Bool index sorts (2026-11-13)

Constant arrays were certified over Int and Real indices only: the exporter
rejected `((as const (Array I E)) v)` over an uninterpreted sort or Bool
("constant arrays are supported over Int and Real indices only"), and the
reconstructor rejected the constant arrays Z3's rewriter makes over such
sorts in inputs that write none ("invalid constant array declaration"):
`(= s (setminus t t))`, and every `(subset a b)` the rewriter does not
decide, which it turns into `(= (setminus a b) empty)`. The reason given
was the default values, which need an infinite index type. A constant
array itself does not: it is the constant function over any index type.
What it needs is an index type that is exactly the model's.

- Over Bool indices a model's constant array embeds as the constant
  function on `Prop`. Over an uninterpreted sort `I` it does when `I` is a
  Lean type of its own, so a constant array makes its index sort one
  (`_index_sorts`, as maps do since 2026-11-12), unless the sort is all of
  the carrier. Over one carrier `(= (store (const v) i w) (store (const w)
  i w))`, which says that `I` has one element when `v` and `w` differ,
  contradicts `(not (= v w))` over another sort, though the two have a
  model (Z3 answers sat): `test_a_one_element_index_sort_is_an_instance`
  has Lean check that model against the reconstructed definitions, and the
  contradiction over one carrier.
- Constant arrays indexed by arrays stay rejected, by the exporter
  ("constant arrays indexed by arrays are not supported") and the
  reconstructor: a model's outer array is constant on the embedded indices
  only.
- Default values stay over Int and Real indices: the exporter rejects
  `(default a)` over another index sort, the reconstructor a `default`
  declaration ("invalid default declaration"), which the array solver
  states of some constant arrays over a sort on its own (`(= red (default
  (const red)))`). No default-value fact is stated over such sorts
  (`_default_const`, `_default_store` take a proof that no finite list
  exhausts the index type).
- Without default values Z3's rewriter compares two constant arrays over
  such a sort by their values, `(= (const v) (const w))` to `(= v w)`,
  which holds because the sort has an index. `_constant_array_comparisons`
  states, for the index sorts constant arrays of the certificate are over
  (`_Graph.constant_indices`), that each equality of arrays a rewrite
  reaches holds at one index of the sort (`_index_witness`: the value of a
  constant, `_m.s0_elems 0` or `_m.elems 0`; `True` over Bool) and that a
  constant array has its value there, next to the reads at the stored
  indices as over Int. Without these facts `grind` fails
  (`test_the_reads_at_an_index_are_needed`).
- An equality between stores over constant arrays over such a sort the
  rewriter expands into a quantified formula (`(forall ((x I)) (= (ite (= x
  i) w v) v))`); the exporter now names it ("quantifiers are not supported
  in the clause log: forall", before "unsupported application head in the
  clause log").

Measured on this iteration's macOS build with
`random_constant_sort_instance` (`test_proof_to_lean_const_sort.py`; every
input was rejected before): with a second sort declared (`index='I'`), 511
of the 565 unsatisfiable seeds of 1-1500 verify in Lean; over the only
sort, 203 of 227 (1-600); over Bool indices, 200 of 218 (1-600). Of the 535
of the first row that reconstruct, 501 state `I` as a type of its own (479
verify); in the other 34 no assertion mentions the second sort, so `I` is
the only sort of the certificate and stays the carrier (32 verify). Of the
others, 35 are
rejected for the solver's default values, 15 by the exporter (11 for a
quantifier, 4 for a fresh symbol of the log), and 46 fail in Lean, 38 of
them in the same way with Int for the index sort. The 30 seeds of
`random_index_sort_instance` 1-1500 that were rejected for a constant
array now reconstruct, and 26 verify (the other 4 fail over Int too). The
existing set, constant-array, subset, enumeration-array, sorted, and
Bool-argument generators reconstruct to the same text as before (613
certificates), and so do the other 211 of `random_index_sort_instance`.

Tests (`test_proof_to_lean_const_sort.py`): `CONSTANT_SORT_INPUTS` (22,
three of them the only sort next to a function with a Bool, an Int, or an
array argument, where it is a type of its own all the same),
`CARRIER_INPUTS` (8: the only sort, Bool indices), the pinned seeds
`CONSTANT_SORT_SEEDS` (Lean); the sorts chosen, the encoding, the facts at
the index and the absence of default-value facts, `REJECTED_INPUTS`, and
tampered certificates (a constant array over array indices, a default
value over the sort, the sorts merged) without Lean. The two subsets of
`REJECTED_SUBSET_INPUTS` over a sort and over Bool indices are among the
inputs that verify.

### Index sorts of maps and set operators as Lean types of their own (2026-11-12)

Every uninterpreted sort is the one Lean type `_m.U`, which is faithful
while arrays are read, stored into, and compared: a model's array is
extended outside its index sort by one fixed value. A pointwise function
does not keep that value, so with maps, set operators, or `subset` over an
uninterpreted index sort the theorem's hypotheses could be stronger than
the input. `(= (store a i true) (complement (store a i false)))` over
`(Array I Bool)` holds exactly when `I` has one element and is satisfiable
next to `(not (= e1 e2))` over another sort `E`; with both sorts as `_m.U`
Lean proves `False` from the two hypotheses alone (checked at the base
revision with the definitions of a reconstructed certificate). No wrong
certificate is known: Z3 answers unsat on the set equality by its default
values (it reasons as if the index sort were infinite), and those steps
were already rejected or failed in Lean. The gap was in what a verified
theorem says.

- The index sort of a map, a set operator, or a subset is now a Lean type
  of its own, `_m.S0`, `_m.S1`, ... (`_index_sorts`), with the fields
  `s0_nonempty`, `s0_elems`, `s0_funs`, and the injection `s0_inj` of its
  terms into `_m.U` where a function or predicate takes them. Arrays over
  it are functions on exactly a model's indices.
- An index sort that is all of the carrier keeps `_m.U`: the only
  uninterpreted sort, no enumeration, and no function, predicate, or
  mapped function with an argument of another sort (Bool, Int, Real, or an
  array, each injected into the carrier). Those certificates are unchanged.
- The helpers that give a sort its Lean type or family name take the graph
  (`_component_type`, `_array_types`, `_array_family`, `_nonempty`, ...).
- An enumeration as such an index sort is rejected by the reconstructor
  (the exporter rejects arrays indexed by an enumeration before that).

Tests (`test_proof_to_lean_index_sort.py`): `INDEX_SORT_INPUTS`,
`ALONE_INPUTS`, `INDEX_SORT_SEEDS` of `random_index_sort_instance` (Lean),
the encoding and the sorts chosen (no Lean; each clause of the condition
that keeps `_m.U` has an input that only it decides: a subset without a set
operator, a predicate over Bool that is mapped and never applied, an
enumeration next to the sets), the enumeration guard run with the sort
classified as an enumeration (`test_an_enumeration_as_index_sort_is_rejected`),
and
`test_a_one_element_index_sort_is_an_instance`: Lean checks a model of the
set equality and the disequality above (`S0` is `Unit`, `U` is `Bool`)
against the reconstructed definitions, and the proof that the same two
statements over one carrier are contradictory.

### subset over sets (2026-11-12)

`(subset a b)` over two sets was rejected by the exporter ("unsupported
propositional operator: subset"). It is certified through the clause log
now, for sets of one sort that are not indexed by arrays (as the set
operators).

- Lean reads it as `_subset a b`, `forall i, a i -> b i`: the statement of
  the theorem says what the input says, not what Z3 makes of it.
- Z3's rewriter makes `(= (setminus a b) empty)` of it, the map of `and`
  over `a` and the complement of `b` compared with the constant array of
  false (`array_rewriter::mk_set_subset`), and the log holds only that. The
  replay ties it to the assertion by a rewrite, which Lean proves from the
  theorem `_subset_eq : _subset a b = (_map2 And a (_map1 Not b) =
  _const_array I False)` (function extensionality, kernel-checked, stated
  in certificates with a constant array) instantiated at each subset a
  step reaches (`_sb` facts, `_array_helpers`).
- The rewriter then simplifies that difference member by member like any
  map, so `_pointwise_map_facts` reads each subset's difference as a
  Boolean function of its sets' leaves and states, by its truth table: the
  subset itself when the difference is empty in every row (`(subset a a)`,
  `(subset (intersection a b) a)`: `_pws`), its negation at any index when
  it is full in every row (`(subset full empty)`: `_pwsn`; over an
  uninterpreted index sort the inhabitant is the value of the
  interpretation's first constant, `_m.elems 0`, unless the interpretation
  states `nonempty`), and otherwise one of
  - its negation at a stored index when the difference is full in every
    row of that index (`(subset full (store s 1 false))`: the rewriter
    pulls the store out of the map and compares it with the empty set
    there);
  - its negation at an index that is none of the stored ones when the
    difference is full in every row off them (`(subset full (store empty 0
    true))`, which the rewriter decides by the default values): such an
    index exists over Int and Real (`_int_unbounded`, `_rat_unbounded` at
    the list of the stored indices);
  - `_pwsv : _subset a b = (p -> q)` when both sets are maps of constant
    arrays alone, of Boolean values other than `true` and `false`
    (`(subset (const p) (const (not p)))`, which the rewriter folds to `(not
    p)`): the subset is that implication at any index;

  and next to any of these three, that the difference as `_subset_eq`
  writes it is the set of the step with that function (`(subset a empty)`
  is left as `(= a empty)`, `(subset (complement a) a)` as `(= (complement
  a) empty)`; the rewriter does not pull a store out from under a union, so
  `(subset (union (store a 0 true) (store b 1 true)) empty)` fails at 0 and
  keeps its equality). The tables only choose the facts; Lean checks each.
- After an assertion that simplifies to false Z3 logs the others as
  written; the replay builds `(subset a b)` itself, and the array solver's
  own axiom of it, `(subset a b)` against `(= (setminus a b) empty)` as two
  `array` lemmas, passes the array lemma check (a subset atom next to an
  equality) and is proved from `_subset_eq`.

Measured on this iteration's macOS build with `random_subset_instance`
(`test_proof_to_lean_subset.py`; all rejected before): of the 1105
unsatisfiable seeds of 1-5000, 1104 verify in Lean; the 400 seeds 1-400 of
its unsimplified variant (a false assertion first) all verify. Seed 1089
fails in a rewrite between two set equalities: the replay ties the clause
of `(subset full s0)` to the assertion `(= s0 full)`, equivalent to it and
earlier in the input, which fails the same way with `(= (setminus full s0)
empty)` written out. Before the facts off the stored indices and next to a
stored index were stated, seeds 1791, 2233, and 2769 failed too (pinned).
The existing set and constant-array generators reconstruct to the same
text as before (457 and 133 unsatisfiable seeds).

Still rejected: a subset over an uninterpreted or Bool index sort that the
rewriter does not decide (its equality needs a constant array over that
sort, which the certificate does not carry: "invalid constant array
declaration"; one the rewriter decides, true or false, leaves no constant
array and verifies, unless a false assertion before it has Z3 log it as
written), sets indexed by arrays,
by bit-vectors, or by an enumeration ("unsupported sort"), and every array
input on the legacy core. Known to be accepted and then fail in Lean
(`grind` failed, a rejected certificate): a subset over a store of a
Boolean value other than `true` and `false` that the rewriter folds to a
formula over the value (`(subset (store empty 0 p) empty)` is `(not p)`:
no fact reads the subset by cases of `p` at the stored index), and the
rewrite of seed 1089. Tests (`test_proof_to_lean_subset.py`):
`SUBSET_INPUTS` (41 documented inputs), `REJECTED_SUBSET_INPUTS`,
`SUBSET_SEEDS` and `UNSIMPLIFIED_SUBSET_SEEDS` (Lean),
`TestSubsetValidation` (the declaration, the log, the replay's terms, the
facts of each kind, tampered certificates), and
`test_subset_facts_are_needed` (Lean rejects twelve of the inputs without
their facts).

### Sets compared member by member (2026-11-11)

Z3's rewriter simplifies a map of connectives over sets as it simplifies
the connective over their members (`array_rewriter::mk_map_core`), and
decides an equality between the results when they are constant arrays:
`(setminus s s)` is the empty set, `(intersection (complement s) (setminus
s t))` too, nested maps of `and` are flattened, sorted, and stripped of a
repeated set, a difference of stores at one index is the store of the
difference, `(= ((_ map and) s (complement s)) full)` is false. The
certificate holds the sets before and after; they are equal as functions
of their members, but by no identity of a single map node
(`_map_identities`), so `grind` failed in the rewrite, or in a cnf lemma
over such sets: 17 of the 114 exported seeds of `random_set_instance`
1-400, and 26 of the 190 of 401-1000.

`_pointwise_map_facts` (`proof_to_lean.py`) reads each set term over
Booleans a rewrite or cnf lemma reaches as a Boolean function of its
leaves: the sets its maps, set operators, and stores are over, the Boolean
values stored or held by constant arrays (other than true and false), and,
per stored index, whether the member's index is that one. It computes the
truth table (at most `_POINTWISE_LEAVES` = 8 leaves and `_POINTWISE_SIZE`
= 48 maps and stores per term, counted as its member formula writes them;
a larger term is a leaf itself) and states

- two terms of one function equal: `have _pwN : A = B := funext (fun _i =>
  propext (rewrite_K_pwJ (_select a _i) ...))`, or `funext (fun _i => rfl)`
  when the two have one member formula (a union and the map of `or` over
  the same sets);
- the sides of an equality whose functions differ in every row different:
  `A = B -> False`, at an inhabitant of the index sort (0 over Int and
  Real; over an uninterpreted sort only when the interpretation already
  states `nonempty`, next to an extensionality witness);
- in a cnf lemma, the members of an equality's sides at each index the
  lemma reads from a set of that sort, `A = B -> (Iff (member of A at i)
  (member of B at i))`, by `congrFun` (three seeds of 401-1000: an
  assertion logged as written, tied to a clause about one member).

The auxiliary theorems `rewrite_K_pwJ` are over the members as
propositions and are proved by `grind` with nothing else in its context;
the member formulas are what the sets' definitions unfold to at an index,
so the instances type-check by unfolding. The tables only choose which
facts to state: a wrong table gives a theorem `grind` cannot prove or a
fact that does not type-check. Steps without a map or set operator get
nothing (stores alone stay with the store identities).

What the facts cost is bounded in two ways, both found on `(select X i)`,
`(not (select a i))`, `(= c (setminus a a))` with `X` sixteen nested maps
`((_ map xor) ... b)` over `a`, which verified in 0.6 s before any
pointwise fact (every second level of the nest has the function of `a` or
of `(xor a b)`, and no step needs to know):

- A map of `xor` writes the member formula of each argument twice and a
  map of `ite` that of its condition, so the formula of a nest doubles per
  level. `_POINTWISE_SIZE` counts a map's argument once per occurrence in
  what `_map_application` writes (`_pointwise_occurrences`): five nested
  maps of `xor` count 31, the sixth is a leaf. Counted as a tree of maps,
  the sixteen levels were under the limit: 10.8 MB of text, and an
  auxiliary theorem out of heartbeats (172 MB at twenty levels).
- A step is first tried without its pointwise facts and then again with
  them (`_grind_lemma`; each attempt is an alternative of `first`). With
  small auxiliary theorems and the facts in the only attempt, the cnf
  lemma of that input, given the eleven equalities between the levels of
  the nest, ran out of its 1,000,000 heartbeats (`whnf`, inside `grind`,
  after 15 s); stating the facts and clearing them took 0.6 s, so the cost
  is `grind` closing the classes of the equated sets under the maps and
  reads of its context. `first` does not catch a heartbeat timeout, so
  the attempt without the facts has to come first: a step that needs none
  is proved as before, and a step that needs them fails the first attempt
  with `grind` failed, as it did before the facts existed.

An auxiliary theorem is stated once per certificate
(`_Graph.pointwise_theorems`, by its text): a later step that compares the
same two member formulas uses the earlier step's theorem. Over the 304
exported seeds of 1-1000 that is 221 auxiliary theorems instead of 477
(207 of those had one formula on both sides, now `rfl`), 7.19 MB of text
against 6.80 MB (the repeated attempts), and the same Lean time (131 s).

After: all 304 exported seeds of 1-1000 verify in Lean (261 before; the
other 64 unsatisfiable ones rest on the default-map axiom and stayed
rejected until "Default values read at a generic index" above). Still
open: an equality of sets decided false over an uninterpreted index sort
when the interpretation has no `nonempty` field (`(= (union a (complement
a)) (setminus b b))` over `(Array Index Bool)`); and a step that needs
some of its pointwise facts while `grind` cannot afford all of them (none
is known).
Tests (`test_proof_to_lean_array.py`): ten documented inputs in
`SET_COMBINATOR_INPUTS` and the pinned seeds `POINTWISE_SET_SEEDS` (Lean;
each failed before), the sixteen nested maps of `xor` and of `ite`
(`set_read_of_nested_xor_maps`, `set_read_of_nested_ite_maps`; Lean),
`test_sets_are_compared_member_by_member`, and
`test_map_facts_are_needed`. The last drops each kind of fact alone; for
the six rewriter identities of a single map of connectives, which the
pointwise facts prove as well, it reconstructs the input without pointwise
facts (over `_POINTWISE_SETS`), checks that Lean accepts it by the
identities alone, and that Lean rejects it without them. Four inputs need
the pointwise facts themselves.

### Set logs: operators as written, unused default-map axioms (2026-11-11)

A sweep of random constraints over four sets of integers
(`random_set_instance`: equalities and disequalities between unions,
intersections, differences, complements, maps of `=>`, `xor`, `and`,
inserts and removals, the empty and the full set, and members read)
showed the replay rejecting 61 of the 142 unsatisfiable seeds of 1-400, for
two reasons that are not about the refutation:

- Once an assertion simplifies to false, Z3 logs the remaining assertions
  as they are written, set operators included: `(complement s2)`,
  `(intersection s1 s1)`, `(setminus a b)`, and union with its sort,
  `((as union (Array Int Bool)) a b)`. Elsewhere the log holds the maps the
  rewriter makes of them, so the replay built `(_ map f)` heads only
  ("unsupported operator in the clause log: complement", "unsupported
  application head"; 28 seeds). `_Terms.build` now builds the four operators
  (`_SET_HEADS`), under `map_parameters` like the input's own, and checks the
  sort an `as` head names. Z3 qualifies only its own functions, so
  `(as union S)` is the operator even when the input declares a function
  named `union` (over other sorts; Z3 rejects one with the operator's own),
  which takes the bare name as for every head. The other three operators
  are printed bare, so beside a function of their name the log is ambiguous
  and the input is rejected ("ill-sorted application of intersection in the
  clause log", an `AttributeError` of z3py before).
- The array solver states the default-map axiom, `(= (default (map f a b))
  (f (default a) (default b)))`, for every map it meets, whether or not a
  conflict comes to rest on it, and the replay rejected it on sight. A log
  of 4 KB or more is trimmed, which drops an unused axiom; a shorter one is
  not, so `(= (setminus a b) empty)` with a member of `a` outside `b` (what
  the rewriter makes of `subset`), or the same as a full `=>` map, was
  rejected although its refutation is two reads (5 seeds). The replay now
  records the axiom's node (`_Replay.uncertified`), rejects with the same
  message only when the refutation reaches it (`_require_certified`), and
  otherwise leaves it out (a compact certificate). The default value of a
  store over a map, `(= (default (store m i v)) (default m))`, was taken for
  the axiom too; it is `_default_store`'s and is kept (`_default_map_axiom`).
  The reconstructor rejects the axiom on its own (`_check_th_lemma`), where
  Lean would have failed before.

After: 114 of the 142 export and 97 verify in Lean (81 and 67 before; 30
of the 33 new ones verify). Still open: the other 28 rest on the
default-map axiom (no member is named, e.g. `(= ((_ map =>) a b) full)`
with `a` full and `b` empty) and stay rejected (certified since "Default
values read at a generic index" above); and 17 fail Lean in a
rewrite where Z3's rewriter decides an equality of sets by map identities
(`(setminus s1 s1)` is empty, `(not (not s))` is `s`, flattened and sorted
`and`s), which had no theorem (14 of them exported before as well; they
verify since "Sets compared member by member" above).
`subset` itself is still rejected as an operator (certified since
2026-11-12, see "subset over sets" above). Tests
(`test_proof_to_lean_array.py`): six documented inputs in
`SET_COMBINATOR_INPUTS` and the pinned seeds `SET_SEEDS` (Lean),
`test_the_replay_reads_set_operators`,
`test_unused_default_values_of_maps_are_left_out`, and
`test_default_values_of_maps_are_rejected` (now an input whose refutation
needs the axiom, short and behind enough clauses for the log to be trimmed,
and the reconstructor's own rejection of both).

### Replay keys of maps and constant arrays (2026-11-06)

The replay ties a clause the log assumes to an input conjunct by its
structural key, which named uninterpreted symbols, numerals, and
constructors but not the parameters of built-in heads: `((_ map and) a b)`
and `((_ map or) a b)`, maps of two declared functions, or of `+` and `-`
over the same arrays shared one key. When preprocessing split a conjunction,
a conjunct with one map was derived from the input's conjunct with the
other, and Lean rejected the step (`grind` failed). The key of a map now
names its function by signature (`(declare-fun f (Int) Int)`, built-ins
alike), and that of a constant array its sort. A random sweep of maps of
several functions over the same arrays inside guarded conjunctions (200
seeds, not kept in the repository) had 5 of 41 unsat seeds fail in Lean
before and 41 of 41 verify after. Other parameterized heads (datatype
accessors, bit-vector `extract`, `as-array`) still key without their
parameters; the export rejects them today, so they must be keyed when
they become supported. Tests:
`test_replay_keys_tell_maps_and_constant_arrays_apart` and the documented
inputs `conjuncts_map_and_or`, `conjuncts_map_f_g`,
`conjuncts_map_plus_minus` (`test_proof_to_lean_array.py`).

### Trimmed map logs (2026-11-06)

The trimmer could not read back any clause log with a map: Z3 printed
`((_ map f) a)` without ever declaring `f` (the declaration collector did not
follow a map's function parameter, as it does for `as-array`) and a built-in
as `(_ map <=)`, without the signature the SMT-LIB parser requires
("unknown function f", "must provide signature for builtin symbol <="). Every
map log of 4 KB or more was replayed untrimmed, and inputs whose search
derived the default-value axiom of a map were rejected even when the
refutation does not use it. `decl_collector` now collects a map's function,
so every printer that uses it (clause logs, but also `to_smt2` and
`Solver.sexpr()`) declares a mapped uninterpreted function. The clause-log
printer (`mk_ismt2_func`, used only by `ast_pp_util::define_expr`) prints the
built-in function of a map with its signature,
`((_ map (<= (Int Int) Bool)) a b)`; other indexed heads such as `(_ is C)`
and `(_ update-field a)` keep their standard form, and Z3's general printer
still prints `(_ map <=)`. The replay accepts both map forms and rejects a logged signature that
is not the rebuilt application's. All 92 unsat seeds of the iter-078 random
map sweep now export with trimming (the 2 previously rejected by the
default-map axiom included) and the 305 documented array inputs trim
without fallback at threshold 0. Tests: `test_native_trimming_reads_map_logs`
and `test_clause_logs_print_datatype_heads_without_signatures`
(`test_proof_certificate.py`), signature heads in
`test_the_replay_reads_maps`.

### Maps of other functions (2026-11-05)

Maps of anything but `not`, `and`, `or`, `=>` were rejected ("maps are
supported over the connectives not, and, or, => only"), although Z3 solves
such inputs. Maps of `xor`, `=` and `distinct`, Int and Real `+`, `-`
(binary and unary), and comparisons, `ite`, and uninterpreted functions and
predicates of up to three arguments, over elements of an uninterpreted sort,
Int, Real, or Bool, are now certified through the clause log. The
certificate names a built-in by its SMT-LIB name and an uninterpreted
function as `("declared", f)`; the replay rebuilds `(_ map +)` (logged
without a signature) from the arrays' element sorts; the reconstructor binds
a mapped function to the input's symbol and signature even when it is never
applied, and checks each built-in's element signature. Lean's
`_map1`/`_map2`/`_map3` are polymorphic in the element types and take a
lambda whose body is the application as the term and formula renderers
write it, so the select-map read facts (beta-reduced by rfl) match the
lemmas' terms; maps of stores and constants reuse the set theorems, and
maps of commutative functions get `_map2_comm` with the pointwise swap
proved by `grind`. A random sweep found one more gap, which set operators
already had: Z3's rewriter skips a store at another numeral index and
evaluates the read of a map below it (`(select (store ((_ map not) s) 1
false) 0)` is `(not (select s 0))`) with no read term of the map, so such
a read now gets the map's read facts too (`_read_levels`), and a read
of a map goes on through the stores below it the same way.
Multiplication, conversions, uninterpreted functions of four or more
arguments, connectives of three or more arguments, and maps over arrays of
arrays stay rejected. Tests: `MAP_FUNCTION_INPUTS` (29 inputs, Lean), `test_map_function_encoding`,
`test_tampered_map_functions_are_rejected`, `test_the_replay_reads_maps`,
and seven more cases in `test_map_facts_are_needed`; of 200 random map
inputs from a one-off sweep (not part of the repository), all 90 unsat ones
that export verify in Lean, and 2 more are rejected explicitly (they need the
default-map axiom). z3test's maps of
arithmetic (`t155.smt2`, `t154.smt2`) are sat or use `eval`/options, so no
z3test file newly certifies.

### Maps and set operators over sets (2026-11-05)

`((_ map f) a b)` was rejected ("unsupported array operator: map"), which
blocked z3test `t8.smt2` and `issue-1665.smt2`. Maps of `not`, `and`, `or`,
`=>` over sets of one sort and Z3's set operators (`union`, `intersection`,
`setminus`, `complement`) are now certified through the clause log: the
certificate's map declaration carries the connective as its parameter, the
replay reads `(_ map f)` heads, and Lean's `_map1`/`_map2` apply a function
over `Prop` pointwise. The select-map axiom (an `array` hint stating the
propagated equality, as for the store axiom) is rfl per read, stated through
nested maps and into the stores and constant arrays below them, which Z3's
rewriter evaluates in one step. The identities euf and the rewriter apply
(commutativity and idempotence of `and`/`or` maps, double complement, maps of
stores at one index, maps of constant arrays) are funext theorems
instantiated per map node, and a `setminus` node is stated equal, by rfl, to
the map of `and` over the complement that the rewriter turns it into
(`setminus_named`; the other set operators share their Lean function with
the map they become); each is shown necessary by
`test_map_facts_are_needed`. The default-map axiom is not valid for
`_default` (a map's arguments need not be constant almost everywhere) and is
rejected explicitly ("the default value of a map is not certified"; since
2026-11-11 only when the refutation uses it, see "Set logs: operators as
written, unused default-map axioms", and only when the input names a
default value, see "Default values read at a generic index"); input
`default` terms are admitted over Int and Real indices. z3test `t8.smt2` and
`issue-1665.smt2` queries 1 and 2 verify in Lean (query 0 takes default
values over an uninterpreted index and stays rejected). Maps of other
functions (uninterpreted, arithmetic) stayed rejected until the entry above.

### Functions into arrays (2026-11-04)

Uninterpreted functions returning an array, `(declare-fun h (I) (Array I
E))`, were rejected by the exporter ("uninterpreted functions over
Array(I, E)") and the reconstructor ("unsupported array declaration"),
although functions over arrays were certified. Both now accept them on the
clause log, for every array sort already supported (index and element sorts
uninterpreted, Int, or Real); the result may be the array sort of an
argument too. Lean renders each as one more family per Lean array type
(`_m.arrs_funs`, `_m.arrs_ii_funs : Nat -> List U -> Int -> Int`, ...),
taking the injected argument list like `_m.funs`, so a model's function
into arrays is an instance through the embedding of its array values that
the array constants use. Applications stay folded in the array lemmas like
stores and are each stated equal to their body (a `_t` fact), so grind's
congruence closure compares them by arguments; without those facts grind
fails (`test_application_facts_are_needed`). Arrays over Bool or arrays stay
rejected as results as well as arguments. No z3test input is newly
certified (the fuzzsmt `t168`/`t170` regressions with such functions are
satisfiable); eleven synthetic inputs (`ARRAY_FUNCTION_INPUTS` in
`test_proof_to_lean_array.py`: store, extensionality, ite, constant arrays,
predicates over applications, Int/Real/mixed sorts, arrays to arrays, two
functions sharing one family) verify in Lean.

### Constant arrays over Int and Real indices (2026-11-03, 2026-11-04)

Constant arrays `((as const (Array I E)) v)` were rejected ("unsupported
array operator: const"), so z3test `regressions/smt2/2549.smt2` and the six
queries of `array.smt2` could not be certified. With constant arrays in the
input, the sat.smt array solver relates arrays through their default values,
logging `array` hints over `(default a)` terms: `(default (const v)) = v` and
`(default (store a i v)) = (default a)` (index sorts it considers large).
Both hold only over an infinite index sort, so uninterpreted index sorts
(possibly finite) stay rejected by the exporter and the reconstructor. Real
indices are infinite but not implemented yet (they need an unboundedness
lemma over Rat like `_int_unbounded`), so constant arrays are now accepted
over Int indices only, on the clause log only. Lean
renders a constant array as `_const_array Int v` and a default value as
`_default _int_unbounded a`, where `_default` is defined on every function
(the value taken outside some finite list of indices, else a store-invariant
choice) and `_default_const`, `_default_store` are theorems from
`_int_unbounded` (no finite list exhausts Int). The replay reads `as const`
and `default` terms (defaults are linear atoms), and the single-equality
`array` hints of these axioms are the propagated equality, like the store
axiom. Z3's rewriter decides an equality between stores over constant arrays
by default values or values at the stored indices; rewrite steps reaching a
constant array get those facts (`_constant_array_comparisons`). Result:
`2549.smt2` and all six `array.smt2` queries export and verify in Lean.
Tests: `CONSTANT_ARRAY_INPUTS` in
`test_proof_to_lean_array.py`.

Real indices (2026-11-04): constant arrays and default values over
Real indices are accepted too. Lean proves `_rat_unbounded` (no finite list
exhausts Rat, bounded by `max (a + 1) b` per element, grind over Rat) and
instantiates the same `_default_const`, `_default_store`, and
`_select_const` at `Rat`; the reconstructor maps each admitted index sort to
its unboundedness theorem (`_UNBOUNDED`), proves only the theorems of the
index sorts of the file's array sorts (Int-indexed output is unchanged), and
still rejects uninterpreted index sorts. No z3test file uses Real-indexed constant arrays; the five
`REAL_INDEX_CONSTANT_ARRAY_INPUTS` (2549 and array.smt2's third query over
Real indices, a Farkas read, stores at Real terms, uninterpreted elements)
verify in Lean, and grind fails on the Real 2549 and comparison inputs once
the default or read facts are removed.

### Arrays over Int and Real, and functions over arrays (2026-11-03)

Arrays were certified only between uninterpreted sorts, so all 13 of
z3test's 25 smtlib-sample QF_AUFLIA files that use arrays (`(Array Int
Int)`) were rejected ("only arrays from one uninterpreted sort to
another"), and 10 of them also by their Skolem function `sk : (Array Int Int) (Array Int Int)
-> Int` ("uninterpreted functions over Array(Int, Int)"). Index and element
sorts may now be Int or Real as well, on the clause log only: Lean renders
them as Int and Rat (`(Array Int Int)` is `Int -> Int`, one family of
constants per Lean array type, `_m.arrs_ii`), and the array definitions
and theorems are generic in both types. A read of an Int or Real array is
an atom of the linear forms on both sides (exporter `_linear`,
reconstructor `_LINEAR_ATOM_KINDS` and the generalized opaque atoms, never
inside a folded array term), the qf_lira sort of a step does not look into
array terms, and an extensionality witness over Int or Rat chooses with
`Nonempty.intro 0`. An `array` lemma may compare Int or Real terms only if
some array of the certificate has that sort. Functions and predicates may
take arrays: an array argument is injected into the carrier by one field per
Lean array type (`_m.arrs_ii_inj`), as Int and Real arguments are. No map
from `U -> U` or `U -> Int` into `U` is injective, so a model is an instance
because only finitely many array values are denoted: `U` gets one fresh
point per denoted array, which the injection picks and the functions read
back. Any theory step reaching a store, not only a rewrite, is offered the
store identities as a last alternative: a `th-lemma cnf` over a predicate
of `(store c n (select c n))` needs `_store_select`. The
unused-simp-argument lint is off for the one store-identity `simp` (it is an
error under `warningAsError` when simp needs only one identity). Result: of
the 13 QF_AUFLIA files with arrays, 8 verify (the largest, a 9.2 MB file,
in 2 minutes); the 4 swap files with `sk` reconstruct to 66 to 243 MB of
Lean, too large to check, and `cvc/dlx-regfile` exhausts the exporter's
memory. Tests: `ARITHMETIC_ARRAY_INPUTS` in `test_proof_to_lean_array.py`.

### Arrays over uninterpreted sorts through the clause log (2026-11-03)

Any array sort was rejected ("unsupported sort"), so none of z3test's 25
smtlib-sample QF_AX benchmarks (storecomm, storeinv, swap) could be
certified. Arrays from one uninterpreted sort to another (array constants,
`select`, `store`, `ite`, equality) now join the UF fragments on the clause
log; the legacy core rejects them explicitly. The replay reads array sorts
in definitions, `select`, `store`, and the extensionality witness
`(_ array-ext 0)` (z3py `Ext`). An `array` lemma is the complement of its
hint, like `euf`, except for the store axiom: that hint lists the
equality it propagates (`propagate_axiom`), so the lemma is that equality.
Lean renders an array as a function `_m.U -> _m.U` (constants `_m.arrs`),
`select` as `_select`, `store` as the classical update `_store`, and the
witness as `_array_diff`, an epsilon choice that needs `_m.nonempty`. A
model's arrays embed injectively, commuting with `select` and `store`, so
every model is an instance. grind proves the array lemmas with two kinds of
per-lemma fact, `_store_apply` for each read of a store and `_array_ext`
for each witness. Array terms stay folded in those lemmas (`term_N`, tied to
its body by `rfl`): inlined, the shared store chains grow exponentially and
exhausted the kernel. Rewrites over stores may also use `_store_store` and
`_store_select`, the identities Z3's rewriter applies. All array facts are
theorems in the file. Result: 23 of the 25 QF_AX files verify (the slowest
in 88 s). `storecomm_t2_np_nf_ai_00050_007` and `swap_t2_np_sf_ai_00009_002`
(17 and 29 MB of Lean) still hit "(kernel) excessive memory consumption".
That happens in outlined proof steps, not in array lemmas. Tests:
`test_proof_to_lean_array.py`.

### Pseudo-Boolean constraints through the legacy core (2026-11-02)

Propositional input may now use `at-most`, `at-least`, `pble`, `pbge`, and
`pbeq` over Boolean variables and their negations (integer parameters; any
other argument, or such a constraint next to arithmetic or uninterpreted
functions, is rejected). The certificate keeps each constraint's bound and
coefficients as declaration parameters, and the reconstructor binds them to
the input like the arguments. Lean states a constraint as an Int comparison
of the weighted sum of its literals' values, the classical `if l then 1 else
0`. theory_pb's `(_ th-lemma pb)` steps and the rewrites over constraints
(Z3 normalizes `at-most k` to `at-least` of the negations, weights by their
gcd, decides trivial bounds) are proved after unfolding: a negation's value
becomes one minus its variable's (`_pb_not`), each variable's value is
generalized to an Int between 0 and 1 (`_pb_bit`; bounds rather than the
disjunction `= 0 or = 1`, which omega splits: 83 s against nothing for a
16-variable at-most), the variable itself becomes `_x = 1`, and omega
decides the rest. Only the legacy core: the sat.smt core compiles the
constraints away before its clause log starts and logs bare `smt` clauses
that cite none of them, so the clause-log exporter rejects them.

Lean rejected two kinds of theory_pb step that do not hold on their own,
both fixed in `theory_pb.cpp` when proofs are enabled. Internalizing a
weighted constraint folded the values of arguments already assigned at
the base level into the bound and then stated, say, `(not (pbge 7 ...))` as
an axiom without them (the input's `(pble 0 ...)` had fixed those
arguments false). With proofs enabled no argument is folded (constants
still are); the arguments are read off the assignment once the constraint's
literal is assigned, so only an early propagation is lost. Cardinality
conflict resolution derived a cutting-plane resolvent and propagated its
asserting literal citing the antecedent literals only, not the constraints
resolved: `(not p3), (not p12), (pbge 28 ...) |- (not p0)` with p0 in no
cited constraint. With proofs enabled the conflict clause is learned
instead, a valid th-lemma. Before the fixes 16 of 31 unsat random 5-variable
instances failed Lean; after them, z3 confirms every th-lemma pb of 486
random and 10 pigeonhole refutations on its own, and all 113, 77, 50, and
37 unsat instances of four random sweeps (5 to 24 variables) and
pigeonhole up to 6 pigeons in 5 holes (1,572 steps, 8 s) verify in Lean;
so do the two unsatisfiable queries of z3test `regressions/smt2/pb.smt2`.
Tests: `test_proof_to_lean_pb.py`.

### cnf lemmas over a distinct's pairs; conjuncts projected from tails (2026-10-30)

NEQ004's twelve cnf lemmas (`(not A) or (not (= c2 c3))` and the like, A
the 814-definition assertion holding `(distinct c0 c1 c2 c3)`) all went to
the unfolded grind fallback, about 3 s each: the propagation prover read
the distinct as one opaque leaf, so the clause's literal named nothing in
A. A distinct over terms whose every argument pair (a, b) has its own node
`(= a b)` (the alldiff literals Z3 logs) is now read as the conjunction of
those equalities negated, which is how `_formula_body` renders it, so the
pairs are shared leaves (and bridged to `(= b a)` like any other equality
leaves). A pair logged only with its sides swapped keeps the distinct a
single leaf. With the lemmas in reach, half of them made the 400-operand
assertion true and projected every conjunct from its proof
(`And.left (And.right ...)`, 80,000 levels): 30 s in Lean, ten times
grind. The prover now projects by field notation from a tail bound once
every `_AND_ELIM_STRIDE` operands, as and-elim does: those lemmas check in
under a second, and NEQ004 as a whole in 79 s at a 5.54 GB peak (was
116 s, 7.06 GB, measured on the same machine), more headroom under the
8 GB cap. Tests: `test_cnf_lemmas_read_a_distinct_over_terms_as_its_pairs`
and `test_cnf_lemmas_over_a_distinct_verify_by_propagation_alone` (the
fallbacks dropped, so Lean checks the propagation proofs themselves) in
`test_proof_to_lean_uf.py`, and the NEQ004 test now requires a
propagation attempt for each of its cnf lemmas.

### One interpretation argument; serial elaboration of large files (2026-10-30)

z3test's QF_UF `NEQ/NEQ004_size4` (16 KB of SMT-LIB) exported in 3 s but
failed in Lean with "(kernel) excessive memory consumption" since the
2026-10-27 `--memory=8192` cap: 20,634 proof steps become 13,700
declarations and 21 MB of text, and Lean's memory grew past 11 GB within
30 s. Two changes bring it to 7.06 GB (103 s). The carrier and maps of the
UF fragments (`_U _elems _funs _preds _bool`, plus `_real _rfuns` or
`_int _ifuns`) are now the fields of one structure `Interpretation`
declared in each file, and every declaration takes the one argument
`(_m : Interpretation)` next to `_atoms` (and `_vars`), so every reference
`formula_k _atoms _m` is two arguments instead of six to eight; quantifying
over the structure is quantifying over its fields, so the theorem states
the same thing. A file of more than 8 MB of Lean text also sets
`Elab.async false`: parallel elaboration keeps far more memory alive. Measured on
NEQ004 (11 GB cap, to see the peaks): six parameters in parallel above 11 GB, one
structure in parallel 10.1 GB, six parameters serially 9.6 GB, one structure
(with `_atoms` folded in too) serially 6.5 GB; four threads instead of all
cores did not help (10.0 GB). Serial elaboration costs about three times the
wall time, so smaller files keep the parallel default (no other test file
exceeds 3.9 MB). Tests: `test_interpretation_is_one_structure_argument`,
`test_large_files_are_elaborated_serially`, and
`test_large_certificates_verify_under_the_memory_cap` (NEQ004, about 110 s)
in `test_proof_to_lean_uf.py`.

### Limits on the legacy solve and the clause-log replay (2026-10-30)

The two in-process stages the note below left unbounded now take the same
limits. The legacy core (`export_certificate(..., timeout, memory)`, and
`proof_certificate.py --timeout/--memory`, which `--core auto` uses for
propositional input) sets the time limit as its solver's `timeout` and the
memory limit as z3's `memory_high_watermark_mb`, a global parameter the smt
core polls during the search, set for the check and restored after it
(`memory_max_size` would throw from the allocator and leave z3 marked out of
memory for the rest of the process). The smt core reports them as unknown
with "canceled" and "memout", now raised as "the legacy solver run exceeded
the time limit of N s" (only when the check lasted the limit; an earlier
"canceled" is an interrupt and stays "unknown: canceled") and "z3's memory in
this process exceeded the limit of N MB during the legacy solver run" (the
watermark compares all of z3's allocations in the process, not the solve's
own). The clause-log replay
(`build_certificate(..., timeout)`) has a wall-clock deadline of the time
limit, checked before every log command and every bounded solver call of
the assumption search: QF_IDL `qlock-4-10-8` exported in 622 s under a 60 s
z3 timeout and is now rejected with "the clause-log replay exceeded the time
limit of 60 s". Nothing about what Lean certifies changes. Tests:
`test_legacy_solve_stops_at_the_limits` and
`test_replay_stops_at_its_time_limit` in `test_proof_certificate.py`.

### Time and memory limits on the exporter's z3 runs (2026-10-30)

The clause-log export starts the z3 executable twice, to solve and to trim,
and before this change bounded neither by memory and the solver only when
the caller passed a timeout. A sweep that exported without one left eleven
z3 processes running after its own deadlines killed the Python workers
(220 GB in total). Both runs now always carry `-T` and `-memory` (600 s and
8192 MB unless the caller passes `timeout`/`memory`, CLI `--timeout` and
`--memory`), so an orphaned run stops by itself, plus a wall-clock deadline
30 s past the time limit. Limits above 10^6 s or 2^22 MB are rejected:
larger ones overflowed `subprocess.run` and z3's `-T`/`-memory` parameters
(4294967295 MB makes z3 report out of memory at once). Hitting a limit is an error naming it ("the
clause-log solver run exceeded the time limit of 1 s", "native proof
trimming exceeded the memory limit of 20 MB"). Before, a trimmer stopped at
either limit (`timeout` on stdout with status 0, `(error "out of memory")`
with status 101) read as an unusable log and the export silently went on
with the untrimmed replay. `trim_clause_log` itself still raises
`subprocess.TimeoutExpired` at the time limit, as z3test's `proof_lean.py`
expects. Not bounded: the legacy core and the replay's own solver calls run
in process (the latter under `_RLIMIT`). Tests: three in
`test_proof_certificate.py`, the live one on pigeonhole inputs.

### Equivalence search only over the clause's symbols (2026-10-29)

`assume` ties an assumed clause the canonical keys do not match by a
bounded solver check for an equivalent conjunct (a rewrite), then for an
implying one (a cnf lemma). On a right-nested conjunction every suffix
shares the clause's symbols: FISCHER6-4-ninc checked seven clauses for
equivalence against all 1,743 such conjuncts, 12,207 solver calls each
asserting a suffix of the conjunction (459 s of export), before the whole
assertion, the first candidate, implied each. Only conjuncts over exactly
the clause's symbols (a hash of each source's symbol set is kept with the
symbol index), and leaf conjuncts (not ands) over at least them, are
checked for equivalence now. The leaves matter: Z3 may simplify a symbol
away (`(f (* 0 y))` to `(f 0)`), and without them such a clause was tied
by the implication pass through a cnf lemma over the whole assertion,
which Lean failed to prove within its heartbeats on a thousand-wide QF_UFLIA
conjunction (review of this change). Each leaf is checked at most once per
clause, so the cost stays linear in the assertions. FISCHER exports in
about 3 s (55 equivalence checks on leaves, 7 implications) and verifies
in Lean; it is test data now (`test_proof_to_lean_lia.py`), with unit
tests in `test_proof_certificate.py` and the QF_UFLIA case in
`test_proof_to_lean_uflia.py`.

### and-elim from shared conjunction tails (2026-10-29)

and-elim projected operand k of a right-nested conjunction by field
notation with k `.2`s, so a refutation that eliminates every operand of a
wide conjunction held a quadratic number of projections. Legacy refutations
that eliminate most operands of a conjunction of 600 or more failed in Lean:
in the 600-operand implication chain one outlined lemma eliminated 250
operands through 94,000 projections and exhausted its heartbeats, and
iter-045's 1,200-operand Real/Boolean chain (`mixed1200`, legacy core)
failed the same way. The reconstructor now binds the rest of such a
conjunction once every 32 operands (`let _tail_P_K := ...`, each tail
projected from the one before with an inferred type) in every lemma and
theorem that eliminates from it, and each and-elim projects at most 32
levels from the nearest tail. Premises that take hypotheses still project
from the start. (Both hold up to 256 operands only since 2026-11-16: out
of a conjunction defined in chunks an and-elim binds no tail and starts
from the chunk's theorem, under hypotheses too; see "and-elim out of a
chunked conjunction starts from its tail theorems".) The 600-operand
implication chain checks in 6 s and
`mixed1200` in 28 s. Tests: `test_proof_to_lean_wide.py`, outlined (600
operands), inline (150), and outlined with the conjunction's proof local to
the eliminating lemma (80).

### Ite value tables evaluate comparisons of numeral-valued ites (2026-10-31)

`sal/carpark/Carpark2-ausgabe-6`, the last of the four rewrite failures
below, verifies (15 s; it failed after 117 s with five heartbeat timeouts).
Its rate is `(ite (= s 4) 20 (ite (= s 3) 10 ...))` over a selector `s`, an
ite chain over four flags with numeral branches, and Z3's rewriter decides
the comparisons, leaving an ite over disjunctions of the flags'
conjunctions. `_ite_table` now evaluates an atom whose linear form ranges
over such numeral-valued ites (`_numeral_ite`) instead of keeping it as an
independent leaf: its leaves are the selector's condition leaves, so the
two rate ites share a table. An atom over an ite with a non-numeral branch
stays a leaf, as before. The atom lemma relating the two rate ites (grind
and `repeat' split` both fail there) gets a third alternative: `by_cases`
on each Boolean variable of the ites' conditions (at most eight), `simp
only` with connective and `ite_true`/`ite_false` rewrites and `decide` to
evaluate the conditions and comparisons, then grind. The matching remains a
heuristic that only chooses which term is rendered; a wrong match fails in
Lean. Tests: `test_rewrite_over_numeral_comparisons_of_selector_ites_verifies`
(clause-log core: grind over the whole rewrite timed out after 60 s before)
and `test_ite_value_tables_evaluate_comparisons_of_numeral_ites` in
`test_proof_to_lean_arith.py`.

### Normalized rewrites over ite terms and wide flattenings (2026-10-30)

Four QF_LRA smtlib-sample benchmarks failed Lean in a whole-assertion
rewrite. In `spider_benchmarks/mode_cntrl` and `current_frame` the
rewriter reshapes Real `ite` terms (`(ite (not b) (ite c (+ x 1) x) x)`
becomes `(ite (or b (not c)) x (+ 1 x))`), so the ites of the two sides
differ, the generalized attempt failed, and grind over the unfolded rewrite
ran out of heartbeats; ites kept these rewrites off the normalized path. An
ite is now one opaque term keyed by its value table (its linear-form value
under every assignment of at most eight condition leaves, Boolean variables
and normalized atoms), and the atom lemma over the other side's ite proves
the two equal by grind, or, when grind fails (an iff or xor condition), by
`repeat' split` and grind on each case. In `clocksynchro_8clocks.main_invar` the
propositional lemma of a 250-way disjunction (left-nested on one side,
flattened on the other) exhausted the prover's character budget, and grind
failed. The prover of a normalized rewrite now first links the structures
of the two sides that are equal up to and/or flattening, order, duplicates,
constants, and double negation, children first (iff by `iff_congr`, the
rest by its search), proves each direction by contradiction, and refutes
the disjuncts of a false disjunction from tails bound every 32 operands
(the mirror of the conjunction tails). mode_cntrl verifies in 6 s,
current_frame in 8 s, clocksynchro_8clocks in 60 s. Still open then (done
2026-10-31, above): `sal/carpark/Carpark2-ausgabe-6`, whose rewriter
evaluates `(= (ite ...) 4)` conditions inside other ites, which a table over
independent leaves does not see. Tests:
`test_rewrite_reshaping_ite_terms_verifies` (both cores),
`test_rewrite_reshaping_ites_with_iff_and_xor_conditions_verifies`,
`test_ite_value_tables_key_reshaped_ites_alike`, and
`test_wide_clock_shaped_flattening_rewrite_verifies` (16 clocks; grind
failed on it before) in `test_proof_to_lean_arith.py`.

### Normalized rewrites: one lemma per atom normalization (2026-10-29)

`_normalized_rewrite` proved each atom's normalization to its canonical
linear form by `grind` in a `have` of the rewrite theorem, so every call saw
the atoms and normalizations before it and all shared the theorem's
1,000,000 heartbeats; the legacy rewrite of a nested conjunction of 1,100
bounds ran out of heartbeats about 200 atoms in. Each normalization is now a
private lemma `normalized_atom_N_A` with its own 1,000,000 heartbeats,
applied by the rewrite's `have`s. That certificate now verifies in 16 s of
Lean, and a 200-atom one drops from 38 s to 15 s. Test: the legacy case of
`test_proof_to_lean_deep.py`, now checked by Lean (it was reconstructed
only).

### Deep nesting: formula walks and the prover on explicit stacks (2026-10-29)

Inputs nested deeper than Python's recursion limit (1000) failed with
RecursionError instead of being certified or rejected. z3test's QF_IDL
`FISCHER6-4-ninc` (a CVC Lite translation) asserts `(and a (and b ...))`
nested a thousand levels, and the clause-log export crashed in the
assumption sources (`_conjuncts`) and then in the canonical keys
(`_Normalizer._key`); the QF_LRA `tta_startup/simple_startup_11nodes` and
`_15nodes` certificates failed in `reconstruct`, where the propositional
prover's search for a cnf lemma went through a thousand nested case splits.
These walks, and `_boolean_structure`, the prover's structure index, the
normalized rewrite's structure and `_render_structure`, now keep their own
stacks; outputs are byte-identical on 322 generated certificates of both
cores. Lean checks a thousand nested case splits (bullets) in a second, so
the prover's search is not capped. The prover also no longer rebuilds the
projections of a true conjunction's operands that are already true (cubic
in the width: two minutes for a legacy rewrite over 1,200 operands, one
second now). The three inputs now export and reconstruct; the tta inputs
do not verify yet: their cnf lemma is not propositional and its grind
fallback times out. FISCHER's export then took 459 s for 12,207
solver equivalence checks of `assume`; it verifies since the equivalence
search note above. Tests: `test_proof_to_lean_deep.py` (1,100 levels; the
clause-log certificates of a Boolean and an LRA conjunction checked by
Lean, a 1,100-split proof checked by Lean, the legacy normalized rewrite
reconstructed; checked by Lean since the per-atom lemmas above).

### Native euf and tseitin checks over Boolean constants and arguments (2026-10-28)

Z3's own replay (`z3 -smt2 log`, the `smt-clause-log` matrix cells) sent
two kinds of steps to its SMT fallback (`verified-smt`). The euf checker
(`eq_theory_checker`) merges the atom of a literal `(not q)` with false but
gives the term `(not q)` no class, so congruence `(pb (not q)) = (pb true)`
was "not congruent"; congruence now also equates Boolean arguments whose
truth values are known, reading `not` through. The tseitin checker matched
gate clauses literal by literal, so a gate over a constant (Z3 writes
`(not (= true b))`, b, false, with false standing for `(not true)`), an
`or` gate with a `true` disjunct, `(= (ite c a a) a)`, and clauses with
complementary literals or a constantly true literal were missed; the checker
now gives the constants their fixed values and accepts those tautologies.
Over 692 unsat logs of the UF-family random generators (seeds 1..300 of
eight generators of the Lean suites) the native replay went from 28 euf and
700 tseitin fallbacks (165 logs) to none; the remaining fallbacks there are
arithmetic (`cut`, `arith`). The Python replay and Lean checked these steps
already, so certificates are unchanged. Tests: `tst_checker_tseitin_constants`,
`tst_checker_euf_negated_arguments`, `tst_replay_boolean_constants_and_arguments`
in `src/test/proof_replay.cpp`, and
`test_native_checker_verifies_boolean_arguments_and_constant_gates` in
`test_proof_certificate.py` (real Z3 logs, all fail on the previous build).

### Trimmer: negated Boolean arguments (2026-10-28)

A Boolean term under an uninterpreted function, x = `(not q)` in
`(pb (not q))`, is a solver variable of its own, and the clause log prints
its literals as `(not q)` and `(not (not q))`, the same text as q negated
and q. The native trimmer (`proof_trim::add_literal` in `proof_cmds.cpp`)
stripped one negation per literal, so `(not (not q))` became a variable
unrelated to q: a conflict through it was missed, and the trimmer rejected
the log ("the empty clause is not derivable", or "the inferred clause ...
is not derivable" for a `rup` step through it), so the export replayed the
untrimmed log. Over seeds 1..2500 of `random_bool_argument_instance` and
1..300 of `random_boolean_predicate_instance` (615 unsat logs), 9 fell back,
three of them in the Lean suite; now none does. The trimmer strips every
negation, as the Python replay (`_strip`) always did; it only selects steps,
and the replay checks every retained one. Tests: `tst_trim_double_negation`
in `src/test/proof_replay.cpp`, `test_native_trimming_strips_every_negation`
in `test_proof_certificate.py` (both fail on the previous build), and in
`test_proof_to_lean_uf.py` the Boolean-argument and Boolean-predicate Lean
tests run with warnings as errors, so they check trimmed certificates, plus
an export-only test over the other six seeds. A clause can now repeat a
literal, `(not (not q)) q a` is q q a; `sat::proof_trim` stored it without
the repeat but looked up its deletion with it, so the deletion was ignored.
Deletions are normalized like additions now
(`tst_trim_deletes_clauses_with_repeated_literals`).

### Clause logs trimmed from 4 KB; Lean memory capped (2026-10-27)

Clause logs were trimmed natively only from 1 MB up, so most real inputs
replayed their whole search. Measured on z3test's `smtlib-sample`, trimming
shrinks every log tried, whatever its size: `QF_UF_cambridge.3.prop1_ab_reg_max`
(695 KB log) goes from 20,656 reachable proof steps, a 17 MB Lean file, and
68 s of export plus Lean to 458 steps, 1.9 MB, and 6.4 s;
`QF_UF_train-gate.6.prop1_ab_reg_max` (32 KB) from 711 KB of Lean to 120 KB;
the QF_LIA `ring_2exp4_5vars_0ite_unsat` (13 KB) from a 4.7 s export to
0.2 s; QF_LRA `Carpark2-t1-2` and `current_frame.base` export two to four
times faster. `_TRIM_THRESHOLD` is now 4,096 characters, below which a log holds a
few dozen commands. The trust boundary is unchanged: the trimmer only selects
steps, the replay checks each retained one, and a failed or unusable trim
still falls back to the untrimmed log with a warning. Every `lean` process of
`scripts/check_lean.sh` and of the library build now runs with
`--memory=8192`, so a runaway proof fails with "excessive memory consumption
detected" instead of exhausting the machine. Tests: `test_proof_certificate.py`
(`test_logs_of_a_few_kilobytes_are_trimmed`), `test_proof_to_lean_uf.py`
(`test_moderate_logs_are_trimmed_by_default`, on the train-gate benchmark in
`lean/python/data`), `scripts/tests/test_check_lean.py`.

More logs now reach the trimmer, and with them three open trimmer bugs, each
handled by the untrimmed fallback (a `RuntimeWarning`, one wasted run):
(1) it crashes (SIGSEGV or SIGBUS, never any output) on any `arith`-hinted
inference over `div`/`mod` by a constant; the minimal input is the first ten
lines of the log of `test_proof_to_lean_lia.random_division_instance(24)`,
ending in `(infer $137 $139)` with `$137 = (= (+ (* (- 3) (div x2 (- 3)))
(mod x2 (- 3))) x2)`, and 58 of the seeds 1 to 59 crash; (2) for
`random_instance(1, 10, 30, ite=True)` it prints only the empty clause, as
`(deps 172 172)`, likely `add_core(null, NONE)` in `proof_trim::trim`
finding the empty clause's own entry; (3) the log of one input of the Lean suite is rejected
("the inferred clause 47 -59 is not derivable by unit propagation"). All three need C++ fixes in
`src/sat/sat_proof_trim.cpp`, each with a `src/test` regression. (1) and (2)
are fixed, see "Trimmer: watches over false literals, empty assumptions,
hints without a checker (2026-10-27)"; (3) is still open.

### Trimmed QF_UF logs; assumption search by shared symbols (2026-10-27)

A first end-to-end pass over z3test's `smtlib-sample` QF_UF files found two
export costs on inputs that verify. (1) The native trimmer prints the input's
`(declare-sort U 0)` ahead of the declarations, and the dependency core
(`_dependency_core`) accepted only `declare-fun`, so every trimmed QF_UF log
was "unusable" and the replay fell back to the untrimmed log (the open
`NEQ004_size4` item of the scaling survey). The core now keeps sort
declarations: `NEQ004_size4` exports in 3.6 s instead of 19.7 s (16,643
resolution steps instead of 47,038) and checks in 40 s of Lean instead of
81 s. (2) An assumed clause that matches no assertion by canonical key was
compared with every conjunct of every assertion, one solver per check, for
equivalence and then for implication; `QF_UF_cambridge.3.prop1_ab_reg_max`
with its log trimmed (1,876 assertions, 90 assumed clauses each implied by
one of them) ran 274,092 checks and spent 90 s building a 460-step
certificate. The search now checks only the conjuncts that share an
uninterpreted symbol with the clause, plus the symbol-free ones
(`_candidate_sources`); a satisfiable conjunct and a non-valid clause without
a shared symbol cannot be related, and anything the search misses still
reaches the unsat-core fallback. Inputs with at most 64 conjuncts
(`_SEARCH_ALL_SOURCES`) are still searched whole, since indexing traverses
every assertion (a second on the BubbleSort circuit, whose 27 conjuncts all
share symbols with its one clause). The index keeps one symbol set per
conjunct, computed by one DAG traversal, not one per subterm: per-subterm
sets are quadratic on a deep ite chain over distinct atoms (5.5 GB at depth
16,000, now 194 MB). The cambridge build takes 1 s (941 checks) with the
same certificate. Nothing is trusted either way: the replay checks each step
and Lean each lemma. Tests: `test_proof_certificate.py`
(`test_dependency_core_keeps_sort_declarations`,
`test_assumption_search_checks_only_conjuncts_sharing_a_symbol`,
`test_assumption_search_index_is_linear_on_deep_terms`),
`test_proof_to_lean_uf.py` (`test_trimmed_logs_over_a_declared_sort_verify`:
a trimmed diamond through Lean with warnings as errors).

### SMT fallback proves the logged clause (2026-10-20)

When a native checker rejected a hint, `smt_proof_checker::infer` built the
fallback verification condition from the logged clause together with the
hint's clause (the default `theory_checker_plugin::vc` appended the hint's
clause to a vector already holding the logged one) and asked the solver to
refute the negation of both. Whenever the hint's clause is a theory
tautology its negation alone is unsatisfiable, so any logged clause passed
as `verified-smt`: a log with `(assume (not d))`, `(infer d (alldiff d
some_eq))` for `d = (distinct a b c)` accepted a refutation of the
satisfiable `(not (distinct a b c))`. Every plugin without its own `vc`
(all but quantifier instantiation) was affected, and the hole predates
the `alldiff` checker.

The fallback now refutes the negation of the logged clause alone under the
assumptions. A plugin's simplified condition (quantifier instantiation:
`phi(t) => psi` instead of the quantified premise, or no solver call when
`psi` is the instantiation itself) speaks for the hint's clause, so it is
used only when the logged clause follows from the hint's clause the way the
native path demands: every logged literal occurs there and the dropped
literals are false by RUP. `infer` returns whether the step verified and no
longer exits the process itself; the replay command and the in-solver check
still exit on a failed step, so the executable's behaviour is unchanged.
The `unit ... is not rup` diagnostic is buffered and printed only when the
step is rejected, since z3test's `proof_matrix.py` classifies any replay
whose output contains it as `checker-rejected`; before, a natively checked
hint whose dropped literal was not RUP printed it and then verified through
the fallback. The `proof_replay` unit test drives the checker directly: the
probe above is rejected with a countermodel, the same step with `some_eq`
assumed false verifies natively, a valid hint the plugin cannot check still
verifies through the fallback with a dropped RUP literal (and without any
`is not rup` line when the dropped literal is not RUP but the logged clause
holds on its own), and a logged clause outside the hint's clause is proved
on its own.

### One-argument `xor` (2026-10-21)

Z3's parser accepts `(xor p)` and its rewriter reads it as `p`
(`bool_rewriter`, `OP_XOR` with one argument; the legacy core records the
rewrite `(= (xor p) p)`), while n-ary `xor` is binarized, so one and two
are the only arities a certificate can carry. The reconstructor rejected
the unary node ("wrong number of arguments"), which kept z3test
`3434.smt2` (`(assert (xor false))`) out of both paths. `_validate_graph`
now admits the one-argument application, `_formula_body`,
`_boolean_connective`, and `_congruence_term` render it as its argument,
and `_gate_contradiction` proves its two gate clauses `(or (xor p) (not
p))` and `(or (not (xor p)) p)`; zero or three arguments stay rejected.
The clause-log exporter builds the application when a log mentions it
(`_unary_xor`; z3py's `Xor` is binary) and `ensure_gates` adds those two
clauses. Z3's simplifier removes the unary `xor` before logging, so live
logs assume the simplified clauses and the exporter ties them to the
assertions by `cnf` lemmas as before; the legacy path is axiom-free.
Tests: `test_proof_to_lean.py` (`UNARY_XOR`, the arity rejections,
`DEF_AXIOM_CLAUSES`, the gate polarity sweep, the structure expansion,
`CONFIGURED_INPUTS["3434"]` verbatim), `test_proof_certificate.py`
(`UNARY_XOR_GATES_LOG`, a constructed log keeping the literal, whose final
`rup` step needs the gates), `test_proof_to_lean_integration.py` (both
cores, the constructed log's def-axioms checked without axioms).

### `distinct` gate clauses as def-axioms, one-argument `distinct` (2026-10-21)

The clause-log exporter routed every `alldiff` clause through its `assume`
path. For the two gate clauses of a `distinct` below the root that path
found no matching assertion and fell back to an unsat core of the
assertions plus a `cnf` theory lemma, a bounded solver call at export time
and a `grind` lemma in Lean, for a clause that holds on its own. The
exporter now checks the gate shape (`proof_clause_log._distinct_gate`: two
literals of one polarity, a `distinct` over terms of at least two
arguments against a disjunction, or a single equality, whose disjuncts
each equate two of its arguments in either orientation, all pairs covered
for the positive clause) and makes such clauses def-axiom nodes; any other
`alldiff` clause still goes through the assertions. The reconstructor
proves the def-axiom from the pairs (`_distinct_gate_contradiction`): with
`d` and `some_eq` held, `Or.elim` over the disjuncts refutes each by the
pair's conjunct of `d` (through `Eq.symm` for a flipped disjunct); with
both denied, the conjuncts of `d` are built by injecting each pair's
equality into `some_eq`. A missing pair, a disjunct that is no pair, or
two polarities leave the clause unproved and rejected. Documented input
`uf_distinct_gates` (both cores), constructed-log and tampered-certificate
tests in `test_proof_certificate.py` and `test_proof_to_lean_uf.py`.

Found alongside: `(assert (not (distinct a)))` over an uninterpreted or
Real constant failed in Lean on both paths with `unfold failed to unfold
term_0`: a one-argument `distinct` renders as `True`, so its argument
occurs nowhere, but the lemma's unfold list and the theory flag were
computed from the graph. `_reachable` no longer descends into such a node
and `_boolean_structure` reads it as `("true",)`; the inputs
`UF_ONE_ARGUMENT_DISTINCT` verify through both cores.

### Native `alldiff` clauses (2026-10-20)

The native `alldiff` checker plugin accepted every hint ("first version
just trusts that distinct is internalized correctly"), so a clause log
could infer any clause natively under that label. Z3 emitted `alldiff`
for two different things: the clausification of a `distinct` asserted at
the root (the clause of all pairwise equalities for a negated root
`distinct`, unit disequalities for a positive one, and the fresh-symbol
encodings above 32 arguments), which follows from the asserted `distinct`
and not from the hint, and the two gate clauses of a `distinct` below the
root, `(or (not d) (not some_eq))` and `(or d some_eq)` with `some_eq`
the disjunction of the pairwise equalities, which are tautologies.

The root clauses are now logged as input clauses, like every other root
clausification (an `(assert (and a b))` logs `(assume a)` and
`(assume b)`), so the log no longer claims a theory inference for them;
the exporter already tied `alldiff` clauses to the original assertions
through its `assume` path, and that path is unchanged. The checker
verifies the gate pair: the two literals have one polarity, every pair of
arguments that can be equal has its equality among the disjuncts for the
positive clause, and every disjunct is an equality of two arguments for
the negated one. Anything else is rejected and falls to the SMT check,
which refutes the old root shape with a countermodel. The `proof_replay`
unit test covers the accepted and rejected shapes and replays a log with
both gate clauses natively.

### Native xor gate clauses (2026-10-19)

The native `tseitin` checker accepted invalid xor gate clauses. For a
positive gate literal it counted marked and complemented arguments with
one sign each and accepted an even total, so `(or (xor a b) a b)` and
`(or (xor a b) (not a) (not b))` verified. The former is false at
`a = b = false`, and the latter at `a = b = true`. Arguments the clause
left free were not counted at all. For a
negated gate it iterated the arguments of the `not` node instead of the
xor, so any clause whose deepest literal was `(not (xor ...))` verified,
for example `(or (not (xor a b)) (not a))`.

The checker now evaluates the xor under the assignment that falsifies the
other clause literals: every argument has to be fixed by a clause literal
or be a constant, and the xor must be true for a positive gate literal and
false for a negated one. Z3's own four clauses per gate still verify
natively, and a replayed xor log reports `+tseitin 4` without SMT
fallback. Z3's rewriter turns `xor` into a negated Boolean equality before
clausification, so the sat.smt log rarely carries these hints; the repair
is to the checker's acceptance, not to proof production or to Lean's
independent def-axiom checking. The `proof_replay` unit test also fails
now when the replay frontend exits inside a log instead of ending the
binary successfully with the remaining checks unrun.

## Arithmetic proof infrastructure

### The rewriter's sign split of a factored product (2026-11-13)

Z3's rewriter decides a comparison of a polynomial with zero by the signs
of its factors (`arith_rewriter.cpp`, `factor_le_ge_eq`): with `f` a factor
of every monomial of `p` and `p = f * g`, `(>= p 0)` becomes `(or (= (>= f
0) (>= g 0)) (= f 0) (= g 0))`, `g` rewritten the same way and the linear
comparisons normalized with their integer rounding, so `(>= (+ (* -2 m) (*
-3 (* n m))) 0)` is logged as `(or (= 0 m) (= (<= 0 m) (<= n -1)))`. The
step reaches the certificate as a rewrite of the assertion, as a cnf lemma
tying a clause logged in the rewritten form to its assertion (a conjunct
`(< 0 (* m n))` next to `(>= m 0)` is assumed as `(>= n 0)`), or as a
theory clause between the leaves of such a lemma. Lean proved none of
them: a product is an opaque atom to omega, and grind does not relate its
sign to its factors'. It was the largest class of Lean failures over
products: 31 of the 39 failing seeds 1-600 of `random_product_instance`,
and z3test's nl38.

- **The proof redoes the factoring, not the rewriter's choices**
  (`proof_to_lean._sign_cases`). From `s - t` of a comparison over a
  product, the atoms every nonconstant monomial shares are factored out:
  `s - t = c * (f1 * (... * fn)) + d`, the last factor the quotient
  polynomial unless it is the constant `c`. That identity is proved by
  grind's ring normalization over the folded atoms before any hypothesis
  is in scope. The factors are split by `Int.lt_trichotomy`; in every case
  the sign of the product follows from those of its factors (`Int.mul_pos`,
  `Int.mul_pos_of_neg_of_neg`, `Int.mul_neg_of_pos_of_neg`,
  `Int.mul_neg_of_neg_of_pos`; `Int.mul_eq_zero` once a factor is zero, the
  factors after it unsplit), and with the identity, the signs, and `0 <= a
  * a` for every square the goal compares, the step is linear arithmetic
  over the atoms and the products as written: `first | omega | grind`, the
  certificate's tactic for theory steps. At most five factors are split.
- **Where it is tried**, always as the first attempt, the existing proofs
  after it: a rewrite step, for the comparisons of its left side over a
  product that the right side does not keep (`_sign_split`; a rewrite the
  normalized-rewrite path takes is left to it); a cnf lemma that is one
  theory fact, after the polynomial refutation; a theory clause over the
  leaves of a cnf lemma (`_sign_split_clause`, `_theory_clause_proof`).
  Certificates without an Int product are untouched.
- **Which comparisons of a rewrite are factored.** The right side keeps a
  comparison when it has one over the same monomials up to a common factor
  that compares them with zero exactly if the left one does, once
  normalized as the rewriter does (`_compares_with_zero`: divided by the
  gcd of the coefficients, the constant rounded, so `(<= (* 2 (* m n)) 1)`
  is `(<= (* m n) 0)`). The rewriter splits only comparisons with zero,
  so `(>= (* m n) 7)` kept on the right side says nothing about a `(<= (*
  m n) 0)` beside it on the left, which is factored. A rewrite that only
  normalizes its product comparisons gets no attempt.
- **What the proof reads.** Comparisons of Int terms under `and`, `or`,
  `not`, `=`, `=>`, `xor`, and `ite` of formulas. Any other formula there
  (a predicate application, a `distinct`, a comparison of other terms) is
  an atom of the step's propositional structure and stays folded, as the
  atoms of the linear forms do; a step in which the rewriter also changed
  such a formula fails the attempt and keeps its other proofs.
- **Monomials equated with zero are not split.** `(= (* m n) 0)` to `(or
  (= m 0) (= n 0))` is `Int.mul_eq_zero`, which the step's own grind is
  given: one line where the split of five factors is 63 leaves (a rewrite
  of four such equations over five variables took 124 kB and 1.9 s of Lean
  with the split, 17 kB and 0.5 s without). A step gets an attempt only if
  it factors some other comparison; then the equations are factored with it.

Nothing is trusted: the factoring is a hint for Lean, which checks the
identity, the case split, and every leaf; a step that needs more than the
signs (`(= (* m m) 3)` to `false`) fails the attempt and the fallbacks, as
before.

Measured: of the 78 nonlinear unsat queries of z3test's `regressions/smt2`,
26 verify (24 before; new: nl38, both queries). Of the 460 unsatisfiable
seeds 1-1200 of `random_product_instance`, 441 verify (375 before: 222 of
235 in 1-600, 194 before; 219 of 225 in 601-1200, 181 before), none that
verified fails. The 19 others: 2 use an `nla` lemma without a refutation,
17 fail in Lean (a `cut`, `bound`, or `implied-eq` over products; a
rewrite or cnf lemma that needs more than signs, as "3 is no square" or `m
n = -1`; a rewrite the replay ties to another assertion). Tests:
`test_proof_to_lean_sign_split.py` (15 documented inputs, 12 of them
through the legacy proof object too, 3 pinned logs, 10 pinned seeds, one
input outside, and a pinned log whose split attempt fails in Lean and
whose other proofs hold: the file verifies, and does not with the split as
the only proof of its steps).

Next: factors that are ites (the gate facts of the ite next to the split,
`(> (* (ite p m 1) n) 0)`); an atom the rewriter renames next to the
product (`(abs n)` to its ite: the split takes the two for different
atoms, fails, and the bridged proof after it holds); theory clauses of cnf
lemmas with a leaf that is no comparison of Int terms (no attempt);
squares of sums. The legacy core's rewrite steps go through the same
function: 12 of the 15 documented inputs verify through the legacy proof
object (none before), `factors_of_the_quotient` and `five_factors` fail in
Lean there as before, and `square_against_its_root` is rejected by the
exporter (`arith assumed nlsat`); of 24 probe inputs 11 fail at the base
and verify, none that verified fails. No sweep of the legacy path was run.

### Lemmas of the nonlinear solver by polynomial refutations (2026-11-13)

A refutation that used a lemma of Z3's nonlinear solver was rejected by
name, and the clauses that solver leaves in the log under other names (a
conflict nlsat found, logged as an assumed clause; a simplex conflict over
a bound it propagated, logged as a coefficient-free `cut` or `bound`) went
to Lean without the fact about the products they rest on and failed there.

- **Polynomial refutations.** A clause that holds by what its products
  denote has one: the facts its literals deny (`0 <= p`, strict bounds
  tightened, or `p = 0`, products multiplied out over the other atoms), the
  square of every atom, an equality times an atom, and products of two of
  these, as many rounds deep as the degree of the literals, sum with
  nonnegative multipliers to a negative constant. This is the kind of
  evidence Z3 itself looks for (`nla_lemma.cpp`, `prove`); the search here
  takes its main derived facts and two of its limits (384 facts, 512
  monomials) but is not the same one: Z3 also weakens a fact with a
  negative constant, takes disequalities, and gives up above 64 given
  facts, so a lemma Z3 has evidence for may have no refutation here. The
  hint's own refutation is not read: it is over the solver's columns,
  which the log does not tie to terms.
  `proof_certificate.polynomial_refutation` searches again, z3 solving for
  the multipliers, and checks the sum in exact arithmetic.
- **Exporter.** An `nla` or `nla-unsupported` lemma is an `nla` th-lemma
  when the logged clause or the clause of the hint's literals has a
  refutation (`_Replay._nonlinear_lemma`); the logged clause may have lost
  the literals false at the base level and is then derived by unit
  propagation. Z3's trimmer takes the logged clause for an axiom and drops
  those unit clauses, so `trim_clause_log` returns the trimmed text with
  the log it was cut from (`TrimmedLog`), and `build_certificate` replays
  that one, with a warning and within the same time limit, when the
  trimmed one lacks them (`TrimmedAwayError`); any caller that trims and
  replays, z3test's `proof_lean.py` included, gets the fallback. An
  assumed clause with a refutation is an `nla` th-lemma instead of a cnf
  bridge to the assertions. A lemma without one is rejected when used, as
  before. Certificates from logs with such lemmas are compact.
- **Reconstructor.** `nla` is a th-lemma hint: a clause over Int terms
  without premises for which the reconstructor finds a refutation itself
  (`_check_th_lemma`, `_polynomial_certificate`); one without is rejected.
  `_product_combination` writes the proof as `_farkas_combination` does,
  with products among the summands (`Int.mul_nonneg`, `Int.mul_eq_zero`,
  a case split for a square, grind's ring normalization for the sum's
  identity). The same attempt goes first for a `cut` or a coefficient-free
  `farkas` or `bound` over products, and for a cnf lemma whose literals are
  bounds.

Nothing is trusted: the multipliers come from a solver, the sum is checked
in Python, and Lean checks the proof; a clause without a refutation is
rejected or left to the tactics it had.

Measured on the 78 nonlinear unsat queries of z3test's `regressions/smt2`:
24 verify (14 before; new: nl10, nl11, nl32 q2 and q3, nl36, nl39), 41 are
rejected for a product of Real terms, 4 use a lemma without a refutation
(nl13, nl19), 6 fail in Lean (nl17 and nl18 q2 on an implied equality over
a square, nl37 q2 and q5 on "no square is 2", nl38 on the rewriter's sign
split, which verifies since the section above), 3 are outside for other
reasons. Four of the six (nl17, nl18 q2,
nl37 q2 and q5), and the input `(= (* m m) 2)`, were rejected by the
exporter before, at their first `nla` lemma; those lemmas now have
refutations, so the inputs are exported and fail in Lean on another step,
which the exporter does not foresee. Nothing unsound is accepted, but a
harness that counts rejections and Lean failures sees five rejections
turn into failures. Of the 235 unsatisfiable seeds
1-600 of `random_product_instance`, 194 verify (182 before), 2 use a lemma
without a refutation, 39 fail in Lean (31 on a sign-split rewrite, 4 on a
`cut`, 5 on a cnf lemma, one seed on two of these). Tests:
`test_proof_to_lean_nla.py` (18 documented inputs, 3 pinned logs, 5 pinned
seeds, the search itself).

Next: a lemma that concludes an equality (split the disequality, two
refutations; nl17, nl18, and `nla-unsupported` lemmas like `m = -1 -> m n +
n = 0`), an equality stated as two bounds (nl13), the literals of an
`nlsat-assumed` hint (the assumed clause lost them; nl37), squares of sums.

### Products of Int terms as atoms of the linear forms (2026-11-13)

Every product of two nonconstant terms was rejected ("nonlinear
multiplication is not supported"), the largest class of rejections in
z3test's `regressions/smt2` after strings and bit-vectors: 78 unsat
queries. A product is a variable of Z3's simplex solver, and many
refutations use nothing else of it: bounds on `(* m n)` against each other,
a product named by a variable, a parity conflict over one.

- **Int products are accepted in every integer fragment** (`qf_lia`,
  `qf_uflia`, `qf_lira`, `qf_uflira`, arrays included), by both exporters.
  In the linear forms of the replay and of the reconstructor
  (`proof_clause_log._linear`, `proof_to_lean._linear_term`) a product of
  two or more nonconstant factors is an atom, the term as written, so
  `farkas`, `bound`, `implied-eq`, and `cut` lemmas over products are
  re-derived and proved as before. Lean's `*` is the product; `grind`
  normalizes polynomials, so the two ways of writing a product that the
  rewriter identifies are one term there. With an Int product in the
  certificate `grind` is given `Int.mul_eq_zero`, for the rewriter's split
  of `(= (* m n) 0)`.
- **Real products stay rejected, with a reason.** Real is `Rat` in Lean,
  which is faithful for linear constraints only: `(= (* x x) 2.0)` has a
  real solution and no rational one, so a theorem over `Rat` would not say
  that the input is unsatisfiable. The message is "nonlinear multiplication
  is supported over Int only: a product of Real terms is not certified"; the
  reconstructor parses the input with the same check. Certifying them needs
  a statement over the reals (an ordered field the theorem quantifies over,
  or a real closed one), not a change of tactics.
- **The nonlinear solver's own reasoning is not certified.** Its lemmas
  (hints `nla`, which carries a polynomial refutation, and
  `nla-unsupported`) become nodes nothing certifies: a refutation that uses
  one is rejected ("the refutation uses a lemma of the nonlinear solver,
  which is not certified: nla"), one that does not leaves it out (before,
  the first such hint in a log rejected it: "unsupported clause-log hint").
  Clauses the log assumes on nlsat's word (`; assumed`, `nlsat-assumed`)
  are tied to the assertions by a cnf lemma like any assumed clause; simplex
  conflicts over bounds the nonlinear solver propagated arrive as
  coefficient-free `cut` or `bound` lemmas; the rewriter splits a factored
  product by the signs of its factors (`(>= (+ (* -2 m) (* -3 m n)) 0)` to
  cases on `m` and `n`). Lean must prove each, and mostly does not: such an
  input is not certified. (Since the section above: the lemmas, the
  assumed clauses, and the conflicts with a polynomial refutation are
  certified; since "The rewriter's sign split of a factored product", the
  sign splits too.)

Measured: of the 78 queries, 14 verify (nl9, nl12, nl37 q0 and q4, nl40,
nl46, nl48, nl49, two queries each), 41 are rejected for a product of Real
terms, 18 use a lemma of the nonlinear solver, 2 fail in Lean on the
rewriter's sign split (nl38), 3 are outside for other reasons. Of the 235 unsatisfiable seeds 1-600 of
`random_product_instance` (linear over three products with their factors
in random orders), 182 verify, 2 use an `nla` lemma, and 51 fail in Lean.
The failing lemmas, a seed counted once for each kind it fails on (some
fail on two): a sign-split rewrite in 34 seeds, a `cut` in 12, a cnf lemma
of an assumed clause in 8, a `bound` in 3. Tests:
`test_proof_to_lean_nonlinear.py` (26 documented inputs, 11 of them through
the legacy core too, 10 rejected inputs, 7 pinned seeds).

The rewriter distributes `to_real` over a product, so `(to_real (* m n))`
is the Real product `(* (to_real m) (to_real n))` in the log, a second
variable of the simplex solver next to `(* m n)` that only the nonlinear
solver relates to it. An input with both is refuted with `nla` lemmas and
assumed nlsat clauses on the way, and is certified only when the trimmed
refutation avoids them (the test accepts both outcomes); with the product
under `to_real` everywhere the refutation is linear and stable.

Next: replay the `nla` hint's polynomial refutation in Lean (products of
premises, then a linear combination `grind` closes), sign facts for the
rewriter's splits, and squares (`0 <= m m`) for the cuts.

### is_int of nested Real chains related to its normal form (2026-11-09)

The rewriter's normal form of `(is_int t)` is `(= (to_real (to_int t'))
t')`, with `t'` the normal form of `t`: another node when `t` is a nested
Real ite chain. Only numeric arguments of uninterpreted applications got
`_r` equalities, so nothing related `t` and `t'`, and the grind lemma
relating the two formulas split both chains. `is_int` of two chains of
six nested Real ites failed on the clause log, compared directly (QF_LIRA,
grind failed after 47 s) or under a predicate `p` (QF_UFLIRA, 55 s). Now
`_real_argument_pairs` also groups the terms each reachable formula floors
(`_floored_terms`: an `is_int`'s argument, the arguments of the `to_int`
atoms of a comparison's sides), and `_real_argument_helpers` runs for any
arithmetic certificate with a `to_int` or `is_int`, not only for those
with uninterpreted symbols. The chains' equality is proved level by
level, and grind relates the formulas by congruence: 10 s and 7 s at
depth 6, 15 s at depth 8. The legacy core already passed and is mostly
unchanged. Tests: `test_is_int_of_nested_real_chains_is_related_to_its_normal_form`
(without Lean) and `test_is_int_of_nested_real_chains_verifies` (both
cores, Lean). `div`/`mod` by a numeral of nested Int chains (under `f` or
compared directly) already pass at depth 6 on both cores.

### Floors keyed by their argument's normal form (2026-11-09)

`to_int` atoms were keyed by node in `_real_atom_key`, so the floor of a
nested Real ite chain and the floor of the rewriter's normal form of that
chain (a different node) had different keys. No `_r` argument equality
related `(f (to_int a8))` and its rewritten form. The rewrite's grind
fallback ran out of heartbeats in `isDefEq` over the unfolded chains
(QF_UFLIRA, depth 8; depth 6 took 47 s and 3.7 GB). A `to_int` is now
keyed by its argument's key. Its level in `_argument_equality_levels` is
its argument's linear form, and two floors of one key get their own
equality, proved with only the two floors unfolded, by congruence from
the equality of the floored chains (which is stated first, level by
level). `_atom_bridge_facts` now also bridges such floors.
`cast_chains_instance(depth, "floor")`, clause log: depth 6 now takes 6 s
and 0.9 GB, depth 8 14 s and 1.3 GB, depth 10 40 s and 1.7 GB. The legacy
core relates the floors by `congrArg` and is unchanged (depth 8: 15 s).
Tests: `test_floors_of_nested_real_chains_are_related_level_by_level`
(without Lean) and the `floor` case of
`test_nested_ite_chains_verify_through_folded_facts` (both cores, Lean).

Keying a floor recurses into its argument, so keying a floor of a nested
chain took about 3^depth calls (as keying an ite argument already did),
and the keys themselves, nested tuples, grew as fast, with every
comparison, hash, and `repr` order paying for it. `_real_argument_key` and
`_real_atom_key` are now cached per graph, and the key of an ite, `abs`, or
`to_int` is interned (`_InternedKey`, compared by identity, ordered by a
short index), so keying is linear in the depth. `reconstruct` of
`cast_chains_instance(16, "floor")` went from over 120 s to 0.3 s, and of
`(= n (to_int a16))` against `(> n (+ (to_int a16) 1))` from over 300 s
to under 0.1 s. Outputs are byte-identical on 282 test inputs with an
ite, `abs`, or `to_int` (both cores). Test:
`test_keys_of_nested_chains_are_linear_in_depth` (without Lean).

### Cast, integrality, and Boolean-argument facts stated over folded definitions (2026-11-09)

The cast facts of a lemma reaching `to_real` or `to_int` (`_c`: an Int atom
transported into Rat; `_f`/`_u`: the floor bounds; `_r`/`_q`: a Real atom
over Int terms tied to an Int atom) and the excluded middles of Boolean
arguments of uninterpreted functions (`_b`) were still written out after the
lemma's unfold. Over nested ites every such fact repeats each inner ite in
full, as the ite gates did before 2026-11-08. They are now stated over the
term and formula definitions, folded, and reverted with the ite gates
before the lemma's one unfold, which rewrites them into the goal's terms
(the integrality fact is proved with its atom unfolded down to the Int terms
of its form). Certificates with arrays keep the written-out form, whose
terms the unfold leaves folded.

`cast_chains_instance(8, ...)` in `test_proof_to_lean_lira.py` compares two
chains of eight nested Int ites with one value (clause log):

| Compare | Fragment | Before | Now |
| --- | --- | --- | --- |
| casts against a Real `y` | QF_LIRA | 15.6 MB, fails (kernel memory, 218 s, 11.2 GB) | 0.92 MB, 20 s, 3.1 GB |
| Real `f` of the casts | QF_UFLIRA | 16.0 MB (not checked) | 0.89 MB, 9 s, 1.8 GB |
| Bool `p` of a bound on each | QF_UFLIA | 8.2 MB, fails (heartbeats, 168 s) | 0.94 MB, 10 s, 1.5 GB |

On the legacy core the QF_LIRA text goes from 23.9 MB to 1.6 MB (9 s).
Tests: `test_facts_over_nested_ites_are_stated_folded` (shapes, without
Lean) and `test_nested_ite_chains_verify_through_folded_facts` (both cores,
Lean). Still open: `to_int` of a Real chain under `f` (QF_UFLIRA, depth 8)
fails in a rewrite's grind fallback (heartbeats in `isDefEq`); the
rewriter's normal form of the floored chain needs an equality grind does not
find.

### Argument equalities proved level by level (2026-11-09)

The 2026-11-08 argument equalities (`_r` facts) were proved with both
arguments unfolded entirely. For two modular chains compared through `f`,
the theory tactic then splits every nested ite on both sides at once, and
at depth 8 (`real_modular_chains_instance(8, function=True)`, QF_UFLRA)
grind ran out of heartbeats in `isDefEq`, so the file failed.

The rewriter's normal form keeps the ites one by one, so two arguments
with one key (`_real_argument_key`) have corresponding nested ites with one
key each. `_argument_equality_levels` relates them bottom up: each pair of
corresponding ites gets its own `have _rA_B : term_A = term_B`, proved
with only its own level unfolded (its condition's sides and its branches
down to their linear atoms). The ites below stay folded, related by the
facts already proved. Every other atom of a level is the same node on both
sides and stays folded too; an `abs` keyed with an ite, and ites of one
key but different sorts (an Int ite under `to_real` against a Real ite),
are unfolded with the level, as before. The outer facts are then unfolded
in place as before, and the inner ones are cleared. (The mixed-sort case
still fails in Lean, before and after: grind does not push the cast
through the ite.)

| Input | Before | Now |
| --- | --- | --- |
| `real_modular_chains_instance(6, function=True)` | 30 s, 2.7 GB | 5 s, 0.85 GB |
| `real_modular_chains_instance(8, function=True)` | fails (heartbeats) | 11 s, 1.3 GB |
| `real_modular_chains_instance(10, function=True)` | fails (heartbeats) | 29 s, 2.0 GB |
| `modular_chains_instance(8, function=True)` (QF_UFLIA) | 19 s, 3.2 GB | 4 s, 1.3 GB |
| `modular_chains_instance(10, function=True)` | fails (heartbeats) | 13 s, 4.1 GB |

Tests: `test_argument_equalities_are_proved_level_by_level` (the shapes,
without Lean) and `test_nested_ite_arguments_verify_level_by_level` (the
Lean check) in `test_proof_to_lean_arith.py`, with
`test_argument_equalities_unfold_their_own_terms` and
`test_argument_equalities_unfold_ites_of_mixed_sorts`. Certificates with arrays
still state the equalities written out.

### Scaling facts and scaled gates stated over folded definitions (2026-11-09)

The Real counterpart of the modular chains,
`real_modular_chains_instance` (each step `(ite (< s 17/2) s (- s 17/2))`
over `s = previous + 5/2`), has fractional constants in its atoms and ite
branches. So its theory lemmas state the `_s` scaling facts
(`_scaling_helpers`) and the scaled `_g` gates (`_ite_gate_helpers`), which
the 2026-11-08 change below had left written out. They were 5.6 MB of the
5.9 MB of Lean text at depth 6 and almost all of the 44 MB at depth 8.

Without arrays, `_folded_ite_gates` now states them over the definitions as
well, and they are reverted, unfolded, and introduced with the integral
gates:

- a scaled gate is `formula_c -> (k * term_ite) = <scaled form over term_N
  atoms>`, proved by rewriting `term_ite` to its branch (`ite_eq_left` or
  `ite_eq_right`), unfolding the definitions from the branch down to the
  atoms of its linear form (`_linear_unfold`), and `grind`;
- a scaling fact is `formula_a -> <scaled form> R 0`, proved the same way
  from the atom.

The atoms, nested ites included, stay folded in these proofs, so grind
does not split them. An atom whose ite cancels (`5 + t = -7/2 + t`) keeps
`t` folded too.

| Input | Before | Now |
| --- | --- | --- |
| `real_modular_chains_instance(6)` | 5.9 MB, 69 s, 4.0 GB | 0.44 MB, 8 s, 1.3 GB |
| same, `function=True` (QF_UFLRA) | 4.6 MB, 43 s, 6.6 GB | 0.48 MB, 31 s, 2.8 GB |
| `real_modular_chains_instance(8)` | 44 MB, killed above 12 GB after 240 s | 0.93 MB, 17 s, 2.6 GB |

Tests in `test_proof_to_lean_arith.py`:
`test_scaled_gates_and_scaling_facts_are_stated_over_folded_definitions`
(the shapes, without Lean) and
`test_real_modular_chains_verify_through_folded_scaled_facts` (the Lean
check); for QF_LIRA, where a folded Int atom is cast to Rat,
`test_folded_scaled_facts_cast_int_atoms_to_rat` and
`test_folded_scaled_facts_over_int_casts_verify`. At depth 8 with
`function=True` the `_r` argument equality of the 2026-11-08 change below
ran out of heartbeats in grind, which was given the nested ites unfolded;
closed by the level-by-level proof above.

### Argument equalities stated over folded definitions (2026-11-08)

The ite gates were not the only written-out helper. Comparing the two
modular chains through a function, `(not (= (f a6) (f b3)))`, Z3's
rewriter replaces both arguments with their normal forms, and the rewrite
step's lemma states each argument equal to its normal form
(`_real_argument_helpers`, `have _rA_B : sA = sB`). Written out, the `a6`
equality was 106 KB of text, and its theory tactic ran out of heartbeats in
`isDefEq`, so the file failed.

Without arrays the equality is now stated over the two terms' definitions,
`(term_A ...) = (term_B ...)`. It is proved by unfolding the definitions
both terms reach and then running the theory tactic, with the same
hypotheses in context as before. The same `unfold ... at _rA_B` then
rewrites the fact into the goal's terms. Certificates with arrays keep the
written-out form, since their array terms stay folded.

`modular_chains_instance(6, function=True)` (QF_UFLIA) is 0.37 MB of Lean
instead of 0.48 MB, and it verifies in 5 s at 1.2 GB; before, it failed.
Tests in `test_proof_to_lean_uflia.py`:

- `test_argument_equalities_are_stated_over_folded_definitions`: the
  shape of the facts, without Lean.
- `test_nested_ite_arguments_verify_through_folded_equalities`: the Lean
  check.

### Ite gates stated over folded definitions (2026-11-08)

A rescan of z3test's `smtlib-sample` QF_UFLIA files of at most 160 KB
found three that no longer verify:
`mathsat/EufLaArithmetic/hard/hard16`, `hard17`, and `hard20`. The 2026-10-28
reconstruction fails the same way, so this is not a regression of the
generator. Earlier checks of these files ran without Lean's `--memory=8192`
limit; with the limit, all three stop with "(kernel) excessive memory
consumption".

The memory goes to info trees. The command-line frontend keeps every
command's info tree until the end of the file (`Language/Lean.lean` in Lean
4.34). Without the proof steps, hard16's definitions take 0.9 GB and its
leaf lemmas 6.8 GB. The leaf lemmas' proof terms account for only about 2.5
million expression objects; turning info trees off (a measurement only)
removed most of the lemmas' cost.

In 644 theory lemmas the largest elaborated text is the ite gates of
`_ite_gate_helpers`: `have`s stating `c -> ite c a b = a` with every term
written out. These files reduce modulo 17 through nested ites, and each
step holds the previous one three times, so the gates took 11 KB per lemma
and 7 MB in all.

`_folded_ite_gates` now states the integral gates over the definitions
(`formula_c -> term_ite = term_branch`, proved by `ite_eq_left`). It
reverts them before the fallback's `unfold`, so that one unfold rewrites
them into the goal's terms, and introduces them again. Scaled Real gates and
certificates with arrays keep the written-out form.

| Input | Before | Now |
| --- | --- | --- |
| hard16 | 20.1 MB, fails at 8 GB | 11.9 MB, 76 s, 4.5 GB |
| hard17 | 21.7 MB, fails at 8 GB | 12.9 MB, 86 s, 4.8 GB |
| hard20 | 27.4 MB, fails at 8 GB | 15.7 MB, 118 s, 6.0 GB |

The other 21 QF_UFLIA files verify, and `wisas/xs_17_37` is beyond the
120 s clause-log solver limit.

Tests in `test_proof_to_lean_lia.py`, on `modular_chains_instance(6)`
(two chains of modular additions compared): 0.3 MB of Lean and 4 s at
1.2 GB, against 4.9 MB, 13 s, and 2.8 GB before.

- `test_ite_gates_are_stated_over_folded_definitions`: the shape of the
  gates.
- `test_nested_ite_chains_verify_through_folded_gates`: the Lean check.

- `test_folded_ite_gates_are_reverted_unfolded_and_introduced` in
  `test_proof_to_lean.py`: on the depth-2 chains, without Lean, each lemma
  reverts its gates, unfolds every definition they name, and introduces
  them again. It also runs in the Python wheel job.

`scripts/ci_lean_proofs.sh` runs all `test_proof_to_lean*.py` modules with
Lean installed, so the Lean check above runs in CI.

### Farkas identities by linear normalization over balanced sums (2026-11-08)

A rescan of z3test's `smtlib-sample` QF_LIA files of at most 160 KB found
two regressions. `bofill-scheduling/SMT_random_LIA/ex11200_2600_100` and
`SMT_real_LIA/ex2360_2400_100` had verified in an earlier recheck but now
failed in Lean. Each has one Farkas lemma of about 200 bounds over more than
400 atoms, each bound spanning up to 20 atoms. Such a lemma now gets the
direct combination (see "Int Farkas lemmas proved by their combination"
below). Its identity, a right-nested sum proved by `omega`, took about five
million heartbeats, five times the lemma's budget. An exhausted budget is
not an error `first` catches, so the unfolded fallback never ran.

Two changes:

- `_combination_sum` nests the sum as a balanced tree.
- `_sum_identity` proves it by `first | (simp +arith only []; done) |
  omega`.

On the bofill lemma, `simp +arith` takes about 2 s. The cost of both
tactics is in the kernel check of their reflective proofs: on a synthetic
202-bound combination with a 300-atom row, 14 s for simp and 17 s for
omega. Results:

| Input | Before | Now |
| --- | --- | --- |
| ex11200 | heartbeat failure | 37 s, 3.5 GB |
| ex2360 | heartbeat failure | 42 s, 4.1 GB |
| `cut_lemma_02_002` (188 split identities) | 150 s | 69 s, 3.8 GB |

The rest of the scan is unchanged: every other file verifies or is out of
reach for z3 or the replay, except QF_LRA `tta_startup` 11 nodes (a known
failure, verified since 2026-11-11, see "Theory clauses for cnf lemmas over
rewritten ites").

Tests in `test_proof_to_lean_lia.py`:

- `test_farkas_combinations_of_many_wide_bounds_verify`: a 140-bound
  conflict over two partitions of 700 variables (`two_partitions_instance`)
  checks in about 9 s with the identity left to simp alone. Before, it ran
  out of heartbeats.
- `test_combinations_are_balanced_sums_proved_by_linear_normalization`: the
  sum's shape and the identity's tactic.

### Int and Real side by side: qf_lira (2026-11-02)

Input with both Int and Real variables was rejected ("mixing integer and
real arithmetic is not supported"), even when no term converts between the
sorts. Such input is now the `qf_lira` fragment (opt-in with the integer
ones, both cores): conversions stay rejected (`to_real` of anything but
numerals, `to_int`, `is_int`), and so do both sorts next to uninterpreted
functions. Every atom is over one sort and Z3 relates no atoms of the two
sorts in one arithmetic lemma. The statement takes two valuations,
`(_vars : Nat -> Rat) (_ivars : Nat -> Int)`; numerals, ite, abs, the
scaling and ite-branch helpers, and the normalized rewrites read the type
off their node, the atom keys round over Int atoms only, and each th-lemma
takes the Int or Real path by the sort of its atoms (`_lemma_numeric`, which
rejects a lemma over both). The clause-log reader values a numeral by its
spelling in such input (`2.0` Real, `2` Int). Found on the way, for every
fragment: once an assertion folds to false, Z3 logs the empty assumption and
then the remaining assertions unprocessed, Int numerals and `to_real`
coercions included, which made the reader fail on a QF_LRA input under
logic ALL ("definition $17 has sort Real, declared Int"); the reader now
gives a numeral the sort of its definition (an Int one under `to_real`,
`div`, `mod`, `rem`) and reads `to_real` of a numeral term as that term over
Real, as the input snapshot does (`_real_counterpart`). (Stopping the replay
at the empty assumption instead was tried and dropped: six reconstructor
tests rely on what Z3 logs after it, gate clauses and solver axioms.)
Tests: `test_proof_to_lean_lira.py` (four documented inputs with farkas, cut,
and arith hints and four `random_mixed_instance` seeds on both cores, the
encoding, label and sort tampering, a lemma over both sorts, the numeral
spelling), classification cases and the raw-tail replay in
`test_proof_certificate.py`. A sweep of the 15 unsatisfiable seeds in 1-60
(30 runs on both cores) verified in Lean. Not done: conversions
(`to_real` of Int terms, `to_int`, `is_int`), which need cast lemmas in Lean.

### to_real of Int terms in qf_lira (2026-11-02)

`to_real` of an Int term (a variable, a sum, an Int `ite`, `div`, `mod`,
`abs`) is now accepted in `qf_lira` on both cores; `to_int`, `is_int`, and
both sorts next to uninterpreted functions stay rejected. This also covers
the iter-055 case of an Int `ite` of numerals in a Real position under
logic ALL, `(to_real (ite p 1 2))`. Lean renders `to_real` as `Int.cast`
into `Rat`. A theory lemma reaching `to_real` mixes the sorts (for example
`x = n`, `(not (<= n 0))`, `x < 1`, which refutes only after the Int literal
is tightened to `n >= 1`). The exporter and the reconstructor check it as a
rational combination in which `(to_real t)` has `t`'s linear form and each
Int atom is tightened on its own. A cut may round only Int atoms and Real
atoms over Int terms alone, such as `(= (to_real n) (/ 9 4))`. Lean core
has `push_cast` and `Rat.intCast_le_intCast`/`_lt_`/`_inj`, but `grind`
does not reason through the cast. The fallback proof of such a lemma
therefore first states two kinds of facts, then runs `push_cast at *` and
`grind`:

- every Int atom is equivalent, in both polarities, to the tightened bound
  between the casts of its sides, through three private lemmas emitted once
  per file (`_int_cast_le`, `_int_cast_lt`, `_int_cast_eq`);
- every Real atom over Int terms alone is equivalent to the Int atom of its
  integer-scaled form.

Removing either kind of fact makes `grind` fail on a lemma that needs it.
The legacy core's congruence through `to_real` is `congrArg Int.cast`. The
legacy core's coefficient-free farkas lemmas over both sorts take the
lattice path, proved by Lean alone. A Real atom over Int terms alone is
tightened (scaled to integer coefficients, rounded to the lattice) before
it is keyed for normalized rewrites and ite tables, so it shares its key
with the equivalent Int atom. Tests: `test_proof_to_lean_lira.py`
(four documented `to_real` inputs with farkas, cut, bound, and arith hints,
four `random_cast_instance` seeds on both cores, the encoding, the cast and
integrality facts, invalid `to_real` declarations, and a cut over a Real
variable rejected by both checkers); classification and raw-tail cases in
`test_proof_certificate.py`. All 99 unsatisfiable `random_cast_instance`
seeds in 1-200 verify in Lean on both cores (198 runs, each at most about
1 s). Not done: `to_int` and `is_int`, and `to_real` next to uninterpreted
functions.

### to_int and is_int in qf_lira (2026-11-02)

`to_int` and `is_int` of linear Real terms are now accepted in `qf_lira` on
both cores. Lean renders `to_int t` as `Rat.floor t` (an opaque Int atom of
the linear forms, like `div`) and `is_int t` as
`((Rat.floor t : Int) : Rat) = t`, SMT-LIB's definition. A step reaching
either is a conversion step like one reaching `to_real`, and its fallback
proof also states, per floored term `a`, the core lemmas
`Rat.floor_le a` and `Rat.lt_floor_add_one a` (the two `arith` axioms Z3
adds for `to_int`), `floor a = D` through `Rat.floor_intCast` when `a` is
itself an integer `D` over Int terms (`(is_int (to_real n))`), and
`floor a = floor b + D` through `Rat.floor_add_intCast` for floored terms
differing by an integer `D` (Z3 rewrites `(is_int (+ x 1.0))` to
`(is_int x)`; these pairs only up to 12 floors per step). The clause log's
`arith` hints may carry `is_int` atoms (its definition axioms). A Real atom
over Int terms alone is now also cast back into Rat after its integrality
fact, so `(not (<= 3.0 (to_real (to_int x))))` bounds `x` by 2. The legacy
core's congruence through `to_int` and `is_int` is `congrArg`. Still
rejected: a cut rounding a Real atom over a Real variable (`x` and `x/2`
both integral gives `(= (* 0.5 x) (to_real (to_int (* 0.5 x))))`), by the
exporter ("cut hint over Real atoms") or the reconstructor; the legacy core
emits such lemmas as farkas steps that Lean then fails to prove. Tests:
`test_proof_to_lean_lira.py` (nine documented floor inputs, one of them
z3test `issue-1608.smt2`, and four
`random_floor_instance` seeds on both cores, the encoding, the floor and
shift facts, the `is_int` axioms, invalid declarations, and the rejected
cut). Of the 81 unsatisfiable `random_floor_instance` seeds in 1-200, 151
of 162 runs verify in Lean (each about 1 s); the other 11 are such
integrality cuts (eight clause-log rejections, three legacy Lean failures).

Update (2026-11-02, later): such integrality cuts through floors are now
certified on both cores. The exporter and the reconstructor accept a cut
when some literal reaches an Int atom (a floor counts; a cut over Real atoms
alone stays rejected), and a cut or coefficient-free farkas or bound of a
conversion step gets its projection onto the Int atoms
(`_projection_facts`): its constraints and floor bounds with every Real
atom eliminated exactly in Python (an equality by substitution, the rest by
Fourier-Motzkin), each projected constraint stated over Int through the
`_int_cast_*` lemmas (`x = 5` and `x/2` integral leave
`2 floor(x/2) - 5 = 0`; `x - 5/4` and `3x/2` integral leave
`8b - 12a - 15 = 0`), which grind's Int module refutes. All 162 runs of the
81 unsatisfiable seeds verify; without the facts six of the eight runs of
the new test inputs fail.

Update (2026-11-12): Floors under applications. A floor that is an
argument of a function, a predicate, or a read needs its value as an Int:
Z3's rewriter turns `(f (to_int 0.5))` into `(f 0)` and `(f (to_int (+
(to_real x) 0.5)))` into `(f x)`, and the equation between the casts into
Rat, the only one stated so far (and only for an integer-valued floored
term), gives `grind` no congruence between the two applications. Every
such rewrite failed in Lean on the clause log (`grind` failed); the legacy
core, whose proof rewrites the argument first, failed on `is_int` of a
constant only. Now (`_floor_shift_facts`):

- `floor a = D + floor c` for a floored term `a` that is an integer form
  `D` over Int terms plus any constant `c`, not only an integer one:
  through `Rat.floor_intCast` when `c` is an integer, else through a
  private lemma `_floor_value` (the floor of a Rat between an Int and its
  successor is that Int, from core's `Rat.le_floor_iff` and
  `Rat.floor_lt_iff`), whose two bounds `grind` proves;
- that equation and the one between floors differing by an integer are
  stated between Int terms (`_zi`, `_di`) and then cast into Rat (`_z`,
  `_d`, as before);
- the floor of a constant (`D` empty) is replaced by its value in the goal
  and in every fact (`generalize`, then `subst`): with `(Rat.floor (-2))`
  in its context `grind` ran out of heartbeats on the rewrite of `(= (to_int
  x) (to_int (- 2.0)))` into bounds of `x` (107 s to the timeout, which
  `first` does not catch), and proves it at once over `-2`;
- the `push_cast` that ends the cast facts may now close the goal (`(=
  (to_int 2.5) 2)` is `2 = 2` by then), so the final tactic of a step with
  cast facts runs under `all_goals`.

`(is_int c)` over a constant with no Int term in the input (`(assert
(is_int 0.5))`) was rejected by the reconstructor on both cores ("qf_lira
certificates contain both Int and Real arithmetic": the certificate
declares `is_int` and Real numerals only): an `is_int` declaration now
counts as Int arithmetic, since `(is_int t)` is a statement about the floor
of `t`. A certificate with `is_int` labelled `qf_lra` or `qf_uflra` is
rejected.

Of the 148 unsatisfiable `random_floor_argument_instance` seeds in 1-600
(`test_proof_to_lean_uflira.py`: `f`, `g`, `p` applied to floors of
numerals, of casts, and of their sums, `is_int` under an ite), 109 failed
in Lean on the clause log before and all verify now; on the legacy core 4
of the 74 in 1-300 failed and all verify.

Two inputs of this kind still fail in Lean (`grind` failed), as they did
before; neither is a matter of the floor facts:

- a read past a store at the floor of a constant under another store,
  `(select (store (store a 1 7) (to_int 2.5) 8) 1)`: the array helpers
  decide that two indices differ for numerals, not for the floor of a
  constant, so the inner store gets no fact (with `2` for the floor the
  input verifies);
- seed 685 of `random_floor_argument_instance` on the clause log, the one
  failure among the 74 unsatisfiable seeds in 601-900: `(f (+ (to_int 1.75)
  0))` next to `(p (to_int 1.75))`. The level-by-level equality of the
  arguments is proved with the other node flooring `7/4` left folded, so
  its goal is `Rat.floor (7/4) = term + 0` over an opaque term.

Tests:
`FLOOR_ARGUMENT_INPUTS` (15 documented inputs) and `FLOOR_ARGUMENT_SEEDS`
(5 seeds) on both cores, `TestFloorArgumentValidation` (the facts, without
Lean) in `test_proof_to_lean_uflira.py`; three more `FLOOR_INPUTS` and
`test_is_int_of_a_constant_is_a_certificate_over_both_sorts` in
`test_proof_to_lean_lira.py`; a read and a store at a floor in
`test_proof_to_lean_array.py`.

### Uninterpreted functions next to both sorts: qf_uflira (2026-11-03)

Input with uninterpreted sorts or functions next to both Int and Real
(a function `Int -> Real`, a predicate over both sorts, or `qf_uflia` and
`qf_uflra` symbols side by side) was rejected ("mixing integer and real
arithmetic with uninterpreted functions"). It is now the `qf_uflira`
fragment (opt-in with the integer ones, both cores), conversions included.
The statement takes both valuations of `qf_lira` next to `_m`, and the
`Interpretation` structure has both numeric pairs: `_m.int`/`_m.ifuns` and
`_m.real`/`_m.rfuns`, each argument injected and each result valued by the
fields of its own sort (`_Graph.injection(node)`,
`_Graph.numeric_functions(node)`). The one reconstructor change beyond the
encoding: `_lemma_numeric` no longer walks into the arguments of an
application (an atom of the linear forms), so a farkas lemma over `(f n)`
with `f : Int -> Real` is a Real lemma, and `_farkas_combination` checks
the hint before asking for the sort, so an `euf` congruence relating
`(= 3 n)` to `(= (f n) (f 3))` is not mistaken for an arithmetic step over
both sorts; a coefficient step over atoms of both sorts without a
conversion is still rejected. The argument-equality helpers
(`_real_argument_helpers`) group function arguments by sort as well as by
linear form: review found that an Int `(ite c 1 0)` and a Real
`(ite c 1.0 0.0)` got an ill-sorted `Int = Rat` helper that failed Lean.
Tests: `test_proof_to_lean_uflira.py` (five
documented inputs and five `random_uflira_instance` seeds, one with ite
arguments of both sorts, with farkas,
implied-eq, cut, bound, and euf hints on both cores, the encoding, label
tampering, the per-lemma sort, no helper across sorts), classification cases in
`test_proof_certificate.py`. Sweeps of `random_uflira_instance` (with and
without `to_real`, 2-3 variables of each sort, depth 2-3): all 392 runs on
both cores of 196 unsatisfiable seeds verified in Lean, plus hand probes
with `to_int` under a function argument, `is_int` next to a predicate, and
the floor of an application. With ite arguments (`ites=True`, seeds 1-300,
2/10/3) all 168 runs of 84 unsatisfiable seeds verify; 42 of them have Int
and Real arguments with one linear form, and three of those (105, 128, 279)
failed Lean before the per-sort grouping. Known gap, shared with
`qf_lira`: an Int ite whose condition compares Reals (or the reverse),
outside a function argument, makes its theory step "over both Int and Real
atoms", which is rejected.

Update (2026-11-06): that gap is closed. An arithmetic ite is an atom of the
linear forms, tied to its branches by gate clauses, so `_lemma_numeric` no
longer counts the atoms of its condition among the step's (the step takes
the ite's sort; a lemma whose own literals are over both sorts is still
rejected). The case also arises without an ite in the input: Z3's rewriter
turns a read of a store into `(Array Real Int)` into an Int ite over a Real
index equality. Tests: `lira_int_ite_over_real_condition` and
`lira_real_ite_over_int_condition` on both cores,
`int_read_of_a_store_at_real_indices`, `random_constant_array_instance`
seed 103 over Real indices and Int elements (seeds 1-300: 192 of 192
unsatisfiable seeds verify in Lean), and `random_mixed_instance` with
`ites=0.3` (ites over conditions of the other sort; seeds 1-150: 13 of 35
unsatisfiable seeds were rejected, now 70 of 70 runs on both cores verify;
three are pinned).

### Enumeration cases of applications stated over folded definitions (2026-11-10)

The `enum_fcases_j` instance a theory step states for each application of
an enumeration sort it reaches wrote the argument list out in full, so an
application over a nested ite chain repeated the chain. In an `euf` lemma,
whose ites stay folded in the goal, the written-out fact did not even meet
the goal's term. Without arrays the fact is now the field applied to the
argument list as the application's definition writes it, over the
arguments' definitions; it is stated before the lemma's unfold and
reverted with the ite gates, so the unfold rewrites it as it rewrites the
goal (`_folded_enumeration_cases`). Two eight-level chains of Color ites
through `f` and `g` (`enumeration_chain_instance(8)`): 27.2 MB of Lean
(26.7 MB of `euf` lemmas), which the 12 GB watchdog stopped after 288 s,
now 0.57 MB, checked in about a second; twelve levels 4.4 MB, 5 s, 2 GB.
Smaller inputs grow by up to 5% (the revert and intro lines). With arrays
the facts stay written out, like the other facts (`fold` in
`_grind_lemma`). Tests: `test_enumeration_cases_of_applications_are_stated_folded`,
`test_enumeration_ite_chains_verify` (`test_proof_to_lean_enum.py`).

### Enumeration datatypes through the clause log (2026-11-06)

Every `declare-datatype(s)` was rejected by the frontend. Enumerations
(all constructors nullary, not parametric) are now accepted as sorts of the
UF fragments, through the clause log only (the legacy core rejects them
explicitly; its datatype steps are not encoded); any other datatype, and an
array over an enumeration, is rejected. In Lean an enumeration joins the
carrier `_m.U`, its constructors are `_m.ctors k`, a recognizer
`((_ is c) t)` is `t = _m.ctors k`, and the `Interpretation` gains fields
read from the input's declarations: `enum_distinct` (constructors of one
enumeration differ) and, per constant or function of an enumeration sort,
`enum_cases_i` / `enum_fcases_j` (its value is one of the sort's
constructors, all of them, for every argument list). The clause log's
`datatype` hints become th-lemmas over enumeration equalities and
recognizers, proved by grind with those fields instantiated; the
reconstructor checks every constructor and recognizer against the input's
enumeration and interns constructors by name. This redoes fork PR #67
(iteration 67, never merged) on top of the array work. Three defects found
there and kept fixed: a root `distinct` with more arguments than the sort
has values had no certifiable proof (the `add_distinct_axiom` shortcut
logged an empty clause with an empty `tseitin` hint, which the exporter
rejects as not derivable by unit propagation, and on iteration 67's build
z3 crashed, exit 139, writing it; with proofs the pairwise clauses are now
added and the datatype solver refutes them); the replay's structural keys ignored
constructor names, so `(= x red)` and `(= x blue)` shared a key; and a
datatype hint may state an equality the other way around from its logged
clause, so the lemma is the logged clause. z3test
`regressions/smt2/t198.smt2` (recognizers) and the second query of
`z3.14.smt2` (the pigeonhole; the first is sat) now certify;
SMT-LIB 2.5's `is-c` recognizers (`OP_DT_RECOGNISER`) are written as
`(_ is c)` (`OP_DT_IS`). The pigeonhole search grows exponentially in the
constructors (with 32 arguments, 7 constructors log 8 MB in 0.7 s and 8
constructors 96 MB in 8 s), and the Lean check costs more than the search:
6 constructors and 7 arguments give 6.5 MB of Lean (18 s, 2 GB), 7 and 8
give 59 MB, which exhausts the kernel's 8 GB. Every clause over the
`distinct` unfolds all its pairwise disequalities, so the arguments count
too: with 5 constructors, 16 arguments check in 7 s (1.5 GB) and 32 exhaust
the kernel's memory; 4 constructors and 32 arguments take 76 s (4.3 GB).
So the exporter rejects a pigeonhole `distinct` (more arguments than
constructors) over more than five constructors or with more than sixteen
arguments; parametric datatypes
are rejected in both the 2.6 (`par`) and 2.5 (`(declare-datatypes (T) ...)`)
syntax. Follow-up: a counting lemma for the `distinct` shortcut. Tests:
`test_proof_to_lean_enum.py` (twelve documented inputs, z3.14, seven
`random_enum_instance` seeds, the encoding, constructor and recognizer
tampering, the pigeonhole and its bounds (a slow-tier check of the largest
accepted one), the keys, a dropped enumeration fact failing Lean).

### Native checks of the rem axioms (2026-10-31)

Z3's own replay of a clause log checked only the `rem` axiom whose guard
`(>= k 0)` is decided in its favour (the guard literal is valid); the other
one, `(= (rem t k) (mod t k))` for `k > 0` or `(= (rem t k) (- (mod t k)))`
for `k < 0`, went to the SMT fallback: 280 steps in the 37 unsatisfiable
logs of `random_remainder_instance` seeds 1 to 40. The `arith` checker's
`expand_definitions` now also replaces `(rem u k)` for a nonzero numeral `k`
by `s * (u - k * (div u k))`, `s` the sign of `k`, so both axioms verify
natively and those logs fall back on `cut` steps only (by design); the other
generators of the Lean suites are unchanged (cut only). `rem` bounds, zero or
term divisors are still rejected. Python and Lean already checked these
steps; certificates are unchanged. A fuzz of 1,500 near-miss `rem` clauses
accepted none that z3py found falsifiable. Tests: the rem cases of
`tst_checker_arith_axioms` and `tst_replay_arith_axioms` in
`src/test/proof_replay.cpp`, and the `lia_rem` input of
`test_native_checker_verifies_arithmetic_axioms`.

### Int rem by a numeral (2026-10-31)

`rem` is a Z3 extension, `(ite (>= k 0) (mod t k) (- (mod t k)))`, and every
input using it was rejected ("unsupported arithmetic operator: rem"). Z3's
rewriter turns `(rem t k)` by a numeral into `mod` or `-mod`, so most such
inputs never show `rem` in the proof, but a sum or product dividend keeps
it, and the arithmetic solver then adds two axioms per term (both cores):
`(or (not (>= k 0)) (= (rem t k) (mod t k)))` and
`(or (>= k 0) (= (rem t k) (- (mod t k))))`. Now the exporter accepts `rem`
by a nonzero numeral (`integer_divisor`, as for `div` and `mod`), the replay
rebuilds `(rem a b)` and keeps it an opaque atom of the linear forms, and the
axioms take the existing `arith` path (shape check in Python, proof in Lean).
The reconstructor declares `rem` in Int certificates only, rejects a zero or
term divisor on every stated node, and states `rem` at its numeral divisor:
`t % k` for `k > 0`, `-(t % k)` for `k < 0`; Lean proves the rewrite to
`mod` and both axioms. Tests: `lia_rem` among the documented QF_LIA inputs
(both cores, and the combination-only Farkas test),
`test_rem_is_stated_at_its_numeral_divisor` (rendering, the four axioms, and
tampering: renamed, wrong arity, term divisor, rem relabelled as mod, rem
in a Real certificate), `test_pinned_remainder_instances_verify_on_both_cores`
(three seeds of the new `random_remainder_instance`, with cuts and an
implied equality), and classification and rejection cases in
`test_proof_certificate.py`. A sweep of 93 unsatisfiable generator seeds
(186 runs on both cores) verified in Lean.

### abs over Real (2026-10-31)

SMT-LIB defines `abs` on Int only, but Z3 accepts it over Real with the
same definition, `(ite (>= t 0) t (- t))`, and its rewriter replaces it by
that ite before solving. Hand-written Real inputs use it for distances and
error bounds, and every one was rejected ("unsupported arithmetic operator:
abs over Real"), on both cores. The exporter now accepts it, and the
reconstructor accepts an `abs` declaration over Real (of the integer
operators, only `abs`; `div` and `mod` stay Int only) and states it as
`(@ite Rat (t >= 0) (Classical.propDecidable _) t (-t))`, the same ite it
already used for Int `abs`. The Rat encoding stays sound: like an ite, `abs`
is linear under each fixed sign of its argument. The rewrite bridges key
`(abs t)` as its ite (`_real_atom_key`), which already handled Real
conditions. Without a logic, `(abs 3)` in a Real position is
`(to_real (abs 3))`; the snapshot now reads it as the Real `abs` of `3.0`,
as QF_LRA does. `(to_real (abs n))` of an Int variable is still rejected. No
trimmed certificate in 450 random seeds kept an `arith` hint over `abs`
(the arithmetic solver's two case axioms, seen in untrimmed logs); such a
lemma is proved by grind as for Int. The replay rebuilds a logged `(abs t)`
as the `abs` application itself, the input's term; it used z3py's `Abs`,
which is `(ite (> t 0) t (- t))`, a different term.
`test_untrimmed_real_abs_axioms_verify` replays seed 59 under QF_LRA
untrimmed, keeping that lemma, through Lean. Tests:
`test_real_abs_verifies` and `..._through_the_legacy_core` (five
hand-written inputs, including the triangle inequality and a QF_UFLRA one,
plus four random seeds, with Lean and `#print axioms`; all 18 runs were
rejected before), `test_real_abs_is_stated_as_its_ite_over_rat`, and the
classification tests in `test_proof_certificate.py`.

Update (2026-11-12): Real `abs` of a constant. Z3's rewriter evaluates
`(abs (- 2.5))` to `2.5`, and the rewrite of `(g (abs (- 2.5)))` into `(g
2.5)`, of a read at that index, of a predicate of it, or of its floor rests
on the value. `grind`, having split the ite, does not identify the branch
`-(-(5/2))` with the numeral under an application (an integer value it
does reach), and does not bound a sum over a split ite whose branch is a
fraction, so on the clause log Lean rejected these inputs (`grind` failed in
a rewrite; the legacy core's proof evaluates the abs in steps of its own
and verified them). Now:

- every Real `abs` of a constant a step reaches (its argument's linear form
  is a constant, with an `abs` of a constant under it counted by its value:
  `_abs_free_value`) is stated equal to its value, `have _avN : (if t >= 0
  then t else -t) = v := by grind`, and replaced by it in the goal and the
  facts stated so far (`generalize`, then `subst`), inner ones first
  (`_abs_value_facts`); the step is then the one of the input with the
  numeral written out. The replacement is not under `try`: the
  `generalize` always has the occurrence in the fact just stated, also for
  the second of two `abs` nodes that are one Lean term, so a failure is an
  error of the step. Its success does not show that the goal had the term;
  the tests show that on inputs Lean rejects with the facts stated and the
  replacements left out;
- the facts of floors come after the replacement and are stated over the
  values (`_floor_shift_facts`): `(to_int (abs (- 2.5)))` is `2`;
- an `abs` of a constant counts by its value in the normal form of an
  argument (`_real_argument_key`), so `(+ (+ 2.0 (- 3.25)) (abs (- 0.25)))`
  is related to `(- 1.0)` by an argument helper, which makes the same
  replacement in its own goal before its tactic (stated folded, or written
  out in a certificate with arrays);
- the constant indices of reads are related as arguments are
  (`_real_argument_pairs`): after the replacement a read at an `abs` is a
  read at a numeral expression, and `grind` did not identify `(select a (+
  (* 2.0 0.5) (+ (- 0.5) (- 0.75))))` with the read at `(- 0.25)` among three
  more numeral expressions in the arguments around it (with or without an
  `abs` in the input).

Each fact is a `have` the kernel checks and each replacement is by an
equation proved in the step; the definitions of the terms are unchanged.
Measured with `random_abs_value_instance` (`test_proof_to_lean_uflra.py`):
of the 151 unsatisfiable seeds in 1-500, 70 failed in Lean on the clause
log; with floors 69 of 132 (seeds 1-400); with arrays 53 of 116 (1-400);
all 399 verify now, and the 150 legacy runs (seeds 1-250, plain and with
floors) verify as before. Still failing: an `abs` over the floor of a
constant, `(g (abs (- (to_real (to_int 2.5)) 4.5)))`, which gets no value
(the floor's is stated after the replacements). Tests:
`TestAbsValueValidation` and `TestAbsValueLeanIntegration` (21 documented
inputs, 17 of them rejected before, and 9 random seeds, 8 of them rejected
before, on both cores; Lean rejects the certificates without the values,
with the values but without the replacements, without the helpers'
replacements, and without the steps'). The facts that relate the floors of
two terms differing by an integer are stated over the values too; no input
found needs that in Lean (the argument helpers relate each floored term to
the rewriter's normal form), so only their text is tested.

### Integer numerals in Real terms (2026-10-30)

Without a `set-logic`, or under `ALL`, Z3 reads an integer numeral where a
Real is expected as an Int term under `to_real`, around the largest Int
subterm: `(* 2 x)` over a Real `x` is `(* (to_real 2) x)`, `(/ 1 3)` is
`(/ (to_real 1) (to_real 3))`, and `(- 5 1)` is `(to_real (- 5 1))`. The
exporter rejected every such input ("unsupported arithmetic operator:
to_real"), even `(assert (> x 1))`, although QF_LRA reads the same text
with Real numerals. The assertion snapshot (`_parse_snapshot`, shared by the
exporter's two cores and the reconstructor's binding to the input) now
replaces `(to_real t)` of a term built from numerals, sums, differences,
products, and negations by the same term over Real numerals, which is what
QF_LRA reads (SMT-LIB defines `to_real` as the injection of the integers
into the reals); the z3 executable folds the same coercions before logging.
An explicit `(to_real (+ 2 1))` is read the same way under any logic.
`to_real` of a variable, an application, `div`/`mod`/`abs`, or an Int `ite`
(`(ite p 1 2)` in a Real position is `(to_real (ite p 1 2))`, which the
clause log keeps over an Int `ite`) is still rejected. Tests:
`test_integer_numerals_coerced_to_real_read_as_under_qf_lra` (the snapshot
equals Z3's QF_LRA/QF_UFLRA reading), `test_coerced_numerals_are_bound_to_the_input_by_value`,
and three inputs through Lean on both cores
(`test_integer_numerals_in_real_terms_verify`,
`..._through_the_legacy_core`).

### Int cut lemmas proved by one split (2026-10-30)

A `cut`, and an Int `farkas` or `bound` without coefficients, names the
bounds it rests on but not the cut's derivation, so `omega` and `grind`
redid the search: QF_LIA `cut_lemmas/20-vars/cut_lemma_02_002` (188 such
lemmas over twenty variables) exhausted Lean's memory, single lemmas taking
over a minute or six gigabytes. Every Gomory cut is a split cut, so
`_split_combination` now proves such a lemma by one case split: z3, as an
untrusted oracle (`_split_certificate`), solves for an integer form `s`, an
integer `k`, and two sets of Farkas multipliers such that each side of
`k < s` or `s <= k` refutes the lemma's bounds rationally (a mixed integer
problem, the coefficients of `s` within [-1, 1] first, within
`_SPLIT_BOUNDED_RLIMIT`, then unbounded, within `_SPLIT_RLIMIT`); Python checks the combinations exactly, and Lean
checks `Int.lt_or_le` and each side as in `_farkas_combination` below. The
attempt comes first under `first`; a lemma without a certificate keeps the
generalized and unfolded proofs. All 188 lattice lemmas of
`cut_lemma_02_002` get a split within [-1, 1] (4 s of z3 in all). Its 25
Farkas lemmas of 20 and 21 bounds with coefficients below 10000 were as
costly through `omega`; a Farkas lemma of at least 16 bounds now gets its
combination when a bound spans 8 atoms or more (`_FARKAS_COMBINATION_ATOMS`;
the wide division seed's bounds span at most four). With serial elaboration
from 5 MB (`_SERIAL_ELABORATION_CHARS`, was 8 MB), the input verifies in
about 3 minutes at a 6.7 GB peak (`test_cut_lemmas_over_twenty_variables_verify`).
The splits also replace `grind`'s cutsat search on 126 of the 129 lattice
lemmas of the wide division seed, whose peak drops from 7.7 GB to 3.7 GB.
`test_lattice_lemmas_are_proved_by_their_split_alone` checks the splits of
the documented inputs (both cores) and pinned instances with no fallback.
Still open: the cut of `lia_gomory` has no split over its listed bounds (a
side needs the gcd rounding of a bound), so it keeps `grind`; each split
costs Lean about 26 MB, mostly the two `omega` identities over dense forms.

2026-12-04: a lattice lemma no single split is found for gets a tree of
splits (`_split_tree`). Since upstream made `sat.branching.stale_lowest` the
default, z3 refutes `cut_lemma_03_012` with 379 th-lemmas, one a cut of 26
bounds over twenty atoms with no split up to an rlimit of 500 million;
`omega` ran Lean past 12 GB on it. The tree is branch and bound over the
lemma's atoms, z3 deciding each node over the rationals (a fresh solver per
check, `_SPLIT_TREE_RLIMIT` each): a node without a rational solution is a
leaf refuted by a combination Python checks, any other splits on the
fractional atom whose two sides close most. Lean checks it as the single
split: the leaves' identities first, then nested `(Int.lt_or_le k atom).elim`
with a combination at each leaf. That cut takes 26 leaves (7.1 s at 1.18 GB
alone, where it was killed at 12.8 GB), and the file verifies in 52.5 s at
2.75 GB (5.09 MB). Past `_SPLIT_TREE_LEAVES` (64) leaves, which bounds the
depth too, the lemma keeps the fallbacks. The cut of `lia_gomory` now gets a
tree of three leaves; no other file of the sample changes.

Lean's cost grows faster than the tree, and an exhausted heartbeat budget is
not an error `first` catches, so a tree too large for the lemma's 1,000,000
heartbeats would fail it before the fallbacks run. Trees of other sizes for
the same cut (other branching rules) checked within 300,000 heartbeats with
39 leaves (315 kB) but not 200,000, within 450,000 with 51 (408 kB), and
within 1,000,000 but not 600,000 with 63 (512 kB). So the tree is also given
up past `_SPLIT_TREE_CHARS` (300,000) characters of lines. Its z3 work has
one budget (`_SPLIT_TREE_BUDGET`, 20 million, shared through the context's
resource count; the cut's tree spends 6.5 million), and z3 over the integers
looks for a point of the bounds first (`_integer_solution`): bounds with one
have no tree, and on dense random bounds over twenty atoms the search spent
48 to 70 s before giving up, where z3 finds such a point within 0.3 s.

### The verified checker divides an integer atom by the gcd of its coefficients (2026-12-17)

Breadth of the verified route (`lean/Z3Checker`, `z3check`): the `cut`
lemmas of the clause log. Over the integers `3x - 3y <= 2` is `x - y <= 0`,
`4x > 5` is `x >= 2`, and `2x + 6y = 5` is false. Z3 relies on it in two
places: a lemma `(cut 1 (<= 1 (+ (* 3 x) (* (- 3) y))) 1 (<= (+ (* 3 x)
(* (- 3) y)) 2))` whose premises contradict each other only after the
rounding, and the atoms themselves, which it divides before it logs an
input clause (`(> (* 4 x) 5)` is logged as `(not (<= x 1))`). The checker's
keys divided a linear form by the gcd of its coefficients and its constant
only, so the atoms of each pair were unrelated: every `log cut` unit test
of the Lean Proof Checker was rejected ("cut lemma not justified"), and a divided
input clause was not implied by its assertion. Now `normLe`, and `normLt`
on an integer-valued form, divide by the gcd `g` of the coefficients alone
and round the constant up (`Lin.tighten`: `g * s + c <= 0` is
`s + ceil(c / g) <= 0`), and `normEq` of an integer-valued form whose `g`
does not divide the constant is the constant false (`Lin.noIntRoot`). A
form with a Real variable or a Real-valued application keeps its key. The
divided coefficients are multiplied back and the rounded constant is
checked against the bounds `g * (q - 1) < c <= g * q`, so the proof needs
nothing about gcd or division: `tighten_le` and `noIntRoot_ne` in
`Proof/Lin.lean` are for a valuation whose even variables are integers
(`IVal`), which `normLe_eval` and `normEq_eval` now take as `normLt_eval`
did. `check_sound` and `check_unsat` keep their statements and axioms. No
step kind was added and the normalizer does not treat `cut` specially: with
equal keys the lemma of two complementary atoms is a tautology step, a
wider one a Farkas step with coefficients 1. `lean/checker/refcheck.py` has
the same keys; `z3cert.py` now writes an input clause that is true by its
keys alone (`2x != 2y + 1`, a pair of a `distinct`) as a tautology step,
since no assertion implies the constant true. Not reached: a cut that
rounds a sum of several premises (`x + y = 3`, `x - y = 2` give `2x = 5`),
which no key of the clause carries; it needs a step of its own. The same
rounding of a sum is behind the one class of inputs the change loses: a
lemma that concludes an equality without an integer root (`euf`,
`implied-eq`: `3y = 12x` and `3 = 3y` give `3 = 12x`, refuted later against
`x = 2`). Its conclusion was an ordinary atom and the lemma a split step;
now the conclusion is the constant false and what is left, that `y = 4x`
and `y = 1` have no integer solution, has only a rational refutation of the
kind the checker has no step for. The route rejects such an input (it does
not accept anything wrongly). Measured by the review on 5,800 random
unsatisfiable inputs over these atoms: 530 certified before, 5,010 now, 3
of the 530 lost this way; none of 30 sample files that certified before is
lost. The Lean Proof Checker test `log-euf/equality-without-integer-root` shows the
class in each round (verified route: one of its two `euf` steps). Lean Proof Checker round
170: `log cut` on the verified route goes from FAIL to PARTIAL (classes
`Int, binary` and `Int, ternary` ACCEPT, 4 of 5 unit tests; `Int, wide`,
the sum, FAIL); nothing else changes, no mutant is accepted. Of seven small
QF_LIA files of the SMT-LIB sample, tightrhombus-283-245-1 now certifies
(steps f 27, a 4, r 10; before 3 lemmas unjustified), five certified
before and do now, cut_lemma_03_012 keeps 2 cuts over sums. Cost: one more
pass over the coefficients of every atom; z3check's check on QF_IDL parity
10.700.graph (230,000 atom keys) 335 -> 365 ms. Tests:
`test_proof_to_lean_checker_cut.py` (whole inputs with and without a cut
lemma, the sample file, certificates changed into certificates of
satisfiable problems, refcheck's keys against their atoms on a box of
points), four tests of `log-cut` in `test_proof_to_lean_proof_checker.py`.

### The normalizer splits on an atom where a lemma rounds a sum of its premises (2026-12-17)

Breadth of the verified route, the follow-up of the note above, with no
change to the checker or its proof. `x + y = 3` and `x - y = 2` have the
rational solution x = 5/2, y = 1/2 and no integer one; each premise alone
has integer points, so the divided keys say nothing and no Farkas sum of
the premises is a contradiction. Z3 logs such lemmas as `cut` (its hint has
coefficients 1 only and names no sum) and as `euf` or `implied-eq` lemmas
that conclude an equality without an integer root; the normalizer left
them unjustified. Now `Normalizer.rounded` (`lean/checker/z3cert.py`), tried
after the rational attempts and not for `tseitin` hints, refutes the
premises over the integers by a tree (`split_tree`). A node is a Farkas sum
(an `f` step) or an atom `d.x <= k` with a subtree for the premises and the
atom and one for the premises and its complement, joined by a unit
propagation (an `r` step). The atom is a node of the graph that no
assertion need mention, and the rounding happens where it is proved: the
key of the complement is `d.x >= k + 1`. The atom is found in three ways.
First, a sum to round: the equalities of the premises, with the bounds that
hold with equality in every rational solution (`implicit_equalities`, one
LP per round: `2 < x + y < 4` is `x + y = 3` after the keys' rounding), are
reduced by integer elimination with the multipliers kept (`rounded_sum`),
which ends in a row `g * (d.x) + c = 0` with `g` not dividing `c` exactly
when they have no common integer root; `k` is the integer below `-c / g`
and both subtrees are Farkas sums. The elimination is exact, so it answers
at once on a lemma it cannot help, where the prototype's mixed integer
query to z3 ran to its 20 s limit. Second (added after the review, which
found the case in a sample file), a bound that those equalities round:
`x = 4y` has integer roots and `1 <= x + 4z <= 3` is not tight, yet no
integer root has `x + 4z = 3`. The same elimination on the equalities and
one bound taken as an equality gives the atom, here `y + z <= 0`; the bound
refutes one side of it by a Farkas sum, and on the other side the atom is
the bound moved to the next integer point. Failing both, branch and bound:
`x <= k` for the first variable with a fractional value in a rational
solution of the premises. A Gomory cut is refuted this way. The rational
solution is asked of a solver in a z3 context of its own, so a lemma's tree
does not depend on what the process did with z3 before. The search stops at
256 atoms for a lemma, 32 on a branch (rational solutions without end where
only a sum of bounds is rounded: 0.2 s), or at a rational solution that is
an integer one (the lemma does not hold: mutants); the lemma is then an `x`
step as before and the route rejects the input. A run that has an `x` step
already stops searching once 256 atoms went into lemmas it did not refute,
so an input that stays rejected pays for a bounded number of failed
searches. Lean Proof Checker round 171, verified route: `log cut` PARTIAL -> ACCEPT
(class `Int, wide`, and the new class `Int, wide, with applications`),
`log euf / equalities` on `equality-without-integer-root` PARTIAL ->
ACCEPT; no other unit test changes, no mutant is accepted, and the verified
route's time over the Lean Proof Checker's unit steps and mutants is unchanged (1.4 s).
QF_LIA cut_lemma_03_012 now certifies: its two Gomory cuts (26 bounds over
15 variables each) take 3 and 45 atoms, 50 Farkas leaves together, at most
15 atoms deep; normalizer 3.4 -> 7.7 s, certificate 120 -> 142 kB, z3check
0.02 s. So does QF_LIA ring_2exp4_5vars_3ite_unsat (arithmetic modulo 16):
its 16 cut lemmas, 3 bounds and 3 to 5 equalities each, round a bound
through the equalities and take one to three atoms; normalizer 0.5 s,
certificate 9 -> 15 kB, 121 steps. Inputs that certified before have the
same certificates: the search runs only where an `x` step was written.
Tests: `test_proof_to_lean_checker_rounded_sum.py` (36 whole inputs, the
benchmark, certificates changed into certificates of satisfiable problems,
`rounded_sum` against Z3 on 300 random systems, the limits, a rejected run
of 20 lemmas), five Lean Proof Checker tests (`log-cut/sum-of-equalities`,
`sum-of-strict-bounds`, `even-term-equals-odd-application`,
`equality-and-loose-bounds`, `log-euf/equality-without-integer-root`).

### Dependency extraction indexes commands without retaining discarded literals (2026-12-28)

The native trim reader validates the log while indexing command spans and
dependency IDs. It parses retained clauses and the definitions they reference
to emit the same ordered core. The compiled checker still checks every retained
step; dependency annotations only select steps.

### The normalizer scans bare log tokens in native code (2026-12-28)

The compiled route's normalizer matches each bare token with a compiled
regular expression instead of stepping over its characters in Python.
Whitespace, comments, quoted symbols, and command nesting are unchanged,
as are the certificate format and the verified checker.

### The verified route checks equality of one- and two-bit vectors (2026-12-28)

The normalizer represents each bit of a one- or two-bit vector constant
by an independent Boolean variable, reads `((_ bit2bool i) x)` as that
bit, and lowers vector equality to the conjunction of the corresponding
Boolean equivalences. The existing checker verifies the resulting Boolean
tautologies and unit propagation. For `bit2eq`, the normalizer proves the
lowered clause without using the hint's literals as premises. A native
two-bit clause checks in isolation; a satisfiable single-bit mutant is
rejected. Wider vectors and bit-vector function signatures remain unsupported.

### The normalizer watches restricted RUP antecedents (2026-12-27)

After an initial pass over the logged dependency pool, `z3cert.py` visits a
clause only when one of its two watched literals becomes false. Replacement
search resumes after the last inspected literal, so propagation does not
rescan the whole pool or start over on wide clauses. Conflict dependencies
are still emitted in propagation order and replayed by the unchanged
verified checker.

### The verified route recovers reads of stores simplified before logging (2026-12-27)

For `log assume`, `z3cert.py` can now recover a read-over-write rewrite from
the source assertion even when the log contains no array lemma. For indices
that are equal or provably distinct without premises, it emits an existing
`w` step and uses checked congruence and linear reasoning to recover the
logged clause. The original assertions and the Lean checker are unchanged.

### The verified route reads an application the log spells another way as the input's (2026-12-27)

Coverage of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py`, the
certificate format or a limit, and nothing asserted. Z3 rewrites the terms of
the input before its sat.smt core sees them (`(f (+ y 1))` is `(f (+ 1 y))` in
the log, `(- x y)` is `(+ x (* (- 1) y))`). For the checker a linear term is
its linear form, but an application is a node, a term of its own for each
spelling of its arguments: the log's clause had another key than the
assertion, no search related the two applications, and the clause stayed an
obligation (`input clause not structurally implied`). Ten QF_UFLIA files of
the SMT-LIB sample (wisas `xs_*`, mathsat/Wisa `xs-*`) stopped at one such
obligation and at nothing else; the scripts route accepts these steps.

Now (1) an application of the log is read as the first application of the
same function whose arguments have the same linear forms, constants included,
over the applications inside them read the same way; a formula argument by
its key (`Normalizer.representative`, as `quotient_argument` reads the
argument of a quotient). The input's nodes come first, so the log's clause is
over the input's application and is the assertion by its key. (2) The
assertions are read as they are spelled (`from_z3` is untouched: the reading
of the input is what a certificate's `A` lines state), so an input that
spells one application in two ways in two assertions has two nodes, and the
log's clause over the first does not follow by keys from the assertion over
the second. Where such a clause would become an obligation
(`Normalizer.respelled_assumption`), a `c` step gives the equality of the
two, with no premise when the arguments have one linear form; for arguments
that have one form only over applications spelled two ways, the equality of
the arguments is a linear step from those applications' equalities. With
these clauses the case search with linear lemmas that `run` already had
(unchanged limits) derives the clause from the assertion; what a candidate
assertion that does not give the clause emitted is taken back. Every step is
checked by `z3check` over the nodes it names: a wrong reading is a failed
step or an obligation, not an accepted certificate.

Measured 2026-12-27 (`state/iter-188/impl/sweep.py`, one process a file):
the ten `xs` files certify, with the same steps and one `a` step in place of
the obligation (xs-11-18-3-3-4-1: 2,484 steps checked, certificate 229,946 ->
229,878 B, normalizer 0.30 -> 0.13 s since the searches that failed are not
run). Over the 182 sample files with a saved trimmed log: certified 125 ->
135, none lost, 172 certificates of the same size, normalizer 95.6 -> 94.7 s
in total. Not covered: Bool arguments in another order (`(k (or p q))`
against `(k (or q p))`), arguments that differ by an `ite` with a flipped
condition (QF_UFLIA hard5/16/17/20), stores that Z3 rebuilds.

The reading by itself loses inputs (found in review; the sample has none, so
"none lost" above held only there). Z3 keeps some spellings apart: a sum of
variables in another order, `(f (+ x y))` and `(f (+ y x))`, and `(mod x 3)`
against `(+ x (* (- 3) (div x 3)))`. Its log has both applications and
relates them by lemmas of its own (`comm` and `cc` hints, the definition of
`mod`), from which the normalizer wrote `c` steps before. With both read as
one node the lemma is `(= A A)`, and a later congruence, array or
input-clause step over the input's other spelling is not justified: `(= x w)
(>= z (+ 1 (h x (f (+ x y))))) (<= z (h w (f (+ y x))))` certified with 8
steps and then ended with `euf lemma not justified`. On random inputs over
such spellings 22 of 594 that certified were lost (10 of 957 over all
spellings). If neither run with respelling is justified and either used it,
`z3cert.certificate` retries with both the log reading and
`respelled_assumption` disabled. Each mode can retry without
`unit_resolved_assumption`, so there are at most four runs. The first
justified result is taken. The initial review fix recovered the lost random
inputs with unchanged gains (765 and 1,914), and on the 182 sample files the
125 shared successes had byte-identical certificates. The fallback does not
combine respelling for one application with Z3's own lemma for another.

`respelled_assumption` gives its search the equalities of the applications
under the conjuncts that the search assumes (`assertion_parts`), not of the
whole candidate assertion: with two conjunctions of 1,600 conjuncts each,
spelled two ways, 26.5 -> 17.5 s (the base, which leaves 3,200 obligations,
9.8 s; what remains quadratic is the table copy of each failed search before
it, as on the base).

Tests: `lean/python/test_proof_to_lean_checker_respelled_arguments.py`
(inputs whose log respells an application, inputs that spell one application
in two ways, three `xs` files, satisfiable inputs with the log of an
unsatisfiable sibling, the input read as spelled; seven inputs whose
spellings the log keeps apart, which runs `certificate` makes, the clauses
given to the search of a wide conjunction), three Lean Proof Checker tests of `log
assume` (`respelled-argument`, `argument-spelled-two-ways`,
`respelled-real-argument`).

2026-12-27: The verified route now reconnects logged assumptions over
`k(ite p r q)` to input assertions over `k(ite (not p) q r)`. The guard-swap
spelling keeps the original branch nodes, and the proved congruence check
compares full values, not just truth keys. The scripts route is unchanged.

2026-12-28: An `ite` branch may also lose one double negation when the
underlying node is a formula with zero numeric component. The checker
proves that this preserves the full branch value and checks both negation
references are backward.

### The normalizer reads a lemma of difference logic off a negative cycle (2026-12-27)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format, and no limit touched. Since 2026-12-21 `farkas` answers
a query of equalities and at most one bound by elimination; a query with two
bounds or more was still an LP in a z3 solver of its own, about 0.5 ms
whatever its size. A lemma of difference logic is such a query and no
linear program: each premise is `x - y + c <= 0` (or `< 0`, `= 0`; one
variable in place of two), an edge of a graph over the variables, and the
premises have no solution exactly when a cycle has negative weight (zero,
with a strict bound on it). The multipliers are 1 on the bounds of the cycle.

Now `farkas` answers a query whose premises are all of that form (true
constants passed over) by `negative_cycle`, and every other query goes to
the LP as before (also one with a disequality among the premises). The
equalities are eliminated from each bound by `Equalities`, which keeps a
difference bound one; a bound left with no variable is a contradiction by
itself or holds. The other bounds are edges over the variables and one node
for zero, with weights that are pairs (the constant, minus one for a strict
bound). Nodes with no edge in or out are left out until none is left;
nodes with one edge in and one out are passed through, so that a lemma,
which is one cycle, is summed directly; over what is left Bellman-Ford
lowers distances from the nodes the last round lowered, and stops at the
first cycle among the links that last lowered a node. That cycle is looked
for once the rounds since the last look have passed as many links as there
are nodes left (those not passed through), and after every round from the
round with that number on: a distance lowered in such a round means the
cycle is there, which is why the search ends on a negative cycle whose
rounds pass one link each. A look walks the nodes left only, so the looks
cost no more than the rounds between them.
The step emitted and its check by `z3check` are unchanged: a wrong cycle
would be a failed step, not an accepted one.

Measured 2026-12-27 on the saved trimmed logs, base 60f2c79a5 against the
change, in process (`state/iter-187/impl/bench.py`): QF_IDL
DTP_k2_n35_c245_s9 normalizer 3.75 -> 0.95 s, solver checks 5,064 -> 0;
planning/plan-21.cvc 2.82 -> 1.55 s, 1,421 -> 2; the certificates are the
same bytes and are accepted. Over the 182 sample files with a saved log
(one process a file): 125 certified before and after, none lost, solver
checks 20,657 -> 10,118, 41 files with fewer and one with more
(QF_LRA mode_cntrl.base 622 -> 787, 1.11 -> 1.44 s: its later LPs return
other solutions once the earlier solvers are not made). One `farkas` call
on generated queries of 100 to 6,400 bounds (15 shapes: cycles with bounds
across, ladders, grids, random sparse and dense graphs, start times with a
horizon, trees of equalities) is 5 to 330 times faster than the LP it
replaces and gives the same answer (on 6,400 random sparse bounds the LP did
not end in 120 s; the search took 0.008 s). Two shapes are quadratic for
the search as for the LP, both with every node on several cycles: two long
cycles joined at every node (0.35 s against 1.9 s at 6,400 bounds), and a
chain with a bound from every node back to the first (0.70 s against 1.4 s
at 6,398 bounds).

Tests: `lean/python/test_proof_to_lean_checker_difference_lemma_cost.py`
(solver checks on generated cells over Int and Real and on the two
benchmarks; `farkas` on 20 hand-written queries; 600 random queries against
Z3; executed lines at 100 against 800 bounds on eight shapes, four of them
with crossing cycles, each failing with one device of the search removed;
and 3,781 bounds passed through between 200 nodes that need 200 rounds are
paid once, which fails when a look for the cycle walks every node).

### The verified route derives Z3's congruence of two equality atoms (2026-12-23)

Coverage of the verified route, in the normalizer only (`lean/checker/z3cert.py`):
no change to the checker, its proof, `refcheck.py`, the certificate format or a
limit, and nothing asserted. To Z3's congruence closure an equality atom is an
application of `=`; a congruence of two atoms that a refutation used ten times
is stated as a clause (dynamic Ackermannization, `euf_ackerman.cpp`): `(not (=
a b))` or `(= (= c a) (= c b))` with the hint `(euf (= a b) (not I) (cc I))`,
`I` the conclusion, used afterwards through the gate clauses of `I`. The
normalizer's congruence step is about uninterpreted functions and the
conclusion is no atom of a linear lemma, so the step ended as `euf lemma not
justified`: 13 files of the sample (8 QF_UF qg5, 4 QF_AUFLIA swap, 1 QF_AX
swap) rejected for 2 to 11 such steps each. `Normalizer.equality_atoms` now
derives the lemma with the steps the checker has: for the other literals `P`
and the atoms `E`, `F`, the linear lemmas `P or (not E) or F` and `P or E or
(not F)` (transitivity with one disequality, `s` steps), the tautologies `I or
E or F` and `I or (not E) or (not F)` (`t` steps, by the key of the
equivalence), and two unit propagations, the first for the case that `E` is
false. Six steps a lemma, no search, tried after the linear lemma and the
tautology and only for a clause with a literal of that shape, so an `euf`
lemma that is not justified costs what it did. The derivation reads one clause
and believes no hint, so a clause that is no congruence stays a failed step.
Z3 logs the lemma without a premise that is true at level 0
(`sat::solver::mk_clause_core` drops the false literal unless it runs in trim
mode; the hint keeps it; 3 of 207 such lemmas in the untrimmed logs of 33
sample files): for those the clause the hint lists is derived the same way,
last, after everything else failed, and the logged clause follows from it by
unit propagation (found in review; without it the Lean Proof Checker's cut-outs of
such steps stayed `euf lemma not justified`). On the trimmed logs saved by the
last sweep of the sample (182
files with a log, same limits): 112 -> 125 certified, the 13 files, none lost;
134 certificates are the same bytes, the normalizer takes 103.9 s before and
101.4 s after over all files, and no `euf lemma not justified` is left on
them. Not read: atoms over formulas (an equivalence of two equivalences; one
in the untrimmed log of gensys_brn023, none in a trimmed log) and an
equivalence with a negated side. Tests:
`test_proof_to_lean_checker_equality_atoms.py` (10 lemmas in the shapes of the
sample logs with either atom true, each assertion left out, 8 clauses that are
no congruence with and without the `cc` term, every such lemma of Z3's log of
two small inputs with its mutant, two sample files, the lemma read from its
clause alone, the lemma logged without a premise by hand and by Z3), three
Lean Proof Checker tests under `log-euf-cc`.

### The verified route reads array extensionality (2026-12-23)

Coverage of the verified route, in the normalizer only (`lean/checker/z3cert.py`):
no change to the checker, its proof, `refcheck.py` or a limit. Z3 decides that
two arrays are equal by naming an index where they would differ, `((_ array-ext
0) a b)`, and logs `a = b` or `(select a k) != (select b k)` with the hint
`array`; the normalizer stopped at the term (`unsupported log operator: _
array-ext 0`, or `unsupported operator: Ext` where an input states it), so no
refutation that proves two arrays equal was looked at: all 25 QF_AX files of
the sample and 3 QF_AUFLIA files. Now the term is the application of a
function of the array sort and the place (builtin, as `select` and `store`),
and for two array terms of the input the graph makes the instance `(or (= a
b) (not (= (select a k..) (select b k..))))` itself (`Graph.extensionality`),
the certificate asserts it after the input's assertions and the `arr` nodes,
and the lemma is an `a` step naming that assertion, which z3check tests as it
tests an input clause (`Normalizer.extensionality`; the hint only says which
two arrays to take). What is trusted is the reading, as for `arr SEL STO`:
that the instance holds in a model of the input, argued in the README of
`lean/Z3Checker`. Two restrictions carry that argument. Instances only, no
axiom over all arrays of a sort: `ReadOverWrite` holds at index lists of every
length, and an extensionality axiom at the sort's index tuples has no model
beside it. And terms of the input only: the clause log is not trusted and its
terms are not sort-checked, `(store A 0.5 5)` over an array from Int is a
store node, and with the instances for that node and for `(store A 0.5 6)`
asserted a log refutes any input (the test generator's prototype, which took
any two array nodes, accepted a satisfiable input with such a log;
`test_an_instance_is_over_arrays_of_the_input`). The two orders of a pair are
two index terms, and no symmetry is assumed (to Z3 they are one index). An
input that states an index itself (the Lean Proof Checker's unit tests; no SMT-LIB input)
is read with the term's documented meaning, which is the `sat.smt` core's and
not always the default solver's: it answers `sat` on `(= (select A 0) 1)`,
`(= (select B 0) 2)` and equal reads at the index of `A` and `B`, which the
route certifies `unsat` on Z3's own log (pinned, with the README saying so).
An instance that does not justify the lemma that asked for it is not asserted.
On the trimmed logs saved by the last sweep of the sample (same files, same
limits): QF_AX 0 -> 22 of 25 certified, QF_AUFLIA 17 -> 19 of 25
(storecomm_t1_np_sf_ni_00020_006, storecomm_t2_np_sf_ni_00030_007), the
normalizer at most 0.3 s on each of them. Not certified: three files with an
input clause Z3 rewrote (an obligation; their extensionality lemma is over an
array the input does not have, so it is not justified either), and six with
2 to 11 unjustified `euf` lemmas, as before. Tests:
`test_proof_to_lean_checker_extensionality.py` (11 whole inputs with each
assertion left out, 4 sample files, 9 genuine and 14 forged hand-written
lemmas, a declared function named `(_ array-ext 0)`, indices misread, the
certificates without the added assertions, the two forged logs over terms of
the log), two Lean Proof Checker tests under `log-array`.

### The normalizer finds the assertion of an input clause by marking keys upward (2026-12-23)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format, and no limit touched. For a clause that the log assumes
the normalizer writes `a ID ASSERTION LITERALS`, and the log does not say
which assertion. `find_assertion` asked every assertion that shares a
variable or an application with the clause, in input order, whether it
implies the clause (`Keys.implies`), and an assertion that does not was
walked whole, again for the next clause: a clause cost the size of every
assertion over its variables before its own. On QF_UF 2018-Goel-hwbench
sokoban.3.prop1_ab_br_max (7,643 assertions, two of them `distinct` over 209
elements, 21,736 disequalities each by their key) that was 2.65 of the
normalizer's 3.35 s: 59,422 assertions asked for 1,463 clauses, 27.2 million
keys walked. Now the search has one table over the keys under all the
assertions, key -> the conjunctions and disjunctions it is a member of (a key
is entered once, however many assertions share it), and the key of every
assertion with the first assertion that has it. The keys that imply the
clause are marked upward from the clause's own: a conjunction once one member
is marked, a disjunction once all are (the position of its first unmarked
member is kept, so a disjunction is read once a clause), the keys with the
fewest parents first, until the key of an assertion is marked. That is
`Keys.implies` asked of every assertion at once: on 10,000 random graphs
(120,000 clauses, also with nested conjunctions kept as keys of their own)
the search names an assertion exactly when one implies the clause, and one
that does. It finds what the old search found and, in 1% of the random
clauses, an assertion that shares no variable with the clause and was not
asked before (its key is a constant: `false` asserted); where several
assertions imply a clause another one may be named.
So with `false` among the assertions every assumed clause is an `a` step
that names it, and none goes on to `valid` or the case searches (on 3,000
random inputs through Z3's log, 109 certificates got shorter this way, for
example 233 -> 12 steps; none was lost or gained).
z3check checks the named assertion as before.
Before -> after, the whole route repeated on the same inputs with the same
limits (2026-12-23, each stage in a process of its own): sokoban normalizer
3.35 -> 0.73 s (`find_assertion` 2.65 -> 0.02 s; the route 5.2 -> 2.5 s), the
certificate 688,030 -> 688,032 B with the same 4,243 steps (two `a` steps
name another assertion), z3check accepts it in 0.07 s, peak 179 MB as
before; the same file reduced to the 1,391 assertions its refutation uses
3.14 -> 0.51 s. On the 183 SMT-LIB sample files whose logs the test
generator's sweep had saved the outcome of z3check is the same on each, the
steps by kind are the same, three certificates differ and only in the
assertion that an `a` step names (7 steps: sokoban 2, two QF_AUFLIA Rodin
files 2 and 3), and no file is more than 0.02 s slower (111 s of normalizer
in all, 113 s before; the sweep repeated on the committed code).
Left: an atom that is a member of n conjunctions which are themselves members
of disjunctions (`(or (and p q_i) r_i)`, the clauses `(or p r_i)`) marks all
n for each clause, where the old search walked half of the n assertions
(n = 2,000: 0.59 s, 2.61 s before); and a clause that no single assertion
implies still goes through the later searches, which walk the candidates.
Tests: `test_proof_to_lean_checker_assertion_search_cost.py` counts the
Python-level calls of the normalizer: the reduced benchmark within 8 million
(53.5 million before, 2.0 now); cells of three clauses beside a `distinct`
over 209 values instead of 16, at most 100 calls for each pair more (1,218
at 300 cells and 7,551 at 2,000 before, 21.3 now); clauses that each share
an element with every other, 6 times the calls for 4 times the clauses (10.6
before, 3.98 now). The marking is loops in one function, which a count of
calls does not see, so two tests count executed lines: n clauses with one
literal in common, and n assertions over one conjunction of n members, at
most 6 times the lines for 4 times n (14.2 and 15.0 before, 4.0 now). Two
more of the same kind pin what keeps the marking linear where it would stay
exact without it (review): the clauses with one literal in common behind an
assertion that names every other literal first, so that the common one has
the largest key (followed in the order of the keys instead of by the number
of parents: 12.0 times the lines for 4 times n, 14.1 before the change,
3.98 now), and 8 clauses of n literals that a unit simplified, each of 8
disjunctions lacking one member (a disjunction read from its first member
each time it is reached: 15.0 times; 3.97 now and before the change). With
no count: the random comparison with `Keys.implies`, and the generator's
hand-written logs (a clause implied through a disjunction of conjunctions,
under nested conjunctions, behind assertions over the same variables).

### The verified checker reads products of Int terms (2026-12-22)

Breadth of the verified route. `z3cert.py` read a product only when all its
factors but one were numerals and stopped at any other (`nonlinear product`),
so nothing of an input with `(* x y)` was checked: `log nla / Int, binary` was
the one class of the Lean Proof Checker that was `z3check FAIL`. Now a product of two or
more Int terms is a node of the graph, `prod A B..` (`Node.prod`, valued by
the product of its factors' values; `mul_node` in `z3cert.py` writes one node
for the ways Z3 writes one product), an integer term of its own in the linear
forms, and `z3check` has one step that relates it to its factors, `m ID LIT...
; T W...` (`Step.prod`, `prodOk` in `Check.lean`, mirrored by `product_ok` in
`refcheck.py`, proved in `Proof/Prod.lean`): an equality `P = 0` that is a
premise, multiplied by the term node `T`, is a literal of the clause, each
term of `P` times `T` a product node `W` whose factors are those of the two.
That is Z3's `nla` lemma for a factor with a value (the hint's polynomial
refutation is not read) and its congruence of `*` (hint `euf`). The statement
of `check_unsat` is unchanged. Products of Real terms stay outside, in the
normalizer (`unsupported product of Real terms`) and in `check`
(`productsInt`): the theorem is about rational values of the Real terms, and
`u * u = 2` has a real solution and no rational one. The normalizer goes by
the sort of the product itself (Z3's sort in the input, the declared sort in
the log), since an Int and a Real term of one form (`(ite p 1 2)`, `(ite p 1.0
2.0)`) share a node and its recorded sort; the checker goes by the linear
forms of the factors and says `refused: a product with a factor that is not
integer-valued`. Not done: the other
lemmas of the nonlinear solver (`nla` with premises, `nla-unsupported`,
`nlsat-assumed`, the `cut` lemmas over a product of two bounds), so `(= (* x
y) 7)` with both factors between 1 and 7 still ends at `cut lemma not
justified`. Tests: `test_proof_to_lean_checker_products.py` (whole inputs,
misread products, changed certificates, 20 forged lemmas), the Lean Proof Checker tests
`log-nla/prime-product`, `square-seven`, `application-factor`.

### The normalizer puts back the literals that Z3's units removed from an input clause (2026-12-22)

Coverage of the verified route, in the normalizer (`lean/checker/z3cert.py`,
not trusted) and in the Lean Proof Checker's harness: no change to the checker, its
proof, `refcheck.py` or the certificate format, and no limit touched. Z3's
sat.smt core leaves a literal out of an input clause when a unit it already
has makes the literal false, and the clause log has the clause as it was
added: `p`, then `(or (not p) q r)`, is logged as `(assume p)` and
`(assume q r)`. No single assertion implies `(or q r)`, so the normalizer had
no `a` step for it; the search over the assertions that share an atom with
the clause never reaches the unit, and the clause was left as an obligation
(`o`), which rejects the input. Now (`Normalizer.unit_resolved_assumption`,
tried when no single assertion implies the clause) the left-out literals are
put back: an `a` step for the clause with them, which one assertion implies
by its keys, and an `r` step that resolves them away against unit clauses.
A unit is a unit clause the certificate already has or a conjunct of an
assertion, assumed by an `a` step of its own (a trimmed log need not keep a
unit that only simplified a clause, and a step cut out of a log comes
without the clauses before it). The literals to put back are found by
walking the keys of a candidate assertion as the checker reads an `a` step
(a conjunction: one conjunct; a disjunction: every member), a member being a
key of the clause or the complement of a unit, the fewest of them. That
covers a clause that is
not a part of an input disjunction: `(or p (and q r))` with `(not p)` and
`(not r)` is logged as `(assume q)` and the empty clause. Z3 does not
propagate while it adds the input (with `(or p q)`, `(not p)` and then
`(or (not q) r t)` the log has the third clause whole), so units are enough.
A second defect was in `refute`, which sums asserted bounds to refute a
left-out disjunct: it took the asserted disequalities for equalities (`y != 1`
and `y != 2` "sum" to `1 = 0`) and wrote an `f` step that z3check failed;
`refute` now sums bounds and equalities only, and `farkas` gives a
disequality the multiplier 0.
Two files of the SMT-LIB sample stopped at five such clauses each and at
nothing else, and certify now (QF_UF QG-classification/qg5; the route
repeated on the same inputs with the same limits, 2026-12-22): gensys_icl1228
normalizer 0.97 -> 0.28 s, certificate 333,968 -> 334,075 B, z3check 0.03 s,
"steps checked 4320, obligations 5" -> "steps checked 4325, failed 0,
obligations 0"; gensys_icl1079 2.64 -> 1.49 s, 1,193,588 -> 1,194,276 B, 0.08
s, 10,810 steps and 5 obligations -> 10,816 steps and none. Of the 74 sample
files with a saved trimmed log, 49 certify before and after and these two
are new; 65 certificates are the same bytes, and four files that certified
have fewer steps, since a clause that the case search used to derive is now
three steps (QF_UFLIA plan-21 27,400 -> 12,064 steps, 2.76 -> 2.19 MB;
qlock-4-10-9 35,842 -> 34,417; QF_LIA RF-09 41 -> 30, RF-14 58 -> 47). On
2,800 random inputs with units and nested clauses 2,434 certify, 259 more
than before and none fewer; of the 366 still rejected, 364 have a Tseitin
lemma that Z3 logged without a literal a unit refutes (not closed here) and
5 keep an obligation (3 have both): the two looked at are clauses that Z3
also rewrote (a flipped `ite`, a repeated conjunct).
The step alone does lose inputs, which the review's fuzz found (units as
atoms with a second spelling, in conjunctions, as what is left of a clause):
9 of 8,500 random inputs that the base certified were rejected. A clause
that the step justifies is three steps, where the case searches derived it
with clauses of their own that stay in the certificate (parts of assertions,
gate clauses), and a later step that the normalizer cannot justify by itself
(eight times a Tseitin lemma of the kind above, once an input clause that Z3
also rewrote) had followed from those. So `certificate` normalizes a log
that is not justified, when the step was used on it, once more without the
step, and takes the second certificate when every step of it is justified.
The 9 certify again; on the review's four seeds and two new ones (12,000
inputs, 16,463 logs with those less some unit lines) no input that the base
certified is rejected, and none of 19,179 satisfiable weakenings is
certified. The second run is paid only by an input that is rejected either
way: the 23 rejected files of the sample take 23.0 s of normalizer with the
retry and 22.9 s without, the 74 files 44.9 against 44.8 s.
The same review reached a defect that the base has too: `drop_disjuncts`,
giving up after `refute` had emitted steps for an earlier member, took the
steps back and left their ids in the occurrence lists, where a later unit
propagation over all clauses found an id that names no clause (KeyError on a
log with unit lines removed). The ids are taken back with the steps
(`take_back`).
The Lean Proof Checker cut an input clause
out with the one assertion that implies it and had no test for the others
("no single assertion implies the input clause"): `isolate_log` now states
assertions that imply the clause together, none of which can be left out,
chosen for the logged clause so that a mutant keeps its teeth. The stated
assertions have a model: a contradiction among the assertions that has
nothing to do with the clause implies it too, and its mutant, and the
deletion can end there (`p`, `(or (not p) q r)`, `s`, `(not s)` was cut out
with `s`, `(not s)`). When what is left refutes itself the deletion starts
again from assertions that are satisfiable together, each one that the ones
kept before it leave satisfiable, in input order and then in the reverse
order; a clause for which neither order gives a set that implies it is
unsupported. `log assume`
is ACCEPT on both routes for `log-assume/or-of-and` and the new tests
`unit-resolved-disjunct` and `application-unit-resolved-disjunct`.
Tests: `test_proof_to_lean_checker_simplified_input_clauses.py` (15 inputs
with a dropped disjunct, 4 with disequalities among the facts, the two
files in the slow tier; a log without the unit's line with and without the
unit's assertion; a disjunct that only a sum of bounds refutes; `farkas`;
three inputs that are certified only by the second run; the occurrence
lists after a failed `drop_disjuncts`) and
`test_proof_to_lean_proof_checker.InputClauseCutOutTests` (six inputs with a
contradiction beside the clause: the stated assertions are satisfiable, the
step is accepted and its mutant rejected).
Not closed: a clause with two or more literals to put back is looked for in
every candidate assertion, so n such clauses over n candidates cost n squared
walks, the order of `find_assertion` before it (n units `p_i` and n clauses
`(or (not p_i) (not p_i+1) q r)`: 0.20, 0.76, 3.1, 12.0 s of normalizer at n
= 200, 400, 800, 1600, all certified; the base certifies none of them).

### The normalizer reads the input by raw handles (2026-12-22)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format, and no limit touched. Before it looks at the log the
normalizer reads the input: Z3 parses it and `from_z3` makes a node of the
graph for every subterm. It walked the terms through z3's Python wrappers:
`children()` twice a node (an `ExprRef` per child each time), the sort of
every node, and a chain of `z3.is_int_value`, `z3.is_rational_value`,
`z3.is_const` and `e.decl().kind()` (a `FuncDeclRef` each time), about 790
Python-level calls and 45 microseconds a node, where Z3's parser takes half
a microsecond. Nothing in it grew faster than the input, but on an input that
is large beside its refutation it was the time of the whole route. Now a
node is read from its handle by z3's C functions (`z3.z3core`), with no
wrapper made for it: its id, whether it is an application, its arguments and
their ids once (kept on the stack until they are read), the kind of its
declaration once; its sort only where the operator does not give it (a
connective, a comparison, an equality is a formula); the name and the sorts
of a declared function once per declaration. 52 to 53 calls a node on the
benchmark's family. A sort is still read by its kind and part by part
(`sort_name`), a declaration by its name and signature, a numeral by its
value (`Z3_get_numeral_string`, as the wrappers did), and nothing by how z3
prints it. A numeral is told by its declaration kind (`Z3_OP_ANUM`): the
ast kind `Z3_NUMERAL_AST` also covers `pi`, which stays refused as an
operator. The graph is the one read before, node for node (nodes, their
order, sorts, function numbers, the sorts noted): compared on 40,000 inputs
(39,000 random ones over every operator read and refused, the test data, the
z3test regressions and the SMT-LIB sample files under 3 MB); the refusals are
the same but one: a quantifier, a lambda or a bound variable is refused as
`unsupported term` and named (`unsupported term: a quantifier`) where it is
met, where the wrappers raised their own `Z3 application expected` or the
walk went on into the body and refused something there (a quantifier over
bit-vectors was `unsupported sort: BitVec(4)`).
Normalizer before -> after, the whole route repeated on the same inputs with
the same limits (2026-12-22; the certificate is the same bytes on each and
z3check accepts it): QF_IDL parity/10.700.graph (6.5 MB, 315,168 nodes, a
trimmed log of 57 clauses) 16.4 -> 3.7 s (the reading 14.1 -> 1.5 s; the
route 26.3 -> 12.4 s), parity/13.400.graph 5.2 -> 1.2 s (4.5 -> 0.5 s),
mathsat PO4-10-PO4 14.1 -> 10.4 s, 20210312-Bouvier vlsat3_c27 2.2 -> 1.4 s;
QF_LIA SMPT BART-PT-040/RC-14 1.6 -> 0.4 s; QF_UF sokoban.3.prop1_ab_br_max
3.9 -> 3.3 s. The peak does not move (10.700.graph 891 -> 893 MB): it is
the graph and the log's clauses, not the wrappers. Left on 10.700.graph: Z3's
solve with the clause log, 6.6 s, now the longest stage; in the normalizer
the reading 1.5 s, `Normalizer.__init__` 0.8 s, the steps 0.7 s.
Tests: `test_proof_to_lean_checker_input_reading_cost.py` counts the
Python-level calls of the normalizer for a whole certificate, a number that
does not depend on the machine, and allows 250 for each node of the graph
(811 to 826 before, 71 to 92 now): on parity/24.100.graph (the smallest file
of the benchmark's family, in `data/`), on three generated shapes of 200
cells that the refutation does not use (a wide conjunction of clauses over
difference atoms; linear terms; applications, elements of a sort and
arrays), and in the slow tier on the first shape at 100,012 nodes, each
with the nodes of the input counted by kind and z3check on the certificate;
and, with no count, the graph of an input over every operator read against
the nodes the wrappers made, numerals made through the API by their value,
19 refusals, and a term shared by assertions read once.

### The normalizer eliminates over equalities instead of asking a solver (2026-12-21)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format, and no limit touched. `farkas` found the multipliers of
every linear step by an LP in a z3 solver of its own: SMT-LIB text, a
solver, a check, the model read back, about 0.5 ms whatever the size. Most
queries are no linear program. An `euf` lemma is split on its one
disequality `t != 0` into `t < 0` and `t > 0` (an `s` step), each side a
query whose premises are equalities and that one bound; so is every equality
of two arguments of a congruence that no premise states, and every
disequality of a full assignment in a case search with theory conflicts.
With at most one bound there is nothing to optimize: the equalities
contradict one another, or the bound's form is a sum of them and a constant
on the wrong side, or there are no multipliers. Now `farkas` answers such a
query (equalities, true constants, at most one `le` or `lt`) by exact
elimination (`Equalities`), and every other query goes to the LP as before.
Each equality that the earlier ones do not imply becomes a row
`v + others + constant = 0` over its smallest variable; a row is reduced by
the later rows only where it is used and is kept reduced then, and what
each row is a sum of is recorded once and the multipliers of the premises
are read off that at the end, so a chain x0 = x1 = ... = xn costs about its
length in any order (32,000 equalities: 0.1 s; the LP took 0.9 s and 2.2 GB
for 8,000). Numbers are integers until a coefficient other than 1 or -1 is
divided by, Fractions then. The answer is the LP's (multipliers exist or
not: 45,000 random systems against the base's `farkas`); the multipliers are
those over the first equalities that suffice, where the LP returned any
solution, so both sides of a split use the same premises and a trimmed
lemma can be shorter, and a case search can learn another lemma from a
theory conflict. z3check checks every multiplier as before.
Normalizer before -> after, the whole route repeated on the same inputs
with the same limits (2026-12-21; z3check's verdict is the same on each):
QF_UF qg5 gensys_brn805 15.3 -> 4.1 s (21,604 solver queries -> 0; 47,120
steps, certified), gensys_brn420 21.1 -> 4.3 s (32,214 -> 0; rejected as
before for 11 lemmas of another kind), gensys_icl565 7.2 -> 3.2 s, qg7
iso_brn043 3.15 -> 0.51 s (5,188 -> 0), gensys_icl1228 6.1 -> 1.1 s (12,424
-> 5; its 5 obligations as before), gensys_icl1079 10.2 -> 2.8 s; QF_IDL
vlsat3_c27 4.8 -> 2.2 s, plan-21 4.7 -> 3.3 s (3,369 -> 1,421: the rest are
LPs over several bounds), qlock-4-10-9 6.2 -> 5.1 s; on saved logs QF_UFLIA
mathsat hard20 5.5 -> 0.8 s, hard17 4.2 -> 0.9 s, medium12 1.5 -> 0.1 s. Of
the 90 sample files with a saved trimmed log 12 are refused as before (a
sort or an operator the route does not read); on 76 of the other 78 the
verdict of z3check and the number of steps of each kind are the same (52
certificates byte for byte), and the two others are QF_LRA files whose case
searches learn another lemma: mode_cntrl.base (three steps fewer, accepted
with its one obligation as before) and uart-18.base (rejected as before, 17
obligations for 18, 55.3 -> 38.5 s). Left on gensys_brn805: `propagate`
over a pool, 2.5 of the 4.0 s, and Z3's trimming, 14.7 s, now the longest
stage of the route.
Tests: `test_proof_to_lean_checker_equality_lemma_cost.py` counts the checks
the normalizer asks of z3 solvers, a number that does not depend on the
machine: at most 30 for 120 generated cells of one `euf` lemma each (240
before, none now), at most 250 on QF_UF qg7/iso_brn043 (5,188, none), at
most 1,000 on qg5/gensys_icl1228 with no more obligations (12,424, 5); and
`farkas` against Z3 on 400 random systems of equalities with at most one
bound, the queries that take the elimination and the ones that do not, a
chain of 4,000 equalities in four orders at no more than 12 times the lines
of one of 500 (8.0), and the multipliers of a redundant system.

### The normalizer's case search takes its decision from a heap (2026-12-19)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format, and no limit touched. An input clause that Z3
simplified, and a tseitin lemma that is not a gate clause, the normalizer
derives by a case search (`by_cases`, then `cdcl`): CDCL over the gate
clauses of an assertion's subformulas. The search decides the unassigned
variable of the largest activity, and it found that variable by a pass over
every variable of the search, so d decisions among v variables cost d * v
whatever was learned. A search that reaches a full assignment decides the
most: one that fails, and one with Farkas lemmas as theory conflicts. Now
the unassigned variables are in a heap ordered by activity, the smaller
variable first on a tie (`heap`, `queued`, `decision`, `backjump` in
`cdcl`). An activity changes only while its variable is assigned, so an
entry is written where a backjump unassigns a variable, and only if the
variable's entry in the heap is not the current one; a decision pops
entries until one is current and its variable unassigned. An entry that is
not current any more stays in the heap until it is popped, and a search
leaves some at every conflict, so a backjump rebuilds the heap from the
current entries once it has passed four times the variables: the heap is
bounded by the variables of a search, not by its conflicts (7 pigeons in 6
holes, 42 variables, 712 conflicts: at most 249 entries, and 5,735 without
the rebuild). The decisions are the same as before, and so is every
certificate, byte for byte, on the files measured. Normalizer before ->
after on the same trimmed logs
(2026-12-19): QF_LRA tta_startup simple_startup_15nodes 34.0 -> 4.6 s (6
searches, 97,494 decisions among 12,730 variables; 1,710,647,284 ->
123,709,153 lines executed), simple_startup_11nodes 8.6 -> 2.4 s,
uart-18.base 158.8 -> 55.3 s (rejected as before), spider_benchmarks
current_frame.base 6.6 -> 4.5 s; mode_cntrl, clocksynchro_9clocks,
copyInit and cut_lemma_03_012 the same within 0.1 s. Tests:
`test_proof_to_lean_checker_case_search_cost.py` counts the lines the
modules of `lean/checker` execute (`sys.settrace`) and, for `cdcl` alone,
the dictionary and set lookups it makes with its variables, numbers that do
not depend on the machine: at most 32 times the lines for 16 times the
choices a search has to decide (15.8 now, 117 before), at most 16 times the
lookups for 8 times the choices (7.8, 57.9), under 400 million lines on
simple_startup_15nodes with no more obligations; and `cdcl` against Z3 on
240 random clause sets, every emitted step checked by unit propagation, and
on the pigeonhole problem above, where the size and the order of the heap
are checked as well.

### The normalizer hands an LP to Z3 as one text (2026-12-18)

Scale of the verified route, in the normalizer only (`lean/checker/z3cert.py`,
not trusted): no change to the checker, its proof, `refcheck.py` or the
certificate format. The normalizer finds the multipliers of a linear
arithmetic lemma by an exact LP that Z3 solves, one unknown per premise and
one equation per variable (`farkas`). It built every equation over every
premise through the Python API, a term `y_i * 0` included, and a term built
that way costs some hundreds of Python-level calls: a query over p premises
and v variables cost p * v terms whatever the number of coefficients, and
Z3's own `check` was a small part of the time (0.9 of 60.8 s on the
benchmark below). The queries are wide where an
input clause that Z3 simplified with arithmetic is searched by case
analysis (`by_cases(..., theory=50)`): each theory conflict is a query over
every arithmetic literal of the assignment, and two more per disequality.
Now the LP is written once per query as SMT-LIB text, each equation from
the premises that mention its variable (`lp_columns`, `lp_sum`), and goes
to Z3 in one call (`lp_solver`, `Solver.from_string`); only the model of a
feasible LP is read through the API (`lp_values`). `implicit_equalities`,
the LP of the rounding search of 2026-12-17, is written the same way. The
LPs are the same, so the answers are the same up to which solution Z3
returns, and with it which lemmas a case search learns; z3check checks
every multiplier as before. Normalizer before -> after on the same trimmed
logs (2026-12-18; the outcome of z3check and the obligations are unchanged
on each): QF_LRA spider_benchmarks mode_cntrl.base 61.0 -> 1.2 s
(984,022,195 -> 4,612,303 Python-level calls), current_frame.base 209.3 ->
6.6 s, tta_startup simple_startup_11nodes 133.4 -> 8.7 s and
simple_startup_15nodes 285.3 -> 34.2 s, clocksynchro_9clocks
main_invar.induct 30.6 -> 4.7 s, 2017-Heizmann copyInit 47.8 -> 12.7 s;
uart-18, over 1,200 s before, takes 159.7 s and is still rejected (10
tseitin steps it cannot justify). Tests:
`test_proof_to_lean_checker_farkas_cost.py` counts the normalizer's
Python-level calls, a number that does not depend on the machine: at most
20 times the calls for 8 times the bounds of a negative cycle (8.0 now, 58
before) and for 8 times the bounds of `implicit_equalities` (7.9, 59.6), at
most 32 times for 16 times the atoms a case search assigns (12.1, about
100), under 250 million on mode_cntrl with no more obligations; and
`farkas` against Z3 on 300 random systems with strict bounds, constants and
coefficients of 20 digits. A number goes into the text exactly
(`lp_number`): the checker's linear forms have integer coefficients, and
one that is not an integer is written as a quotient, not rounded (review).

### The verified checker finds an input clause's conjunct by its key (2026-12-17)

Scale of the verified route (`lean/Z3Checker`, `z3check`). An input-clause
step `a ID ASSERTION LIT...` was justified by `implies` on the assertion's
key: a walk over the members of the conjunction up to the one that implies
the clause, with a table made for that step. The steps of one wide
assertion cost their number times its width: 29.2 of z3check's 29.5 s on
QF_IDL parity 10.700.graph (6,175 such steps, one `and` of 115,040
operands). `check` now builds once an index of the conjuncts of every
asserted conjunction, through nested conjunctions (`indexConjuncts` in
`Check.lean`): a conjunct is entered under its own key and, a disjunction,
under each of its members, with the way that leads from it up to the
assertion (the conjunctions passed and the position in each). Keys are
shared, so a key is entered once for an assertion, by the first way found
(entered once per way, 16 levels of a conjunction that holds the one below
twice, a 93 kB certificate, took 4.1 GB where the walk takes 7 MB), and
assertions are entered while the index holds at most `indexFactor` (4)
times the size of the key table: assertions that share no conjunct never
reach that, 2,000 assertions over one conjunction of 2,000 members would
hold it 2,000 times (974 MB; now 30 MB, the assertions past the bound are
walked as before). `stepOk` looks the clause's keys up (`viaConjunct`),
the key with the fewest conjuncts first, since one member may be shared by
all of them (a guard), and falls back to the walk, so what was accepted
still is. A disjunction is entered under its direct members only: a clause
that its conjunct implies through a nested member (`(or g (and a b))` for
the clause `g a`) is found under the shared `g` alone, among all its
conjuncts, and such steps still cost the width. Nothing is
taken on the index's word: `conjunctOf` checks a way against the key table
(position by position: a conjunction, and its member there is the key
before), the conjunct must be one of the clause's keys or imply them by
the existing `implies`, and `stepOk_sound` is proved for any index
(`conjunctOf_sound`, `viaConjunct_sound` in `Proof/Sound.lean`).
`check_sound` and `check_unsat` keep their statements and axioms. The same
lookup is in `Keys.implies` of `lean/checker/refcheck.py`, which the
normalizer's `find_assertion` uses, with the same two bounds. Same
certificates, before -> after (processor seconds of z3check, peak memory,
one quiet back-to-back run): parity 10.700.graph 31.6 -> 0.59 s, 181 ->
223 MB; 13.400.graph 6.8 -> 0.18 s, 66 -> 79 MB; PO4-10-PO4 (a chain of
41,822 binary conjunctions) 3.9 -> 1.29 s, 230 -> 243 MB; the normalizer
on PO4-10-PO4 20.4 -> 12.9 s. The index is the memory: about 360 bytes per
conjunct of an assertion on the parity files, and at most 5 times the key
table's size in entries over all assertions. Tests:
`test_proof_to_lean_checker_wide_conjunction.py` (growth of z3check's
processor time and of refcheck's calls over an implication chain asserted
as one conjunction, in five forms; a conjunct found by one literal that
does not imply the clause is rejected; z3check's peak memory and
refcheck's allocations over conjunctions that share a conjunction, and
over many assertions that hold one).

### The verified checker reads applications of uninterpreted functions (2026-12-14)

Breadth of the verified route (`lean/Z3Checker`, `z3check`). Its graph had
no node for `(f x)`, and `z3cert.py` stopped at the first one with
"unsupported operator: f", so 7 of the Lean Proof Checker's 31 clause-log classes
never reached the checker. `Node.app f isInt xs` is now the application of
function symbol `f` to the nodes `xs`; `value` gives it `φ f` at the values
of its arguments, for an interpretation `φ : Funs` that `check_sound` and
`check_unsat` quantify over next to `ρ σ β` (an Int-valued application is
rounded down, so every `φ` gives an integer and every integer function is
some `φ`). In the forward pass an application is a term variable of its
own, as an arithmetic `ite` is, so the existing steps (`a`, `r`, `f`, `s`,
`t`) check input clauses, unit propagation and linear lemmas over
applications; no step kind was added. Arguments may be Int, Real or Bool;
a Bool-valued function or an uninterpreted sort is refused ("unsupported
sort"). There is no congruence rule yet: a `euf` lemma is not justified
and its certificate is rejected. The value depends on the symbol and the
argument values only (`value_app`), which is what such a rule will be
proved against. Lean Proof Checker round 168: the classes with applications of `log
assume` (Int), `log rup`, `log farkas` (Int and Real) and `log implied-eq`
go from UNSUPPORTED to ACCEPT. Tests:
`test_proof_to_lean_checker_applications.py` (whole inputs, forged logs
and certificates, the theorem's statement and axioms), four classes in
`test_proof_to_lean_proof_checker.py`.

(2026-12-18) The checker has that rule now: the step `congr` (certificate
line `c ID LIT...`). `congrLit` in `Check.lean` accepts a clause with the
positive literal of an equality of two applications of one function number,
both Int-valued or both Real-valued, whose arguments are equal pairwise:
one node twice, or two terms with linear forms whose equality has the key
`true` or the key of a premise (the complement of another literal of the
clause). It is proved from `value_app` in `Proof/Congr.lean`; an
interpretation takes its arguments as pairs (number, truth value), so
`InfoOk` now also says that a node with a linear form has the truth-value
part `false` (`lin_snd`; an arithmetic `ite` has it from its branches).
`check_sound` and `check_unsat` keep their three axioms. `z3cert.py`
(`Normalizer.congruence`) writes a `c` step for each `cc` term of an `euf`
hint over an uninterpreted function; an argument equality that no premise
and no earlier `cc` states gets an equality node of its own, derived by a
linear step (transitivity is a Farkas sum). That step is asked of the
premises linked to the pair through shared variables, and its clause keeps
the ones the Farkas sums use; asked of every premise of the lemma, a
function of 400 arguments, each pair equal through a third term, took 17 s
and 3.1 MB of certificate (now 0.5 s, 86 kB). Since a step now identifies
applications by their function number, `Parse.lean` refuses a certificate
that shows two names for one number. Lean Proof Checker round 173: `log euf cc` on the
verified route FAIL -> PARTIAL, its class `with applications` ACCEPT (3
tests; the class `equalities` is select over arrays, an unsupported sort).
SMT-LIB sample: QF_UFLIA EufLaArithmetic medium12 (169 `euf` lemmas, 1,500
`cc` terms) certifies, 1,331 `c` steps, normalizer 1.4 s, certificate
167 kB, z3check 0.02 s;
hard5, hard16 and hard17 have no unjustified step left and keep one
obligation each (an input clause Z3 simplified). Not covered: Bool
arguments equal up to commutativity (`comm` terms, `log euf comm`). Tests:
`test_proof_to_lean_checker_congruence.py`, three Lean Proof Checker inputs under
`data/proof_checker/rules/log-euf-cc`.

(2026-12-19) The congruence step reads Bool arguments. A function may take
Bool arguments, two formula nodes have no linear form, and the step refused
every pair of them that was not one node: `f(x = y) = f(y = x)` (Z3's `comm`
term) and `f(p) = f(q)` from `p = q` were unjustified steps. `argsEq` now
also accepts two formulas with one truth value (`propsEq` in `Check.lean`):
they have one key, or both keys are true under the premises (the key of a
premise or the constant `true`, `keyTrue`), or the complements of both are.
The premises reach it as key ids (`ks.map tab.negOf` in `stepOk`), since
`KNode.holds` says nothing about a conjunction or disjunction key. A formula
is a node of any formula kind but `ite` (`Node.isProp`): `value` gives it
the number part 0 (`isProp_fst`), so equal truth values are equal values. An
`ite` has the value of a branch, and `ite p x q` with a term `x` has the key
of a formula, so an `ite` argument stays refused. The proof is
`propsEq_sound` in `Proof/Congr.lean`, from `InfoOk.key_eval` and
`Tab.Good.neg_eval`; `InfoOk`, `check_sound` and `check_unsat` are
unchanged, with their three axioms. `z3cert.py` (`Normalizer.congruence`):
a pair of Bool arguments with one key adds nothing to the step's clause;
otherwise the lemma's own literals that make both true or both false go into
it (Z3's congruence closure merges an assigned Bool term with `true` or
`false`, so it logs `q ∨ p ∨ f(p) = f(q)` and `¬q ∨ ¬p ∨ f(p) = f(q)`). The
linear step that ends a lemma which is more than its congruences leaves out
the literals that only decide Bool arguments (a Bool variable has no linear
key, and a false equality atom would be a second disequality: the step is
tried without such atoms, then with each one), and falls back to the whole
clause, which may be a tautology by its keys over a literal that is not
linear (`¬(r ↔ A = B) ∨ r` with the cc equality `A = B`; the step asked this
before, and only a log written by hand shows it). Lean Proof Checker round
176: `log euf comm` class `with applications` FAIL -> ACCEPT on the verified
route (the rule stays PARTIAL: its class `equalities` is over an
uninterpreted sort); new units `log-euf-comm/equality-argument-beside-a-premise`
and `log-euf-cc/boolean-arguments`. Not covered: Bool `ite` arguments,
argument formulas equal by a congruence of their own while neither truth
value is known (`f(x = 12)` against `f(z = 12)` under `x = z`). Tests:
`test_proof_to_lean_checker_bool_arguments.py` (35 whole inputs, hand-written
logs, changed and hand-written certificates).

### The verified checker has the read-over-write axioms of arrays (2026-12-21)

Breadth of the verified route. `z3cert.py` read array variables and `select`
and stopped at the first `store` (`unsupported operator: Store`), so `log
array / Int, unit`, a class the scripts route accepts, was UNSUPPORTED on the
verified route: the last parity entry of the Lean Proof Checker. Now `(store a i.. v)` is
the application of a function `store` of its array sort (`Graph.store`, from
`Z3_OP_STORE` in the input and from the log, where the builtin is told from
a declared function `store` by the sorts of its arguments, as `select` is),
and `z3check` has a step for the two axioms, `w ID ASSERTION LIT...`
(`Step.store`, `storeLit` in `Check.lean`, mirrored by `store_ok` in
`refcheck.py`): the positive literal of an equality, either way round, of a
read `SEL [S, j..]` of `S = STO [a, i.., v]` with `v`, when the indices are
equal pairwise (as the congruence step compares arguments) and, under an
Int-valued read, `v` is integer-valued; or with `SEL [a, j..]`, when the
disequality of an `i` and the `j` at its place is true by its key or is a
premise of the clause. The meaning: an interpretation of the function symbols
is arbitrary, and under an arbitrary one the axioms do not hold. So that two
symbols are the `select` and the `store` of arrays is a formula of the graph,
the node `arr SEL STO`, whose truth value is that property of the
interpretation (`ReadOverWrite` in `Basic.lean`; `value` is `noncomputable`
since, which nothing compiled uses). The normalizer writes the node for each
array sort with a `store` and asserts it after the input's assertions, and a
`w` step names that assertion; the checker refuses a `w` step whose assertion
is no such node. `check_sound` and `check_unsat` are stated as before and
depend on Lean's three axioms only (`Proof/Store.lean`: `holds_arr`,
`readOk_sound`, `storeLit_sound`). What is trusted is the reading, as for the
rest of the graph: that the builtin `select` and `store` of an array sort
satisfy read-over-write in a model of the input, coded as the README of
`lean/Z3Checker` describes (arrays numbered, a countable set closed under
writing a cell). That the input's models are kept is argued there and not
proved in Lean; that some interpretation satisfies `ReadOverWrite` for every
pair of a select and a store symbol at once is proved
(`readOverWrite_model` in `Proof/StoreModel.lean`, an array as the numbered
list of its writes), so the theorem is not empty for a certificate on account
of its `arr` assertions. Arrays with Bool elements are refused (an
application has a number for its value), as are constant arrays, `map`,
lambdas and extensionality lemmas (`unsupported`). Two indices are told
apart by their linear forms, so the second axiom at a Bool index is not
accepted yet (a failed step; the first axiom at a Bool index is). In the normalizer the
hint `array` goes to `Normalizer.read_over_write`: a `w` step for the logged
clause, or for the negated literals of the hint (Z3 leaves `i = j` out of the
clause when it is false at level 0), or for the hint's one equality (the
first axiom, written with its sides exchanged), then the logged clause by
unit propagation. Of the 12 QF_AUFLIA sample files with a saved trimmed log,
all stopped at `Store` before; now 4 certify (storecomm_t3_pp_nf_ni_00010_009
with 40 axiom steps, storecomm_t3_pp_sf_ni_00040_003 with 156,
storeinv_t3_pp_sf_ai_00008_001 with 34, swap_t1_pp_sf_ai_00003_002 with 19,
each in at most 0.1 s of normalizer), 3 stop at an extensionality lemma, 1
keeps an obligation and 4 have 2 to 11 unjustified `euf` lemmas among 70,000
to 176,000 congruence steps; the certificates of the other 53 files are
byte-identical. Tests: `test_proof_to_lean_checker_store.py` (24 whole inputs
with each assertion left out in turn, 10 changed certificates, 7 genuine and
25 forged hand-written lemmas, stores misread, declared functions named
`store` and `select`, two sample files, certificates with the asserted pair
removed or changed, the statement of the theorem over `ReadOverWrite`,
three `arr` nodes holding together, the 60 certificates that the forged
lemmas become when the normalizer's own test of an instance is switched off,
each refused by `z3check`, and reads at a Bool index),
Lean Proof Checker inputs `log-array/select-of-stored-array` and
`log-array/select-at-either-index`. Lean Proof Checker round 180, verified route: `log
array` UNSUPPORTED -> ACCEPT (3 of 3 units, 3 of 3 mutants rejected), rules
accepted 15 -> 16; no parity entry is left.

### The verified route reads array variables and `select` (2026-12-21)

Breadth of the verified route. `z3cert.py` refused every input with a
constant of an array sort ("unsupported sort: Array(Int, Int)"), so the Lean Proof Checker
class `log euf cc / equalities` (`log-euf-cc/select-index`: `i = j` gives
`(select A i) = (select A j)`) was UNSUPPORTED there while the scripts route
accepts it. When an input has array variables and `select` and builds no
array, Z3 logs no array axiom: congruences of `select` (`cc` terms), equality
lemmas, Tseitin clauses of an ite over arrays and arithmetic over the
elements, which is what it logs over an uninterpreted sort. The change is in
the normalizer alone: an array sort is read as a sort of its own
(`Graph.array`; a constant is `iv A (Array Int Int)`), and `(select A i..)`
as the application of a function `select` of that sort of which nothing is
known (`Graph.select`, an `fi` or `fr` node). The arrays of a model of the
input and its `select` are one interpretation of such a sort and function, so
a refutation of the reading refutes the input (README of `lean/Z3Checker`,
"What the theorem does not cover"; not formalized, like the argument for
sorts it rests on). It holds because nothing else over an array is read:
`store`, constant arrays, `map` and lambdas stay `unsupported operator`, and
a lemma that needs an array axiom has no step that justifies it (12
hand-written logs with a read-over-write claim that does not hold are not
accepted). `lean/Z3Checker`, its proof and `refcheck.py` are unchanged.
In the graph an array sort is the tuple of its parts (index sorts, value
sort) and an uninterpreted sort is a string, so the two cannot be one sort
whatever an input names its sorts (`|(Array Int Int)|`), and `(Array Int |my
sort|)` and `(Array Int my sort)` are two tuples. The test generator's
prototype named an array sort by a string made of its parts and compared that
with the declared names: a sort named `|(Array Int Int) Int|` as the value of
an array then had the name of an array with two indices, and a satisfiable
input (`e = d` at one of the two sorts, not at the other) was accepted with a
hand-written log; it is a test now. The `select` of an
array sort has a function number of its own kind beside any declared function
named `select` (Z3 refuses a declared `select` whose argument sorts are the
builtin's). A declared sort named as Z3 prints an array sort of the same
input (`|Array(Int, Int)|`) stays refused, as before. In the log, `(Array Int
Int)` is read as the sort of a declaration, and `select` as the builtin when
its first argument is of an array sort with that many indices and the other
arguments are of its index sorts (the log does not declare it). When an
index is of another sort and the log declares a function `select` of that
many parameters, the term is an application of that function: Z3 accepts
`(declare-fun select ((Array Int Int) Bool) Int)`, and an input that used it
kept an obligation, its applications being read as the builtin in the log
(review of the change; 6 of 801 generated inputs gain a certificate, none
loses one). A log term with an indexed operator (`((_ array-ext 0) A
B)`, Z3's extensionality lemma) is `unsupported log operator` (it was a
TypeError). An array sort of the input is taken apart once (`Graph.read`,
by Z3's id of the sort, not by its printed text: Z3 prints `(Array Int |Int,
Int|)` and `(Array Int Int Int)` alike): before, every term and parameter of
the sort took it apart and printed it again (2,000 constants of an array of
arrays: `from_z3` 0.76 s, now 0.35 s, as over a declared sort). Lean Proof Checker round 179, verified route: `log euf cc` PARTIAL -> ACCEPT
(9 of 9 units), rules accepted 14 -> 15; `log array` is still UNSUPPORTED
(`unsupported operator: Store`). Of 37 small array inputs, 27 certify; the
others need `store` or a constant array (5), an extensionality lemma (1),
quantifiers (1), Bool elements (a Bool-valued `select`, 1) or an index Z3
rewrites (`(select A (+ j 1))`, 2). No sample file reads arrays without
writing them, so none changes status (12 QF_AX / QF_AUFLIA files with a saved
log now stop at `unsupported operator: Store`; the certificates of the other
53 are byte-identical). Tests: `test_proof_to_lean_checker_arrays.py` (25
whole inputs with each assertion left out in turn, 26 hand-written lemmas,
12 changed certificates, array sorts told apart from each other and from
declared sorts written alike, 6 inputs with a declared function `select`
over an array sort, 4 inputs with `store` or a constant array against the
log of the input a reading without the operator would make), Lean Proof Checker inputs `log-euf-cc/select-index`,
`log-euf-cc/select-equal-arrays`, `log-euf/array-equality-chain`.

### The verified route reads uninterpreted sorts (2026-12-21)

Breadth of the verified route. `z3cert.py` refused every input that declares
a sort ("unsupported sort: U", at the first constant or function over it), so
nothing of QF_UF reached `z3check`. The checker's graph has no sorts and the
change is in the normalizer alone: a constant of an uninterpreted sort is an
integer variable of its own (`Graph.element`, node line `iv NAME SORT`), a
function to a sort an integer-valued application (`fi`), and the log's
`(declare-sort U 0)` is read. The only atoms over a sort are equalities, so
Z3's `euf` lemmas over a sort are the linear steps the route already has
(`f`, `s`) and its `cc` terms are `c` steps; `lean/Z3Checker`, its proof and
`refcheck.py` are unchanged. Integers are enough for a refutation: from a
model of the input, map the elements its terms denote to distinct integers,
one map for each sort, and keep the functions' values on the arguments that
occur (README of `lean/Z3Checker`, "What the theorem does not cover"; about
the reading of the graph and not formalized, like the argument for the
reals). The argument needs two constants or two functions of the input to
stay two, and SMT-LIB lets one name be declared at several sorts, so a
variable is keyed by its name and sort (`e` of sort U, `e` of sort V and the
Int `e` are three nodes: a node made of the name alone accepted the
satisfiable `(= (as e U) (as d U))`, `(not (= (as e V) (as d V)))` in the
test generator's prototype), a function number by its name and its signature
with the sorts by name, and an input in which one name stands for two sorts
is refused (Z3 prints `(P Int)` and `(P Real)` of a parametric sort both as
`P`; `proof_certificate.query_snapshot` refuses a sort with parameters
before that). Arrays, bit-vectors and datatypes stay `unsupported sort`: a
sort is read by its kind in Z3 and only Bool, Int, Real and an uninterpreted
sort have a name in the graph. The first version named a sort that is not
read by Z3's text for it and asked whether that name was a declared sort, so
a declared sort named `|Array(Int, Int)|` or `|BitVec(2)|` merged with the
array or bit-vector sort: ten satisfiable inputs (a constant pair and a
function pair over an array, a bit-vector, an array of elements, a sequence
and a floating-point sort) were accepted with a three-line hand-written log
(review of iteration 177; they are rows of the test module now). A
log that declares one constant name at two sorts of which one is
uninterpreted is refused (`unsupported: the log declares e with the sorts U
and V`): it writes a constant by its name alone. For Bool, Int and Real the
later declaration is taken, as before (an input with an Int `e` and a Real
`e` certified before this change and still does). Lean Proof Checker round 177,
verified route: `log euf comm` PARTIAL -> ACCEPT,
`log euf cc` class `equalities` UNSUPPORTED -> PARTIAL (its other input is
`select` over an array); rules accepted 13 -> 14. SMT-LIB sample: 12 of the
25 QF_UF files certify (all 8 `iso_*`, `gensys_brn805` with 47,120 steps in
15.7 s of normalizer and 0.31 s of `z3check`, `gensys_icl565`, two hwbench
files), and 4 files of other logics that only declare a sort (3 QF_UFLIA
TwoSquares, 1 QF_AUFLIA Rodin); before, each stopped at `unsupported sort`.
Not covered: Bool-valued functions (3 of the QF_UF files); `euf` lemmas whose
conclusion is an equivalence of two equalities (2 to 11 unjustified steps in
8 `gensys_*` files); input clauses Z3 simplified (5 obligations each in 2
files); a constant name used at two sorts in one log. Tests:
`test_proof_to_lean_checker_sorts.py` (31 whole inputs with each assertion
left out in turn, hand-written logs, changed certificates, one name at
several sorts, what is refused), three Lean Proof Checker inputs
(`log-euf-comm/swapped-equalities`, `log-euf-cc/sort-ite-branches`,
`log-euf-cc/sort-congruence`).

### The verified checker reads integer div and mod by a numeral (2026-12-18)

Breadth of the verified route. Its graph had no node for an integer
quotient or remainder, and `z3cert.py` stopped at the first one
("unsupported operator: /" for `div`, "%" for `mod`). `Node.idiv a k` and
`Node.imod a k d` are now the quotient and the remainder of node `a` by the
integer `k`, valued in `value` by `Int.ediv` and `Int.emod` of the value of
`a` rounded down: Euclidean division, which is SMT-LIB's `div` and `mod`
for `k ≠ 0`. In the forward pass (`nodeInfo`, which now takes the graph) a
quotient of a term with an integer-valued linear form is an integer
variable `q` of its own with the definition `k * q ≤ a ∧ a ≤ k * q + (|k| -
1)` in `Info.defn` (`divInfo`), and the existing `d` step checks a clause
against it; no step kind was added. A remainder is the linear form `a - k *
q` (`modLin`), `q` the variable of the quotient node `d` that its node line
names, when `g[d]` is `idiv a k` with `a < d < n`; otherwise it is a
variable nothing is known about. So the remainder has no definition: the
identity `a = k * q + r` is true by its key, and `0 ≤ r ≤ |k| - 1` are the
two conjuncts of the quotient's definition. The proof is two cases of
`nodeInfo_spec` (`ediv_bounds`, `divInfo_spec`; `Int.emod_def`,
`Int.emod_nonneg`, `Int.emod_lt`); `InfoOk` is unchanged, and `check_sound`
and `check_unsat` keep their three axioms. For `k = 0` SMT-LIB leaves the
two open and Lean has `x / 0 = 0`: the forward pass derives nothing about
such a node, `Parse.lean` refuses it, and `z3cert.py` refuses a divisor that
is 0 or not a numeral ("unsupported divisor of div", so the Lean Proof Checker reads it
as UNSUPPORTED). `z3cert.py` (`division_node`,
`Normalizer.quotient_definition`): the three lemmas Z3 logs per term with
the hint `arith` become a tautology step and two `d` steps; a bound Z3
derives from them (`(mod y 10) >= 0` implies `(div (mod y 10) 3) >= 0`) is
a linear lemma with the two bounds, unit clauses by `d` steps emitted when
the first such lemma asks for them, as further premises; and a quotient in
the log that is not a node of the input is read as the input's quotient by
the same divisor whose argument has the same linear form, then as one by
another divisor (Z3 writes `(mod (+ x 1) 2)` as `(mod (+ 1 x) 2)`). Lean Proof Checker
round 174: on the verified route `log arith` UNSUPPORTED -> ACCEPT, `log
euf` and `log farkas` PARTIAL -> ACCEPT. Not covered: `rem`, `abs`, inputs
Z3 decides before it logs anything (one obligation), two quotients in the
input by one divisor whose arguments are equal without being one node.
Tests: `test_proof_to_lean_checker_divmod.py` (37 whole
inputs, forged logs, changed and hand-written certificates), four Lean Proof Checker
inputs (`log-arith/mod-above-divisor`, `log-arith/negative-divisor`,
`log-euf/division-equality`, `log-farkas/int-division`).

### A clause cut out of a leaf or under units is tied and proved directly (2026-12-11)

Scale, not breadth. Z3 simplifies a disjunction under the unit conjuncts that
refute some of its disjuncts before it logs it: `(and (not b) (or b L1 ...
Ln) ...)` logs the clause `L1 ... Ln` (`wide_clause_under_a_unit(n)`). The
replay tied it to the or and `not b` by an unsat core over every leaf
conjunct, which its fixed rlimit cut off between 6,400 and 8,000 leaves; above
8,192 conjuncts it then checked every conjunct alone, each check cut off too,
and ran past its time limit (12,800 bounds: no export). The cnf lemma over
the sources was proved by the propositional prover at about 156 characters a
bound, over its budget near 6,400 bounds, and its unfold+grind fallback
alone failed in Lean (8,000 bounds: 110.5 s, 7.62 GB). Now
`_Replay._cut_disjunction` finds the or and a unit leaf negating each missing
disjunct by literal keys (no solver), and `_cut_disjunction_proof` proves the
lemma directly when the cut disjuncts lead the or: `Or.resolve_left` against
each unit, and, for an or defined in chunks, one small theorem per chunk
(`th_lemma_N_rK`) relaying the or's chunks to the clause's, which start one
operand earlier (unifying the two chunkings at once reaches Lean's maximum
recursion depth from about 800 disjuncts). The grind fallback stays after the
direct proof. Anything else keeps the prover's proof.

Measured 2026-12-11, one Lean at a time, as chains: 1,600 bounds 2.57 MB,
9.4 s, 1.86 GB -> 2.38 MB, 8.2 s, 1.59 GB (the cnf lemma 259 kB -> 39 kB, its
relay theorems 35 kB); 6,400 bounds 9.69 MB, 38.6 s, 1.50 GB (51.3 s,
1.69 GB before); 8,000 bounds 12.14 MB, 48.2 s, 1.52 GB (failed before);
12,800 bounds export 15.4 s, 19.48 MB, 79.2 s, 1.60 GB (no export before).
No smtlib-sample input reaches either new path. Tests:
`test_proof_to_lean_clause_under_a_unit.py`.

(2026-12-11, later) The cut disjuncts may now be anywhere in the or: the
lemma walks O once to the clause's tail (`Or.imp_right` past a kept
disjunct, `Or.resolve_left` with its unit at a cut one), and each relay
walks one chunk of O into the same chunk of the clause, which O's chunk
leaves early (the clause runs up to c + 1 operands ahead, one less after
each cut disjunct): the rest of O's chunk goes to the first operands of the
clause's next chunk by `Or.elim`, the next chunk of O to all of it by the
next relay, which takes the units of the cut disjuncts from its chunk on.
With b at 4,000 of 8,000 bounds the lemma was the prover's grind fallback
alone and Lean failed (146.9 s, 9.18 GB); now 12.15 MB, 12 modules, 48.6
s, 1.53 GB (the lemma 200 kB with its fallback, 250 relays). 1,600 bounds,
b at 800: 2.57 MB, 9.6 s, 1.86 GB -> 2.39 MB, 8.3 s, 1.60 GB. No
smtlib-sample input reaches the direct proof. Tests:
`TestDisjunctCutInsideTheOr`.

### An euf value conflict is proved by the path between its two numerals (2026-12-12)

Scale, not breadth. When the egraph merges two Int numerals of different
values (`f x0 = 0`, `f xn = 1`, `x0 = ... = xn`), the euf lemma's clause
is n + 2 refuted equalities and no positive one, so `_congruence_proof`
wrote no path and the lemma was `unfold` of its statement and `grind`,
quadratic: `value_conflict_chain_source(800)` failed after 75.9 s, grind
out of the lemma's 1,000,000 heartbeats. Now, when no positive equality's
sides are merged, two Int numerals (a uminus of one too) of the closure's
universe with different values in one class are the conflict: their path
over the same proof forest, ascribed `((v : Int) = (w : Int))`, refuted by
`absurd ... (by decide)`; the grind fallback stays after the attempt. 800:
2.0 s at 0.77 GB, 3,200: 8.6 s at 1.95 GB (3.17 MB). Every value conflict
of the storecomm `_ni_` sample lemmas now has the path. Real and Boolean
values keep grind. Tests: `test_proof_to_lean_congruence.py`
(`test_value_conflicts_check_without_the_grind_fallback`,
`test_a_value_conflict_of_*`).

### Trimmer memory linear in a wide clause (2026-12-12)

Scale, not breadth. `sat::proof_trim` reads every clause into one reused
buffer and kept copies of it (the trail entry and the key of its clause
map); a z3 vector copy allocates the source's capacity, so after a clause
of n literals every later clause cost 2 n literals of accounted memory,
and z3's `-memory` limit (8,192 MB in `trim_clause_log`) stopped the
trimmer on wide and gates: `false_conjunction_of_true_atoms(28000)`
needed 9.8 GB of accounting for a 1.1 GB process. The copies are now
sized to the clause (`clause_copy`). Accounted max-memory of the trimmer:
conjunction 4,000 / 16,000 / 28,000 atoms 235 / 2,665 / 9,807 -> 48 /
165 / 182 MB; sokoban.3.prop1_ab_br_max 344 -> 123 MB; PO4-10-PO4 67 ->
33 MB; trim times unchanged. The 28,000-atom conjunction now exports and
verifies, and `true_disjunction_of_false_atoms(40000)` gets past the
trimmer (340 MB). Tests: `test_proof_trim_memory.py`, `test-z3
proof_replay` (`tst_trim_memory_after_a_wide_clause`).

### The clause of a leaf equivalence is tied without a solver (2026-12-12)

Scale, not breadth. For `(assert (= q (or a0 ... a(n-1))))` Z3 logs the
clause `(or (not q) (or a0 ...))`, one direction of the equivalence, as
assumed (`true_disjunction_of_false_atoms(n)`). The replay tied it by a
bounded check of `Implies(conjunct, clause)` under the fixed `_RLIMIT`,
whose cost grows with the width: cut off from about 18,500 atoms, then
every leaf checked alone (cut off too) and the last resort's core cut off,
"resource limit reached while tying an assumed clause". Now
`_Replay._equivalence_direction` looks a two-literal clause up by its
literal keys in an index built once over the leaf equivalences `x = y` over
Bool (`(or (not x) y)` and `(or x (not y))`, either order), before any
check, and makes the cnf lemma over the leaf the decided check made: the
texts are the same, and Lean proves the lemma as before. 20,000 atoms:
export failed after 125.5 s (the 120 s limit) -> 12.4 s, reconstruct
4.1 s, 10.65 MB, 10 modules, 89.8 s, 3.03 GB.
Of the 130 smtlib-sample inputs four reach the new tie (Rodin QF_AUFLIA,
three Goel QF_UF; 4 to 134 clauses each), all with texts byte-identical
to before. Tests: `test_proof_to_lean_wide_equivalence.py`.

### A farkas lemma over a negative difference cycle is summed along it (2026-12-11)

Scale, not breadth. Over QF_IDL Z3 refutes difference bounds whose weights
sum to a negative number around a cycle by one `farkas` (or `bound`)
th-lemma whose clause negates every bound. `unfold` of the statement and
`first | omega | grind` cost Lean the square of the cycle or more: on
`negative_difference_cycle_source(n)` 50,000 to 62,500 thousand heartbeats
at 256 bounds and 250,000 to 300,000 at 512 (36.9 s, 6.01 GB for the whole
certificate), 2,048 far past the lemma's own 1,000,000; the `unfold` alone is
quadratic, and the Farkas combination is no cheaper. `_difference_cycle` now
proves such a lemma without unfolding anything: the literals' refutations
are bound by name through the clause (`_classical_chain`, or
`_classical_pieces` above 32 literals), each bound becomes `u - v <= w` by
one helper theorem (`dl_neg_upper`, `dl_sub_strict_lower`, `dl_cmp`, ...: a
comparison of `a + -1 * b` or `a - b` with a numeral either way round, an
equality `c = a - b` used in whichever direction the cycle takes, or a
comparison of two terms) that Lean applies by unification against the folded
`formula_N`/`term_N` definitions, and the bounds are summed along the cycle
by `dl_trans`, the partial sums numerals Python computes and Lean evaluates
by `rfl` (a `(by decide)` per bound is postponed to the end of the term and
was quadratic), closing with `dl_close` on `u0 - u0 <= total < 0`. Python
only chooses the order; Lean checks every application. A lemma with
premises, a disequality, another linear form, bounds that are not exactly
one cycle, or a nonnegative cycle keeps the unfolded proof. The chain is the
lemma's only proof: an unfolded fallback after it doubled the text of the
small lemmas (QF_IDL DTP grew 17%), and for a wide lemma it would exhaust the
heartbeats, which `first` does not catch.

Measured 2026-12-11, one Lean at a time, base and new texts: the cycle of
512 bounds 38.5 s at 5.59 GB -> 4.6 s at 0.95 GB, 2,048 bounds 19.3 s at
2.83 GB (its lemma 44,800 to 51,200 thousand heartbeats, about 23 a bound).
Every farkas lemma of the QF_IDL sample texts takes it: DTP_k2_n35_c245_s9
(5,064 lemmas) 88.5 s at 1.89 GB -> 46.7 s at 1.27 GB, plan-21 (2,639, 2 to
29 literals) 201.0 s at 3.07 GB -> 112.5 s at 1.23 GB, their texts 0.7 and
1.0% longer. Tests: `test_proof_to_lean_difference_cycle.py`.

### Int Farkas lemmas proved by their combination (2026-10-30)

An Int `farkas` or `bound` th-lemma with coefficients was proved by `omega`
(or `grind`) with every bound in scope, so `omega` searched for the
combination the reconstructor had already re-derived. On QF_LIA
`cut_lemmas/20-vars/cut_lemma_03_012` (z3test smtlib-sample, 2.8 KB) two
21-literal lemmas over twenty variables with coefficients of seven and eight
digits ran for ten minutes each without an answer, so the 80 KB certificate
never checked. `_farkas_combination` now writes the proof directly: each
premise and each negated clause literal becomes `0 <= upper - lower` by a
core `Int` lemma (strict bounds tightened by one, equalities oriented by the
sign of their multiplier), the facts are scaled by integer multipliers (the
hint's coefficients for inequalities, solved for equalities) and summed by
`Int.add_nonneg`/`Int.mul_nonneg`, and `omega` checks only that the sum is a
negative constant, before any hypothesis is in scope. The attempt comes
first under `first`, ahead of the generalized and unfolded proofs, for
lemmas of at least 16 bounds (`_FARKAS_COMBINATION_BOUNDS`) with a
coefficient of magnitude at least 10000 (`_FARKAS_COMBINATION_COEFFICIENT`):
on the others omega is quick and its proof cheaper (the combination cost
Lean about 3 MB per lemma against 1 MB; the 800 mostly two-literal Farkas
lemmas of the wide division seed would have pushed it past the 8 GB cap,
and even its 59 lemmas of 16 to 26 bounds, coefficients at most 780,
raised its peak by 0.2 GB to within 0.3 GB of the cap). A combination that
needs a bound step's rounding gets no attempt. The input now verifies in
1.4 s. Every such lemma of the documented QF_LIA and
QF_UFLIA inputs through both cores is proved by the combination alone
(`test_farkas_lemmas_are_proved_by_their_combination_alone`,
`test_wide_farkas_conflicts_with_large_coefficients_verify` in
`test_proof_to_lean_lia.py`). Still open: Real Farkas lemmas keep `grind`,
and `cut_lemma_02_002` of the same family still exhausts Lean's memory on its
186 coefficient-free `cut` lemmas (verified since, see above).

### Native checks of the arithmetic solver's axioms (2026-10-29)

Clauses the sat.smt arithmetic solver adds without a hint of their own
(`arith_axioms.cpp`) reach the log with a bare `arith` hint listing the
negated clause literals, and Z3's own replay had no checker for that name:
every one went to the SMT fallback (5,213 steps in 164 of 452 unsat logs of
the LRA/LIA/UFLRA random generators, all from `random_division_instance`
and its variant with functions, plus 18 in the UFLRA logs of the iter-043
scan). The arithmetic checker now registers `arith` and accepts a clause when
one literal is valid by linear arithmetic once `(mod u k)` is replaced by
`u - k * (div u k)` and `(/ u k)` by `u / k` for nonzero numerals k, or by
the bounds `0 <= (mod u k) <= |k| - 1`, or when the clause is one of the two
`abs` cases, `(abs u) = u` or `(abs u) = -u` with the case condition implied
by the negation of the other literal. A leading `true` stands for the false
`q = 0` literal of `q * (p / q) = p` that the logged clause omits; the
checker's `clause` drops it, so the trimmer keeps the logged clause. Anything
else under `arith` (to_int, powers, nonlinear divisors) still falls back
(`rem`: see 2026-10-31).
After the change the same logs have no `arith` fallback (only the `cut`
steps, by design), and a soundness fuzz of 3,000 random near-miss clauses
found no accepted invalid one. The Python replay and Lean checked these
steps already, so certificates are unchanged. Tests:
`tst_checker_arith_axioms`, `tst_replay_arith_axioms` in
`src/test/proof_replay.cpp`, and
`test_native_checker_verifies_arithmetic_axioms` in
`test_proof_certificate.py` (all three inputs fail on the previous build).

### Constant rows in native implied-equality checking (2026-10-19)

The native `implied-eq` checker now handles constant inequalities before
selecting a variable for Fourier-Motzkin elimination. A slack premise such
as `0 <= 1`, or a row reduced to one by equality substitution or elimination,
previously dereferenced an empty coefficient map and could crash or fall
back to the SMT solver.

Slack constant rows are skipped, zero rows retain their tightness
dependencies, and contradictory constant rows discharge the hint. Tight-row
state is cleared between hints, including after an early contradiction.
Native `proof_replay` regressions cover Real and Int rows, zero-weight
strict premises, checker reuse, and replay without SMT fallback. Tautologies
alone still cannot prove an unrelated equality; solver search and Lean's
independent verification are unchanged.

### Native implied-equality conclusions (2026-10-19)

The native arithmetic checker requires an `implied-eq` hint to end in a
disequality with a nonzero numeral coefficient. Previously,
`(implied-eq 0 (not (= x y)))` erased its target row and verified even
though `x != y` is satisfiable. `(implied-eq 1 (<= x 0.0))` also verified:
without a concluding disequality, the consequent row was still the initial
zero row. Neither is evidence for an implied equality.

Only a successfully parsed concluding disequality can now reach the
implied-equality check, and its coefficient cannot erase the conclusion.
Empty and incomplete hints are rejected too. Native `proof_replay`
regressions cover these malformed hints over Real and Int, and preserve
valid equality propagation with positive or negative nonzero conclusion
coefficients. This changes native checker acceptance, not solver search
or Lean's independent verification of the implied equality.

### Trimmer: watches over false literals, empty assumptions, hints without a checker (2026-10-27)

Since trimming starts at 4 KB, three trimmer bugs sent many logs back to the
untrimmed replay. Over 40 seeds of each random generator of the Lean suites
(clause log of each instance, then `trim_clause_log`), 43 of 133 logs
above 4 KB fell back; after the fixes none does.
(1) At base level the SAT solver watches a clause's first two literals as
given, and `proof_trim::assume` passed them in sorted order. A clause whose
first two literals were already false never propagated, so the trimmer missed
the conflict. The empty clause then went in as a fresh conflict, with no
clause behind it, and its core was the empty clause depending on itself
(`(deps 172 172)`, rejected as "cyclic clause dependencies"; 12 QF_LRA and
QF_LIA logs). The trimmer now watches the clause's non-false literals.
(2) An assertion that preprocessing reduces to false is logged as an empty
assumption, `(assume)`. The trimmer kept "no conflict yet" as an empty
conflict clause, so it took this conflict for none, went on adding clauses to
an inconsistent solver, and again wrote a self-dependent empty clause (12
QF_UF and QF_UFLIA logs with `ite`, and 8 QF_LIA division logs once (3) was
fixed). The conflict is a flag now, and an assumed empty clause sets it; the
inferred empty clause depends on the assumed one. An inferred empty clause
that arrives without a conflict is checked by propagating the whole trail
again; if that finds none either, `trim()` rejects the log ("the empty
clause is not derivable by unit propagation") instead of writing a cycle.
An empty clause inferred under a theory hint is assumed like any theory
axiom; when it is the first conflict, the trimmer cannot know its premises,
and `trim()` rejects the log ("the empty clause is a theory axiom whose
premises are unknown") rather than make it depend on itself. An assumed
empty clause after the conflict is left out of the core.
(3) Z3 logs div/mod axioms under a bare `arith` hint, for which
`euf::theory_checker` has no plugin. The trimmer (`proof_cmds.cpp`) looked up
the hint's clause anyway, read through a missing map entry, and crashed with
SIGBUS or SIGSEGV and no output (19 of 19 division logs). A hint without a
plugin (`theory_checker::has_rule`) is now treated as a theory axiom over its
logged clause, like any other.
The trust boundary is unchanged: the replay checks every retained step.
Tests: `src/test/proof_replay.cpp` (`tst_trim_watches_literals_that_are_not_false`:
the missed conflict, the rejected underivable empty clause, the assumed empty
clause; `tst_trim_assumed_empty_clauses`: the rejected theory-axiom empty
clause, the assumed empty clause after a conflict) and `test_proof_certificate.py` (one test per bug through the z3
executable's trimmer with warnings as errors, then the core replayed; all
three fail on the previous build). Four Lean-suite tests had been checking
untrimmed certificates through these fallbacks: the wide division seeds of
`test_proof_to_lean_lia.py` and `test_proof_to_lean_uflia.py` (their trimmed
cores leave out the Farkas lemmas the tests are about) and the wide
conjunction of `test_proof_to_lean_wide.py` (trimmed, its core is the
assumed empty clause). They now export the untrimmed log explicitly; the
conjunction test checks the trimmed default in Lean as well. Three
fallbacks remain in the Lean suite, now as explicit errors: the "inferred
clause ... not derivable" of a Boolean-predicate input, and two
`random_bool_argument_instance` seeds whose final empty clause is not
derivable over the clauses the trimmer assumes. All three are fixed: see
"Trimmer: negated Boolean arguments (2026-10-28)".

### Trimmer: deletions of clauses it never added (2026-10-23)

The clause-log export of z3test's QF_LRA `LassoRanker/SV-COMP/
HarrisLalNoriRajamani-2010SAS-Fig1_true-termination.c_Iteration1_Lasso_4-
pieceTemplate.smt2` (141,681 log lines, 114,408 clause additions) failed
native trimming with "the clause ... used by the proof was never added" and,
since 2026-10-22, fell back to replaying the untrimmed log: 240 s of export
and 29 MB of Lean text that does not check in time. The trimmer's own unit
propagation finds the conflict as soon as the clause set is inconsistent,
here about 3,000 additions before the solver logs its empty clause; it
ignores the clauses added in between but recorded their deletions, and the
backward pass "revived" each such clause by adding it to the solver, where it
took part in the probes. A core that chased a literal such a clause implied
referred to a clause registered nowhere, hence the error. A deletion logged
before the conflict for a clause the trimmer never added (a theory lemma Z3
deletes under its logged literals while the trimmer assumed the checker's
clause, `proof_cmds.cpp`) revived one the same way.

Now `proof_trim::del` ignores every deletion after the conflict (nothing
after it changes the state the conflict was derived in) and records a
deletion only when the solver held a copy of the clause (`detach`: a
registered clause object, an attached binary watch; a unit's assignment is
never withdrawn, so its deletion is a no-op). The LassoRanker log trims to
62,659 retained steps and exports again. Tests: `src/test/proof_replay.cpp`
(`tst_trim_ignores_deletions_of_clauses_never_added`, both placements, which
the previous trimmer fails with the exact error) and `test_proof_certificate.py`
(the same log through the z3 executable's trimmer with warnings as errors,
the ignored resolvent absent from the core, the core replayed).

### Trimmer: implied literals of duplicate clauses, explicit failure (2026-10-22)

The clause-log exports of z3test's QF_UFLIA
`mathsat/EufLaArithmetic/hard/hard16.smt2` and `hard20.smt2` were rejected
with "inferred clause is not derivable by unit propagation" although the
untrimmed logs replay. The native proof trimmer (`src/sat/sat_proof_trim.cpp`,
see "Real QF_LRA hardening" below for its earlier defect) walks the log
backwards and, before removing a clause, unassigns the literal it implied and
that literal's cone of influence; it took any true literal of the clause as
implied by it. Z3 logs the same binary theory lemma several times (five
copies of one clause in hard16), and the copies share one justification, so
removing the last copy unassigned the literal although earlier copies
remained, and with it every fact derived from it. Facts whose own clause the
log had deleted in the meantime (and units asserted after a clause already
implied them) have no watch to re-derive them, so the probe of a later `rup`
step found no conflict; the trimmer then read the stale conflict state and
reported arbitrary, incomplete dependencies, which the exporter rejected.

Now `prune_trail` unassigns only the literal whose justification is the
clause itself (by clause object, or for a binary clause only when it is the
last attached copy, or for a unit when the literal has no other reason); a
probe that finds no conflict raises an error instead of emitting a core (the
trimmer's output is untrusted, but a core the replay cannot use is a
rejection of an input Z3 solved); a probe on a clause a level-0 fact already
satisfies depends on that fact's justification alone (the solver's conflict
carries no clause there, which used to read a non-existent unit clause); and
a clause the core refers to but was never added is an internal error rather
than undefined behaviour. The copies of a binary clause are told apart only
by counting attached watches, so a log that deletes a binary clause
(`big::reduce_tr` logs such deletions during in-processing) and later adds
it again can still lose a fact; that case ends in the explicit error and the
untrimmed replay, not in a wrong core.

On the Python side `trim_clause_log` treats a failed or unusable trimming as
what it is, an optimization that did not apply: it warns and returns the
untrimmed log, which the replay checks step by step. hard16 (10,689 steps
before, 3,292 in the core) verifies in 40 s of Lean and hard20 (4,624 in the
core) in 57 s, both axiom-free apart from the standard three. Tests:
`src/test/proof_replay.cpp` (`tst_trim_duplicate_binary_keeps_implied_
literal`, which the previous trimmer fails, and
`tst_trim_rejects_underivable_inference`), `test_proof_certificate.py`
(the same log through the z3 executable's trimmer with warnings as errors,
and the fallback for a failing trimmer, a rejected inference, and a cyclic
core).

### Native arithmetic row strictness (2026-10-16)

The native arithmetic checker now keeps strictness on each linear row, not
in one flag shared by the premises and the consequent. Previously,
`(farkas 0 (< x 0.0))` was accepted even though its only literal is
satisfiable: multiplying the strict inequality by zero erased its terms
but left a strict `0 < 0`. A second counterexample,
`(bound 1 (< x 0.0) 1 (<= (- x x) 0.0))`, was accepted because the strict
premise incorrectly made the separate consequent row strict. Both
literals hold at `x = -1`.

Strictness now follows only nonzero weighted contributions to the row
being checked and is preserved when rows are combined or equalities
eliminated. A bound hint still verifies when either row independently
reduces to a contradiction. Native `proof_replay` regressions cover both
strict comparison orientations, negated non-strict comparisons, zero weights on premises and
consequents, and valid strict contradictions. This repairs native checker
acceptance without adding proof rules or changing Lean's independent
verification boundary.

### Real QF_LRA hardening (2026-10-07)

The planned LassoRanker example contains 1,463 Real variables and 105 original
assertions. Its source is pinned in z3test under
`regressions/proofs/lean/real/`, unchanged and with its upstream license.
A proof-free run reports unsat in about one second, while the no-preprocessing
clause log contains about 600,000 inferences and 39 MB of text. Replaying the
whole log in Python exceeds the small-canary budget.

The exporter now reduces large logs using native dependency annotations,
validates the dependency graph, and reconstructs the selected refutation.
Every retained step is still checked, and all original assertions remain in
the certificate. Cached normalization and literal keys avoid repeated AST
traversals. EUF cc/comm annotations are recognized without turning their
conclusions into assumptions.

This exercise exposed a native proof-trimmer defect: when adding a clause
with one unassigned literal, it failed to check whether another literal was
already true. It could therefore propagate from a satisfied clause and
produce an invalid dependency core. The minimized case is `p`, `not q`,
`p or q or r`, `not r`, `not p`; only the final `not p` contradicts the
preceding assertions. The trimmer must not propagate `r` from the satisfied
third clause. Native and external replay regressions cover this case.

The reconstructed certificate has about 67,000 nodes and 41,000 proof steps,
so a single deeply nested Lean term is unsuitable. Arithmetic proof DAGs are
outlined at shared subproofs into independently checked lemmas with explicit
input and hypothesis scopes (since 2026-10-12 every fragment above 500 steps
is outlined, and chains are also cut every 500 nested steps; see "Long
refutations in every fragment" above). Large arithmetic rewrites normalize each atom
separately, then reconstruct and/or rearrangements over abstract propositions.
This avoids sending large Boolean equivalences back through arithmetic search.

The complete reconstructed LassoRanker refutation was accepted by the pinned
Lean kernel with `--trust=0` and warnings treated as errors. The final matrix
run reports `lean-verified`, with 109 seconds for certificate production and
830 seconds for reconstruction and Lean checking. All 105 original assertions
and the input, raw log, reduced log, certificate, and checked proof hashes were
retained and verified. The generated source is approximately 89 MB, so
this is a correctness milestone, not yet an efficient large-benchmark checker.
Because this cost is unsuitable for routine CI, LassoRanker is manual-only:
neither PR CI nor scheduled/nightly builds run it. An explicit invocation of
the matrix runner selects the file and its production/checking budgets.
Automatic CI retains the small examples and minimized regressions, with their
existing budgets and strict rejection policy unchanged.

The arithmetic proof infrastructure is slightly broken and must be repaired
before milestone 3 can claim checked arithmetic. Known defects:

- **Fixed (2026-09-28), two checker-side defects and one producer defect found
  by the matrix.** The two `farkas` misses on QF_RDL `bignum_rdl2` were the
  arithmetic checker not parsing printed numerals: a replayed log carries
  non-integers as `(/ n d)`, and the checker accepted only plain numerals and
  `(- n)`, so any hint with a fractional constant was rejected (branch
  `proof-checker-numerals`). The 16 `bound` misses on QF_LIA `bignum_lia1`
  were the producer: `lar_solver::explain_implied_bound` handed every premise
  to the consumer with coefficient 1 behind a TODO, because the dependency
  flattening had lost the row coefficients. A bound on column `j` from row
  `sum_k a_k x_k = 0` uses each other column's bound with Farkas coefficient
  `|a_k / a_j|`; the bound analyzer now supplies those weights through
  `implied_bound` (branch `lp-bound-explanation-coefficients`). This is the
  second of Nikolaj's two coefficient situations, bounds derived from a
  tableau row over slack columns. After both fixes every `farkas` and `bound`
  hint in the canary set is accepted.
- `theory_lra` attaches Farkas coefficients to `th-lemma arith farkas`, but the
  coefficients can be wrong in two situations: when a lemma is reused for unit
  propagation rather than the conflict it was derived for, and when the LP
  solver derives bounds internally that do not correspond to literals and
  those bounds enter an LP explanation. The `sat.smt=true` arithmetic checker
  already re-derives `farkas` and `bound` justifications, so the first step is
  to run the matrix with that checker and with `smt.arith.validate` on the
  linear logics and measure how often each defect occurs. The fix is to explain
  only in terms of literal bounds, or to emit explicit derived-bound steps
  that the checker can replay, and to regenerate coefficients for the
  propagated orientation.
- `nla` lemmas are built at more than fifty sites across the basics, order,
  monotonicity, tangent, power, and Groebner modules, and the self-checker
  falls back to the SMT solver for them. Proposal: inventory the lemma schemas,
  certify each schema statically at build time as a parameterized theorem,
  name the schema in the `lemma_builder` output, and emit each lemma with a
  hint recording the schema and its instantiation (monomial, factors, sign, and
  bounds). The proof checker then instantiates the certified schema from the
  hint instead of calling a solver. Lemmas without a certified schema stay in
  the `unverified-fallback` class of the matrix until they are covered.

## 2026-12-29: verified legacy Boolean assumptions

The Lean Proof Checker now sends propositional `asserted / atom over Bool` and `or`
cut-outs from the legacy proof DAG to `z3check`. The normalizer matches each
leaf to the isolated source and emits a checked assumption. The closing
`unit-resolution` emits checked RUP; a negated disjunction remains one
negative literal. Other legacy rule rows remain outside this route.

## 2026-12-29: native trimming follows dependency IDs

The native trimmer emits the backward dependency closure by proof ID, not
every copy of a needed clause. Its output has no deletions, so dependencies
can refer to the first occurrence of a clause even after deletion and
reinsertion. Backward propagation still undoes every attachment and
deletion in the original log. The certificate checker and its trust boundary
are unchanged.

## 2026-12-30: verified legacy Boolean unit resolution

The Lean Proof Checker routes propositional `unit-resolution` cut-outs with one or
two units and a nonempty conclusion to `z3check`. The normalizer reads the
stated residual clause and emits a RUP step using only that inference's
premises, then checks the closing resolution separately. Asserted leaves
still have to match the isolated source. Other resolution classes remain
unrouted, and no Lean rule or trust assumption was added.

## 2026-12-30: verified legacy implication and negated conjunction assertions

The Lean Proof Checker also routes propositional `asserted / =>` and `asserted / and`
cut-outs to `z3check`. Both polarities of each connective check using the
existing source-backed assumptions and closing RUP step; all four
satisfiable mutants are rejected. This does not add support for the
corresponding rewrite steps in whole legacy proofs.

## 2026-12-30: reuse native dependency spans

The dependency core extractor reads canonical `Proof (deps ...)` bodies
as flat tokens and copies their original spans into the preamble instead
of rebuilding S-expression trees. Other definitions still use the full
parser; dependency order and the certificate checker are unchanged.

## 2026-12-30: parse retained aliases once

The span scan indexes alias names and checks definition arity without
building term trees. Retained term and hint aliases share one parse for
reference discovery and preamble rendering. Dependency order and the
certificate checker are unchanged.

## 2026-12-30: verified legacy Boolean equivalence and conditional assertions

The Lean Proof Checker routes propositional `asserted / iff` and `asserted / ite`
cut-outs to `z3check` using the existing source-backed assumptions and
closing RUP step. This does not add support for equivalence or conditional
rewrite steps in whole legacy proofs.

## 2026-12-31: stream clause-log parsing in the compiled route

The normalizer reads one top-level S-expression at a time, retaining
definitions needed by later steps rather than every command's syntax tree.
It still checks the syntax after the empty clause and starts each retry
from the original log text. On `gensys_brn805`, normalization peak RSS
fell from 240.3 MB to 195.6 MB with the same certificate size and checker
verdict. The log text remains in memory; the checker is unchanged.
`test_proof_to_lean_checker_log_reading_memory.py` covers the startup
memory bound and parsing across command lines and after the empty clause.

## 2026-12-31: verified mixed Int/Real bound propagation

The compiled route reads `to_real` as the same numeric value as its Int
operand, retaining the Real sort when reading log terms. This lets the
existing checked linear rules verify the mixed-row Real bound cut-outs
without a new certificate rule or a fresh variable for the cast.

## 2026-12-31: watched propagation in the compiled normalizer's case search

CDCL watches two literals per clause and resumes replacement scans from
the previous position, wrapping to reconsider literals freed by
backjumping. Clauses retain their original order for RUP reasons. On the
15-node startup benchmark, normalization took 3.62 → 3.15 s with zero
checker failures and the same one existing obligation. The checker and
certificate format are unchanged.

## 2026-12-31: verified closing Boolean unit resolutions

The Lean Proof Checker now also sends propositional legacy `unit-resolution`
cut-outs with one or two units and conclusion `false` to `z3check`.
The existing normalizer matches each premise to the isolated source
and emits a checked RUP step for the empty clause. Nonpropositional
closures do not reach `z3check`; the verified route can still report an
exporter's refusal as `UNSUPPORTED`. Closures with more than two units
remain unrouted.

## 2026-12-31: trace shared level-zero reasons once per native trim analysis

The native trimmer expands each level-zero assignment's justification once
per conflict analysis, keeping first-visit dependency order. The visited
set resets for each analysis because backward replay can change the
justifications. The certificate checker and trust boundary are unchanged.

## 2026-12-31: verified Tseitin equivalence over predicates

The compiled route preserves Boolean-valued uninterpreted applications as
formula nodes (`fb`), with their function symbol and argument nodes. The
existing Tseitin checks validate both ternary polarities over a predicate
operand. Predicate-result congruence and Boolean-valued array operations
remain outside this change.

## 2027-01-01: order only the selected root reasons in CDCL hints

The compiled normalizer records trail positions for level-zero
implications and sorts only the reasons each RUP hint needs. Backjumps
preserve those positions. The sparse-reason case-search pin checks both
refutations with `z3check` and caps lookup growth at 16x. At 64 and 512
gadgets, the counts dropped from 17,114 / 595,930 (34.82x growth) to
8,666 / 69,594 (8.03x).

## 2027-01-01: verified unit-reduced ITE Tseitin clauses

The compiled route proves the full clause listed in a Tseitin hint, then
checks the logged residual by reverse unit propagation. Lean Proof Checker cut-outs
keep earlier units that refute omitted disjuncts and add the negated
target only after the inference. The Boolean and integer ITE unit cases
now pass `z3check`; the checker rules are unchanged.

## 2027-01-01: read Farkas LP models in bulk

The compiled route's normalizer reads one exact SMT-LIB model per LP
instead of evaluating each multiplier separately. On 15-node startup,
normalization took 3.08 → 2.40 s with the same certificate size and
checker verdict. The checker and certificate format are unchanged.
Other inputs can produce different certificate bytes or step counts
without changing the verdict.

## 2027-01-01: verified legacy Boolean XOR assertions

The Lean Proof Checker routes positive and negated propositional `asserted / xor`
cut-outs to `z3check`. They use the existing exact source matching and
checked closing RUP step. XOR rewrites in whole legacy proofs are unchanged.

## 2027-01-01: cache signed literal classifications during CDCL theory search

The compiled normalizer classifies each signed literal once per CDCL
search, including non-arithmetic literals, and collects premises in the
current assignment order. On 15-node startup, theory classifications
fell from 636,500 to 14,008; the certificate and checker are unchanged.
The Boolean-unit cost pin checks a smaller theory refutation with
`z3check` and bounds repeated classification of unrelated units.

## 2027-01-01: verified legacy Int and Real arithmetic assertions

The Lean Proof Checker routes legacy `asserted` cut-outs in the
`atom over Int` and `atom over Real` classes to `z3check` for supported
arithmetic inputs, including positive and negated equalities. The
normalizer matches the typed proof terms to the original source and uses
existing assumption and RUP steps. Legacy arithmetic theory inferences
are unchanged.

## 2027-01-01: partition CDCL arithmetic conflicts by shared variables

The compiled normalizer tries small arithmetic components first instead
of building one Farkas LP for the whole assignment. A disequality split
can join multiple components and still needs both branches refuted.
On the 15-node startup and current-frame inputs, normalization took
2.21 → 2.01 s and 2.64 → 1.26 s, respectively. The checker and
certificate rules are unchanged.

## 2027-01-01: verified legacy binary Int distinct assertions

The Lean Proof Checker routes the native binary Int `asserted / distinct`
cut-out to `z3check`. It uses the existing exact source matching and
checked assumption and RUP steps. This does not cover the `distinct`
rewrite or the subsequent modus ponens in the full proof.

## Completed first-milestone evidence

- CMake/Ninja Release build with local Python bindings; full native build
  completed in 101.70 seconds. No legacy Python/make artifacts were present.
- 22 exporter tests passed against the local build, including exact DAG
  preservation, deep terms, escaped symbols, and command/fragment rejection.
- All 18 existing build-script tests passed with Python site packages disabled.
- Solver, Python bindings, help, and copied CMake examples were exercised.
- `boolean-unsat.proof.json` in this session's files directory contains an
  exported three-assertion refutation: 16 nodes, 12 declarations, and native
  asserted/mp/rewrite/unit-resolution steps. Its status is explicitly unverified.
