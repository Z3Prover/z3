# Neuro-Formal Audits of Z3 Source Code

[Overview](../README.md) | [Formalization](FORMALIZATION.md) | [Proof checking](PROOF_CHECKING.md)

## Purpose and scope

This activity examines selected Z3 C++ implementations using the
[formalized SMT theories](FORMALIZATION.md). An audit identifies semantic
obligations in the source, proves the corresponding laws in F*, and
records the correspondence, findings, and exclusions in a report.
It can confirm a rule, expose a bug, validate a fix, or refute a proposed
bug by showing that the actual branch conditions rule out the witness.

Source audits are independent of the proof-checker activity. Auditing code
that produces or checks proofs is still a source audit; it does not require
running the verified checker on proofs. Conversely, a proof checker can
use a formalized law without relying on an audit of its C++ implementation.

These are scoped audits, not a machine-checked refinement of all Z3 C++
code. Reports distinguish proved semantic properties from source-level
inspection, implementation bookkeeping, deferred cases, and trust
boundaries. Consult each report for detailed coverage and verification
results rather than treating a report link as blanket verification.

## Theory implementations and rewriters

| Subject | Report | Main formalization/proof modules |
|---|---|---|
| Prime finite fields: declarations, rewriting, solvers, and tactics | [Finite fields](FINITE_FIELD_REPORT.md) | [`theories/finite_field/Z3.FiniteField.Semantics.fst`](../theories/finite_field/Z3.FiniteField.Semantics.fst), [`theories/finite_field/Z3.FiniteField.Search.fst`](../theories/finite_field/Z3.FiniteField.Search.fst) |
| Sequence rewrites, regex membership/algebra, derivatives, and axioms | [Sequences and regex](SEQ_REWRITER_REPORT.md) | [`theories/seq/Z3.Seq.Rewrites.fst`](../theories/seq/Z3.Seq.Rewrites.fst), [`theories/seq/Z3.Seq.Derive.fst`](../theories/seq/Z3.Seq.Derive.fst), [`theories/regex/Z3.Regex.Membership.fst`](../theories/regex/Z3.Regex.Membership.fst), [`theories/regex/Z3.Regex.Rewrites.fst`](../theories/regex/Z3.Regex.Rewrites.fst), [`theories/seq/Z3.Seq.Axioms.fst`](../theories/seq/Z3.Seq.Axioms.fst), [`theories/seq/Z3.Seq.IndexOf.fst`](../theories/seq/Z3.Seq.IndexOf.fst), [`theories/seq/Z3.Seq.StringToInt.fst`](../theories/seq/Z3.Seq.StringToInt.fst) |
| Nested sequence extraction and concrete-string `indexof` width | [Extract/index audit](SEQ_REWRITER_EXTRACT_REPORT.md) | [`theories/seq/Z3.Seq.RewriterExtract.fst`](../theories/seq/Z3.Seq.RewriterExtract.fst), [`theories/seq/Z3.Seq.RewriterIndex.fst`](../theories/seq/Z3.Seq.RewriterIndex.fst) |
| Sequence equation solving and length coherence | [Sequence equation solver](SEQ_EQ_SOLVER_REPORT.md) | [`theories/seq/Z3.Seq.EqSolver.fst`](../theories/seq/Z3.Seq.EqSolver.fst) |
| Regex AST information and nullable computation | [Regex/AST audit](REGEX_REPORT.md) | [`theories/regex/Z3.Regex.Info.fst`](../theories/regex/Z3.Regex.Info.fst) |
| Floating-point rewriter and FP-to-BV converter | [Floating point](FPA_REPORT.md) | [`theories/fp/Z3.Fp.Rewrites.fst`](../theories/fp/Z3.Fp.Rewrites.fst), [`theories/fp/Z3.Fp.Converter.fst`](../theories/fp/Z3.Fp.Converter.fst) |
| FP rounding, conversions, NaNs, and model construction | [FP rounding follow-ups](FPA_ROUNDING_AUDIT.md) | [`theories/fp/Z3.Fp.RoundingAudit.fst`](../theories/fp/Z3.Fp.RoundingAudit.fst), [`theories/fp/Z3.Fp.RoundingBits.fst`](../theories/fp/Z3.Fp.RoundingBits.fst), [`theories/fp/Z3.Fp.ZeroSign.fst`](../theories/fp/Z3.Fp.ZeroSign.fst), [`theories/fp/Z3.Fp.NanCongruence.fst`](../theories/fp/Z3.Fp.NanCongruence.fst), [`theories/fp/Z3.Fp.NanWrap.fst`](../theories/fp/Z3.Fp.NanWrap.fst), [`theories/fp/Z3.Fp.ToRealSign.fst`](../theories/fp/Z3.Fp.ToRealSign.fst) |
| Arbitrary-precision MPF library | [MPF library](MPF_REPORT.md) | [`theories/fp/Z3.Fp.Mpf.Semantics.fst`](../theories/fp/Z3.Fp.Mpf.Semantics.fst), [`theories/fp/Z3.Fp.Mpf.Round.fst`](../theories/fp/Z3.Fp.Mpf.Round.fst), [`theories/fp/Z3.Fp.Mpf.Exact.fst`](../theories/fp/Z3.Fp.Mpf.Exact.fst) |
| Denormal `round_to_integral` bug | [Round-to-integral audit](FP_ROUND_TO_INTEGRAL_REPORT.md) | [`theories/fp/Z3.Fp.Mpf.RoundToIntegral.fst`](../theories/fp/Z3.Fp.Mpf.RoundToIntegral.fst) |
| Non-linear arithmetic solver lemmas | [NLA lemmas and real-analysis assumptions](NL_ARITH_REPORT.md) | [`theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti`](../theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti) |
| Boolean and arithmetic rewriters | [Boolean/arithmetic rewriters](BOOL_ARITH_REWRITER_REPORT.md) | [`theories/boolean/Z3.Bool.Rewriter.fst`](../theories/boolean/Z3.Bool.Rewriter.fst), [`theories/arith/Z3.Arith.Rewriter.fst`](../theories/arith/Z3.Arith.Rewriter.fst), [`theories/arith/Z3.Arith.Rewriter.Power.fst`](../theories/arith/Z3.Arith.Rewriter.Power.fst), [`theories/arith/Z3.Arith.Rewriter.Cast.fsti`](../theories/arith/Z3.Arith.Rewriter.Cast.fsti), [`theories/arith/Z3.Arith.Rewriter.Order.fsti`](../theories/arith/Z3.Arith.Rewriter.Order.fsti) |
| Bit-vector rewrites and overflow predicates | [Bit-vector rewriter](BV_REWRITER_REPORT.md) | [`theories/bv/Z3.Bv.Semantics.fst`](../theories/bv/Z3.Bv.Semantics.fst), [`theories/bv/Z3.Bv.Rewriter.fst`](../theories/bv/Z3.Bv.Rewriter.fst) |
| Datatype recognizers, accessors, updates, and equality | [Datatype rewriter](DATATYPE_REWRITER_REPORT.md) | [`theories/datatype/Z3.Datatype.Semantics.fst`](../theories/datatype/Z3.Datatype.Semantics.fst) |
| Arrays, maps, and set operations | [Array rewriter](ARRAY_REWRITER_REPORT.md) | [`theories/array/Z3.Array.Semantics.fst`](../theories/array/Z3.Array.Semantics.fst) |
| Theory-rewriter plugin survey and finite sets | [Other theory rewriters](OTHER_TH_REWRITER_REPORT.md) | [`theories/finite_set/Z3.FiniteSet.Semantics.fst`](../theories/finite_set/Z3.FiniteSet.Semantics.fst) |
| Pseudo-Boolean coefficient transformations | [Pseudo-Boolean rewriter](PB_REWRITER_REPORT.md) | [`theories/pb/Z3.PseudoBoolean.Semantics.fst`](../theories/pb/Z3.PseudoBoolean.Semantics.fst) |
| Recursive-function unfolding termination | [Recursive-function rewriter](RECFUN_REWRITER_REPORT.md) | [`theories/recfun/Z3.Recfun.Semantics.fst`](../theories/recfun/Z3.Recfun.Semantics.fst) |

## Preprocessing and proof infrastructure

These reports audit transformations and proof-producing/checking C++
infrastructure. Their formalized inference rules are also useful to the
independent [proof-checking activity](PROOF_CHECKING.md).

| Subject | Report | Main modules |
|---|---|---|
| Quantifier distribution and substitution congruence; preprocessor survey | [Simplifiers](SIMPLIFIERS_REPORT.md) | [`glue/preprocessing/Z3.Preprocessing.Simplifier.fst`](../glue/preprocessing/Z3.Preprocessing.Simplifier.fst) |
| Monotone real-variable elimination, equisatisfiability, and well-formed model reconstruction | [Monotone elimination](ELIM_MONOTONE_REPORT.md) | [`glue/preprocessing/Z3.Preprocessing.ElimMonotone.fst`](../glue/preprocessing/Z3.Preprocessing.ElimMonotone.fst) |
| Restoration of eliminated symbols and model-converter semantics | [Model reconstruction](MODEL_RECONSTRUCTION_REPORT.md) | [`glue/preprocessing/Z3.Preprocessing.ModelReconstruction.fst`](../glue/preprocessing/Z3.Preprocessing.ModelReconstruction.fst) |
| Universal instantiation and array/set-indicator witnesses | [Leibniz simplifier](LEIBNIZ_SIMPLIFIER_REPORT.md) | [`glue/preprocessing/Z3.Preprocessing.Leibniz.fst`](../glue/preprocessing/Z3.Preprocessing.Leibniz.fst) |
| `rewriter_def.h` proof production and proof smart constructors | [Rewriter proofs](PROOF_REWRITER_REPORT.md) | [`glue/proof/Z3.Proof.Semantics.fst`](../glue/proof/Z3.Proof.Semantics.fst) |
| `smt_justification.cpp`, unit resolution, modus ponens, and elimination rules | [Proof justifications](PROOF_JUSTIFICATIONS_REPORT.md) | [`glue/proof/Z3.Proof.Justifications.fst`](../glue/proof/Z3.Proof.Justifications.fst) |
| Preprocessing proof rules and pipeline composition | [Preprocessing proofs](PREPROCESSING_PROOFS_REPORT.md) | [`glue/preprocessing/Z3.Preprocessing.Proof.fst`](../glue/preprocessing/Z3.Preprocessing.Proof.fst) |
| Proof production versus omission across rewriters, simplifiers, tactics, and SMT | [Proof-omission audit](PROOF_OMISSION_AUDIT.md) | Source catalogue and follow-up fixes; no separate theory module |
| Arithmetic proof-checker preconditions and Farkas certificates | [LRA Farkas report](LRA_FARKAS_REPORT.md) | [`theories/arith/linear/Z3.Arith.Linear.Farkas.fst`](../theories/arith/linear/Z3.Arith.Linear.Farkas.fst) |

## Focused pull-request audits

The [F* NFV PR audit workflow](../../.github/workflows/fstar-nfv-audit.md)
audits selected obligations when source-changing PRs are opened or updated.
It publishes proof sources, a report, verification logs, and a hash manifest
as downloadable run artifacts, with a revision-specific PR comment linking
the evidence. Neither same-repository nor fork PR branches are modified;
artifacts expire after 30 days.
The verifier uses pinned F* and its independent released Z3 backend, not a
solver built from the PR. Only the trusted base is checked out, and PR
source is treated as data. These are advisory, scoped semantic audits:
unproved obligations and inconclusive runs do not establish correctness.

| Change | Report | Proof module |
|---|---|---|
| #11159: RTN selection in real-to-float conversion | [RTN selector audit](PR_11159_RTN_SELECT_REPORT.md) | [`theories/fp/Z3.Fp.RTNSelect.fst`](../theories/fp/Z3.Fp.RTNSelect.fst) |
| #11160: floating-point rounding for extreme integer exponents | [Extreme-exponent audit](PR_11160_MPF_EXTREME_EXP_REPORT.md) | [`theories/fp/Z3.Fp.Mpf.ExtremeExp.fst`](../theories/fp/Z3.Fp.Mpf.ExtremeExp.fst) |
| #11162: array-theory give-up for uninterpreted uses of lambdas | [Array give-up audit](PR_11162_ARRAY_GIVEUP_REPORT.md) | [`theories/array/Z3.Array.GiveUp.fst`](../theories/array/Z3.Array.GiveUp.fst) |
| #11164: ground-index array equality and MBQI | [Ground-index equality audit](PR_11164_ARRAY_GROUND_INDEX_EQ_REPORT.md) | [`theories/array/Z3.Array.GroundIndexEq.fst`](../theories/array/Z3.Array.GroundIndexEq.fst) |
| #11165: provably out-of-range substring offsets | [Sequence extract audit](PR_11165_SEQ_EXTRACT_LENGTH_PRODUCT_REPORT.md) | [`theories/seq/Z3.Seq.ExtractLengthProduct.fst`](../theories/seq/Z3.Seq.ExtractLengthProduct.fst) |
| #11180: exponentiation preprocessing, counterexamples to original bounds, and corrected real-exponent clauses | [Exponentiation audit and scope correction to the original NLA power proofs](PR_11180_POWER_REPORT.md) | [`theories/arith/power/Z3.Arith.Power.Preprocessing.fst`](../theories/arith/power/Z3.Arith.Power.Preprocessing.fst), [`theories/arith/power/Z3.Arith.Power.Saturation.fst`](../theories/arith/power/Z3.Arith.Power.Saturation.fst) |
| zwine: SMT-LIB signed integer power, guarded journal-paper rewrites/refinements, and private search phasing | [Integer exponentiation audit: standard-semantics bridge over five historical kernels, with manual C++ boundaries](ZWINE_NFV_REPORT.md) | [`theories/arith/swine/Z3.Arith.Swine.StandardPower.fst`](../theories/arith/swine/Z3.Arith.Swine.StandardPower.fst), [`theories/arith/swine/Z3.Arith.Swine.Power.fst`](../theories/arith/swine/Z3.Arith.Swine.Power.fst), [`theories/arith/swine/Z3.Arith.Swine.Refinements.fst`](../theories/arith/swine/Z3.Arith.Swine.Refinements.fst), [`theories/arith/swine/Z3.Arith.Swine.Interpolation.fst`](../theories/arith/swine/Z3.Arith.Swine.Interpolation.fst), [`theories/arith/swine/Z3.Arith.Swine.Search.fst`](../theories/arith/swine/Z3.Arith.Swine.Search.fst), [`theories/arith/swine/Z3.Arith.Swine.Prime.fst`](../theories/arith/swine/Z3.Arith.Swine.Prime.fst) |
| #11296 / issue #11295: branch-dependent store-index deduplication in array conflicts | [Array index-dependency audit](PR_11296_ARRAY_INDEX_DEPENDENCIES_REPORT.md) | [`theories/array/Z3.Array.IndexDependencies.fst`](../theories/array/Z3.Array.IndexDependencies.fst) |
| #12521 / issue #12483: pb2bv totalizer bounds at or above the coefficient sum | [pb2bv totalizer audit](PR_12521_PB2BV_TOTALIZER_REPORT.md) | [`theories/pb/Z3.PseudoBoolean.Pb2bvTotalizer.fst`](../theories/pb/Z3.PseudoBoolean.Pb2bvTotalizer.fst) |
| #12512 / issue #12345: sign of rounded coefficients in pb_solver `round_to_one` | [PB round-to-one audit](PR_12512_PB_ROUND_TO_ONE_REPORT.md) | [`theories/pb/Z3.PseudoBoolean.ResolveRounding.fst`](../theories/pb/Z3.PseudoBoolean.ResolveRounding.fst) |

For proof-leaf tagging experiments and checker coverage measurements,
see [proof-checking experiments](PROOF_CHECKING.md#experiments-and-coverage).
