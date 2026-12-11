# Formalization of SMT Theories

[Overview](../README.md) | [Source audits](SOURCE_AUDITS.md) | [Proof checking](PROOF_CHECKING.md)

## Purpose and relationship to the other activities

This activity defines abstract semantics for SMT expressions and theory
values, then proves semantic laws in F*. The models do not depend on Z3's
internal C++ types. They provide a shared mathematical foundation for two
independent consumers: Neuro-Formal source audits and verified proof
checkers. A semantic lemma can support either activity without requiring
the other.

Some modules combine a theory model and its lemmas; others separate them
into `Theory`, `Rewrites`, or interpretation modules. Reports often describe
the foundational model together with an application to source auditing or
proof checking; the links below identify those shared resources, not a
dependency on the corresponding application.

## Foundations and theory library

| Area | Main modules | Related reports |
|---|---|---|
| Expressions and evaluation | [`ast/Z3.Ast.Syntax.fst`](../ast/Z3.Ast.Syntax.fst): sorts, declarations, expressions, well-formedness, environments, interpretations, and evaluation; [`theories/boolean/Z3.Bool.Semantics.fst`](../theories/boolean/Z3.Bool.Semantics.fst): basic-family operator classification | [Regex/AST](REGEX_REPORT.md), [simplifier primitives](SIMPLIFIERS_REPORT.md) |
| Checker operator vocabulary | [`ast/Z3.Ast.Tags.fst`](../ast/Z3.Ast.Tags.fst): transport tags independent of concrete semantic carriers | [Proof-checking architecture](PROOF_CHECKING.md) |
| Carrier-independent clausal soundness | [`glue/proof/Z3.Proof.ClausalSemantics.fst`](../glue/proof/Z3.Proof.ClausalSemantics.fst): clauses and unit resolution over ghost truth valuations | [Proof-checking architecture](PROOF_CHECKING.md) |
| Carrier-independent observational soundness | [`glue/proof/Z3.Proof.Observation.Semantics.fst`](../glue/proof/Z3.Proof.Observation.Semantics.fst): agreement over scoped ghost denotations; [`glue/proof/Z3.Proof.Observation.Soundness.fst`](../glue/proof/Z3.Proof.Observation.Soundness.fst): abstract-carrier proof theorem | [Proof-checking architecture](PROOF_CHECKING.md) |
| Carrier-independent syntax | [`glue/proof/Z3.Proof.Clause.fst`](../glue/proof/Z3.Proof.Clause.fst), [`theories/datatype/Z3.Datatype.Syntax.fst`](../theories/datatype/Z3.Datatype.Syntax.fst), and [`ast/Z3.Ast.Scope.fst`](../ast/Z3.Ast.Scope.fst): canonical clause construction, datatype recognition, and expression scoping without legacy semantic values | [Proof-checking architecture](PROOF_CHECKING.md) |
| Sort-indexed semantic values | [`theories/datatype/Z3.Datatype.Value.fst`](../theories/datatype/Z3.Datatype.Value.fst): well-sorted constructor trees over parameterized carriers; [`semantics/Z3.Semantics.Model.fst`](../semantics/Z3.Semantics.Model.fst): structural carriers including nested arrays | [Sort and expression model plan](SORT_EXPRESSION_MODEL_PLAN.md) |
| Boolean and arithmetic laws | [`theories/boolean/Z3.Bool.Rewriter.fst`](../theories/boolean/Z3.Bool.Rewriter.fst), [`theories/arith/Z3.Arith.Rewriter.fst`](../theories/arith/Z3.Arith.Rewriter.fst), [`theories/arith/Z3.Arith.Rewriter.Power.fst`](../theories/arith/Z3.Arith.Rewriter.Power.fst), [`theories/arith/Z3.Arith.Rewriter.Cast.fsti`](../theories/arith/Z3.Arith.Rewriter.Cast.fsti), [`theories/arith/Z3.Arith.Rewriter.Order.fsti`](../theories/arith/Z3.Arith.Rewriter.Order.fsti), [`theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti`](../theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti) | [Boolean/arithmetic](BOOL_ARITH_REWRITER_REPORT.md), [non-linear arithmetic and its assumptions](NL_ARITH_REPORT.md) |
| Real exponentiation | [`theories/arith/power/Z3.Arith.Power.Preprocessing.fst`](../theories/arith/power/Z3.Arith.Power.Preprocessing.fst), [`theories/arith/power/Z3.Arith.Power.Saturation.fst`](../theories/arith/power/Z3.Arith.Power.Saturation.fst), using `FStar.Math.Pow` for positive-base real powers | [Power bounds, counterexamples, and remaining analysis boundary](PR_11180_POWER_REPORT.md) |
| Exact linear arithmetic | [`theories/arith/linear/Z3.Arith.Linear.Semantics.fst`](../theories/arith/linear/Z3.Arith.Linear.Semantics.fst), [`theories/arith/linear/Z3.Arith.Linear.Syntax.fst`](../theories/arith/linear/Z3.Arith.Linear.Syntax.fst), [`theories/arith/Z3.Arith.Polynomial.fst`](../theories/arith/Z3.Arith.Polynomial.fst) | [Arithmetic certificates (historical unindexed model)](ARITHMETIC_CERTIFICATE_REPORT.md) |
| Arrays | [`theories/array/Z3.Array.Semantics.fst`](../theories/array/Z3.Array.Semantics.fst): extensional arrays, select/store, maps, and set operations | [Array theory and rewrites](ARRAY_REWRITER_REPORT.md) |
| Bit-vectors | [`theories/bv/Z3.Bv.Semantics.fst`](../theories/bv/Z3.Bv.Semantics.fst), [`theories/bv/Z3.Bv.Rewriter.fst`](../theories/bv/Z3.Bv.Rewriter.fst), using `FStar.UInt` | [Bit-vector laws and overflow predicates](BV_REWRITER_REPORT.md) |
| Datatypes and recursive functions | [`theories/datatype/Z3.Datatype.Semantics.fst`](../theories/datatype/Z3.Datatype.Semantics.fst), [`theories/recfun/Z3.Recfun.Semantics.fst`](../theories/recfun/Z3.Recfun.Semantics.fst) | [Datatypes](DATATYPE_REWRITER_REPORT.md), [recursive-function termination](RECFUN_REWRITER_REPORT.md) |
| Finite fields | [`theories/finite_field/Z3.FiniteField.Semantics.fst`](../theories/finite_field/Z3.FiniteField.Semantics.fst), [`theories/finite_field/Z3.FiniteField.Search.fst`](../theories/finite_field/Z3.FiniteField.Search.fst) | [Field operations, polynomial reasoning, and finite search](FINITE_FIELD_REPORT.md) |
| Finite sets and pseudo-Boolean constraints | [`theories/finite_set/Z3.FiniteSet.Semantics.fst`](../theories/finite_set/Z3.FiniteSet.Semantics.fst), [`theories/pb/Z3.PseudoBoolean.Semantics.fst`](../theories/pb/Z3.PseudoBoolean.Semantics.fst) | [Finite sets](OTHER_TH_REWRITER_REPORT.md), [pseudo-Boolean laws](PB_REWRITER_REPORT.md) |
| Sequences and regular expressions | [`theories/seq/Z3.Seq.Semantics.fst`](../theories/seq/Z3.Seq.Semantics.fst), [`theories/regex/Z3.Regex.Semantics.fst`](../theories/regex/Z3.Regex.Semantics.fst), [`theories/regex/Z3.Regex.ExprTheory.fst`](../theories/regex/Z3.Regex.ExprTheory.fst), [`theories/seq/Z3.Seq.StringToInt.fst`](../theories/seq/Z3.Seq.StringToInt.fst) | [Sequence/regex laws](SEQ_REWRITER_REPORT.md), [regex AST semantics](REGEX_REPORT.md), [sequence equations](SEQ_EQ_SOLVER_REPORT.md) |
| Floating point | [`theories/fp/Z3.Fp.Semantics.fst`](../theories/fp/Z3.Fp.Semantics.fst), [`theories/fp/Z3.Fp.Converter.fst`](../theories/fp/Z3.Fp.Converter.fst), [`theories/fp/Z3.Fp.Mpf.Semantics.fst`](../theories/fp/Z3.Fp.Mpf.Semantics.fst), [`theories/fp/Z3.Fp.Mpf.Round.fst`](../theories/fp/Z3.Fp.Mpf.Round.fst), [`theories/fp/Z3.Fp.Mpf.Exact.fst`](../theories/fp/Z3.Fp.Mpf.Exact.fst) | [Floating-point semantics](FPA_REPORT.md), [MPF semantics and rounding](MPF_REPORT.md) |
| Substitution, quantifiers, and model reconstruction | [`glue/preprocessing/Z3.Preprocessing.Simplifier.fst`](../glue/preprocessing/Z3.Preprocessing.Simplifier.fst), [`glue/preprocessing/Z3.Preprocessing.ModelReconstruction.fst`](../glue/preprocessing/Z3.Preprocessing.ModelReconstruction.fst), [`glue/preprocessing/Z3.Preprocessing.Leibniz.fst`](../glue/preprocessing/Z3.Preprocessing.Leibniz.fst) | [Simplifier primitives](SIMPLIFIERS_REPORT.md), [model reconstruction](MODEL_RECONSTRUCTION_REPORT.md), [Leibniz instantiation](LEIBNIZ_SIMPLIFIER_REPORT.md) |

Proof calculi and certificate semantics build on these foundations; their
modules and reports are indexed on the [proof-checking page](PROOF_CHECKING.md).

## Transition terms and regex equivalence certificates

[`util/Z3.Util.PredicateAlgebra.fst`](../util/Z3.Util.PredicateAlgebra.fst),
[`theories/regex/Z3.Regex.TransitionTerm.fst`](../theories/regex/Z3.Regex.TransitionTerm.fst), and
[`theories/regex/Z3.Regex.Certificate.fst`](../theories/regex/Z3.Regex.Certificate.fst) start a representation-level
counterpart to the [Lean development](https://doi.org/10.5281/zenodo.23383207)
(revision `45f8abb5aab735d18df4489ef3d1aec36b746830`).
They complement `theories/seq/Z3.Seq.Derive.fst`, whose derivative laws are denotational.

The predicate interface separates Boolean interpretation laws from a sound,
potentially incomplete emptiness test. Only established emptiness permits
pruning. A negative test result means "not established", including unknown;
it does not assert satisfiability. `never_empty` is a sound conservative
implementation. Predicate representations need not obey Boolean identities
syntactically, and no finite alphabet or predicate ordering is assumed.

Transition terms have generic leaves, evaluation, substitution (`bind`), and
unary/binary lifting. Evaluation is proved to commute with these operations.
Guard-relative restriction preserves evaluation on the guard. The leaf checker
checks every branch not proved infeasible, preserving exhaustive alphabet
coverage even with an incomplete emptiness test.

The certificate is a finite list of states with proposed class labels. The
checker compares each state with its class representative, checking nullability
and symbolic successor classes. Conflicting duplicate labels and missing
nonidentical successors fail. Identical successor states need no table entry.
No union-find data structure, merge history, worklist invariant, or producer
termination theorem is trusted. A `false` result rejects the supplied certificate;
it is not evidence that the languages differ.

`lemma_check_equivalence_sound` proves acceptance implies language equivalence,
using the existing `Z3.Regex.Semantics.lang` and `equiv`. Its explicit hypotheses are
the predicate algebra laws, soundness of the emptiness test, and the supplied
state implementation's nullability and one-symbol derivative laws. Its word
induction handles cyclic certificates without a finiteness theorem for the
producer's derivative closure.

This is a generic, executable checker with a conditional semantic soundness
theorem, **not yet a checker for native Z3 regex output**. A concrete regex-state
implementation, its semantic proofs, guard backends, certificate serialization,
and native proof integration remain to be supplied. Ordered ITE merging,
canonicalization, and optimized bisimulation shortcuts are not modeled.
This layer alone does not certify complete SMT SAT models or UNSAT proofs.

[`theories/regex/Z3.Regex.CertificateTests.fst`](../theories/regex/Z3.Regex.CertificateTests.fst) supplies an inhabited
Boolean-alphabet derivative system, a second system interpreted directly using
`re_empty`/`re_full`, and tests cyclic equivalence certificates,
infeasible branches, conservative unknown handling, and malformed/incomplete
certificates. These modules are verification-only entries in
`tools/checker_modules.json`; they are not added to the existing native checker's
extraction or acceptance route. Run the shared harness with `-RunTests` to
include them.

## Bounded Boolean equivalence

[`theories/boolean/Z3.Bool.TruthTable.fst`](../theories/boolean/Z3.Bool.TruthTable.fst) is a verified semantic
procedure over `Z3.Ast.Syntax.expr`, with executable entry point:

```fstar
bounded_bool_equiv :
  depth:nat -> width:nat -> s:Z3.Ast.Syntax.expr -> t:Z3.Ast.Syntax.expr -> bool
```

It recognizes constants, n-ary `and`/`or`/`xor`, unary `not`, and binary
`implies`/Boolean `eq` using `Z3.Bool.Semantics.decl_kind_of` tags in
`func_decl.interp`, not declaration names. This basic-family encoding is
distinct from the `Z3.Ast.Tags` proof-checker tag encoding. Declaration
domains, ranges, arities, parameters, and argument sorts must match.
Malformed or unrecognized applications, non-Boolean equality, variables,
and quantifiers are opaque; quantifier bodies are not traversed.
Nonidentical non-Boolean inputs return `false`.

`depth` bounds candidate discovery and connective expansion.
`candidate_nodes` visits the outer structure up to and including that
depth, without entering opaque nodes. `common_boundaries` intersects the
two candidate sets by structural equality. Each Boolean skeleton stops
at its first shared candidate, even if it appears at different depths
in the two inputs. Constants remain constants rather than boundaries;
unmatched nodes at the depth cutoff become opaque atoms.
`cut_with_boundaries` also supports a supplied boundary list, with
`lemma_cut_at_boundary` proving selected nodes atomic.

For example, depth 3 compares `(and (or (and A y) z) y)` with
`(and y (or A z))` using just the shared atoms `A`, `y`, and `z`, even
when `A` is arbitrarily deep.

`width` caps distinct atoms in the combined frontier, not discovered
candidates or internal AST nodes. The checker streams at most `2^width`
truth-table rows, using the same assignment for both inputs and stopping
at the first disagreement. Identical expressions succeed immediately,
even with zero bounds. Discovery is depth-bounded, not breadth-bounded;
structural equality can still inspect deep subtrees because the AST has
no constant-time node-identity operation.

`lemma_bounded_bool_equiv_sound` proves that success implies equal
`Z3.Ast.Syntax.eval` results under any interpretation and environment
satisfying `boolean_semantics`: ordinary Boolean evaluation laws and a
faithful Boolean representation. This is a semantic contract, not an
assumption that the checker is correct or the inputs equivalent.
`boolean_interpretation` constructs such an interpretation from a fallback,
`lemma_boolean_interpretation_semantics` proves its contract, and
`lemma_bounded_bool_equiv_boolean_sound` specializes soundness to it.
These proofs use no axioms or admitted obligations.

`false` means equivalence was not established, not necessarily that the
inputs differ. Bounds and opaque boundaries can lose semantic
relationships: freezing `A = (or p q)` prevents establishing
`(or A p) = A` when `A` and `p` are treated as independent atoms.

[`theories/boolean/Z3.Bool.TruthTableTests.fst`](../theories/boolean/Z3.Bool.TruthTableTests.fst) covers the
connectives, empty n-ary operations, malformed/opaque expressions,
budget exhaustion, shared boundaries at unequal depths, deep shared
subtrees, and native evaluation soundness. Use the shared verification
command in the [overview](../README.md).
