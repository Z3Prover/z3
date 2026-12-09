# Certified arena rewrite progress

This report tracks migration from native arena rewriting to generated,
F*-verified rule producers. It covers Basic/Arithmetic identities and the BV
identity, structural, comparison, shift, conversion, overflow and division groups. Certification of
a group does not imply complete parity with every native rule or parameter.

## Integration with master's sort-indexed checker

The master merge retires the untyped checker rather than restoring it. The
focused arithmetic and BV checkers now prove equality of sort-indexed values
using `Z3SortedArithmetic` and `Z3SortedBv`. The arithmetic route is integrated
into `Z3SortedProof` for closed expressions; unsupported leaves remain proof
obligations. Generated arena producers and their extracted C are unchanged.

The focused arithmetic port handles Int polynomial equivalence, checked bound
rounding, indivisible integer equations, binary distribution/factoring, and
bounded matching application contexts. It preserves all eight original
Int-sorted positive fixtures and three negative fixtures. It does not port
the retired wrapper's generic Real/product-sign acceptance; master's separate
typed Real routes remain available. This is not a claim of identical acceptance
for every formula handled by the retired checker.

Duplicate-preserving modular-sum matching now lives in `Z3BvSyntax`, with its
value-preservation proof in `Z3SortedBv`; `Z3BvAddNormalize` is retired.
The focused BV wrapper uses master's word rewrites, modular sums, and a proved
multiply-by-one identity. It retains the eight positive/four negative AST
fixtures and four positive/three negative generated-plan fixtures, but does
not claim the entire retired BV wrapper's acceptance breadth.

Strict F* verification passes for both focused checkers, the BV multiset
theorem/tests, both Pulse fixture modules, `Z3SortedProof`, and its complete
test module, including a valid distribution node and an invalid target that
must remain an obligation. Array, NNF/ITE, and conditional-definition proofs
in the dependency closure needed explicit sort/recognizer facts and branch-local
reasoning; their executable checks and semantic contracts are unchanged.
Focused and full sorted-kernel Custard OCaml extraction pass; the emitted
kernel dispatches to the focused arithmetic checker, and the focused modules'
runtime dependencies respect the build order. Six real F* carrier
dependency regressions pass, including isolation from retired models.
Verification uses F* 2026.12.06 with `--warn_error @1..999` and the native Linux
checkout Z3 5.5.0 backend built at `ff227920a`, not a newly rebuilt merged Linux
solver. No admissions, warning suppression, or weakened semantic contracts
are used. No rebuilt native OCaml executable or fresh corpus replay is claimed.

The merged Windows build of `shell`, `test-z3`, and
`build_z3_python_bindings` succeeds. All **152 default native test modules
pass**, with zero failures; CLI version/help and satisfiable-model checks and
the checkout Python binding/model smoke also pass. Forty-six arena test
constructor calls were migrated to master's `ast_config` API without changing
their proof modes. Current logs and verified-source hashes are under
`build\arena-master-port`; the proof verification/extraction workspace is on
the native Linux filesystem to avoid Windows/WSL solver-pipe stalls.

## Arithmetic and BV executable/proof-checker expansion (pre-merge validation)

The following measurements and legacy checker references describe the completed
pre-merge campaign. The integration above supersedes its checker architecture
and proof-model boundaries, not its producer application counts.

This round adds native subset-of-summands factoring under `hoist_mul`,
positive integral power comparisons against zero, and fixed nonzero arithmetic
right shifts below the operand width. The BV lowering agrees with the legacy
`mk_bv_ashr` rule: replicate the sign bit, then concatenate the retained slice.

The generated arithmetic producer now additionally certifies `x-x`,
`x+(-x)`, `(-x)+x`, representable Int32 literal addition/subtraction/
multiplication/negation, and left-literal distribution over a binary sum.
These apply to Int and integral-valued Real numerals. Int32 restricts literal
recognition and result construction, not the mathematical Int/Real semantics.
Int64 intermediates guard every literal operation; unrepresentable results
fail closed. Plans 302 and 303 construct the numeral or distributed products
without calling a native rewriter.

BV plan 148 / internal rule 248 certifies `bvashr(x,k)` for `0<k<width`,
with sign replication and extraction interpreted independently of the producer.
Its checked applicability binds the source, amount, width, opcode, operands,
and all unused plan fields. Widths and declaration parameters retain the
existing native representability guards. Shift-by-zero and overshift continue
to use the already-certified rules; symbolic amounts still fall back.

### Proof certificates are measured separately

`Z3FocusedArithmeticRewrite` checks arithmetic/integer normalization, product
sign rewrites, and changed leaves inside matching application contexts, with
depth fuel 64 at the Pulse entry point. Its semantic theorem is wired into
`Z3UnifiedProof`. `Z3FocusedBvRewrite` combines checked BV leaf rewrites with
modular-sum normalization, guarding both input trees at 512 occurrences.
`Z3BvAddNormalize` now checks a multiset of opaque summands instead of their
sequence: permutation is supported, but dropped/duplicated/substituted atoms
are rejected. Its removal-based algorithm is quadratic in the bounded number
of summands and has a value-preservation proof.

The Pulse entry points refine those executable checks. The BV Pulse tests
also check actual generated shift plans through the independent applicability
checker and its universal source/plan theorem. This is separate from checking
AST proof leaves: the focused AST BV fragment does **not** gain arithmetic-right
shift syntax merely because the arena plan is certified. Failed plans are not
accepted as rewrite evidence.

### Validation and measured coverage

| Check | Result |
|---|---|
| Direct arithmetic producer applications | 68 accepted; 32 native-fallback controls |
| Existing/expanded direct BV inventory | 554 accepted; 17 native-fallback controls |
| Focused BV shift suite, proofs off/on | 20 accepted; 8 native-fallback controls |
| Arithmetic AST certificates through Pulse | 8 accepted; 3 rejected |
| BV AST certificates through Pulse | 8 accepted; 4 rejected |
| BV generated-plan certificates through Pulse | 4 accepted; 3 rejected |
| Integrated `Z3UnifiedProof` kernel | Strict verification; all verification conditions discharged |
| Default native unit suite | 151 modules passed; 0 failed |
| Checker scope/registration tests | 14 passed; 4 platform-dependent tests skipped |

These are test instances, not distinct rules or percentages of all rewriter
code. The 68 arithmetic instances exercise 17 source patterns across Int/Real
and proofs off/on; the focused arithmetic Pulse fixtures are Int-sorted.
The focused BV shift cases overlap the larger BV inventory and must not be
added to it as unique-rule coverage. The BV plan cases include width-one
overshift plus the new below-width rule at widths 4, 65 and 256.

Strict verification uses F* 2026.12.06 (Linux AArch64 under WSL), bundled Pulse,
checkout Z3 5.5.0, and `--warn_error @1..999`. The producer driver
`fstar\tools\build_arena_pilot.py` verifies all 11 producer/proof/test modules,
extracts four C units, and checks shared ABI, statelessness and SHA-256
provenance. Its `--check` mode replays byte-identical extraction. Focused
checker semantic proofs, arithmetic/BV Pulse suites, modular-sum regressions,
and the existing Pulse proof-calculus suite are verified separately.

The integrated `Z3UnifiedProof` kernel also passes strict verification with
`--z3rlimit 100`. Producer generation/replay and the focused suites use the
Windows checkout solver. The final kernel check uses a native Linux build of
the same checkout at `build\arena-certified-expansion\linux-smt\z3`, avoiding
a Windows/WSL SMT pipe stall on the large final proof obligation. No warning
suppression, admissions, or weakened model assumptions are introduced.

Native validation builds `shell`, `test-z3`, and `build_z3_python_bindings`,
runs `build\test-z3.exe /a`, then checks CLI version/help, a satisfiable Int
formula with a model, and Python solving from `build\python`. Local logs are
under `build\arena-certified-expansion`, including
`native-all-tests.log`, `rewriter-pulse-verification.log`,
`bv-regeneration-final.log`, `regeneration-check.log`, and
`unified-linux-verification.log`.
The optional determinism linter was not run: this Windows build has neither
a built linter plugin nor clang-tidy available. No rebuilt OCaml checker or
fresh full SMT-LIB corpus replay is claimed.

These are schema/application-test coverage results, not instrumented C++/C
line or branch coverage and not a complete legacy-rule census. Native parity
tests do not certify the corresponding producer code. Full polynomial
normalization, arbitrary rational/algebraic literal evaluation, general
division/modulus/casts/powers/transcendentals, and most arithmetic native
fallbacks remain outside the generated arithmetic reducer. BV coefficient
collection, general numeral folding, and many equality/comparison heuristics
also retain native fallback; modular-sum certificates do not collect duplicate
atoms into coefficients or normalize arbitrary products.

Producer theorems assume faithful native AST snapshots and correct native
interpretation of emitted plans. Proof-leaf theorems assume the existing
numeric/BV/Boolean model contracts. Extraction, the plan interpreter, the
native bridge, and the previously documented global untyped-model foundation
gap remain trust boundaries; no unconditional SMT-LIB soundness or complete
proof-corpus certification is claimed.

## Architecture and acceptance criteria

`arena_rewriter` owns separate family-indexed native and certified registries.
Certified `reduce` runs first; success bypasses native reduction. Failure rolls
back that attempt's allocations before fallback. Equality additionally tries
the operand sort family's certified equality hook.

Generated reducers inspect fresh node views and return construction plans.
`certified_rewrite_builder` interprets plans without calling native rewriters.
The BV reducer filters candidates through an independent applicability/binding
checker and its universal source/plan soundness theorem. Candidates without a
semantic certificate fail closed and retain native fallback.
The source application's declaration name annotates `replace`; proof objects
are built only during node-local proof reconstruction. Internal rule IDs are
not proof-label names.

A rule is complete only when its matching/plan checks and semantic schema are
strictly verified in F*, its generated C passes provenance checks, and native
tests establish the actual source/result identity, proof reconstruction and
rollback behavior. A plan-range refinement alone is **not** semantic
certification.

## Previously completed pilot

| Module | Certified schema | Status |
|---|---|---|
| Basic | Boolean double negation | Complete |
| Arithmetic | Binary Int/Real zero elimination | Complete |
| Arithmetic | Positive Int32 coefficient/bound rounding, with representable result | Complete |
| BV | Full-width extraction | Complete |

The pilot's strict F* verification, stateless C11 build, two arena suites,
SMT/CLI/Python smoke tests and byte-identical extraction passed before this
expansion. Rounding excludes the unrepresentable `a=1, b=INT32_MIN` result.

## Basic and Arithmetic identity expansion

This section records the earlier identity-only stage; the expansion above
supersedes its literal/distribution limits.

The following additional schemas have generated producers guarded by independent
source/plan binding checks in their respective F* modules. Their soundness
theorems prove equality of source and returned-plan values for every faithful
valuation; the producer refinements and `lemma_reduce_extension_*` theorems
connect those checks to the actual emitted plans. Boolean valuations are Boolean
functions of node IDs; arithmetic valuations use unbounded mathematical integers
or reals. Literal and nested-negation facts are explicit snapshot obligations,
not assumptions about a proposed rewrite. The existing pilot proofs are unchanged.

### Basic (Boolean operands/results only)

| Source schema | Certified result |
|---|---|
| `not true`, `not false` | `false`, `true` |
| Binary `and(x,x)`, `or(x,x)` | `x` |
| Binary `and(x,true)`, `and(true,x)` | `x` |
| Binary `and(x,false)`, `and(false,x)` | `false` |
| Binary `or(x,false)`, `or(false,x)` | `x` |
| Binary `or(x,true)`, `or(true,x)` | `true` |
| Binary `xor(x,x)` | `false` |
| Binary `xor(x,false)`, `xor(false,x)` | `x` |
| `implies(x,x)`, `implies(false,x)`, `implies(x,true)` | `true` |
| `implies(true,x)` | `x` |
| Boolean `ite(true,x,y)`, `ite(false,x,y)` | `x`, `y` |
| Boolean `ite(c,x,x)` | `x` |

### Arithmetic (both Int and Real)

| Source schema | Certified result |
|---|---|
| Binary `x * 1`, `1 * x` | `x` |
| Binary `x * 0`, `0 * x` | The existing zero operand |
| Binary `x - 0` | `x` |
| Unary `-(-x)` | `x` |
| Unary `-0` | The existing zero operand |

All new checks validate current node IDs, child bindings, sorts, arities and
parameter counts. They return only existing arena nodes or the existing Boolean
constant construction recipe. There are no new arithmetic constructors, AST
construction/export/import calls, native-rule invocations or parameter overrides
in reduction. Rules without an accepted checked plan fail closed to native
fallback. Internal IDs 300/301 identify these groups, not individual schemas or
proof labels; declaration names still label deferred rewrite proofs.

Limits: Boolean ITEs only; no n-ary AND/OR/XOR/MUL expansion, complemented operand
cancellation, XOR-with-true, implication-with-false consequent, general numeral
folding, arithmetic coefficient collection, or non-Boolean ITE certification is
claimed. The separate `Z3ArenaPilot.check` API still checks only the four original
pilot schemas; the expanded reducers have their own checked-plan predicates and
semantic theorems.

Validation for this expansion uses the unchanged strict
`fstar\tools\build_arena_pilot.py` harness, F* v2026.12.06 Custard and the
checkout's Z3 5.5.0 backend, with `--warn_error @1..999`. The complete eleven-module
replay, including positive/malformed-view/wrong-plan regression controls, and
four-module C extraction preserve the shared ABI, statelessness and SHA-256
provenance checks. Unchanged BV dependency caches are reused, not replaced with
unchecked assumptions. Artifacts are under `build\arena-certified-expansion`.
The focused native regression source is
`src\test\arena_certified_expansion.cpp`; it is registered in the regular
unit-test suite and passes with the integrated native plugins.

The isolated Windows ARM64 regression runner passes **72 direct certified
applications and 28 native-fallback controls**, across proof-enabled/disabled
modes. It checks the exact source/result, declaration-name proof labels,
proof-checker acceptance, arena invariants, rollback and unchanged AST counts
and arena import/export/materialization counters during `reduce`. The generated
Basic/Arithmetic units compile as C11. A separate generated-C differential run
passes 428 semantic instances from 102 accepted snapshots and 408 malformed-view
rejections. All 20 provenance hashes match. Independent strict re-extraction of
both expanded modules produces four byte-identical C/header files. These counts
are tests of the schemas above, not additional certified rules or a rerun of the
historical BV inventory. The parent integration owns the full CMake build and
test registration; the isolated runner links existing library objects with fresh
generated reducers and the updated view adapter, without building global targets.

Exact strict regeneration command from a Windows PowerShell at the checkout root
(the installed Custard toolchain is a Linux executable run through WSL):

```powershell
@'
from pathlib import Path
import subprocess
r = Path.cwd()
p = lambda *parts: str(r.joinpath(*parts))
subprocess.run([
    'python3', p('fstar', 'tools', 'build_arena_pilot.py'),
    '--fstar', p('build', 'arena-pilot', 'tools', 'fstar', 'bin', 'fstar.exe'),
    '--smt', p('build', 'z3.exe'),
    '--build-dir', p('build', 'arena-certified-expansion')
], check=True)
'@ | wsl --exec python3 -
```

The final harness line is `Verified certified reducers, extracted C, and
provenance agree.` The persistent isolated native runner is
`build\arena-certified-expansion\focused.exe`; after parent test registration,
the normal command is `build\test-z3.exe arena_certified_expansion`.

## BV expansion inventory

The planned expansion below is **complete**. The full gated inventory passes
**548 of 548 direct certified native applications**, with zero missing cases,
plus ten configured-div0 controls. This completes the planned schemas, not every
legacy BV rewrite. The batch sections retain the earlier measurements as history.

| Group | Implemented certified coverage | Unported native patterns |
|---|---|---|
| Identities | Double complement/negation; zero-length extensions; add/subtract zero; multiply one/zero; shifts by zero; rotations by width multiples; repeat once | General literal evaluation |
| Bitwise/constants | AND/OR idempotence; self-XOR; zero/all-ones identities and absorbers; complementary operands; NOT of zero/all-ones; NAND/NOR/XNOR expansion | General numeral combinations; full n-ary duplicate/complement cancellation and sorting |
| Polynomial organization | First-child associative flattening of add/multiply; subtraction to add-negation; negation distribution over addition | Arbitrary-position flattening; coefficient collection, monomial merging/sorting, factoring and `mul2concat` |
| Slicing/concat | Nested extracts; extracts of concat including crossing slices; adjacent extract merging; first-child concat flattening; extract through ITE and selected operators | Numeral concat/extract folding and arbitrary-position concat merging |
| Extensions/repeat | Same-kind fusion; sign extension of a positive zero extension; expansion to concat/fill; low and crossing extracts; repetition expansion | General numeral extension folding |
| Comparisons/equality | Signed/unsigned reflexivity and bound cases; strict/greater normalization; negated equality; concat equality splitting; width-one equality | General numeral comparison/equality folding |
| Shifts/rotates | Symbolic constant logical shifts; oversized logical/arithmetic shifts; constant rotations and extended rotations | Nonzero constant arithmetic-shift evaluation; arbitrary-size rotate-amount literals |
| Bit predicates/constructors | Bit2bool through extract/NOT/concat/ITE/bitwise operators/MKBV; MKBV expansion; comparison and reduction-bit constructors; carry/XOR3 expansion | General numeral bit evaluation |
| Int/BV conversions | Int2bv round trips at equal/narrow/wider widths; distribution over add/multiply/subtract/negation; signed-to-int sign case; unsigned concat-to-int | General numeral conversion folding |
| Division/remainder | Divisor one/minus-one/zero; unsigned powers of two; regular-to-internal division; configured div0 conditional lowering | General constant quotient/remainder evaluation and further algebraic simplifications |
| Overflow | Negation/division overflow; unsigned add/subtract; signed add/subtract sign formulas; widened unsigned/signed multiplication predicates | General constant evaluation |

All groups retain native fallback for unported patterns. No legacy AST rewriter
is invoked by the generated producer or plan interpreter.

### Certified BV rule schemas

The following is the current schema catalog, checked against
`fstar\Z3ArenaBvRewriter.fst` and the construction-plan interpreter in
`src\ast\arena\certified_rewrite_builder.cpp`. The **548 applications are test
instances, not 548 distinct rules**. A schema can cover several operators,
operand orders, widths or arities; multiple schemas can share a plan/rule ID.
Every entry remains subject to the independent certificate checker, the width
and geometry guards, and the parameter gates listed below.

Notation: `x`, `y` are width-`w` bit-vectors unless stated otherwise; `0`, `1`
and `ALL` are width-indexed constants, with `ALL = 2^w-1`. BV arithmetic is
modulo `2^w`. `~x` is bitwise NOT, `-x` is BV negation, `x[h:l]` is an inclusive
slice, and `++` concatenates high bits before low bits. `bit_i(x)` returns a
Boolean; `sign(x) = bit_(w-1)(x)`. `MIN`/`MAX` denote the signed or unsigned
bounds appropriate to the comparison. `zext_k`/`sext_k` add `k` bits.

#### Arithmetic and associative organization

| Source schema | Certified result |
|---|---|
| `-(-x)` | `x` |
| `x + 0`, `0 + x`, `x - 0` | `x` |
| `x * 1`, `1 * x` | `x` |
| `x * 0`, `0 * x`, `x - x` | `0` |
| `x - y` | `x + (-y)` |
| `-(x_1 + ... + x_n)` | `(-x_1) + ... + (-x_n)` |
| `op(op(xs...), ys...)`, first-child nesting | `op(xs..., ys...)`, for BV add/multiply, AND/OR/XOR, and concat; bitwise flattening requires `flat` |

#### Bitwise identities and constructors

| Source schema | Certified result |
|---|---|
| `~(~x)` | `x` |
| `~0`, `~ALL` | `ALL`, `0`, respectively |
| `x AND x`, `x OR x` | `x` |
| `x XOR x` | `0` |
| `x AND 0`, `0 AND x` | `0` |
| `x OR ALL`, `ALL OR x` | `ALL` |
| `x AND ALL`, `ALL AND x` | `x` |
| `x OR 0`, `0 OR x`, `x XOR 0`, `0 XOR x` | `x` |
| `x XOR ALL`, `ALL XOR x` | `~x` |
| `x AND ~x`, `~x AND x` | `0` |
| `x OR ~x`, `~x OR x`, `x XOR ~x`, `~x XOR x` | `ALL` |
| `~concat(x_1, ..., x_n)` | `concat(~x_1, ..., ~x_n)`, gated by `bv_not_simpl` |
| Binary NAND/NOR/XNOR | NOT of the corresponding AND/OR/XOR |

#### Extraction, concatenation, extension and repetition

| Source schema | Certified result |
|---|---|
| `x[w-1:0]` | `x` (original certified pilot) |
| `(x[h:l])[a:b]` | `x[a+l:b+l]` |
| Slice of concat, including a slice crossing child boundaries | Concat of the overlapping child slices in original order |
| `x[h:k] ++ x[k-1:l]` | `x[h:l]` |
| `(ite(c,x,y))[h:l]` | `ite(c,x[h:l],y[h:l])` |
| Slice through NOT or n-ary AND/OR/XOR | The same operator applied to the operand slices, gated by `bv_extract_prop` |
| Low slice `[h:0]` through n-ary ADD/MUL or unary NEG | The same arithmetic operator on the low slices, gated by `bv_extract_prop` |
| `zext_0(x)`, `sext_0(x)` | `x` |
| `zext_a(zext_b(x))`, `sext_a(sext_b(x))` | Same-kind extension by `a+b` |
| `sext_a(zext_b(x))`, `b > 0` | `zext_(a+b)(x)` |
| Positive zero extension | Zero prefix concatenated with `x` |
| Positive sign extension | Repeated sign-bit prefix concatenated with `x`, gated by `elim_sign_ext` |
| Slice of an extension wholly within the original operand | The corresponding slice of the original operand |
| Slice wholly in an extension's fill region | Zero fill or repeated original sign bit |
| Slice crossing the original/fill boundary | Appropriate fill concatenated with the surviving original slice |
| `repeat_1(x)` | `x` |
| `repeat_k(x)`, positive representable `k` | Concat of `k` copies of `x` |

#### Comparisons and equality

Comparison schemas apply to both signed and unsigned orders, with greater-than
forms normalized by exchanging operands.

| Source schema | Certified result |
|---|---|
| `x <= x`, `x >= x` | `true` |
| `x < x`, `x > x` | `false` |
| `MIN <= x`, `x <= MAX` | `true` |
| `x < MIN`, `MAX < x` | `false` |
| `x <= MIN`, `MAX <= x` | Equality of the two operands |
| `x < y`, `x > y` | `not(y <= x)`, `not(x <= y)`, respectively |
| `x >= y` | `y <= x` |
| BV equality `x = x` | `true` |
| `(-x) = (-y)` | `x = y` |
| Equality with a concat on either side | Conjunction equating each concat child to the matching slice of the opposite side, gated by `split_concat_eq` |
| Width-one `x = 1`, `x = 0`, either operand order | `bit_0(x)`, `not(bit_0(x))`, gated by `bit2bool` |

#### Shifts and rotations

| Source schema | Certified result |
|---|---|
| SHL/LSHR/ASHR of `x` by zero | `x` |
| SHL/LSHR/ASHR of zero by any amount | Zero |
| `shl(x,k)`, recognized constant `0 < k < w` | `x[w-k-1:0] ++ 0_k` |
| `lshr(x,k)`, recognized constant `0 < k < w` | `0_k ++ x[w-1:k]` |
| SHL/LSHR by a recognized constant `k >= w` | Zero |
| ASHR by a recognized constant `k >= w` | `ite(sign(x), ALL, 0)` |
| Parameterized rotate-left/right, or extended rotate with a recognized constant amount | Reduce amount modulo `w`; return `x` for zero, otherwise concatenate the two appropriate slices |

Nonzero in-range arithmetic-right-shift expansion is not in this catalog.

#### Bit predicates and Boolean/BV bridges

| Source schema | Certified result |
|---|---|
| `bit_i(mkbv(b_0,...,b_(n-1)))` | `b_i`; MKBV arguments are LSB-first |
| `bit_i(x[h:l])` | `bit_(i+l)(x)` |
| `bit_i(~x)` | `not(bit_i(x))` |
| Bit selection from concat | Select the containing child and adjust the index by the lower children's total width |
| `bit_i(ite(c,x,y))` | `ite(c,bit_i(x),bit_i(y))` |
| Bit selection through n-ary AND/OR/XOR | Corresponding Boolean AND/OR/XOR of the selected operand bits |
| `mkbv(b_0,...,b_(n-1))` | `concat(ite(b_(n-1),1_1,0_1), ..., ite(b_0,1_1,0_1))` |
| BV comparison constructor `bcomp(x,y)` | `ite(x=y,1_1,0_1)` |
| Reduction OR / reduction AND | `ite(x!=0,1_1,0_1)` / `ite(x=ALL,1_1,0_1)` |
| Boolean `carry(p,q,r)` | `(p and q) or (p and r) or (q and r)` |
| Boolean `xor3(p,q,r)` | `(p xor q) xor r` |

#### Integer/BV conversions

| Source schema | Certified result |
|---|---|
| `int2bv_n(ubv2int_w(x))` or `int2bv_n(sbv2int_w(x))`, `n <= w` | Low `n` bits of `x`; identity at equal width |
| The same round trip with `n > w` | Zero extension for unsigned-to-Int; sign extension for signed-to-Int |
| `int2bv_n` of integer add/multiply/subtract/negation | Corresponding BV operator on the converted operands |
| `sbv2int(x)` | `ite(sign(x), ubv2int(x)-2^w, ubv2int(x))` |
| `ubv2int(concat(x_1,...,x_n))` | Sum of each child's unsigned integer value times `2` to the total width of its lower children |

#### Division and remainder

These schemas cover unsigned division/remainder and signed division/remainder/
modulo, including their internal total-operation forms where applicable.

| Source schema | Certified result |
|---|---|
| Quotient by one | Dividend; signed divisor-one handling requires `w > 1` |
| Remainder/modulo by one | Zero, with the same signed width-one exclusion |
| Signed quotient by all-ones (minus one) | Negated dividend |
| Signed remainder/modulo by minus one | Zero |
| Unsigned division by `2^k`, `0 < k < w` | Logical right shift by `k`, constructed as zero prefix plus upper slice |
| Unsigned remainder by `2^k`, `0 < k < w` | Dividend AND `(2^k-1)` |
| Unsigned total quotient by zero | `ALL` |
| Signed total quotient by zero | `ite(sign(x),1,ALL)` |
| Total remainder/modulo by zero | Dividend |
| Regular operation with `hi_div0`, or a known nonzero numeral divisor after the cases above | Corresponding internal total operation |
| Regular zero-divisor operation with configured div0 semantics | Corresponding unary div0 function |
| Regular operation with a potentially zero divisor and configured div0 semantics | `ite(divisor=0, div0_function(dividend), internal_operation(dividend,divisor))` |

#### Overflow predicates

Here `SMIN = -2^(w-1)` and `SMAX = 2^(w-1)-1`; `sx`, `sy`, `sr` are the
operand/result sign bits. For multiplication, `P` is the exact `2w`-bit product
of zero-extended or sign-extended operands as appropriate.

| Source predicate | Certified result |
|---|---|
| Negation overflow | `x = SMIN` |
| Signed division overflow | `(x = SMIN) and (y = ALL)` |
| Unsigned addition overflow | `(x+y) <u x` |
| Unsigned subtraction overflow | `x <u y` |
| Signed addition overflow | `(sx = sy) and (sx != sr)`, with `r = x+y` |
| Signed subtraction overflow | `(sx != sy) and (sx != sr)`, with `r = x-y` |
| Unsigned multiplication no-overflow / overflow | Upper `w` bits of `P` equal zero / do not equal zero |
| Signed multiplication no-overflow (`OP_BSMUL_NO_OVFL`) | `P <=s SMAX` in doubled width; this is the upper-bound check only |
| Signed multiplication no-underflow (`OP_BSMUL_NO_UDFL`) | `SMIN <=s P` in doubled width |
| Signed multiplication overflow (`OP_BSMUL_OVFL`) | `not(SMIN <=s P and P <=s SMAX)` in doubled width |

### Verified identity batch

Selected-operand plans (kind 1, rule 101) now have connected certificates for
zero-length zero/sign extension (operators 18/19), repeat once (27), zero shift
amount or zero operand including ASHR (20--22), unary rotations by width
multiples (23/24), and numeral extended rotations by width multiples (25/26).
The five split modules strictly passed, as did 40 ghost positive fixtures at
widths 1/4/65/256 and five exact-binding mutation rejections. These changes are
integrated into the root proof sources; guarded regeneration, ABI/provenance
checks and the native build pass. The former first gap, heterogeneous concat
flattening, is now certified. Diagnostics collect all missing cases before
the final `missing == 0` assertion. Native fallback never counts as success.

### Full native inventory and extract/extension batch

Before the extract/extension batch, the original 493 positive cases yielded
369 certified successes and 124 missing certificates. Forty additional cases
cover NAND/NOR/XNOR, zero-operand shifts,
extended rotations by width multiples, repeat expansion and nested sign/sign
extension. The first resulting inventory yielded 401 successes and 132 missing cases.
After integrating the extract/extension batch it yields **443 successes and 90
missing cases out of 533**, plus ten passing configured-div0 checks. Successful cases validate
the actual source/result, declaration-name annotation, deferred proof conditions,
arena invariants and rollback. Missing cases allocate no nodes and remain failed;
the suite deliberately fails its aggregate acceptance assertion. The initial
full inventory exposed existing coverage beyond the first gap; the subsequent
42 successes follow the new proof integration.

The additional 42 accepted applications cover nested extraction, low extraction
through extensions, adjacent-extract merging, extension fusion including
sign/sign, sign-over-positive-zero-extension, and Int/BV round trips at equal,
narrower and wider widths. Repeat expansion and concat flattening were accepted
in the subsequent batch below; other unconnected patterns remain fail-closed.

Kind-7 extraction and kind-8 extension connections are strictly verified in
staging, including 13 positive and eight rejection fixtures. The complete
Extended module passed in 579.092 seconds and the facade in 25.504 seconds.
Minimal metadata, operand, source and existing-plan projections reduce the
previous 60.28-second timeout to a 0.00-second composition goal, without changing
limits or semantic contracts. The two root sources are byte-identical to the
verified staged artifacts, and the matching production caches are integrated.
The first production extraction rejected reachable unbounded-integer arithmetic
(`UInt32.v`) in `extraction_checked`. The repair replaces
reachable geometry with guarded UInt32 comparisons, additions and subtractions;
the proof chain, BV producer, existing fixtures and ten new signed-limit/wrap
controls pass strictly. BV-producer C extraction also passes.
The complete eleven-module production verification, C extraction, ABI/provenance
checks and shell/test/library/Python build now pass. The native storage suite
passes; the certified suite validates all 443 accepted applications and fails
only its aggregate assertion for the remaining 90 missing certificates.

### Concat/repeat batch

Heterogeneous concat flattening (100) and repeat expansion (118) pass the complete
strict proof chain, producer verification, 16 positive and 16 rejection fixtures,
and C extraction (31.476 seconds). The verified Model/Extended sources and matching
caches are integrated. Production generation, ABI/provenance checks, native build,
storage tests and accepted source/result/proof/rollback controls pass.
The native suite now also exercises heterogeneous arity-four concat flattening
to an arity-five result and repeat-five expansion, covering variadic argument
tables and source-tail traversal. These two additional cases raise the final
acceptance inventory to 535. The batch adds ten successful native applications:
four concat-flatten cases, four repeat-three cases and both variadic controls.
The measured inventory at that stage was **453 passing / 82 missing out of 535**.

### Remaining structural/shift/predicate batch

The next staged batch connects the 34 structural, 15 shift/rotation and 18
comparison/reduction/equality cases: 67 of the 82 previous gaps. The complete
strict proof chain, 22 positive/30 rejection fixtures and mandatory C extraction
pass. Verified Model/Extended/facade sources and matching caches are integrated.
The production eleven-module verification, C extraction, ABI/provenance checks,
native build and storage suite pass. All 67 expected applications are accepted,
bringing the native inventory to **520 passing / 24 missing out of 544**.
Successful applications pass source/result, proof, declaration-name, invariant
and rollback checks; the certified suite fails only its zero-missing assertion.

The final proof scope also includes the draft low-bit ADD/MUL/NEG extraction
variants of recipe 111. Nine native cases at widths 4/65/256 now exercise these
variants, raising the acceptance inventory to 544. At that stage they remained
fail-closed alongside the final bit2bool/MKBV cases.
Bit2bool through extraction now explicitly checks that the factor width fits
`INT32_MAX`; a wide rejection and ordinary-width preservation control cover it.

### Final bit predicates, constructors and low-arithmetic batch

The final batch connects all 24 remaining applications: 15 bit2bool/MKBV cases
and nine low-bit ADD/MUL/NEG extractions. Recipes 120/121/123/124/125/126 preserve
the original LSB-indexed Boolean operands, exact extraction index, heterogeneous
concat child widths, ITE condition/branch IDs, arbitrary-arity bitwise operands
and the reversed BV1-ITE concat used to construct MKBV. Recipe 111 handles low
extraction through arbitrary-arity ADD/MUL and unary NEG. The independent runtime
checker binds every emitted field and checks the geometry and policy conditions;
the universal theorem proves actual source/plan equality over faithful snapshots.

The complete strict proof chain, 11 positive/16 rejection fixtures, public
fixtures and mandatory C extraction pass. Fresh staged verification took
24.765 seconds for Model, 163.368 for Common, 332.203 for Extra, 625.497 for
Extended, 36.740 for the facade, 40.536 for the producer and 40.903 for PilotTests;
full producer C extraction took 30.087 seconds. Production replay uses validated
dependency caches, not unchecked assumptions.

Four further native controls cover MKBV4, bit selection from MKBV4 and
heterogeneous variadic concat, and bit selection through n-ary XOR. The final
inventory is **548 certified successes, zero missing**. Production generation,
shared ABI/provenance, C11 compilation, storage and direct producer suites pass.
Every accepted case passes actual source/result, declaration-name, deferred-proof,
invariant and rollback checks. Parameter/fallback controls and the ten separate
configured-div0 parity cases also pass. No fallback counts as certified success.

## Guards and parameter preservation

- BV values and identities are width-indexed; ordinary BV literals are not
  restricted to 32 or 64 bits. Literal views expose zero/one/all-ones,
  signed-min/max and power-of-two classifications.
- Machine-sized literal payloads are used only for recognized shift/rotate
  amounts. Other amounts remain native fallback.
- Identity matches use current representative handles; structurally equal
  terms stored under different handles can still require native fallback.
- Width/index addition is checked before generated machine arithmetic.
  Generated declaration indices/counts must also fit Z3's signed integer
  parameter representation. Widened multiplication recipes require room for
  the doubled declaration width.
- New extraction plans cap the operand width at `INT32_MAX`, validate indices
  and preserve the output width. Extension plans cap child width plus count at
  `INT32_MAX`, matching native signed-size addition. Repeat expansion checks
  positive representable count, nonoverflowing count times child width, and
  exact output width. Existing-node identities do not impose a global BV-width
  cap because they construct no indexed or resized application.
- `flat`, `bv_extract_prop`, `elim_sign_ext`, `bv_not_simpl`, `bit2bool` and
  `split_concat_eq` continue to gate their transformations.
- `hi_div0` preserves the native distinction between hardware total division
  and configured div0-function lowering. Signed divisor-one handling excludes
  width one, where the one bit represents minus one.

## Source modules

| File | Responsibility |
|---|---|
| `fstar\Z3ArenaPilot.fst` | Shared views/plans and the original pilot checker/lemmas |
| `fstar\Z3ArenaBasicRewriter.fst` | Basic pilot and Boolean identity producer, independent plan checks and valuation soundness |
| `fstar\Z3ArenaArithRewriter.fst` | Arithmetic pilots and Int/Real identity producer, independent plan checks and valuation soundness |
| `fstar\Z3ArenaBvRewriter.fst` | Generated BV matching, guarded plan selection and producer refinements |
| `fstar\Z3ArenaBvSemantics.fst` | Expanded semantic proof development |
| `fstar\Z3ArenaBvCertificateModel.fst` | Snapshot semantics, applicability/binding checks and plan interpretation |
| `fstar\Z3ArenaBvCertificateCommon.fst` | Shared projections and basic certificate proofs |
| `fstar\Z3ArenaBvCertificateExtra.fst` | Extra structural, comparison, conversion and shift connections |
| `fstar\Z3ArenaBvCertificateExtended.fst` | Extended rule connections |
| `fstar\Z3ArenaBvCertificates.fst` | Stable public certificate API and soundness dispatch |
| `src\ast\arena\certified_bv_rewriter.cpp` | Family adapter and operand-theory equality hook |
| `src\ast\arena\certified_rewrite_builder.cpp` | Fresh metadata and construction-plan interpretation |
| `src\test\arena_rewriter.cpp` | Direct producer, source/result, proof, rollback and fallback tests |
| `src\test\arena_certified_expansion.cpp` | Focused Basic/Arithmetic producer, arena-only reduction, proof and rollback regressions |
| `fstar\tools\build_arena_pilot.py` | Strict verification, C extraction, shared ABI/provenance checks and reproducibility |

## Proof verification performance

The certificate decomposition above is **strictly verified**. A profile of 828
completed monolithic proof queries found individual goals taking 39.39 seconds
in overflow, 20.78 seconds in equality, 16.72 seconds in argument-list value
reconstruction and 14.10 seconds in shift projections. These measurements are
per goal, not whole-module runtimes.

The refactor separates stable snapshot/plan semantics and common bookkeeping
from independently cached rule-group proofs. Shape, operand and source/plan
projection lemmas expose only the facts needed by each value-level law;
composition proofs use bounded local unfolding rather than repeatedly opening
the whole faithful snapshot and plan interpreter. Semantic contracts and strict
verification remain unchanged: no admitted goals or numeric-kind approvals.

The generator now lists dependencies bottom-up, records each module's wall
time, and retains SMT query statistics in `build\arena-pilot\verification.log`.
F* already reuses valid unchanged checked modules without new SMT queries.
The eleven-module pipeline passed strict verification, C extraction, ABI and
provenance checks. The native shell, test, library and Python targets built,
and the arena storage suite passed. The final strict native producer test
validates all 548 expected applications directly, with zero missing certificates.
It still does not accept native fallback as certified success.

| Split module | Fresh strict verification |
|---|---|
| Model | 12.49 seconds |
| Common | 157.21 seconds |
| Extra | 339.91 seconds |
| Extended | 236.75 seconds |
| Public facade | 11.50 seconds |

The former complement-projection goal canceled after 85--95 seconds. Exact
numeral bindings and separate fidelity, source, basic-plan and constant
projections reduce the composition goal to 0.00 seconds; the largest supporting
source-projection goal takes 1.12 seconds. Cached replay of all five modules
passes without SMT queries, with roughly 25--35 seconds of loading overhead per
invocation. The improvement is localized proof robustness and incremental
reuse, not elimination of all fresh-verification cost.

## Trust boundary

F* establishes local rule schemas and producer obligations, not the entire
arena implementation. Faithful native views, construction-plan interpretation
(including variable-length argument traversal), arena mutation, proof
reconstruction, extraction and C compilation remain explicit trusted parts.
Operator-name annotations alone do not certify arbitrary rewrite leaves.

## Validation log

| Check | Expansion status |
|---|---|
| Shared-view and producer safety verification | Candidate geometry guards, wide signed/unsigned concat controls and independent certificate-binding mutations strictly passed |
| Expanded semantic schemas and producer linkage | 200 value-level lemmas and all planned identities, structural, conversion, comparison, shift, overflow, division, bit2bool/MKBV and low-arithmetic certificates strictly verified/extracted/integrated |
| Generated C/header ABI and provenance | Complete eleven-module verification/extraction/ABI/provenance pipeline passes with the guarded UInt32 checker repair |
| Native build and direct producer tests | Guarded build and storage suite passed; all 548/548 gated applications pass, zero missing |
| Deferred proofs and rollback | All 548 successful gated cases pass; negative controls allocate no nodes and roll back cleanly |
| Parameter/fallback controls | Disabled-parameter controls and ten configured-div0 parity cases pass in the gated inventory |
| Full native unit suite | `build\test-z3.exe /a /j:8`: 148 passed, zero failed, 25.6 seconds |
| Native proof examples | All 20 regenerated examples pass; archived equivalence inputs are unchanged and all 20 replay as `unsat` |
| Byte-identical regeneration | Generator `--check` passed for all eight C/header files and source/generated-file provenance |
| SMT, CLI and Python smoke tests | Passed |

Git attributes preserve the exact verified bytes of provenance inputs and
generated files across checkouts. Extractor-produced EOF blank lines are retained
instead of hand-editing generated C or churning verified proof sources.
The delivery branch is `arena`; its history identifies the published revision.

The first expanded control-test run hit SMT resource limits on locally bound
request records. Closed top-level fixtures preserve the same assertions and
strict verification now passes. The generated draft compiles as C11.
The new producer gate and certificate-mutation controls also strictly verify;
the controls use a closed top-level result fixture to avoid SMT unfolding
timeouts. Arbitrary-size Int numerals are not interpreted using an unavailable
Int32 payload; a large-literal conversion regression has been added.
The repeat-count geometry guard initially exposed an eager-normalization
`Division_by_zero` in F*. An explicit zero-count conditional preserves the
same intended applicability and avoids evaluating the division at zero.
Producer verification and the added zero-count, overflow, width-mismatch and
wide-construction controls strictly pass.

SMT equivalence checks for wide division, overflow predicates and
mixed Int/BV round trips exceeded the test oracle's resource limit. These
adapter cases are tested exhaustively at widths 1 and 4, and with zero, one,
signed maximum/minimum and all-ones values at widths 65 and 256. Boundary
sampling is not a universal proof: the corresponding F* semantic certificate
remains required. Other symbolic cases use the existing SMT equivalence oracle.
