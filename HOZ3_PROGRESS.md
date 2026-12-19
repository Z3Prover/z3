# Higher-order Z3 benchmark progress

![Z3 and Vampire coverage over time](HOZ3_PROGRESS.svg)

| Run | Z3 solved | Vampire solved | Fast Vampire proofs missed by Z3 | Suite size |
| --- | ---: | ---: | ---: | ---: |
| baseline | 2078 | 2390 | 447 | 4495 |
| Pre-witness reference | 2040 | 2390 | 448 | 4495 |
| Lambda witnesses | 2011 | 2390 | 450 | 4495 |
| Pre-predicate reference | 2088 | 2390 | 435 | 4495 |
| Constant predicate witnesses | 2085 | 2390 | 432 | 4495 |
| Pre-projection reference | 2088 | 2390 | 434 | 4495 |
| Projection witnesses | 2090 | 2390 | 434 | 4495 |
| Pre-universal predicate reference | 2093 | 2390 | 433 | 4495 |
| Universal predicate literals | 2092 | 2390 | 432 | 4495 |
| Relational equality | 2091 | 2390 | 430 | 4495 |
| Compound predicate witnesses | 2102 | 2390 | 421 | 4495 |
| Defined lambda witnesses | 2103 | 2390 | 420 | 4495 |
| Guarded lambda definitions | 2103 | 2390 | 419 | 4495 |
| Nested lambda witnesses | 2108 | 2390 | 414 | 4495 |
| Leibniz equality | 2110 | 2390 | 411 | 4495 |
| Boolean truth table witnesses | 2110 | 2390 | 409 | 4495 |
| Mixed-binder Leibniz equality | 2114 | 2390 | 408 | 4495 |
| Iteration witnesses | 2119 | 2390 | 405 | 4495 |
| Equality relation witnesses | 2127 | 2390 | 396 | 4495 |
| Joint constant predicate witnesses | 2112 | 2390 | 399 | 4495 |
| Pointwise lambda definitions | 2131 | 2390 | 392 | 4495 |
| Predicate separation | 2132 | 2390 | 391 | 4495 |
| Pointwise predicate elimination | 2132 | 2390 | 391 | 4495 |
| Constant function witnesses | 2141 | 2390 | 388 | 4495 |
| THF connective arguments | 2140 | 2390 | 387 | 4495 |
| Nested existential lambda definitions | 2153 | 2390 | 378 | 4495 |
| Function observation elimination | 2152 | 2390 | 377 | 4495 |
| Quantified identity witnesses | 2149 | 2390 | 377 | 4495 |
| Mixed-binder constant outputs | 2153 | 2390 | 376 | 4495 |
| Subset witness elimination | 2154 | 2390 | 375 | 4495 |
| Image predicate elimination | 2151 | 2390 | 375 | 4495 |
| Single function observations | 2148 | 2390 | 376 | 4495 |
| Function space equality | 2142 | 2390 | 375 | 4495 |
| Pointwise choice functions | 2164 | 2390 | 354 | 4495 |
| Choice-gated pointwise functions | 2162 | 2390 | 355 | 4495 |
| Equality relation instances | 2154 | 2390 | 356 | 4495 |
| Curried pattern loop guard | 2182 | 2390 | 343 | 4495 |
| Function witness instances | 2189 | 2390 | 342 | 4495 |
| Leibniz variable instances | 2199 | 2390 | 333 | 4495 |
| Bounded equational overlaps | 2200 | 2390 | 333 | 4495 |
| Diagonal function witnesses | 2194 | 2390 | 334 | 4495 |
| Preserve polymorphic lambda definitions | 2242 | 2390 | 317 | 4495 |
| Universal diagonal conflicts | 2239 | 2390 | 317 | 4495 |
| Singleton predicate witnesses | 2241 | 2390 | 317 | 4495 |
| Guarded lambda closure instances | 2243 | 2390 | 315 | 4495 |
| Nested equational witnesses | 2235 | 2390 | 313 | 4495 |
| Goal disequality instances | 2241 | 2390 | 314 | 4495 |
| Goal disequality term literals | 2249 | 2390 | 309 | 4495 |
| Induction goal instances | 2251 | 2390 | 308 | 4495 |
| Diagonal existential consequences | 2253 | 2390 | 305 | 4495 |
| Nested Leibniz instances | 2255 | 2390 | 304 | 4495 |
| Ground Leibniz instances | 2256 | 2390 | 303 | 4495 |
| Guarded hypothesis triggers | 2253 | 2390 | 303 | 4495 |
| Lambda-pattern instances | 2257 | 2390 | 300 | 4495 |
| Nested universal clauses | 2265 | 2390 | 299 | 4495 |
| Existential witness instances | 2263 | 2390 | 297 | 4495 |
| Covering nested-universal splits | 2264 | 2390 | 297 | 4495 |
| Defined-constant witnesses | 2267 | 2390 | 294 | 4495 |
| Hypothesis Skolem witnesses | 2258 | 2390 | 295 | 4495 |
| Definition witnesses via unit facts | 2271 | 2390 | 294 | 4495 |
| Surjectivity hypothesis instances | 2272 | 2390 | 291 | 4495 |
| Primitive equality witnesses | 2275 | 2390 | 291 | 4495 |
| Joint primitive equality witnesses | 2279 | 2390 | 286 | 4495 |
| Primitive equality hypothesis instances | 2278 | 2390 | 284 | 4495 |
| Extensionality equivalence instances | 2277 | 2390 | 286 | 4495 |
| Equational induction instances | 2281 | 2390 | 282 | 4495 |
| Identity projection instances | 2285 | 2390 | 281 | 4495 |
| Empty family instances | 2286 | 2390 | 280 | 4495 |
| Pair instances | 2283 | 2390 | 280 | 4495 |
| Lifted fact witnesses | 2286 | 2390 | 278 | 4495 |
| Chain rule triggers | 2292 | 2390 | 272 | 4495 |
| Horn saturation | 2295 | 2390 | 269 | 4495 |
| Lambda argument soundness | 2291 | 2390 | 270 | 4495 |
| Lambda chain step triggers | 2295 | 2390 | 268 | 4495 |
| Verified hypothesis match witnesses | 2302 | 2390 | 265 | 4495 |
| Pulled Skolem witness patterns | 2306 | 2390 | 260 | 4495 |
| Polarity equivalence of Boolean equations | 2312 | 2390 | 258 | 4495 |
| Projection and equation witnesses | 2311 | 2390 | 257 | 4495 |
| Untriggered case splits at equation witnesses | 2316 | 2390 | 254 | 4495 |
| Horn facts seeded from negative goals | 2316 | 2390 | 255 | 4495 |
| Guard comprehension witnesses | 2311 | 2390 | 254 | 4495 |
| Joint match witnesses | 2318 | 2390 | 250 | 4495 |
| Singleton witnesses | 2323 | 2390 | 249 | 4495 |
| First-order uncurrying | 2355 | 2390 | 244 | 4495 |
| Narrowing witnesses | 2350 | 2390 | 246 | 4495 |
| Skolem set-witness trigger fallback | 2356 | 2390 | 244 | 4495 |
| Injective inverses | 2355 | 2390 | 241 | 4495 |
| Unification witnesses | 2372 | 2390 | 233 | 4495 |
| Lambda lifting | 2398 | 2390 | 220 | 4495 |
| Goal induction | 2401 | 2390 | 217 | 4495 |
| Diagonal witnesses | 2400 | 2390 | 217 | 4495 |
| Extremal instances | 2412 | 2390 | 211 | 4495 |
| Surjection instances | 2416 | 2390 | 209 | 4495 |
| Partial pointwise functions | 2411 | 2390 | 210 | 4495 |
| Skolemized function variables | 2441 | 2390 | 205 | 4495 |
| Point induction | 2454 | 2390 | 202 | 4495 |
| Singleton sorts | 2453 | 2390 | 203 | 4495 |
| Lambda instances | 2441 | 2390 | 205 | 4495 |
| Complement instances | 2451 | 2390 | 202 | 4495 |
| Witness sets (initial, regressions) | 2440 | 2390 | 205 | 4495 |
| Witness sets (refined) | 2447 | 2390 | 203 | 4495 |
| Projection congruence | 2447 | 2390 | 203 | 4495 |
| Commutativity (initial, regression) | 2451 | 2390 | 202 | 4495 |
| Commutativity (refined) | 2451 | 2390 | 202 | 4495 |
| Endofunction commutativity | 2450 | 2390 | 198 | 4495 |
| Surjective singleton (initial, regression) | 2452 | 2390 | 200 | 4495 |
| Surjective singleton (refined) | 2453 | 2390 | 200 | 4495 |

| Focused suite | Baseline Z3 | Patched Z3 | Suite size |
| --- | ---: | ---: | ---: |
| ALG270-289, version 5 | 5 | 7 | 20 |
| SYO lambda witnesses | 0 | 6 | 6 |
| SEV383 predicate witness | 0 | 1 | 1 |
| NUM418 projection witness | 0 | 1 | 1 |
| SYN991 universal predicate | 0 | 1 | 1 |
| SEV121 relational equality | 0 | 1 | 1 |
| SEV048 compound predicate witness | 0 | 1 | 1 |
| SYO379 defined lambda witness | 0 | 1 | 1 |
| SEV260 guarded lambda definition | 0 | 1 | 1 |
| SYO194 nested projection witness | 0 | 1 | 1 |
| SYO005 Leibniz equality | 0 | 1 | 1 |
| SYO311 Boolean truth table | 0 | 1 | 1 |
| SYO364 mixed-binder Leibniz equality | 0 | 1 | 1 |
| NUM419 iteration witness | 0 | 1 | 1 |
| SEV084 equality relation witness | 0 | 1 | 1 |
| SYO259 joint constant predicates | 0 | 1 | 1 |
| SYO263 pointwise lambda definition | 0 | 1 | 1 |
| SYO227 predicate separation | 0 | 1 | 1 |
| SYO266 pointwise predicate | 0 | 1 | 1 |
| SYO885 constant function | 0 | 1 | 1 |
| SYO024 connective argument | 0 | 1 | 1 |
| SEV239 nested lambda definition | 0 | 1 | 1 |
| SYO218 function observations | 0 | 1 | 1 |
| SEV057 quantified identity witness | 0 | 1 | 1 |
| SEU882 mixed-binder constant output | 0 | 1 | 1 |
| SEV236 subset witness | 0 | 1 | 1 |
| SEU906 image predicate | 0 | 1 | 1 |
| SYO257 single function observation | 0 | 1 | 1 |
| SEU844 function space equality | 0 | 1 | 1 |
| SYO527 pointwise choice function | 0 | 1 | 1 |
| SEU945 equality relation instance | 0 | 1 | 1 |
| SEU712 curried pattern loop guard | 0 | 1 | 1 |
| SEU957 function witness instance | 0 | 1 | 1 |
| NUM637 Leibniz variable instance | 0 | 1 | 1 |
| NUM713 bounded equational overlaps | 0 | 1 | 1 |
| SEU894 diagonal function witness | 0 | 1 | 1 |
| ANA123 polymorphic lambda definition | 0 | 1 | 1 |
| SEU768 universal diagonal conflict | 0 | 1 | 1 |
| SYO222 singleton predicate witness | 0 | 1 | 1 |
| NUM705 guarded lambda closure instance | 0 | 1 | 1 |
| SEU619 nested equational witnesses | 0 | 1 | 1 |
| SEU517/600/649/715 goal disequality instances | 0 | 4 | 4 |
| SEU604/ANA113 goal disequality term literals | 0 | 2 | 2 |
| NUM636^3 induction goal instance | 0 | 1 | 1 |
| SYN731^5 diagonal existential consequence | 0 | 1 | 1 |
| NUM814/817^5 nested Leibniz instances | 0 | 2 | 2 |
| NUM816^5 ground Leibniz instance | 0 | 1 | 1 |
| SEU590/681^2 guarded hypothesis triggers | 0 | 2 | 2 |
| SEU593/701/703^2 lambda-pattern instances | 0 | 3 | 3 |
| ANA111^1, NUN050^1 nested universal clauses | 0 | 2 | 2 |
| ANA122^1, CAT038^2 existential witness instances | 0 | 2 | 2 |
| SEV478^1 covering nested-universal split | 0 | 1 | 1 |
| NUM021/800/801^1 defined-constant witnesses | 0 | 3 | 3 |
| SEV076^5 hypothesis Skolem witness | 0 | 1 | 1 |
| PUZ140^1 definition witness via unit facts | 0 | 1 | 1 |
| SYO334^5 surjectivity hypothesis instances | 0 | 1 | 1 |
| SEV085^5 primitive equality witness | 0 | 1 | 1 |
| SEV064/066/095/100/101^5 joint primitive equality witnesses | 0 | 5 | 5 |
| SYO276^5 primitive equality hypothesis instance | 0 | 1 | 1 |
| SEV603^1, DAT326^1 extensionality equivalence instances | 0 | 2 | 2 |
| NUM827^5 equational induction instance | 0 | 1 | 1 |
| SEU897^5, SEV080^5 identity projection instances | 0 | 2 | 2 |
| SEV256^5, SEV257^5 empty family instances | 0 | 2 | 2 |
| SEV162^5, SEV164^5, SYO300^5 pair instances | 0 | 3 | 3 |
| SYO262^5 function witness lifted from a fact | 0 | 1 | 1 |
| SYO383^5, SYO385^5, ITP060^1 forward triggers for chain rules | 0 | 3 | 3 |
| SYO386/387/388/391^5 bounded Horn saturation | 0 | 4 | 4 |
| SEU927^5 (unsound before), SYO328^5 lambda-argument models | 1 | 0 | 2 |
| SEU927^5 forward triggers for lambda chain steps | 0 | 1 | 1 |
| SYO309^5 and 7 more: witnesses by matching hypotheses | 0 | 8 | 8 |
| SEV009^5 and 4 more: pulled Skolem witness patterns | 0 | 5 | 5 |
| SEU477^1, SEV272^5: polarity equivalence of Boolean equations | 0 | 2 | 2 |
| SEV171^5, SEV005^5: Leibniz projection and equation witnesses | 0 | 2 | 2 |
| NUM696^1: untriggered case splits at equation witnesses | 0 | 1 | 1 |
| SYO103^5: Horn facts seeded from negative goals | 0 | 1 | 1 |
| SEU940^5: guard comprehension witnesses | 0 | 1 | 1 |
| NUM824^5: joint match witnesses with rigid-head matching | 0 | 1 | 1 |
| SEU875^5: singleton witnesses for guard-only set variables | 0 | 1 | 1 |
| PUZ094^5 and 28 more: uncurrying first-order problems | 0 | 29 | 29 |
| ALG282^5 and 2 more: narrowing witnesses with demodulated overlaps | 0 | 3 | 3 |
| SEV028^5, SEV010^5, SEV032^5: triggers for Skolem set witnesses | 0 | 3 | 3 |
| SEV429^1 and 3 more: left inverses of injective functions | 0 | 4 | 4 |
| SYO883^1 and 5 more: unification witnesses by projection and imitation | 0 | 6 | 6 |
| SYO535^1 and 27 more: lifting lambdas with existential bodies | 0 | 28 | 28 |
| NUM636^1, NUM637^1: induction with the abstracted goal | 0 | 2 | 2 |
| SET557^1, SYO219^5 and 3 more: Cantor diagonal witnesses | 0 | 5 | 5 |
| QUA005^1, QUA006^1 and 1 more: extremal set and retraction instances | 0 | 3 | 3 |
| SET741^4: surjection instances at goal constants | 0 | 1 | 1 |
| SYO244^5 and 4 more: un-Skolemizing partially applied function variables | 0 | 5 | 5 |
| SEV019^5 and 18 more: Skolemizing function variables into first-order functions | 0 | 19 | 19 |
| PUZ108^5 and 9 more: point induction with goal-abstracted predicates | 0 | 10 | 10 |
| SEU961^5: collapsing singleton sorts and function sorts into them | 0 | 1 | 1 |
| SET598^5 and 1 more: in-place lambda instances of predicate quantifiers | 0 | 2 | 2 |
| SEV382^5: complement instances of Skolem predicates (well-founded induction) | 0 | 1 | 1 |
| SEV384^5: goal-related witness-set instances | 0 | 1 | 1 |
| SEV166^5: universal function congruence by projections | 0 | 1 | 1 |
| SEU995^5: projection witnesses for noncommutativity | 0 | 1 | 1 |
| SEU918^5: commuting endofunctions and singleton domains | 0 | 1 | 1 |
| COM024^5: singleton sorts from surjective endofunction encodings | 0 | 1 | 1 |

## Reproduce the comparison

Install the official [TPTP v10.0.0 corpus](https://tptp.org/TPTP/Distribution/TPTP-v10.0.0.tgz)
and [Vampire v5.1.2](https://github.com/vprover/vampire/releases/tag/v5.1.2).
Run both solvers under the same Linux/WSL installation. On this host, from the
repository root in Ubuntu 24.04 WSL:

```sh
mkdir -p /root/hoz3-data
tar -xzf /mnt/c/TPTP/TPTP-v10.0.0.tgz -C /root/hoz3-data \
    TPTP-v10.0.0/Problems TPTP-v10.0.0/Axioms
cmake -G Ninja -S . -B /root/hoz3-build -DCMAKE_BUILD_TYPE=Release -DZ3_BUILD_PYTHON_BINDINGS=ON
cmake --build /root/hoz3-build --parallel 10 --target shell test-z3 build_z3_python_bindings
cp /root/hoz3-build/z3 /root/hoz3-data/z3-baseline
python3 scripts/hoz3.py /root/hoz3-data/TPTP-v10.0.0 \
    --vampire vampire --z3 /root/hoz3-data/z3-baseline --revision "$(git rev-parse HEAD)" \
    --extract /mnt/c/TPTP/HigherOrder --workers 6 --progress baseline
```

The TPTP archive SHA-256 is `f23c2cb84c501f2c9441a4c056111d4db9a1e07dc74421760563ff0e2917499e`.
The full corpus is installed in `C:\TPTP`. The WSL-native copy avoids timing
cross-filesystem file access and serves as the include root. The subset under
`C:\TPTP\HigherOrder` contains problem files and `modal-excluded.txt`.
The filter checks TPTP modal syntax,
legacy modal operator names and modal annotations in problem and include files.
The benchmark runner caches measurements next to the corpus, keyed by solver
binary, command, revision (Z3), and worker count. Use a new progress label after
a validated change. Compare solved sets as well as totals and investigate any
new `BUG` result or previously solved problem lost.

The baseline used two six-worker batches in parallel: one per solver until
Vampire finished, then two disjoint Z3 batches for the remaining cases.

Vampire can reject higher-order inputs that require built-in theory reasoning
(for example, `ANA046^1.p`). A run that exits without an SZS status is recorded
as an exit, not a timeout or a solve.

## Investigations

### ALG281^5: overlap universal equalities before ground E-matching

Vampire proved `Problems/ALG/ALG281^5.p` in **0.034 s**; baseline Z3 timed out.
This is a THF input, but the proof only needs equational reasoning. Z3 encodes
the application as nested array selects. Changing the encoding to ordinary
uninterpreted functions still timed out; the missing step was inferring new
universal equations without waiting for matching ground terms.

**Informal proof.** Write multiplication as `*`, the left identity as `e`,
and the left inverse operation as `j`. Associativity, `j(x) * x = e`, and
`e * y = y` give `j(x) * (x * y) = y`. Apply this identity again with `j(x)`
as its first argument and `x * y` as its second. The inner product reduces to
`y`, so `j(j(x)) * y = x * y`. Set `y = j(x)` and use the original left-inverse
law at `j(x)` to conclude `x * j(x) = e`.

**What Vampire did.** It negated the goal and introduced a counterexample
constant. Constrained superposition and demodulation gave the first identity
(`f13`, `f16`). A self-overlap produced the second identity (`f21`).
Superposition into the original inverse axiom gave the right-inverse law
(`f46`), contradicting the counterexample (`f71`, `f72`).

**Change.** Z3 now adds a bounded set of overlap consequences for small TPTP
goals with applicative equations. It unifies a shrinking side with a nonvariable
subterm of another equation using separate variable banks, then adds the
universally closed consequence. It keeps all premises, skips proof-tracking
states, and can be disabled with `tptp.equational_overlaps=false`.

**Focused comparison.** Five-second wall limit, paired cases `ALG270^5.p`
through `ALG289^5.p`: baseline Z3 solved **5/20**, patched Z3 solved **7/20**,
with no solved case lost. This is a focused result, not a full-corpus delta.

| Benchmark | Baseline Z3 | Patched Z3 |
| --- | --- | --- |
| `ALG281^5.p` | 5.000 s / Timeout | 0.232 s / Theorem |
| `ALG284^5.p` | 5.000 s / Timeout | 2.353 s / Theorem |

The theorem regression times out on the original shell and passes on the
patched shell. The same test also checks that a variant without a left identity
remains counter-satisfiable. `test-z3 /a` passed all 153 tests. The separate
`tptp` test still fails on its rational-literal error-code assertion; the
original shell and the patched shell with overlaps disabled reproduce it.
The shell suite's `.log` diagnostic test also fails identically on the
original and patched binaries.

### SYO553^1: synthesize a lambda witness for a function equation

Vampire proved `Problems/SYO/SYO553^1.p` in **0.017 s** in the baseline;
Z3 with the preceding overlap improvement still timed out. The conjecture
asks for a binary function that always returns its second argument.

**Informal proof.** Take `F = lambda x. lambda y. y`. For arbitrary `x`
and `y`, applying `F` to both arguments beta-reduces to `y`, as required.
Vampire negates the conjecture and introduces a counterexample pair for
each `F`. Its `projection` inference (`f8`) chooses this lambda for `F`.
Beta/eta normalization (`f10`) then turns the alleged counterexample
into a disequality between identical terms, which closes the proof (`f11`).

**Change.** Z3 recognizes a negated existential whose body defines one
function by equality on all of its arguments. The preprocessor builds the
curried lambda from the other side and requires it to be closed and have the
existential's sort before discharging the assertion. This avoids quantifier
search for this pattern without assuming that arbitrary function equations
have solutions. Repeated arguments and self-reference do not qualify. The
pass does not run with proof tracking and can be disabled with
`tptp.lambda_witnesses=false`.

**Focused comparison.** The previous Z3 timed out on all six cases at 5 s.
The patched solver proved `SYO553^1.p` in **0.030 s** and also proved
`SYO550^1.p`, `SYO551^1.p`, `SYO552^1.p`, `SYO032^1.p`, and `SYO033^1.p`
in **0.023-0.037 s**. Disabling the new pass restores the timeout on
`SYO553^1.p`. The regression cases also check that a repeated-argument
equation and a self-referential Boolean equation remain counter-satisfiable.

**Full-corpus comparison.** On the same 4,495 cases, the pre-witness
reference solved **2,040** and the patched solver solved **2,011** at 5 s.
Fast Vampire proofs missed by Z3: **448 -> 450**.
The two twelve-worker Z3 sweeps overlapped on the same host; wall-time changes
near the cutoff can reflect load. The raw comparison had 24 gains and
53 losses, with no contradictory verdicts or new `BUG` statuses.
A separate six-worker paired recheck reproduced 11 gains and
0 losses. The Vampire results were reused unchanged.

Reproduced gains: `NUM798^1.p`, `SYO032^1.p`, `SYO033^1.p`, `SYO229^5.p`, `SYO230^5.p`, `SYO231^5.p`, `SYO234^5.p`, `SYO550^1.p`, `SYO551^1.p`, `SYO552^1.p`, `SYO553^1.p`.

### SEV383^5: constant witnesses for predicate literals

Vampire proved `Problems/SEV/SEV383^5.p` in **0.019 s** in the baseline.
The preceding Z3 run gave up. The conjecture asks for a unary predicate
that is false at a given individual `a`.

**Informal proof.** Choose `P = lambda x. false`. Then `P(a)` reduces
to `false`, so `not P(a)` is true. Vampire negated the goal and used
`primitive_instantiation` to test the constantly false predicate (`f11`).
Beta/eta normalization produced `true = false` (`f13`), closing the proof
(`f14`).

**Change.** Recognize a single positive or negative literal whose curried
application is headed by the existentially bound predicate. A constant
predicate of the required polarity makes the literal true at every tuple,
even when the arguments contain universal variables or fixed terms. The
pass does not rewrite a literal headed by a different binder. The same
`tptp.lambda_witnesses` option and proof-tracking guard apply.

**Focused comparison.** On `SEV383^5.p`, the previous solver gave up in
**2.215 s** and the patched solver proved the theorem in **0.018 s**.
The regression tests cover both polarities and a counter-satisfiable formula
whose literal is headed by a universally bound predicate.

**Full-corpus comparison.** The sequential 16-worker sweeps solved **2,088 -> 2,085** of 4,495 problems at 5 s; fast Vampire misses changed **435 -> 432**. The raw comparison had 5 gains and 8 losses; a separate six-worker paired recheck reproduced 2 gains and 0 losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV383^5.p`, `SYN992^1.p`.

### NUM418^1: try projection witnesses after unfolding definitions

Vampire proved `Problems/NUM/NUM418^1.p` in **0.014 s** in the paired
corpus report. The preceding Z3 solver timed out at five seconds.
The conjecture asks for a Church numeral `N` such that `plus N three = three`.

**Informal proof.** Write `three f x = f(f(f(x)))`. By definition,
`plus N three f x = N f (three f x)`. Choose Church zero,
`N = lambda f. lambda y. y`. At any `f` and `x`, the right-hand side
reduces to `three f x`, so the two functions are equal.

**What Vampire did.** It unfolded `plus` and `three` (`f47`) and
beta/eta-normalized the negated equality (`f48`). Projection chose
Church zero (`f49`); normalization made both sides identical (`f52`),
and trivial inequality removal closed the proof (`f53`).

**Change.** When a small existential function equation is not a direct
lambda definition, Z3 tries the well-sorted projections of up to four
curried arguments. It substitutes each closed candidate and discharges
the negated existential only if the entire instantiated body rewrites
to `true`. The regression cases exercise a first and a second projection
at non-variable arguments and a counter-satisfiable equation that no
projection can witness. The existing `tptp.lambda_witnesses` option applies.

**Focused comparison.** Z3 went from a 5-second timeout to **0.019 s**.
Disabling `tptp.lambda_witnesses` on the patched binary restored the timeout.
The targeted tests, default native suite, and CLI and Python smoke checks passed.

**Full-corpus comparison.** The sequential 16-worker sweeps solved **2,088 -> 2,090** of 4,495 problems at 5 s; fast Vampire misses changed **434 -> 434**. The raw comparison had 5 gains and 3 losses. A six-worker paired recheck reproduced 1 gains and 0 losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `NUM418^1.p`.

### SYN991^1: refute universal predicate literals by constant instantiation

Vampire refuted `Problems/SYN/SYN991^1.p` in **0.018 s** in the corpus
report. The preceding Z3 solver gave up. The axioms define reflexivity and
assert that every binary relation is reflexive.

**Informal proof.** Take the empty relation `R = lambda x. lambda y. false`.
The universal axiom states that `R(x,x)` holds for every individual `x`.
But `R(x,x)` reduces to `false`, so the axioms are inconsistent.

**What Vampire did.** It unfolded `refl` and extracted `R(x,x)` (`f11` to `f14`).
Primitive instantiation chose disequality for `R` (`f16`), a different
relation that is also false on the diagonal. After beta/eta normalization
and clausification, the resulting `x != x` closes the proof (`f22` to `f25`).

**Change.** Under the existing `tptp.lambda_witnesses` option, Z3 now
refutes a universally quantified positive or negative predicate literal
when the predicate head is bound by the universal prefix. Instantiating
that binder with the opposite constant predicate falsifies the literal
regardless of its arguments. The check allows multiple universal binders
but does not cross an existential or apply to a fixed predicate head.

**Focused comparison.** Z3 went from `GaveUp` in **0.928 s** to
`Unsatisfiable` in **0.018 s**. Disabling the witness pass restored
`GaveUp`. The targeted tests, default native suite, and CLI and Python
smoke checks passed.

**Full-corpus comparison.** The sequential 16-worker sweeps solved **2,093 -> 2,092** of 4,495 problems at 5 s; fast Vampire misses changed **433 -> 432**. The raw comparison had 3 gains and 4 losses. A six-worker paired recheck reproduced 2 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYN991^1.p`, `SYO286^5.p`.

### SEV121^5: recover equality from all reflexive relations

Vampire proved `Problems/SEV/SEV121^5.p` in **0.015 s** in the corpus
report. The preceding Z3 solver gave up. The conjecture equates the
equality predicate with membership in every reflexive binary relation.

**Informal proof.** If `x = y`, every reflexive relation contains `(x,y)`
because this pair is on the diagonal. Conversely, if every reflexive
relation contains `(x,y)`, choose equality as that relation. Its membership
test on `(x,y)` is exactly `x = y`.

**What Vampire did.** Negative extensionality reduced the function
disequality to a disagreement at two individuals (`f10` to `f14`).
When the individuals differ, primitive instantiation chose equality
as the reflexive relation (`f47`), contradicting that all reflexive
relations contain the pair (`f55`, `f67`). When the individuals agree,
superposition and demodulation use the alleged counterexample relation's
diagonal facts to rule it out (`f68` to `f71`).

**Change.** Z3 rewrites the normalized quantification over reflexive
relations to an equality between the two tested arguments. It requires
the antecedent to quantify over the full diagonal of the same relation,
and both arguments must be independent of that relation's binder.
The rewrite handles nested occurrences under other binders and is
controlled by `tptp.lambda_witnesses`.

**Focused comparison.** Z3 went from `GaveUp` in **0.026 s** to `Theorem`
in **0.017 s**. Disabling the witness pass restored `GaveUp`. Regressions
cover non-variable arguments, non-diagonal premises, and arguments that
depend on the relation. The targeted tests, default native suite, and CLI
and Python smoke checks passed.

**Full-corpus comparison.** The new 16-worker sweep solved **2,091** of 4,495 problems at 5 s, compared with **2,092** in the preceding published sweep under the same settings. Fast Vampire misses changed **432 -> 430**. The raw comparison had 5 gains and 6 losses. A six-worker paired recheck reproduced 4 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV121^5.p`, `SYO226^5.p`, `SYO356^5.p`, `SYO361^5.p`.

### SEV048^5: try constant predicates in compound formulas

Vampire proved `Problems/SEV/SEV048^5.p` in **0.016 s** in the corpus
report. The preceding Z3 solver timed out. The conjecture asks for a
transitive binary relation on predicates.

**Informal proof.** Choose the full relation: `R = lambda x. lambda y. true`.
For every triple `x,y,z`, `R(x,z)` is true, so the transitivity implication
holds regardless of its premises.

**What Vampire did.** It negated the goal and introduced a counterexample
triple for each `R` (`f5` to `f7`). The alleged counterexample needs
`R(x,z)` to be false (`f8`). Imitation chose the constantly true relation
(`f18`); beta/eta normalization reduced the literal to `true != true`
and closed the refutation (`f23`, `f24`).

**Change.** Z3 now tries both constant predicates for small negated
existential goals with compound bodies. It constructs a closed curried
constant array of the binder's sort, substitutes it, and only discharges
the assertion if the entire instantiated formula rewrites to `true`.
The search shares the existing projection witness size and arity bounds.

**Focused comparison.** Z3 went from a 5-second timeout to **0.018 s**.
Disabling the witness pass restored the timeout. The regression tests
exercise both constant choices and a counter-satisfiable formula that
neither constant can witness. Targeted tests, the default native suite,
and CLI and Python smoke checks passed.

**Full-corpus comparison.** The new 16-worker sweep solved **2,102** of 4,495 problems at 5 s, compared with **2,091** in the preceding published sweep under the same settings. Fast Vampire misses changed **430 -> 421**. The raw comparison had 12 gains and 1 loss. A six-worker paired recheck reproduced 5 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV048^5.p`, `SEV049^5.p`, `SEV081^5.p`, `SYO296^5.p`, `SYO378^5.p`.

### SYO379^5: substitute a lambda fixed by an existential equality

Vampire proved `Problems/SYO/SYO379^5.p` in **0.017 s** in the corpus
report. The preceding Z3 solver gave up. The conjecture asks for a
nonempty predicate equal to the singleton predicate for `c`.

**Informal proof.** Choose `P = lambda x. x = c`. It is the required
predicate by definition, and `c` witnesses nonemptiness because `c = c`.

**What Vampire did.** It unfolded both definitions (`f16`, `f17`) and
normalized the negated goal. The resulting clause says that any predicate
equal to the singleton is false at every individual (`f21`). Equality
resolution substitutes the singleton for that predicate (`f24`), leaving
`c != x` for arbitrary `x`. Instantiating `x` with `c` produces `c != c`
and closes the refutation (`f33`, `f35`).

**Change.** Z3 substitutes a nonrecursive lambda that is equated to an
existential function variable in a conjunct. The equality forces that
value, so the substitution preserves equivalence while simplifying the
other conjuncts. Binder-aware substitution preserves references to outer
variables, and the theory rewriter removes the vacuous existential.

**Focused comparison.** Z3 went from `GaveUp` in **1.589 s** to `Theorem`
in **0.020 s**. Disabling the witness pass restored `GaveUp`. Regressions
cover a lambda referring to an outer binder, an empty predicate, and a
self-reference that must not be substituted. Targeted tests, the default
native suite, and CLI and Python smoke checks passed.

The first corpus sweep caught a regression on `SYO378^5.p`: beta
reduction exposed a second lambda definition after the rewrite had
already visited the formula. Z3 now repeats rewriting and beta reduction
for up to four rounds, restoring the proof of `SYO378^5.p` in **0.017 s**
while preserving the gain on `SYO379^5.p`. The nested form is covered by
a regression test.

**Full-corpus comparison.** The corrected 16-worker sweep solved **2,103** of 4,495 problems at 5 s, compared with **2,102** in the preceding published sweep under the same settings. Fast Vampire misses changed **421 -> 420**. The raw comparison had 4 gains and 3 losses. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO379^5.p`.

### SEV260^5: substitute lambdas in universal equality guards

Vampire proved `Problems/SEV/SEV260^5.p` in **0.017 s** in the corpus
report. The preceding Z3 solver timed out.

**Informal proof.** Write `S` and `T` for the two families of open sets.
The relevant premise says that the inverse image under `f` of any set in
`S` belongs to `T`. If the complement of `X` belongs to `S`, its inverse
image therefore belongs to `T`. Inverse image commutes with complement
pointwise: both resulting predicates map `x` to `not X(f(x))`. So the
complement of the inverse image of `X` belongs to `T`, as required.

**What Vampire did.** Equality resolution substituted the complement
lambda and the inverse-image lambda into guarded membership statements
(`f35`, `f36`). It combined those memberships by constrained
superposition (`f46`); beta/eta normalization exposed the same predicate
on both sides of the contradiction (`f41`, `f52`, `f53`).

**Change.** Z3 now substitutes nonrecursive lambda definitions from
universal equality guards, including guards with other conjuncts and
quantifiers with several declarations. The substitution preserves the
other guards and binders, and the theory rewriter eliminates the now
vacuous variable. An equality in a positive disjunct is not a guard.

**Focused comparison.** Z3 went from a 5-second timeout to **0.029 s**.
Disabling the witness pass restored the timeout.

**Full-corpus comparison.** The new 16-worker sweep solved **2,103** of 4,495 problems at 5 s, compared with **2,103** in the preceding published sweep under the same settings. Fast Vampire misses changed **420 -> 419**. The raw comparison had 3 gains and 3 losses. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV260^5.p`.

### SYO194^5: try projection witnesses under other quantifiers

Vampire proved `Problems/SYO/SYO194^5.p` in **0.018 s** in the isolated
proof run. The preceding Z3 solver gave up. The conjecture says that each
individual has a function that fixes it.

**Informal proof.** For any `x`, choose the identity `F = lambda y. y`.
Then `F(x)` reduces to `x`. The same function works for every `x`. Vampire
negated the conjecture, replaced the alleged counterexample with a
constant (`f4`), and used projection to choose the identity (`f7`).
Beta/eta normalization reduced the disequality to `x != x`, closing
the proof (`f8`, `f9`).

**Change.** Z3 now checks existential lambda witnesses while visiting
quantifiers, rather than only when the entire assertion is a negated
existential. This lets a closed projection witness an existential under a
universal binder without capturing variables from that binder. The same
normalization check and existing search bounds apply.

**Focused comparison.** Z3 went from `GaveUp` in **2.953 s** to `Theorem`
in **0.023 s**. Disabling the witness pass restored `GaveUp`. The regression
tests cover a non-variable projection argument under a universal binder
and a counter-satisfiable formula that no projection can witness.

**Full-corpus comparison.** The new 16-worker sweep solved **2,108** of 4,495 problems at 5 s, compared with **2,103** in the preceding published sweep under the same settings. Fast Vampire misses changed **419 -> 414**. The raw comparison had 7 gains and 2 losses. A six-worker paired recheck reproduced 4 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV056^5.p`, `SYO194^5.p`, `SYO200^5.p`, `SYO267^5.p`.

### SYO005^1: reduce Leibniz equality before instantiation

Vampire proved `Problems/SYO/SYO005^1.p` in **0.013 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** If every predicate true of `F` is true of `G`, choose
the predicate `H |-> (H = F)`. It holds at `F`, so it holds at `G`, giving
`F = G`. Hence `F(x) = G(x)` for every `x`, and no predicate on those
results can distinguish them.

**What Vampire did.** It unfolded the definitions (`f20`, `f21`) and
turned the universal predicate implication (`f25`) into `F = G` via
Leibniz equality elimination (`f32`). Argument congruence (`f42`) and
superposition (`f44`) made the allegedly distinguishing predicate true
and false of the same term (`f45`, `f46`).

**Change.** Z3 rewrites `forall P. P(s) => P(t)` to `s = t` when neither
argument depends on `P`. Equality implies the original formula by
substitutivity; the predicate `z |-> (z = s)` proves the reverse. The
rewriter shifts references to enclosing variables when removing `P`.

**Focused comparison.** Z3 went from `Timeout` to `Theorem` in **0.017 s**.
Disabling `tptp.lambda_witnesses` restored the timeout. The tests cover
function arguments, reversed disjunct order, and a predicate-dependent
argument that must not be rewritten. `SYO035^1.p` also went from timeout
to `Theorem` in **0.025 s** in isolation.

**Regression and fix.** The first sweep exposed `SYO324^5.p`: the
universal-only rewrite removed two predicate quantifiers but left a
third that asks whether any predicate can distinguish two terms.
Without SMT-LIB dumping, the old binary proved it in 0.024-0.031 s
while the universal-only binary timed out in three alternating runs.
The simplifier now also rewrites `exists P. P(s) & ~P(t)` to `s != t`
under the same independence check. A singleton predicate supplies the
witness for distinct terms; identical terms cannot be distinguished.
With both rewrites, Z3 proved `SYO324^5.p` in **0.021 s** and retained
the `SYO005^1.p` gain. The regression tests cover the existential
form as well as the universal form.

**Full-corpus comparison.** The corrected 16-worker sweep solved **2,110** of 4,495 problems at 5 s, compared with **2,108** in the preceding published sweep under the same settings. Fast Vampire misses changed **414 -> 411**. The raw comparison had 5 gains and 3 losses. A six-worker paired recheck reproduced 4 gains and no losses. There were no contradictory verdicts or new `BUG` results; `SYO324^5.p` remained a theorem. Vampire measurements were reused.

Reproduced gains: `SYO005^1.p`, `SYO035^1.p`, `SYO236^5.p`, `SYO277^5.p`.

### SYO311^5: try complete small Boolean truth tables as witnesses

Vampire proved `Problems/SYO/SYO311^5.p` in **0.073 s** in an isolated
proof run. The preceding Z3 returned `GaveUp` in **2.703 s**.

**Informal proof.** Choose `F(x,y) = x and y`. Its only true row is
`(true,true)`, as required. The other conjunct compares the value of
an arbitrary predicate at `true` and at `true => true`; these arguments
are the same Boolean value.

**What Vampire did.** After negation and splitting, primitive instantiation
substituted the conjunction lambda (`f36`). Beta/eta normalization (`f88`)
and Boolean simplification closed the branch (`f117`). The remaining
propositional clauses were inconsistent (`s8`, `f123`).

**Change.** Z3's bounded witness search now tries all Boolean truth tables
for one or two Boolean inputs, represented as closed lambdas. The two
constant tables are already covered by the existing search. Only a
witness whose substitution and normalization turn the *entire* body into
`true` discharges the existential. Tests cover unary negation, an
asymmetric binary table, and a table whose required rows conflict with
a quantified symmetry constraint.

**Focused comparison.** Z3 now proves `SYO311^5.p` in **0.017 s**.
Disabling `tptp.lambda_witnesses` restores `GaveUp`. `SYO310^5.p`,
whose witness is Boolean equivalence rather than conjunction, also
changed from `GaveUp` to `Theorem` in **0.018 s**.

**Full-corpus comparison.** The new 16-worker sweep solved **2,110** of 4,495 problems at 5 s, compared with **2,110** in the preceding published sweep under the same settings. Fast Vampire misses changed **411 -> 409**. The raw comparison had 4 gains and 4 losses. A six-worker paired recheck reproduced 3 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO310^5.p`, `SYO311^5.p`, `SYO559^1.p`.

### SYO364^5: eliminate Leibniz predicates inside mixed binders

Vampire proved `Problems/SYO/SYO364^5.p` in **0.089 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** For any `X` and `Y`, the first premise says no
predicate distinguishes `f(X)(Y)` from `g(X)(Y)`. Choosing the predicate
that tests equality to `f(X)(Y)` gives pointwise equality. The second
premise similarly gives `h(Z) = j(Z)` for every `Z`, so extensionality
gives `h = j`. The first equality at `X = h`, followed by congruence
and extensionality, gives `f(h) = g(j)`, as required.

**What Vampire did.** Leibniz equality elimination replaced the two
predicate implications by pointwise equalities (`f18`, `f37`).
Negative extensionality and constrained superposition turned a
purported difference between `f(h)` and `g(j)` into a difference
between `h` and `j` (`f17`, `f54`, `f55`). Extensionality supplied an
input at which they must differ, contradicting `f18` (`f56`, `f57`).

**Change.** Z3 now recognizes the same bound predicate in both
applications even when the quantifier also binds other variables.
It checks that neither argument depends on the predicate, then
leaves the remaining variable indices unchanged and lets the theory
rewriter remove the unused predicate binder. This also handles the
dual existential form. Distinct predicate heads are not rewritten.

**Focused comparison.** Z3 now proves `SYO364^5.p` in **0.019 s**.
Disabling `tptp.lambda_witnesses` restores the timeout. The regression
tests check elimination in both quantifier kinds without dropping
ordinary variables, and retain formulas with two distinct predicates.

**Full-corpus comparison.** The new 16-worker sweep solved **2,114** of 4,495 problems at 5 s, compared with **2,110** in the preceding published sweep under the same settings. Fast Vampire misses changed **409 -> 408**. The raw comparison had 5 gains and 1 losses. A six-worker paired recheck reproduced 1 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO364^5.p`.

### NUM419^1: try bounded iteration witnesses

Vampire proved `Problems/NUM/NUM419^1.p` in **0.061 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** A Church numeral represents repeated application of
an endofunction. Choose Church one, `N(f)(x) = f(x)`. In `plus N three`,
the inner numeral applies `f` three times, and `N` applies it once more.
Thus `plus N three` agrees with `four` on every `f` and `x`.

**What Vampire did.** It unfolded `plus`, `three`, and `four` (`f47`,
`f48`), then used negative extensionality twice (`f49`, `f51`) to obtain
a disagreement at a function and an input. Equality resolution (`f54`)
chose the one-step lambda, up to beta/eta equivalence. Normalizing the
remaining disequality made its sides identical (`f60`, `f61`).

**Change.** For an equality witness of type `(T -> T) -> T -> T` with
non-array `T`,
Z3 tries one through four applications of the function argument to the
value argument, after the existing projection candidates. These are
closed lambda candidates, and the same bounded substitution and
normalization check must prove the whole existential body.

**Focused comparison.** Z3 now proves `NUM419^1.p` in **0.019 s**.
Disabling `tptp.lambda_witnesses` restores the timeout. The projection
case `NUM418^1.p` still proves in **0.023 s**. The regressions cover a
two-step iteration and a false existential whose right-hand side
varies while the application arguments are fixed.

**Full-corpus comparison.** The new 16-worker sweep solved **2,119** of 4,495 problems at 5 s, compared with **2,114** in the preceding published sweep under the same settings. Fast Vampire misses changed **408 -> 405**. The raw comparison had 7 gains and 2 losses. A six-worker paired recheck reproduced 3 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `NUM020^1.p`, `NUM419^1.p`, `NUM799^1.p`.

### SEV084^5: try equality as a binary relation witness

Vampire proved `Problems/SEV/SEV084^5.p` in **0.046 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** Let `R(P,Q)` mean `P = Q`. Equality is reflexive
and transitive. The all-true and all-false predicates disagree at
every individual; since the domain is nonempty, `R` does not relate them.

**What Vampire did.** Primitive instantiation chose the equality lambda
(`f159`). Beta/eta normalization exposed ordinary equalities (`f165`).
Argument congruence ruled out equality of the true and false predicates
(`f112`-`f118`), and demodulation used transitivity to contradict the
remaining case (`f187`-`f191`).

**Change.** Z3 now tries the closed candidate `lambda x y. x = y` for a
binary relation on functions or predicates of the same type. Boolean
argument sorts already have this candidate in the truth-table search. The rewrite
discharges the existential only if the entire substituted body
normalizes to `true`. A negative test checks that reflexivity alone
does not suffice when another conjunct forbids symmetric edges.

**Focused comparison.** Z3 now proves `SEV084^5.p` in **0.016 s**.
Disabling `tptp.lambda_witnesses` restores the timeout. The same
candidate also proved `SEV087^5.p` in **0.019 s** and `SEV158^5.p`
in **0.018 s**; both previously timed out.

**Regression and fix.** The first sweep found eight reproducible gains
and two losses. `SYO340^5.p` gave up and `SYO341^5.p` timed out, despite
the old and new SMT-LIB dumps being identical. Both problems quantify
relations on individuals. Restricting the candidate to relations on
functions or predicates restored both `CounterSatisfiable` verdicts in
**0.028 s** and retained all eight gains in isolation.

**Full-corpus comparison.** The corrected 16-worker sweep solved **2,127** of 4,495 problems at 5 s, compared with **2,119** in the preceding published sweep under the same settings. Fast Vampire misses changed **405 -> 396**. The raw comparison had 11 gains and 3 losses. A six-worker paired recheck reproduced 8 gains and no losses. There were no contradictory verdicts or new `BUG` results, and both countermodel cases remained `CounterSatisfiable`. Vampire measurements were reused.

Reproduced gains: `SEV052^5.p`, `SEV058^5.p`, `SEV082^5.p`, `SEV083^5.p`, `SEV084^5.p`, `SEV086^5.p`, `SEV087^5.p`, `SEV158^5.p`.

### SYO259^5: try simultaneous constant predicate witnesses

Vampire proved `Problems/SYO/SYO259^5.p` in **0.021 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** Choose both existential predicates to be always
true. Each of the three disjunctions then has a true disjunct,
regardless of the outer variables or predicate.

**What Vampire did.** It negated the goal and extracted a universal
clause in which at least one of the proposed predicates must be false
at a test point (`f11`). It split that clause (`f25`), refuted the
second branch by instantiating with a complemented predicate and
resolving (`f52`-`f64`), and closed the first branch by imitating
`true` (`f83`-`f96`). The propositional refutation combined the two
contradictions (`f97`).

**Change.** Z3 now tries all combinations of constant true and false
predicates when two or three predicates share an existential binder.
The existing bounds on predicate arity and body size still apply.
Substitution is simultaneous and respects declaration order, and
the entire instantiated body must normalize to `true`. The tests
cover different predicate arities, opposite truth values, and an
incompatible universally quantified conjunct.

**Focused comparison.** Z3 now proves `SYO259^5.p` in **0.017 s**,
down from a five-second timeout. Disabling `tptp.lambda_witnesses`
restores the timeout.

**Regression and fix.** The first sweep confirmed the target gain and
also proved `SEV088^5.p`, but `SYO340^5.p` changed from
`CounterSatisfiable` to `GaveUp` with no change in its SMT-LIB dump.
Joint search now skips quantified bodies that refer to enclosing
binders, avoiding speculative normalization in that case. The corrected
binary found the countermodel in **0.029 s** and retained both new proofs.

**Full-corpus comparison.** The corrected 16-worker sweep solved **2,112** of 4,495 problems at 5 s, compared with **2,127** in the preceding published sweep under the same settings. Fast Vampire misses changed **396 -> 399**. The raw comparison had 3 gains and 18 losses. A six-worker paired recheck reproduced 2 gains and no losses. There were no contradictory verdicts or new `BUG` results, and `SYO340^5.p` remained `CounterSatisfiable`. Vampire measurements were reused.

Reproduced gains: `SEV088^5.p`, `SYO259^5.p`.

### SYO263^5: recognize pointwise lambda definitions

Vampire proved `Problems/SYO/SYO263^5.p` in **0.020 s** in an isolated
proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** Choose `N(x) = not P(x)` and let `M` be always true.
The conjunct defining `N` then holds by construction; `P(b) or N(b)`
is excluded middle, and `M` makes both remaining disjunctions true.

**What Vampire did.** After negating and splitting the goal, it used
imitation to choose the constant true predicate (`f160`-`f173`) and
primitive instantiation to introduce the complement lambda (`f200`).
Beta/eta normalization and superposition forced incompatible truth
values for the same predicate application (`f269`, `f303`, `f308`),
and the final propositional refutation combined the branches (`f313`).

**Change.** An existential conjunct of the form `forall x. F(x) = t`
can define `F` by lambda abstraction when `F` is existentially bound,
the arguments are exactly the pointwise binders, and the definition
does not depend on `F`. The Boolean disequality form defines `F` by the
complement instead. The existing capture-avoiding substitution and
normalization then expose the remaining constant witness.

**Focused comparison.** Z3 now proves `SYO263^5.p` in **0.017 s** and
the related `SYO264^5.p` in **0.018 s**. Disabling
`tptp.lambda_witnesses` restores the target timeout. The regression
tests cover a definition depending on an outer predicate and check
that a recursive pointwise definition is not eliminated.

**Full-corpus comparison.** The new 16-worker sweep solved **2,131** of 4,495 problems at 5 s, compared with **2,112** in the preceding published sweep under the same settings. Fast Vampire misses changed **399 -> 392**. The raw comparison had 21 gains and 2 losses. A six-worker paired recheck reproduced 3 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV174^5.p`, `SYO263^5.p`, `SYO264^5.p`.

### SYO227^5: eliminate finite predicate separation

Vampire proved `Problems/SYO/SYO227^5.p` in **0.014 s** in an isolated
proof run. The preceding Z3 returned `GaveUp` in **4.305 s**.

**Informal proof.** Irreflexivity and the two edges `a < b` and `b < c`
give `a != b` and `b != c`. The singleton predicate `P(x) = (x = b)`
is therefore true at `b` and false at both `a` and `c`.

**What Vampire did.** Leibniz equality elimination (`f16`, `f35`)
replaced the negated separation goal with `a = b or b = c`.
Equality resolution derived irreflexivity (`f15`); superposition shows
each equality would force `b < b` (`f55`, `f58`). The propositional
refutation (`f61`) then closes the proof.

**Change.** Z3 generalizes its two-literal Leibniz rewrite to bounded
conjunctions on one existential unary predicate and the dual universal
disjunctions. Separation is possible exactly when every positive point
differs from every negative point: the characteristic predicate of the
positive points witnesses the reverse implication. The rewrite rejects
arguments that depend on the eliminated predicate and preserves other
binders. Tests cover both polarities, a mixed binder, and a dependent
argument that must not be rewritten.

**Focused comparison.** On the same runner, Z3 went from `GaveUp`
in **4.319 s** to `Theorem` in **0.023 s**. Disabling
`tptp.lambda_witnesses` restored `GaveUp` in **4.280 s**.

**Full-corpus comparison.** The 16-worker sweep solved **2,132** of 4,495 problems at 5 s, compared with **2,131** in the preceding published sweep under the same settings. Fast Vampire misses changed **392 -> 391**. The raw comparison had 6 gains and 5 losses. A six-worker paired recheck reproduced 2 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO227^5.p`, `SYO302^5.p`.

### SYO266^5: eliminate a pointwise Boolean predicate

Vampire proved `Problems/SYO/SYO266^5.p` in **0.056 s** in an isolated
proof run. The preceding Z3 returned `GaveUp` in **0.086 s**.

**Informal proof.** If `P(x) or Q(x)` holds everywhere, choose the
witness `S = Q`. Then `S(x) or P(x)` holds, and `not S(x) or Q(x)`
is a tautology. Conversely, if both clauses hold for some `S`, resolve
them on `S(x)` to obtain `P(x) or Q(x)` at every point.

**What Vampire did.** Constrained superposition resolved the two
clauses for a Skolem predicate (`f56`, `f57`). In the other direction,
equality factoring instantiated the universal predicate with `Q`
(`f72`); the resulting clauses contradicted each other (`f85`-`f88`).
The propositional refutation combined the branches (`f89`).

**Change.** When every occurrence of `S` is `S(x)`, Z3 rewrites
`exists S. forall x. B(S(x), x)` to `forall x. B(true, x) or B(false, x)`.
The reverse implication uses the lambda `S(x) = B(true, x)`. The dual
rewrite uses conjunction. Calls at another argument or uses of `S`
as a value prevent elimination. Tests cover both polarities, an outer
binder, and rejection of a call at a different argument.

**Focused comparison.** Z3 went from `GaveUp` in **0.035 s** to
`Theorem` in **0.025 s**. Disabling `tptp.lambda_witnesses` restored
`GaveUp` in **0.029 s**.

**Full-corpus comparison.** The 16-worker sweep solved **2,132** of 4,495 problems at 5 s, compared with **2,132** in the preceding published sweep under the same settings. Fast Vampire misses changed **391 -> 391**. The raw comparison had 7 gains and 7 losses. A six-worker paired recheck reproduced 4 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `ALG247^2.p`, `ALG262^2.p`, `SWX161^1.p`, `SYO266^5.p`.

### SYO885^1.033.003: synthesize constant functions from output equations

Vampire proved `Problems/SYO/SYO885^1.033.003.p` in **0.063 s** in an
isolated proof run. The preceding Z3 timed out at five seconds.

**Informal proof.** All three applications of `F` must return the same
term `f(a0, a1, a2)`. Let `F` ignore its arguments and return that term.
Each required equality then reduces to reflexivity.

**What Vampire did.** Equality resolution (`f6`) imitates the head `f`
in the negated clause, leaving helper functions for two arguments.
Further equality resolution (`f12`) makes these helpers constant.
Beta normalization exposes only reflexive disequalities (`f13`),
which are deleted to close the refutation (`f14`).

**Change.** Z3 tries a constant function when a small, quantifier-free
body equates a saturated application of the existential function to a
non-Boolean output independent of that function. The candidate may
refer to an enclosing binder. Z3 substitutes it and accepts it only
when the entire body simplifies to true. Tests cover a curried witness
depending on an outer variable and a candidate that satisfies only one
part of the goal.

**Focused comparison.** Z3 now proves the target in **0.021 s**,
down from a five-second timeout. Disabling `tptp.lambda_witnesses`
restored the timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,141** of 4,495 problems at 5 s, compared with **2,132** in the preceding published sweep under the same settings. Fast Vampire misses changed **391 -> 388**. The raw comparison had 9 gains and 0 losses. A six-worker paired recheck reproduced 3 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `ALG267^1.p`, `ALG267^2.p`, `SYO885^1.033.003.p`.

### SYO024^1: parse parenthesized connectives as THF arguments

Vampire proved `Problems/SYO/SYO024^1.p` in **0.056 s** in an isolated
proof run. The preceding Z3 dropped the conjecture at `(&)` and
returned `GaveUp`.

**Informal proof.** For every pair of Boolean inputs, `x & y` and
`not (not x or not y)` agree by De Morgan's law. The two curried
functions are therefore equal by extensionality, so any predicate
that holds of one holds of the other.

**What Vampire did.** It derived a disequality between the functions
from the negated Leibniz equality (`f20`, `f21`). Negative
extensionality introduced a distinguishing argument for each of the
two function layers (`f23`, `f25`). Propositional reasoning then
ruled out a differing result, closing the refutation (`f73`).

**Change.** The THF parser now uses its existing parenthesized-atom
parser for an argument to `@`, so a connective term receives the same
Boolean lambda semantics in argument position as elsewhere. Tests
cover binary and unary connectives, chained applications, and ordinary
negation precedence inside an argument.

**Focused comparison.** On the original files, Z3 now proves
`SYO024^1.p` in **0.024 s** and `SYO042^2.p` in **0.022 s**.
The preceding Z3 returned `GaveUp` on both after a parse error.

**Full-corpus comparison.** The 16-worker sweep solved **2,140** of 4,495 problems at 5 s, compared with **2,141** in the preceding published sweep under the same settings. Fast Vampire misses changed **388 -> 387**. The raw comparison had 5 gains and 6 losses. A six-worker paired recheck reproduced 3 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO024^1.p`, `SYO042^1.p`, `SYO042^2.p`.

### SEV239^5: eliminate lambda definitions across nested existentials

Vampire proved `Problems/SEV/SEV239^5.p` in **0.015 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** A point `x` belongs to `y` exactly when it belongs
to a singleton whose element `u` belongs to `y`. In the forward
direction choose `u = x` and the singleton predicate `z = x`.
In the reverse direction, membership in the singleton forces `x = u`.

**What Vampire did.** Negative extensionality introduced a point of
disagreement (`f10`). In one direction equality resolution instantiated
the predicate with the singleton (`f60`); in the other, superposition
identified the disagreement point with the singleton's element (`f96`,
`f102`). The resulting contradictions close the refutation (`f105`).

**Change.** Z3 can now eliminate an outer existential function defined
by a lambda in an inner existential conjunct. It shifts the sibling
conjuncts into the inner scope before substitution, so the definition
can refer to inner binders without capturing references in siblings.
Tests cover both scopes, reversed equality, and rejection of a
recursive definition.

**Focused comparison.** Z3 now proves `SEV239^5.p` in **0.020 s** and
`SEV221^5.p` in **0.021 s**, both down from a five-second timeout.
Disabling `tptp.lambda_witnesses` restores both timeouts.

**Full-corpus comparison.** The 16-worker sweep solved **2,153** of 4,495 problems at 5 s, compared with **2,140** in the preceding published sweep under the same settings. Fast Vampire misses changed **387 -> 378**. The raw comparison had 14 gains and 1 losses. A six-worker paired recheck reproduced 7 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV124^5.p`, `SEV125^5.p`, `SEV129^5.p`, `SEV130^5.p`, `SEV221^5.p`, `SEV223^5.p`, `SEV239^5.p`.

### SYO218^5: eliminate quantification over two function observations

Vampire proved `Problems/SYO/SYO218^5.p` in **0.073 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** The premise says that every function returning
`x` on the singleton `{x}` returns `y` on `{y}`. Apply it to the
constant function returning `x`: it must return both `x` and `y`
on `{y}`, so `x = y`.

**What Vampire did.** Imitation instantiated the function with the
constant lambda (`f12`); beta normalization and removal of a reflexive
disequality (`f13`, `f14`) yielded `x = y`, contradicting the negated
conjecture (`f15`).

**Change.** Z3 rewrites `forall F. F(s) = x => F(t) = y` when all four
terms are independent of `F`. The constant function forces `x = y`.
If `s = t` this is sufficient; otherwise a function can return `x` at
`s` and a value different from `y` at `t` unless the result sort has
only one value. The rewrite retains that singleton-sort condition
and also implements the existential dual.

**Focused comparison.** Z3 now proves `SYO218^5.p` in **0.019 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.
Tests cover both polarities and the singleton result-sort case.

**Full-corpus comparison.** The 16-worker sweep solved **2,152** of 4,495 problems at 5 s, compared with **2,153** in the preceding published sweep under the same settings. Fast Vampire misses changed **378 -> 377**. The raw comparison had 2 gains and 3 losses. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SYO218^5.p`.

### SEV057^5: try identity witnesses in quantified conditions

Vampire proved `Problems/SEV/SEV057^5.p` in **0.027 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** Choose the identity function. It maps each member
of the set to itself. For any member `y`, choose `y` as its preimage;
every preimage under the identity is equal to `y`.

**What Vampire did.** Equality resolution introduced the identity
lambda (`f210`) and specialized the preimage condition to it (`f260`).
Beta normalization exposes reflexive equalities, and resolution rules
out the remaining membership counterexamples (`f340`-`f348`), closing
the refutation (`f349`).

**Change.** Z3 now tries the existing identity projection for a unary
endofunction in a small quantified condition, not just an equation.
It replaces the existential with true only if substituting the
identity and normalizing makes the entire condition true.

**Focused comparison.** Z3 now proves `SEV057^5.p` in **0.020 s**,
down from a five-second timeout, and `SEU917^5.p` in **0.021 s**,
where the previous build gave up. Both gains disappear with
`tptp.lambda_witnesses=false`. The related `SEV080^5.p`, which states
unique preimages through an equality between lambdas, still times out.

**Full-corpus comparison.** The 16-worker sweep solved **2,149** of 4,495 problems at 5 s, compared with **2,152** in the preceding published sweep under the same settings. Fast Vampire misses changed **377 -> 377**. The raw comparison had 3 gains and 6 losses. A six-worker paired recheck reproduced 2 gains and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEU917^5.p`, `SEV057^5.p`.

### SEU882^5: try constant outputs in mixed existential binders

Vampire proved `Problems/SEU/SEU882^5.p` in **0.064 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** Given a desired value `y`, let `F` be the
constant function returning `y`. Any argument `x` then satisfies
`F(x) = y`.

**What Vampire did.** It negated the goal and Skolemized the desired
value (`f5`). Imitation instantiated the function with the constant
lambda returning that value (`f7`). Beta normalization exposed a
reflexive disequality (`f10`), which closed the refutation (`f11`).

**Change.** Z3 now tries a constant-output witness on an equation
when the function shares its existential binder with other variables.
It substitutes only that function and accepts the candidate only
when the whole equation rewrites to true. Tests cover a curried
function, references to enclosing and sibling variables, and rejection
of a recursive output.

**Focused comparison.** Z3 now proves `SEU882^5.p` in **0.019 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,153** of 4,495 problems at 5 s, compared with **2,149** in the preceding published sweep under the same settings. Fast Vampire misses changed **377 -> 376**. The raw comparison had 5 gains and 1 loss. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEU882^5.p`.

### SEV236^5: eliminate subset witnesses

Vampire proved `Problems/SEV/SEV236^5.p` in **0.167 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** A point belongs to some subset of `S` exactly when
it belongs to `S`: use `S` itself as the witness in one direction, and
apply the subset condition at the point in the other. The predicate
defined by the existential is therefore equal to `S`, so applying `K`
to either predicate gives the same result.

**What Vampire did.** Negative extensionality introduced a point of
disagreement (`f275`). Leibniz equality elimination fixed the
counterexample for the singleton at that point (`f367`), and
superposition and resolution excluded the two membership disagreements
(`f552`, `f559`, `f561`).

**Change.** Z3 rewrites `exists P. P(t) and forall x. (P(x) => B(x))`
to `B(t)` when neither `t` nor `B` depends on `P`. It abstracts `B`
over the point binder, applies the resulting lambda, and removes the
existential binder without capturing other variables.

**Focused comparison.** Z3 now proves `SEV236^5.p` in **0.019 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.
Tests cover enclosing variables, swapped clause order, and rejection
of an upper bound that refers to the eliminated predicate.

**Full-corpus comparison.** The 16-worker sweep solved **2,154** of 4,495 problems at 5 s, compared with **2,153** in the preceding published sweep under the same settings. Fast Vampire misses changed **376 -> 375**. The raw comparison had 5 gains and 4 losses. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEV236^5.p`.

### SEU906^5: eliminate predicates defined on an image

Vampire proved `Problems/SEU/SEU906^5.p` in **0.170 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** Define `P(y)` to hold when there is an `x` with
`f(x) = y` and `S(x)`. Injectivity ensures that if `y = f(a)`, the
only possible preimage is `a`. Hence `P(f(a))` agrees with `S(a)`.

**What Vampire did.** It introduced a left inverse from injectivity
(`f11`) and used imitation to build a candidate predicate `S(g(y))`
with an unknown function `g` (`f16`, `f17`). Superposition chose the
left inverse for `g`, reducing the negated goal to a reflexive
disequality (`f21`, `f22`).

**Change.** Z3 rewrites `exists P. forall x. P(f(x)) = B(x)` to
`forall x y. f(x) = f(y) => B(x) = B(y)` when both the image term
and property are independent of `P`. Agreement on equal images is
necessary by congruence and sufficient by the existential preimage
construction above. Tests cover injective and constant images,
including an enclosing parameter in the property.

**Focused comparison.** Z3 now proves `SEU906^5.p` in **0.022 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,151** of 4,495 problems at 5 s, compared with **2,154** in the preceding published sweep under the same settings. Fast Vampire misses changed **375 -> 375**. The raw comparison had 3 gains and 6 losses. A six-worker paired recheck reproduced 1 gain and no losses. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEU906^5.p`.

### SYO257^5: eliminate functions observed at one argument tuple

Vampire proved `Problems/SYO/SYO257^5.p` in **0.04 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** Fix any `x`. If the hypothesis
`forall f z. P(z, f(x)) and P(x, y)` holds, choose `z = y` and the
constant function `f = (fun _ => g(h(y)))`. Then `P(y, g(h(y)))` holds,
which is the conclusion.

**What Vampire did.** After skolemizing `y` as `sK0(x)` (`f6`), the
clause `forall x f z. P(z, f(x))` (`f8`) was matched against the
negated conclusion `~P(sK0(x), g(h(sK0(x))))` (`f7`). Constrained
superposition solved `f(x) = g(h(sK0(x)))` by imitation (a constant
function), so the empty clause followed immediately (`f12`, `f13`).

**Change.** Z3 rewrites `Q F. Phi[F(s)]` to `Q v. Phi[v]` when every
occurrence of the function variable `F` is a full application to
the same argument tuple `s`, and `s` depends only on variables bound
outside `Phi` or in the same quantifier block. The forward direction
instantiates `v := F(s)`; the reverse uses the constant function
`fun _ => v`, which every Henkin model contains. The pass applies only
when every used binder in the block becomes first-order. In an initial
version, partially rewritten blocks widened instantiation and lost
`SYO858^1.p` in the paired recheck. Tests cover a nested occurrence
under an inner binder, curried functions, a function applied at
a bound point (not rewritten), and a non-theorem.

**Focused comparison.** Z3 now proves `SYO257^5.p` in **0.02 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,148** of 4,495 problems at 5 s, compared with **2,151** in the preceding published sweep under the same settings. Fast Vampire misses changed **375 -> 376**. The raw comparison had 7 gains and 10 losses. A six-worker paired recheck reproduced 4 gains and no losses; every raw loss solved under both binaries. There were no contradictory verdicts or new `BUG` results, and `ALG248^2.p` matched its expected `CounterSatisfiable` status. Vampire measurements were reused.

Reproduced gains: `ALG248^2.p`, `SWX156^1.p`, `SYO257^5.p`, `SYO270^5.p`.

### SEU844^5: reduce equality over a whole function space

Vampire proved `Problems/SEU/SEU844^5.p` in **0.05 s**. The preceding
Z3 timed out at five seconds.

**Informal proof.** The hypothesis says any two predicates on `a` are
equal. The predicates `fun _ => true` and `fun _ => false` differ at
every point, so the hypothesis is false and the implication holds.

**What Vampire did.** Argument congruence turned
`forall X0 X1. X0 = X1` into `forall X0 X1 X2. X1(X2) = X0(X2)`
(`f34`), which clausifies to `X1(X2) = false | X0(X2) = true` (`f35`).
Constrained superposition against the skolemized counterexample
literals instantiated this with the constant predicates and derived
`true = false` on each AVATAR branch (`f41`-`f65`).

**Change.** Z3 rewrites `forall x y : A -> B. x = y` (two variables of
the same block) to `forall u v : B. u = v`, and to `false` when `B` is
Boolean. `exists x y. x != y` is handled dually. The two statements
are equivalent in every Henkin model: if `B` has two values, the
corresponding constant functions differ; if `B` is a singleton,
extensionality makes the function space a singleton too. Tests cover
predicates, curried functions with an individual range, existential
disequality, and a non-theorem.

**Focused comparison.** Z3 now proves `SEU844^5.p` in **0.01 s**.
Disabling `tptp.lambda_witnesses` restores the five-second timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,142** of 4,495 problems at 5 s, compared with **2,148** in the preceding published sweep under the same settings. Fast Vampire misses changed **376 -> 375**. The raw comparison had 5 gains and 11 losses. A six-worker paired recheck reproduced 1 gain and no losses; every raw loss was a 2-3 s problem solved by both binaries. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `SEU844^5.p`.

### SYO527^1: eliminate choice functions applied pointwise

Vampire proved `Problems/SYO/SYO527^1.p` (the Skolem form of choice)
in **0.01 s**. The preceding Z3 timed out at five seconds.

**Informal proof.** The axiom says every `x : a` has some `y : b` with
`r(x, y)`. By choice, pick such a `y` for each `x`; the resulting
function `F` satisfies `r(x, F(x))` for every `x`.

**What Vampire did.** Skolemizing the axiom gave the function
`sK0` with `r(X0, sK0(X0))` (`f9`, `f11`). The negated conjecture
became `forall F. ~r(sK1(F), F(sK1(F)))` (`f12`). Constrained
superposition instantiated the function variable `F` with the
Skolem function `sK0` itself and closed the proof (`f15`, `f16`).

**Change.** Z3 rewrites `exists F. forall xs. B(xs, F(xs))` to
`forall xs. exists y. B(xs, y)` when `F` occurs only fully applied to
exactly the point variables `xs` (each once, in any order). The
universal dual is handled the same way. This is the converse of
Skolemization and is valid only under the axiom of choice. TPTP's
primary THF status assumes choice: `SYN996^1.p` and `SYN997^1.p` are
listed as Theorem and, in their headers, as CounterSatisfiable without
choice. The rewrite is therefore gated on a new `tptp.choice`
parameter, which defaults to true to match TPTP's primary status. With
`tptp.choice=false` the rewrite is disabled. A regression test checks
that the Skolem property is then not reported as a theorem;
`SYO527^1.p`, `SYN996^1.p` and `SYN997^1.p` return to timeouts.
It generalizes the Boolean
pointwise predicate rewrite to arbitrary ranges and curried
functions. An initial version also removed pure definitions
`exists F. forall xs. F(xs) = t`. That is trivially valid, but it
discarded the Skolemized lambda that Z3 uses as an instantiation
term, and it lost `ALG251^2.p` and `ALG251^3.p` in the paired recheck.
Such definitions are now left alone. Tests cover an enclosing
parameter, a curried two-argument function with permuted arguments,
and two non-theorems where `F` is not applied to exactly the point
variables.

**Focused comparison.** Z3 now proves `SYO527^1.p`, `SYO516^1.p`,
`LCL727^5.p` and `SYO268^5.p` in about **0.03 s** each. Disabling
`tptp.lambda_witnesses` restores the five-second timeouts.

**Full-corpus comparison.** The 16-worker sweep solved **2,164** of 4,495 problems at 5 s, compared with **2,142** in the preceding published sweep under the same settings. Fast Vampire misses changed **375 -> 354**. The raw comparison had 30 gains and 8 losses. A six-worker paired recheck reproduced 26 gains and no losses; every raw loss solved under both binaries. There were no contradictory verdicts or new `BUG` results. Vampire measurements were reused.

Reproduced gains: `LCL727^5.p`-`LCL731^5.p`, `LCL733^5.p`-`LCL736^5.p`, `LCL738^5.p`-`LCL741^5.p`, `SEV430^1.p`, `SEV432^1.p`, `SYN996^1.p`, `SYN997^1.p`, `SYO268^5.p`, `SYO332^5.p`, `SYO513^1.p`, `SYO516^1.p`, `SYO517^1.p`, `SYO527^1.p`, `SYO531^1.p`, `SYO532^1.p`, `SYO548^1.p`.

**Choice guard sweep.** After adding `tptp.choice` (default true), a fresh 16-worker sweep solved **2,162** of 4,495 problems with 355 fast Vampire misses. The raw comparison with the unguarded binary had 7 gains and 9 losses, all 2-3 s `ITP`, `GRA` and `NUM` problems. A six-worker paired recheck solved every one under both binaries, so default behavior is unchanged. There were no contradictory verdicts or new `BUG` results.

### SEU945^5: instantiate partially applied relations with equality

Vampire proved `Problems/SEU/SEU945^5.p` in **0.10 s**. The preceding
Z3 gave up after 0.08 s.

**Informal proof.** Take `F(x) = (fun y => x = y)`. If `F(x) = F(y)`,
then applying both sides to `x` gives `(x = x) = (y = x)`, so `y = x`.
Hence `F` is injective.

**What Vampire did.** After skolemizing the counterexample pair
(`f5`), argument congruence turned `X0(sK0(X0)) = X0(sK1(X0))` into a
pointwise equation (`f10`, `f11`). Primitive instantiation then
substituted the equality relation `(=)` for the relation variable
`X0` (`f13`). Beta reduction and equality resolution gave
`sK0(=) = sK1(=)` (`f19`-`f32`), contradicting `f6`.

**Change.** Z3 rewrites `exists R : A -> A -> Bool. Phi(R)` to
`Phi(fun x y => x = y) or exists R. Phi(R)`. This is an equivalence,
because the instance implies the existential. The retained quantifier
is tagged so the instance is added once. Two restrictions came from
the paired rechecks of earlier versions:
- The instance is added only when `R` occurs partially applied. Fully
  applied relations are instantiated by MBQI already, and the extra
  disjunct cost `SYO340^5.p` and `SYO341^5.p` their
  `CounterSatisfiable` verdicts.
- It is added in a separate final pass that runs no other rewrite,
  after the eliminations above reach their fixpoint. Adding it during
  the main rounds hid the nested lambda definitions behind
  `SEV123^5.p`-`SEV130^5.p`. A universal dual broke four of them again
  and was dropped.

These restrictions also gave up the raw gains `GRA030^1.p` and
`SEV085^5.p`. Tests cover the injectivity witness, an enclosing pair
of parameters, and a non-theorem.

**Focused comparison.** Z3 now proves `SEU945^5.p` in **0.02 s**.
Disabling `tptp.lambda_witnesses` restores `GaveUp`.

**Full-corpus comparison.** The 16-worker sweep solved **2,154** of 4,495 problems at 5 s, compared with **2,162** in the preceding published sweep under the same settings. Fast Vampire misses changed **355 -> 356**. An Ubuntu `unattended-upgrade` ran in WSL during the sweep, and the raw comparison had 7 gains and 15 losses. A six-worker paired recheck reproduced 2 gains and no losses; every raw loss was a 2-4 s problem solved by both binaries. There were no contradictory verdicts or new `BUG` results, and `SEV304^5.p` matched its expected `CounterSatisfiable` status. Vampire measurements were reused.

Reproduced gains: `SEU945^5.p`, `SEV304^5.p`.

### SEU712^2: keep looping partial applications out of multi-patterns

Vampire proved `Problems/SEU/SEU712^2.p` in **0.06 s**. The preceding
Z3 timed out. The problem is first order: it gives the power set
introduction and elimination rules as Boolean definitions. A
hand-written first-order SMT-LIB version is `unsat` immediately, and
the curried encoding is `unsat` with `smt.ematching=false` or with
explicit full-application patterns.

**Informal proof.** Assume `X ∈ P(A)`. By `powersetI` it suffices to
show `Y ∈ P(A)` for every `Y ∈ P(X)`. By `powersetE`, `Y ∈ P(X)` gives
`Y ⊆ X`, and `X ∈ P(A)` gives `X ⊆ A`. Hence `Y ⊆ A`, and `powersetI`
gives `Y ∈ P(A)`.

**What Vampire did.** FOOL elimination turned the Boolean definitions
into first-order axioms. Clausification skolemized the subset witness
of `powersetI`, and a few resolution steps chained the two subset
facts.

**Diagnosis.** In the curried encoding `in X B` is
`select(select(in, X), B)`. Pattern inference decomposes a full
application into a multi-pattern of its arguments. For the
skolemized `powersetI` clause it produced the multi-pattern
`{select(in, X), select(powerset, A)}`, whose first piece is a
partial application. Every instance creates
`select(in, sk(A, B))`, a fresh term that matches the same piece
again, so E-matching loops.

**Change.** A new `pi.curried_patterns` parameter, set by
`tptp.curried_patterns` (default on), adds a loop check to pattern
inference. A partial application (an array-valued `select`) is
*looping* if it is strictly more general than another candidate term
in the same body that contains a non-ground Skolem term, such as
`select(in, X)` versus `select(in, sk(A, B))`. Under the parameter,
`mk_pattern` keeps the full application rather than decomposing into
a looping piece, and `candidates2multi_patterns` does not use looping
pieces. Two broader versions were rejected after paired rechecks:
- Dropping every partial application as a pattern candidate gained
  124 raw problems but lost 81. Patterns such as `R x`, where `R` is
  a variable or a choice term `epsii P` used as a value, are the
  right triggers (`SYO541^1.p`, `SEV157^5.p`, `ALG251^2.p`).
- Never decomposing curried applications lost 17, because liberal
  multi-patterns such as `{real_le x, sup s}` are needed
  (`SEV492^1.p`). Restricting the check to Skolem candidates and to
  partial applications fixed `ALG251^2.p` and `QUA004^1.p`. Also
  guarding `candidates2multi_patterns` fixed `SEU815^2.p`.

A test covers a `SEU712`-style power set theorem: it is proved by
default and not proved with `tptp.curried_patterns=false`.

**Focused comparison.** Z3 now proves `SEU712^2.p` in **0.02 s**.
Disabling `tptp.curried_patterns` restores the timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,182** of 4,495 problems at 5 s, compared with **2,154** in the preceding published sweep under the same settings. Fast Vampire misses changed **356 -> 343**. The raw comparison of this final sweep with the preceding one had 37 gains and 9 losses (net +28). Six-worker paired rechecks covered all 46 of them, as part of the 226 raw changes from the four sweeps of this cycle. They reproduced 23 gains and 2 losses (net +21). The remaining 21 raw changes (14 gains, 7 losses, net +7) were 2-3 s `ITP`, `NUM`, `SEU` and `COM` problems with the same verdict under both binaries. Much of that +7 is the preceding sweep's noise: it ran during an Ubuntu `unattended-upgrade` and lost several such problems, which this sweep solved again. The paired net change of +21 is the measured effect of the guard. There were no contradictory verdicts or new `BUG` results, and Vampire measurements were reused.

Reproduced gains: `SEU509^1.p`, `SEU518^1.p`, `SEU521^1.p`,
`SEU522^1.p`, `SEU523^1.p`, `SEU524^1.p`, `SEU573^1.p`, `SEU578^1.p`,
`SEU579^1.p`, `SEU633^1.p`, `SEU646^1.p`, `SEU658^1.p`, `SEU710^1.p`,
`SEU711^1.p`, `SEU712^2.p`, `SEU717^1.p`, `SEU753^2.p`, `SEU757^2.p`,
`SEU796^1.p`, `SEU797^1.p`, `SEU823^2.p`, `SEU824^2.p`, `SYO879^1.p`.

Reproduced losses: `SYO858^1.p` (1.0 s -> timeout) and `SEU681^2.p`
(0.02 s -> timeout). Both use the liberal multi-pattern of a set
elimination axiom (`x ∈ ⋃A -> ∃y. x ∈ y ∧ y ∈ A`, or the Cartesian
product analogue) as a term generator. The same pattern makes
`SEU712^2.p` and `SEU815^2.p` loop, and no syntactic criterion found
so far separates the two cases. Instead of trading these problems
back, the guard is published for its net gain of 21 problems.

### SEU957^5: instantiate function universals with Skolem function witnesses

Vampire proved `Problems/SEU/SEU957^5.p` in **0.01 s**. The preceding
Z3 timed out. The theorem says: given a choice function on `a`, if some
`g : a -> b` is surjective, then some `f : b -> a` is injective.

**Informal proof.** Because `g` is surjective, choose for every `y : b`
some `f(y)` with `g(f(y)) = y`. Then `f` is injective: if
`f(x) = f(y)`, then `x = g(f(x)) = g(f(y)) = y`. The choice-function
hypothesis is not needed. Choosing `f` uses the axiom of choice, which
TPTP's THF semantics assumes.

**What Vampire did.** Clausification skolemized surjectivity as
`sK3(sK4(y)) = y` (`f9`). The negated conjecture became
`X(sK2(X)) = X(sK1(X))` and `sK1(X) != sK2(X)` for every function `X`
(`f10`, `f11`). Constrained superposition of `f9` into `f10`
instantiated `X` with the Skolem function `sK4`. Demodulation gave
`sK1(sK4) = sK2(sK4)` (`f26`, `f27`), which contradicts `f11`.

**Diagnosis.** The key step uses a Skolem function as the value of a
function variable. Z3 Skolemizes `forall y. exists x. g x = y` into a
first-order function that is not an array value, and E-matching and
MBQI never instantiate `forall X : b -> a` with it. Even with the
inverse given explicitly, as in
`exists g F. forall y. g (F y) = y`, Z3 timed out: the universal was
never instantiated with the array constant `F`.

**Change.** A new preprocessing pass, `tptp.function_witnesses`
(default on), works in three steps:
1. It collects the function sorts bound by top-level universals
   (`forall X` or `not exists X`).
2. It takes witnesses of those sorts from top-level existentials.
   `exists x. phi` is Skolemized to a constant. With `tptp.choice`,
   `forall y. exists x. phi` becomes `forall y. phi[F y]` for a fresh
   array constant `F`.
3. Each such universal also gets its instance at each witness, at most
   four per sort. The universal itself is retained.

Both rewrites preserve satisfiability, and the instances follow from
the universals. The pass runs only when a witness has a demanded sort,
and only on inputs of at most 12 formulas. That is the bound of the
equational overlap pass. An unbounded first version lost `ITP137^1.p`
(0.18 s -> timeout) and `ITP028^1.p` (2.2 s -> timeout). In those
Isabelle libraries, surjective pairing `forall p. exists x y. p = pair x y`
yields projection witnesses, which instantiate hundreds of library
universals over function sorts and flood E-matching.

Tests cover the surjective-to-injective theorem, the variant with an
explicit inverse, a non-theorem (`forall f` instead of `exists f`), and
the absence of a proof with `tptp.choice=false`.

**Focused comparison.** Z3 now proves `SEU957^5.p` in **0.02 s**.
With `tptp.function_witnesses=false` or `tptp.choice=false` it times out.

**Full-corpus comparison.** The 16-worker sweep solved **2,189** of 4,495 problems at 5 s, compared with **2,182** in the preceding published sweep under the same settings. Fast Vampire misses changed **343 -> 342**. The raw comparison had 13 gains and 6 losses. A six-worker paired recheck of all 19 reproduced 1 gain and no losses; the other 18 were 2-3 s `ITP`, `NUM`, `GRA` and `COM` problems solved by both binaries. There were no contradictory verdicts or new `BUG` results, and Vampire measurements were reused.

Reproduced gain: `SEU957^5.p`.

### NUM637^2: Leibniz instances for predicates applied to universal variables

Vampire proved `Problems/NUM/NUM637^2.p` in **0.02 s**. The preceding
Z3 timed out. The axioms are Peano's: `one` is not a successor, `succ`
is injective, and induction holds for every predicate `M`. The
conjecture is that every `x != one` is a successor.

**Informal proof.** Apply induction to `M(z) = (z = one or exists u. z = succ u)`.
`M(one)` holds, and `M(succ x)` holds for every `x`. Hence every `x`
satisfies `M`.

**What Vampire did.** Vampire did not need this predicate. The
clausified induction axiom is
`not M(succ(sk(M))) or M(y) or not M(one)` (`f18`). It contains `M`
applied to the variable `y` in a positive literal and to other terms in
negative literals. Leibniz equality elimination instantiated
`M := (fun z => z != y)` (`f51`). That makes `M(y)` false and turns the
negative literals into equations:
`y = one or succ(sk(fun z => z != y)) = y` (`f71`). So every `y` is
`one` or a successor. Superposition with the negated conjecture
(`f15`) closed the proof (`f78`-`f90`).

**Diagnosis.** Z3 only instantiates `M` with terms that occur in the
problem, and the existing `tptp.leibniz_instantiation` builds
witnesses only from ground arguments. Adding the instance
`forall w. Phi[M := (fun z => z != w)]` by hand gives `unsat` at once.

**Change.** A new preprocessing pass, `tptp.leibniz_variables` (default
on), handles a top-level `forall P : T -> Bool. Phi`. When `Phi`
applies `P` to a variable bound universally (by the outer quantifier,
or by a nested quantifier of universal polarity), it adds:
- `forall w. Phi[P := (fun z => z != w)]` for a positive occurrence
  `P(y)`;
- `forall w. Phi[P := (fun z => z = w)]` for a negative occurrence.

The instances follow from the universal, which is kept. Three
restrictions came from paired rechecks of the first version, which
had 8 gains and 3 losses:
- `P` may occur only as the head of applications. In the choice axiom
  `forall P. (exists x. P x) => P (eps P)`, the instance creates
  `eps (fun z => z = w)` terms, and `SYO530^1.p` and `SYO547^1.p` lost
  their 0.03 s proofs.
- The `!=` instance needs a negative literal that applies `P` to a
  non-variable term, as `not M(one)` does here, so that it yields an
  equation `w = t`.
- Instances whose body still quantifies over a function sort are
  skipped. The universe-closure induction of `SYO879^1.p` produced
  one, and the 0.5 s proof was lost.

The last restriction also gives up the raw gains `SYO858^1.p` and
`SYO873^1.p`, which need that kind of instance. Tests cover the
induction theorem with a nested and a prenex conclusion, and a
non-theorem.

**Focused comparison.** Z3 now proves `NUM637^2.p` in **0.03 s**.
Disabling `tptp.leibniz_variables` restores the timeout.

**Full-corpus comparison.** The 16-worker sweep solved **2,199** of 4,495 problems at 5 s, compared with **2,189** in the preceding published sweep under the same settings. Fast Vampire misses changed **342 -> 333**. The raw comparison had 14 gains and 4 losses. A six-worker paired recheck of all 18 reproduced 6 gains and no losses; the other 12 were 2-3 s `ITP`, `NUM` and `GRA` problems solved by both binaries. There were no contradictory verdicts or new `BUG` results, and Vampire measurements were reused.

Reproduced gains: `DAT288^1.p`, `DAT290^1.p`, `ITP061^1.p`,
`NUM636^2.p`, `NUM637^2.p`, `SEV273^5.p`.

### NUM713^1: bound the growth of equational overlap consequences

Vampire proved `Problems/NUM/NUM713^1.p` in **0.02 s**. The preceding
Z3 timed out. The problem is first order: from `x = y + u0` for some
`u0`, commutativity of `*`, and left distributivity, prove
`x * z = y * z + u` for some `u`.

**Informal proof.** Take `u = z * u0`. Then
`x * z = z * x = z * (y + u0) = z * y + z * u0 = y * z + z * u0`.

**What Vampire did.** It superposed commutativity into distributivity
to get the mirrored law `(Y * X) + (X * Z) = X * (Y + Z)` (`f27`).
Superposition of that law into the demodulated negated conjecture gave
`z * (y + u) != z * x` (`f40`). Superposition with `x = y + sK0`
(`f18`) closed the proof.

**Diagnosis.** The plain SMT-LIB dump was also not solved. It
contained 46 extra weight-0 equations from `tptp.equational_overlaps`,
the overlap pass added for `ALG281^5.p`. Most of them nest the premises
more deeply, for example
`ts(a, ts(b, pl(c, d))) = pl(ts(a, ts(b, c)), ts(a, ts(b, d)))`. Each
round overlaps the previous results into commutativity and
distributivity again. Without them Z3 proves the goal at once, and
E-matching finds the witness.

**Change.** The overlap pass now keeps a consequence only if its size
(both sides) is at most that of the larger premise. This is the kind
of growth bound a superposition prover's term ordering enforces. It is
controlled by `tptp.bounded_overlaps` (default on). The consequences
that `ALG281^5.p` needs, such as `j(x) * (x * y) = y`, are no larger
than associativity and are kept. In `ALG270^5.p`-`ALG289^5.p`, the
family that motivated the pass, no proof was lost, `ALG280^5.p` became
provable, and `ALG284^5.p` is proved in 0.04 s (2.4 s when the pass
was introduced). A test
covers this theorem and checks that it is not proved with
`tptp.bounded_overlaps=false`.

**Focused comparison.** Z3 now proves `NUM713^1.p` in **0.03 s**.
With `tptp.bounded_overlaps=false` it times out.

**Full-corpus comparison.** The 16-worker sweep solved **2,200** of 4,495 problems at 5 s, compared with **2,199** in the preceding published sweep under the same settings. Fast Vampire misses stayed at **333**. The raw comparison had 8 gains and 7 losses. A six-worker paired recheck of all 15 reproduced 2 gains and no losses; the other 13 were 2-3 s `ITP`, `NUM` and `COM` problems solved by both binaries. There were no contradictory verdicts or new `BUG` results, and Vampire measurements were reused.

Reproduced gains: `ALG280^5.p`, `NUM713^1.p`.

### SEU894^5: project existential conclusions at a diagonal witness

Vampire proved `Problems/SEU/SEU894^5.p` in under 0.1 s. The previous
Z3 timed out on the 5 s run.

**Informal proof.** For any `F`, choose `G = F`. If the antecedent holds,
`G` has a unique fixed point and therefore has a fixed point. That point
is also a fixed point of `F`. Neither uniqueness nor the closure
condition on `G` is needed for this implication.

**What Vampire did.** Negating the conjecture gives a Skolem function
`sK0` with no fixed point (`f14`), but also gives a fixed point `sK2(G)`
for every `G` (`f10`). Constrained superposition substitutes `G = sK0`
and overlaps the equations at `sK0(sK2(sK0))`, producing a reflexive
disequality (`f20`) and then the empty clause (`f21`).

**Change.** The lambda-witness simplifier now recognizes a direct
projection of an existential premise into an existential conclusion
after choosing an enclosing variable of the function's sort. It checks
that the conclusion is independent of the witness binder, the inner
binders have matching sorts, and an exact conjunct match holds after
abstracting the enclosing function to the witness binder. It then
replaces the whole witness existential by `true`; it does not add
quantifier instances to the search. Tests check the projection and
reject a near match with the opposite equality polarity.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,194**
of 4,495 problems, versus **2,200** in the preceding sweep. Raw gains
and losses were 9 and 15; fast Vampire misses changed **333 -> 334**.
Paired rechecks of all 24 changes reproduced one gain and no losses:
`SEU894^5.p` went from timeout to **0.017 s** (0.052 s in the sweep).
Both binaries solved the other 23 cases in the paired runs. There were
no contradictory verdicts or new `BUG` results; Vampire measurements
were reused.

### ANA123^1: preserve polymorphic lambda definitions

Vampire proved `Problems/ANA/ANA123^1.p` in under 0.1 s; the previous
Z3 returned `GaveUp`. The problem states that the identity lambda on
the real type is a polynomial function and asks whether the named
polymorphic identity specialized to the real type is polynomial.

**Informal proof.** Specialize `I[A] = (fun x : A => x)` at the real
type. The goal then becomes the given polynomial-function axiom.

**What Vampire did.** Definition unfolding (`f16`, using `f13`)
specialized the identity definition at the real type in the negated
goal, which contradicted the polynomial-function axiom (`f12`,
`f17`).

**Diagnosis and change.** The lambda macro pass keyed substitutions
by exact declaration, so the generic declaration did not match
its concrete use. The pass discarded the defining equality anyway,
before on-demand type instantiation could use it. It now leaves
polymorphic constants and type-variable-bearing definitions to the
polymorphism engine; ordinary monomorphic macro unfolding is
unchanged. The regression test uses the same identity definition
at two distinct types.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,242**
of 4,495 problems, versus **2,194** in the preceding sweep. Raw gains
and losses were 50 and 2, and fast Vampire misses fell **334 -> 317**.
Paired rechecks of all 52 changes confirmed **26 gains and no losses**:
one ANA, five COM, seven DAT, and thirteen ITP problems. In particular,
`ANA123^1.p` changed from `GaveUp` to `Theorem` in **0.027 s**. The other
26 verdict changes did not reproduce. No contradictory verdicts or
new `BUG` results were found; Vampire measurements were reused.

### SEU768^2: close exact universal diagonal conflicts

Vampire proved `Problems/SEU/SEU768^2.p` in under 0.1 s. The previous
Z3 timed out. The premise states that a property holding on all
eligible pairs from `A` and `B` holds on every element of a relation
`R` contained in `A × B`. The goal specializes both sets to `A`.

**Informal proof.** For arbitrary `A`, `R`, and property `P`, take
`B = A` in the premise. The containment condition becomes
`R ⊆ A × A`, and the assumptions and conclusion are exactly those
of the goal after unfolding the relation definitions.

**What Vampire did.** The negated goal supplies a counterexample set,
relation, predicate and element (`f33`–`f35`, `f56`). Superposition
against the `A × A` containment fact specializes both set variables
of the general relation clauses to the same set. The pair premises
are then discharged (`f76`–`f89`), and the instantiated conclusion
forces the predicate on the counterexample element (`f90`–`f96`),
contradicting `f34` in `f98`.

**Change.** After lambda unfolding, preprocessing checks whether a
negated universal is an exact diagonal instance of an asserted
universal, including one exposed by an asserted Boolean definition.
It tries identifying one binder with another of the same sort, using
capture-avoiding substitution under nested binders and checking exact
body equality. An exact match entails a contradiction; unsuccessful
matches leave the search unchanged. The check is bounded and does
not add speculative instances. Regression tests also cover an
unasserted definition and a body that does not match.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,239**
of 4,495 problems, versus **2,242** in the preceding sweep. Raw gains
and losses were 4 and 7, and fast Vampire misses stayed at **317**.
Paired rechecks of all 11 changes confirmed **one gain and no losses**:
`SEU768^2.p` went from timeout to **0.027 s** (0.060 s in the sweep).
The other ten verdict changes did not reproduce. No contradictory
verdicts or new `BUG` results were found; Vampire measurements were reused.

### SYO222^5: reduce nonempty predicate witnesses to singleton elements

Vampire proved `Problems/SYO/SYO222^5.p` in under 0.1 s. The previous
Z3 timed out. The goal asks for a predicate `A` such that `A(f(x))`
implies `P(x)`, and `A` is nonempty if `P(a)` holds and `f` is
injective.

**Informal proof.** If `P(a)` holds and `f` is injective, let `A` be
the singleton `{f(a)}`. If `f(x)` belongs to it, then `f(x) = f(a)`,
so `x = a` and `P(x)` holds. Otherwise use the empty predicate.

**What Vampire did.** In the negated conjecture, Leibniz equality
elimination specializes the predicate to a singleton (`f35`).
Superposition with injectivity forces the corresponding preimage
of `f(a)` to be `a` (`f49`–`f57`), contradicting that branch.
Primitive instantiation at the empty predicate closes the
other branch (`f63`–`f70`), and AVATAR combines the conflicts (`f73`).

**Change.** The lambda-witness pass reduces
`exists A. (forall x. A(t(x)) => Q(x)) and (D or exists y. A(y))`
to `D or exists y. forall x. t(x) = y => Q(x)`, provided `D`, `t`,
and `Q` do not refer to `A`. If `D` holds, the empty predicate
satisfies the original. Otherwise, any element of a feasible
predicate gives a feasible singleton, and the converse uses
exactly that singleton as `A`. The rewrite removes the predicate
binder instead of asking the solver to guess a predicate value.
Tests cover the theorem and a non-theorem with unguarded nonemptiness.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,241**
of 4,495 problems, versus **2,239** in the preceding sweep. Raw gains
and losses were 6 and 4, and fast Vampire misses stayed at **317**.
Paired rechecks of all ten changes confirmed **two gains and no losses**:
`SYO222^5.p` and `SYO317^5.p` went from timeouts to **0.031 s** and
**0.040 s**, respectively. The other eight verdict changes did not
reproduce. There were no contradictory verdicts or new `BUG` results;
Vampire measurements were reused.

### NUM705^1: instantiate guarded lambda closure rules

Vampire proved `Problems/NUM/NUM705^1.p` in under 0.1 s. The previous
Z3 timed out. The conjecture says that the predicate of minima of `p`
satisfies `some` and contains at most one element.

**Informal proof.** Specialize the closure axiom at `p`. The fact
`some(p)` then implies `some(minima(p))`. If `x` and `y` are both
minima, each is in `p`, so `lessis(x,y)` and `lessis(y,x)` both hold.
The second fact rules out `more(y,x)`, and the first, together with
that negation, gives `x = y`.

**What Vampire did.** It specialized the closure clause at `p` and
used `some(p)` to force the AVATAR component for `some(minima(p))`
(`f49`, `f77`–`f78`). In the counterexample branch with two unequal
minima, resolution derived both order facts and then equality
(`f85`, `f96`–`f103`). AVATAR combined the conflicts (`f105`).

**Change.** Z3 now adds a bounded instance of
`forall P. H(P) => H(lambda ...)` when `H(c)` is an asserted fact
with a named constant `c` and an exact match on `H`. Substitution
under the lambda is capture-avoiding. The original rule is retained,
and newly added facts are not fed back into the same pass. The
instance is an immediate consequence of the rule and fact, not a
guess at a predicate. Tests cover the minimum theorem and check
that it is not proved in the absence of the triggering fact.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,243**
of 4,495 problems, versus **2,241** in the preceding sweep. Raw gains
and losses were 7 and 5, and fast Vampire misses changed **317 -> 315**.
Paired rechecks of all 12 changes confirmed **one gain and no losses**:
`NUM705^1.p` went from timeout to **0.022 s** (0.088 s in the sweep).
The other 11 verdict changes did not reproduce. There were no
contradictory verdicts or new `BUG` results; Vampire measurements
were reused.

### SEU619^2: use an equation to choose nested witnesses

The conjecture says that the set constructed by `pair(x,y)` satisfies
`iskpair`. Its two hypotheses say that `x` and `y`, respectively, are
members of the union of `pair(x,y)`.

**Informal proof.** Fix arbitrary `x,y` and unfold `iskpair(pair(x,y))`.
Choose `x` and `y` for its two existential witnesses. The constructor
equation becomes `pair(x,y) = pair(x,y)`, and the two membership
obligations are exactly the hypotheses. No injectivity of `pair` is
needed.

**What Vampire did.** It unfolded the definitions and negated the
witness condition to a universal clause (`f31`–`f46`). Equality
resolution on the constructor disequality selected both witnesses
(`f49`). Demodulation with the two membership axioms eliminated the
remaining literals (`f50`–`f53`). The fresh Vampire run took 0.05 s
wall time; the pinned Z3 baseline reached the 5 s timeout.

**Change.** For a small negated universal with conjunctive existential
witnesses, Z3 looks for an equation whose two sides match when all
existential variables are assigned terms that refer only to the outer
scope. It adds the consequence that those particular witnesses fail,
but retains the original assertion: uninterpreted constructor terms
can coincide even with different arguments. Tests cover the nested
pair theorem and a variant with one membership premise missing.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,235**
of 4,495 problems, versus **2,243** at baseline: four raw gains and 12
raw losses. Fast Vampire proofs missed by Z3 fell from **315 to 313**.
Paired rechecks of all 16 verdict changes confirmed **one gain and no
losses**. `SEU619^2` went from timeout to **0.030 s** (0.039 s in the
sweep); the other 15 changes did not reproduce. No verdicts became
contradictory and no new `BUG` results appeared. Vampire measurements
were reused.

### SEU715^2: resolve goal disequalities against extensionality

The conjecture says that two members `X`, `Y` of `powerset(A)` are
equal if each contains the elements of `A` that the other contains.
The axioms are set extensionality (`setext`) and the powerset
elimination rule (`powersetE`), both given as Boolean definitions.

**Informal proof.** Fix `A`, `X`, `Y` and assume `X ≠ Y`. By
extensionality there is either an `x ∈ X` with `x ∉ Y` or an
`x ∈ Y` with `x ∉ X`. In the first case `x ∈ A` by `powersetE`
because `X ∈ powerset(A)`, so the first inclusion hypothesis gives
`x ∈ Y`, a contradiction. The second case is symmetric.

**What Vampire did.** It Skolemized the negated goal into ground facts,
including `sK7 ≠ sK9` and `sK7, sK9 ∈ powerset(sK8)` (`f36`–`f42`).
Setext became four clauses with the literal `X4 = X5` and Skolem
witnesses `sK2/sK3(X5,X4)` (`f56`–`f60`). Superposition with the goal
facts specialized these clauses to `(sK7, sK9)` (`f69`–`f92`), and
`powersetE` with the inclusion hypotheses closed the proof
(`f103`–`f104`). The fresh Vampire run took 0.02 s; the pinned Z3
baseline reached the 5 s timeout.

**Why Z3 missed it.** In the frontend's pattern configuration
(`pi.avoid_skolems=false`), setext's only patterns were its own Skolem
terms `Xx!0(A,B)`, which no ground term matches. MBQI then
instantiated setext at arbitrary model values such as
`powerset(Xx!0(…))`. Each instance created new Skolem terms, which fed
`powersetE`'s multi-pattern and never reached `(X, Y)`. The pinned
binary solved the SMT dump of the problem with default pattern
settings, but only because MBQI happened to choose `(X, Y)` there.

**Change.** When a top-level negated universal goal is present, the
TPTP lambda-witness pass Skolemizes it with fresh constants, turning
`not (or …)` into a conjunction of negated disjuncts. It collects the
resulting ground disequalities `s ≠ t`. For each two-variable
universal clause with a positive `x = y` literal (including one
exposed by an asserted Boolean definition), it adds `C[s,t]` and
`C[t,s]` and replaces the goal with its Skolemized form. This is
Vampire's resolution step with a ground unit, done once during
preprocessing. The Skolemized goal implies the original and is
satisfiable whenever the original is. A test covers the powerset
theorem and a variant whose reverse inclusion is vacuous.

An attempt to also remove "local" Skolem patterns (Skolem functions
that occur in only one quantifier) during pattern inference was
dropped. It disabled the curried-pattern loop guard, which relies on
seeing those Skolem candidates, and it turned an array-sorted
counter-satisfiable regression test into `GaveUp`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,241**
of 4,495 problems, versus **2,235** at baseline: 15 raw gains and 9
raw losses. Fast Vampire proofs missed by Z3 went from **313 to
314** in the raw sweep. All 24 changes were rechecked in pairs. Four
gains were confirmed and there were **no losses**: `SEU517^2`,
`SEU600^2`, `SEU649^2` and `SEU715^2` each went from timeout to about
**0.02 s**. The other 20 changes are ITP, GRA and NUM problems solved
by both binaries in 2–3.3 s, so they flip with load. No verdicts became
contradictory and no new `BUG` results appeared. Vampire measurements
were reused.

### SEU604^2: match goal disequalities against term equality literals

The conjecture is that `A ⊆ B` implies `A \ B = ∅`. The axioms,
given as Boolean definitions, are subset introduction and
elimination, `setminus` elimination (left and right), and
`X ⊆ ∅ ⇒ X = ∅`.

**Informal proof.** By `X ⊆ ∅ ⇒ X = ∅` with `X := A \ B`, it suffices
to show `A \ B ⊆ ∅`. By subset introduction, take `x ∈ A \ B`. Then
`x ∈ A` and `x ∉ B` by `setminus` elimination. Since `A ⊆ B`, also
`x ∈ B`, a contradiction, so `x ∈ ∅` holds vacuously.

**What Vampire did.** It Skolemized the goal to
`setminus(sK7,sK8) ≠ emptyset` with `subset(sK7,sK8)`. Superposition
through the subset-introduction witness `sK0` and the two `setminus`
rules derived `subset(setminus(sK7,sK8), X)` for every `X` (`f95`–`f175`).
The clause `¬subset(X, emptyset) ∨ X = emptyset` then gave
`setminus(sK7,sK8) = emptyset` (`f178`–`f180`), contradicting the goal.
The fresh Vampire run took 0.02 s; Z3 reached the 5 s timeout.

**Why Z3 missed it.** The term `subset(setminus(a,b), emptyset)`
never appears, so E-matching on `subset(X, emptyset)` cannot fire.
The `X = emptyset` literal is the only link to the goal, and the
previous step only handled literals `x = y` between two variables.

**Change.** The goal-disequality step now accepts any non-Boolean
equality literal `l = r` in a universal clause with at most four
binders. If `(l, r)` matches the Skolemized goal disequality `(s, t)`
in either orientation and binds every variable, the clause instance is
added. For `SEU604^2` this yields
`¬subset(setminus(a,b), emptyset) ∨ setminus(a,b) = emptyset`, and
E-matching does the rest. A test covers the theorem and a variant in
which `setminus` elimination keeps `x ∈ B`, which is not a theorem.

**A side effect found and fixed.** The first version of this change
Skolemized every goal that contained any candidate equality, even when
nothing matched. That lost `ANA118^1` (0.04 s → timeout, confirmed in
a paired recheck). No formula changed, but the discarded fresh constants
advanced Z3's fresh-name counter, which perturbed the later search. The
pass now probes first, using deterministic placeholder constants, and
creates fresh Skolem constants only when an instance will be added.
Goals without a match are left byte-for-byte unchanged.

**Full-corpus comparison.** The final 16-worker, 5 s sweep solved
**2,249** of 4,495 problems, versus **2,241** at baseline: 12 raw
gains and 4 raw losses. Fast Vampire proofs missed by Z3 fell from
**314 to 309**. Paired rechecks of all 16 verdict changes confirmed
**two gains and no losses**: `SEU604^2` (0.025 s) and `ANA113^1`
(0.031 s), both previously timeouts. The other 14 are GRA, ITP and NUM
problems solved by both binaries in 2.1–3.0 s. No verdicts became
contradictory and no new `BUG` results appeared. Vampire measurements
were reused.

### NUM636^3: instantiate induction with the goal predicate

The conjecture says `succ` has no fixed point. The problem supplies
induction and the base and step lemmas for `m(x) := succ(x) != x`.

**Vampire's proof.** Skolemizing the negated goal gives `succ(c) = c`
(`f44`). Since `one` is not a successor, `one != c` (`f50`).
Injectivity then gives `succ(x) = c => x = c` (`f52`). Thus the
predicate `x != c` holds at `one` and is preserved by `succ`. Induction
makes it hold everywhere, contradicting `c = c`. Vampire specializes
the induction clauses to this predicate (`f227`) and closes the
contradiction in `f261`–`f278`. The fresh proof took 0.05 s wall time.

**Z3's route.** The problem already provides a shorter proof: induction
with `m` gives the goal directly from its base and step lemmas.
Lambda unfolding had removed the named predicate `m`, and search did
not recover the corresponding induction instance in 5 s. Z3 now builds
the lambda from a negated unary universal goal and adds one instance
of a matching universal predicate rule. The rule must conclude that
the predicate holds everywhere and have an asserted instance of a
ground base case. The instance keeps all of the rule's premises; the
base check only controls when to generate it. The regression test
times out on the pinned old binary and passes with the change.

**Full-corpus comparison.** At 5 s per problem with 16 workers,
Z3 solved **2,251 of 4,495**, versus **2,249** before. The raw sweep
showed six gains and four losses; fast Vampire proofs missed fell
from **309 to 308**. Paired rechecks of all ten changed verdicts
confirmed one gain and no losses: `NUM636^3` went from timeout to
**0.027 s** (0.030 s in the sweep). Both binaries solved the other
nine cases in the recheck. There were no contradictory verdicts or
new `BUG` results, and the Vampire measurements were reused.

### SYN731^5: close a diagonal existential consequence

The conjecture is `exists w. (forall x. exists y. P(w,x,y)) =>
(exists z. P(z,z,w))`.

**Informal proof.** If the conjecture were false, the premise would hold
for every `w` and `P(z,z,w)` would be false for every `z,w`. Pick any
`w`, take `x = w`, and let `y` witness `P(w,w,y)`. The negated conclusion
forbids `P(w,w,y)` by taking `z = w` and its last argument to be `y`.

**What Vampire did.** It Skolemized the premise witness in `f7` and
split the result into the positive and negative clauses `f8` and `f9`.
Constrained superposition (`f12`) matched the repeated arguments of the
negative clause against the two universal arguments of the positive one,
yielding the empty clause after simplification (`f13`). The fresh Vampire
proof took 0.034 s; the pinned Z3 baseline reached the 5 s timeout.

**Change.** Z3 now recognizes this conflict in a bounded fragment before
Skolemization. The two sides of the negated implication have independent
universal choices, so source universals of the same sort can be assigned
one value. Repeated target variables must consistently match source
universals or the very same existential witness; the check never assumes
that a witness equals a universal or another witness. The targeted test
also checks that a near-match requiring such an identification is not
proved. Replacing `P(z,z,w)` with `P(z,z,z)` admits a two-element
countermodel where `P(w,x,y)` holds exactly when `x != y`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,253 of
4,495** problems versus **2,251** at baseline: six gains and four
losses. Fast Vampire proofs missed by Z3 fell from 308 to 305 in the
raw sweep. Paired rechecks of all ten changed verdicts confirmed
**one gain and no losses**: `SYN731^5` went from timeout to **0.023 s**
(0.034 s in the sweep). The other nine problems were solved by both
binaries on recheck. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### NUM817^5: expose a predicate under a negated existential

The problem defines an element as even if every predicate containing `0`
and closed under `S(S(x))` contains it. It asks for an element that is not
even, given that `S` is injective and `0` is not in its range.

**Informal proof.** Take `S(0)` and use the predicate `P(x) := x != S(0)`.
It contains `0`, and `S(S(x))` cannot equal `S(0)`: injectivity would
give `S(x) = 0`, which is excluded. Thus `P` is closed under the double
successor, but it does not contain `S(0)`.

**What Vampire did.** After unfolding and clausifying (`f21`–`f31`),
Leibniz equality elimination used the predicate `x != w` (`f102`).
It then derived that every element other than `0` is a double successor
(`f144`). At `w = S(0)`, injectivity would put `0` in the range of `S`
(`f151`–`f223`). The fresh Vampire proof took 0.024 s.

**Change.** The TPTP Leibniz pass now recognizes an asserted
`not (exists x. not (forall y. B))` as `forall x y. B` when looking
for predicate instances. Combining the binders preserves the variable
indices in `B`. The pass adds only the existing Leibniz consequences
and leaves the original assertion in place. The regression test also
removes the axiom excluding `0` from the range of `S`; then a one-element
model with `S(0) = 0` shows the conjecture is not valid.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,255 of
4,495** problems versus **2,253** at baseline: seven gains and five
losses. Fast Vampire proofs missed by Z3 fell from 305 to 304 in the
raw sweep. Paired rechecks of all twelve changed verdicts confirmed
**two gains and no losses**: `NUM817^5` (0.030 s) and `NUM814^5`
(0.042 s) both went from timeout to theorem. The other ten cases
were solved by both binaries on recheck. There were no contradictory
verdicts or new `BUG` results; Vampire measurements were reused.

### NUM816^5: specialize Leibniz elimination to a ground term

This variant asks directly whether `S(0)` is outside the inductively
defined even set. The witness predicate `P(x) := x != S(0)` contains
`0` and is closed under the double successor: if `S(S(x)) = S(0)`,
injectivity implies `S(x) = 0`, which is excluded by hypothesis.
Since `P` omits `S(0)`, that element is not even.

Vampire chose that ground predicate by Leibniz equality elimination
(`f52`). It derived that `S(0)` is either `0` or a double successor
(`f63`), ruled out the first case, and used injectivity to contradict
the second (`f72`–`f104`). The fresh Vampire proof took 0.031 s; the
pinned Z3 baseline reached the 5 s timeout.

When the existing variable-target heuristic does not apply, the TPTP
Leibniz pass now considers a small ground application `t` used positively
in `P(t)`, provided there is also a negative occurrence on a non-variable
term. It adds the universal instance for `P := (lambda x. x != t)`
without introducing a new quantified variable for `t`. Only one ground
target per predicate is tried. The regression test exercises both the
ground and quantified variants and checks that dropping the no-predecessor
axiom does not produce a proof.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,256 of
4,495** problems versus **2,255** at baseline: six gains and five
losses. Fast Vampire proofs missed by Z3 fell from 304 to 303.
Paired rechecks of all eleven changed verdicts confirmed **one gain
and no losses**: `NUM816^5` went from timeout to **0.023 s**
(0.047 s in the sweep). The other ten cases were solved by both binaries
on recheck. There were no contradictory verdicts or new `BUG` results;
Vampire measurements were reused.

### SEU681^2: add guarded forward-chaining multi-patterns

The conjecture says that a property `phi` holding on every pair
`kpair(x, y) ∈ R` with `x ∈ A`, `y ∈ B` holds on every element of a
relation `R ⊆ A × B`. Informally: take `u ∈ R`. Since `R ⊆ A × B`,
`u ∈ A × B`; by the product membership axiom `u = kpair(a, b)` with
`a ∈ A` and `b ∈ B`. The hypothesis on pairs then gives `phi(kpair(a, b))`,
that is `phi(u)`.

Vampire found exactly this first-order refutation in 0.007 s. Its key
step (`f59`) superposes the ground fact `subset(R, A × B)` into the
clause `¬subset(X, Y) ∨ ¬in(Z, X) ∨ in(Z, Y)`, chaining forward to
`in(u, A × B)` (`f62`). The rest unfolds the Skolemized product
membership and closes with the pair hypothesis.

Z3 timed out at 5 s. The subset clause has no single-term pattern, and
the TPTP frontend limits inference to one extra multi-pattern. Both
generated multi-patterns contain the conclusion `in(Z, Y)`:
`{in(Z, Y), in(Z, X)}` and `{in(Z, Y), subset(X, Y)}`. They fire only
once `in(u, A × B)` already exists, which is the very term the proof
needs to derive. The forward trigger `{in(Z, X), subset(X, Y)}` was
never produced, so the run depended on MBQI and diverged.

The new pattern-inference option `pi.hypothesis_patterns`, enabled by
the TPTP frontend, keeps every inferred pattern. When a quantifier has
no unary pattern and no multi-pattern made only of terms from negated
literals, it adds one multi-pattern built from those hypothesis terms.
The trigger must contain a *guard* piece: one whose head symbol, looking
through curried `select` applications, does not occur in a positive
literal. This excludes self-feeding rules such as transitivity.

Two earlier variants were rejected after paired rechecks:

- Reordering candidates so that hypotheses came first changed the
  patterns of many quantifiers. It gave 9 gains and 10 losses.
- An unguarded additive trigger lost `ANA079^1`. Forward-chaining
  `real_le` transitivity flooded the search there.

The regression test checks the definitional form of the problem.
Without the product membership hypothesis it must not prove the goal.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,253 of 4,495** problems versus **2,256** at baseline: four gains
and seven losses. Six raw losses are about 2.5 s boundary problems;
`ITP269^1` took 1.84 s before and 1.77 s after on recheck, so its raw
loss was sweep noise.
Paired rechecks of all eleven changed verdicts confirmed **two gains
and no losses**:

- `SEU681^2` went from timeout to **0.026 s**.
- `SEU590^2` went from timeout to **0.026 s**.

The other nine cases were solved by both binaries on recheck. Fast
Vampire proofs missed by Z3 stayed at 303 in the raw sweep. There were no
contradictory verdicts or new `BUG` results; Vampire measurements were
reused.

### SEU593^2: instantiate universals at closed lambda-pattern terms

The conjecture says that `A ⊆ B` implies `A ∩ B = A`, where
`A ∩ B` is defined as `dsetconstr(A, λx. x ∈ B)`. Informally: by
extensionality (`setextsub`) it suffices to show both inclusions.
`A ∩ B ⊆ A` is the axiom `binintersectLsub`. For `A ⊆ A ∩ B`, take
`x ∈ A`. Then `x ∈ B` by `subsetE`, so `x ∈ A ∩ B` by `binintersectI`.

Vampire proves it in 0.024 s. It resolves the negated goal
`sK7 ≠ dsetconstr(sK7, λx. x ∈ sK8)` against extensionality (`f177`).
It discharges one side with the `binintersectLsub` instance (`f178`),
and the other with the `subsetI1` Skolem witness through `subsetE` and
`binintersectI` (`f122`–`f169`).

Z3 timed out at 5 s. Adding the problem's facts by hand isolated two
gaps:

- **The goal disequality was ignored.** The pass added for `SEU715^2`
  resolves goal disequalities against extensionality. It accepted only
  terms satisfying `is_ground`, which rejects any term that contains a
  lambda, even a closed one like `dsetconstr(a, λx. x ∈ b)`. It now
  accepts terms without free variables.
- **E-matching cannot fire `binintersectLsub`.** Its only trigger,
  `dsetconstr(A, λx. x ∈ B)`, contains a lambda that captures the
  quantified variable `B`. With that single instance added by hand, the
  problem became unsat in 0.035 s.

**Change.** A new preprocessing step, `instantiate_lambda_patterns`,
collects subterms of universal facts that carry such a capturing lambda
and mention every bound variable. It matches them, descending under
binders, against closed terms of the problem, such as the Skolemized
goal's `dsetconstr(a, λx. x ∈ b)`, and adds the instances. The step is
bounded to 16 patterns, 64 target terms and 16 instances.

The first build lost `ANA113^1` (0.03 s to timeout) on paired recheck,
although it added no formulas there. The goal probe now saw a
lambda-containing disequality and pinned its sides, and freeing them
later changed the order in which AST ids are recycled, which perturbed
the search. The probe no longer pins terms, and the matcher compares
equality sides directly instead of building the reversed equality.

The regression test proves the intersection theorem, and fails to prove
it when the lower-subset axiom only covers `A ∩ A`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,257 of 4,495** problems versus **2,253** at baseline: eight raw
gains and four raw losses. Paired rechecks of all twelve changed
verdicts confirmed **three gains and no losses**:

- `SEU593^2` went from timeout to **0.049 s**.
- `SEU701^2` went from timeout to **0.052 s**. Vampire times out on it.
- `SEU703^2` went from timeout to **0.063 s**. Vampire times out on it.

The other nine cases are 2–3.4 s boundary problems solved by both
binaries on recheck. Fast Vampire proofs missed by Z3 fell from 303
to 300. There were no contradictory verdicts or new `BUG` results;
Vampire measurements were reused.

### ANA111^1: split universals over nested universal conjuncts

The conjecture is HOL Light's `SUM_CLAUSES_NUMSEG` successor case:
`sum (m..SUC n) f = COND (m <= SUC n) (sum (m..n) f + f (SUC n)) (sum (m..n) f)`.
Informally: `sum` is defined as `iterate (+)` over the reals, and
`ITERATE_CLAUSES_NUMSEG` gives exactly this recursion for `iterate op`
whenever `op` is monoidal. `MONOIDAL_REAL_ADD` discharges that premise.
The two sides of the goal then coincide.

Vampire proves it in 0.021 s. Clausification splits the axiom into one
clause per conjunct (`f20`). Constrained superposition with
`monoidal real_add` (`f28`) and the unfolded goal (`f24`) gives a
trivial disequality (`f31`).

Z3 timed out at 5 s. The axiom has the shape
`∀f op. ¬monoidal op ∨ (∀m. P ∧ ∀m n. Q)`. The function variable `f`
occurs only inside the nested universals, so no trigger of the outer
quantifier can bind it. E-matching never instantiated the axiom, and
MBQI did not find the instance. Neither `smt.pull_nested_quantifiers`
nor `smt.distribute_forall` helped. A hand-written monomorphic version
with the axiom pre-split into two clauses was unsat in 0.026 s.

**Change.** A new preprocessing step, `tptp_nested_universal_simplifier`,
rewrites `∀xs. C ∨ (∀ys. P ∧ ∀zs. Q)` into the equivalent clauses
`∀xs ys. C ∨ P` and `∀xs zs. C ∨ Q`. It fires only when the nested
disjunct is a conjunction containing a universal and some outer
variable occurs nowhere outside the nested universals. It is bounded to
8 conjuncts and 8 variables per clause.

A first version also merged a single nested universal into its parent,
`∀xs. C ∨ ∀ys. P`. On paired recheck that lost `NUM655^4` and
`NUM657^4` (about 2.1 s to timeout), because the merge changed the
inferred triggers. Z3 already handles that shape, so the step now
requires a conjunction.

The regression test uses a monomorphic analogue. It proves the
recursion when the operator is monoidal, and fails to prove it when only
a different operator is.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,265 of 4,495** problems versus **2,257** at baseline: ten raw gains
and two raw losses. Paired rechecks of all twelve changed verdicts
confirmed **two gains and no losses**:

- `ANA111^1` went from timeout to **0.021 s**.
- `NUN050^1`, the same lemma for `nsum` over the naturals, went from
  timeout to **0.023 s**.

The other ten cases are 2–3.2 s boundary problems solved by both
binaries on recheck. Fast Vampire proofs missed by Z3 fell from 300
to 299 in the raw sweep. There were no contradictory verdicts or new
`BUG` results; Vampire measurements were reused.

### ANA122^1: instantiate negated existentials with closed-term witnesses

The conjecture is HOL Light's `POLYNOMIAL_FUNCTION_CONST`: every
constant function `λx. c` is a polynomial function, where
`polynomial_function f` is defined as
`∃n a. ∀x. f x = sum (0..n) (λi. a i * x^i)`. Informally: take `n = 0`
and the coefficients `a = λi. c`. Then `sum (0..0) g = g 0`
(`SUM_SING_NUMSEG`), `x^0 = 1` and `c * 1 = c`, so both sides agree.

Vampire proves it in 0.026 s. Superposition of the definition's clause
with `SUM_SING_NUMSEG` (`f27`) fixes `n = 0`. Demodulation by `x^0 = 1`
and `c * 1 = c` (`f30`, `f31`) leaves `c ≠ a(0)` (`f36`), and imitation
chooses `a = λi. c` (`f37`).

Z3 timed out at 5 s. Reduced variants showed where it stopped. With the
definition unfolded and even with `n = 0` supplied, Z3 still timed out.
With the coefficient witness `λi. c` also substituted, it proved the
goal in 0.023 s. The existing constant-witness passes accept a
candidate only when the body rewrites to true on its own. Here the check
needs three axioms, so they never fired.

**Change.** A new preprocessing step, `instantiate_existential_witnesses`,
looks for goals that entail `¬∃ys. B`, either directly or through a
Boolean definition `∀xs. P xs = ∃ys. B` applied in a negative goal
literal. It then adds the instances `¬B[ys := ws]`, which follow from
the goal by instantiation. The candidate witnesses `ws` are closed
subterms of `B` of each binder's sort, plus constant functions returning
closed subterms of the binder's range. The step runs only when some
binder is function-sorted, with at most 4 candidates per binder and
8 instances.

A first build again lost `ANA113^1`, although the step added nothing
there: building the probe terms changed later AST ids. The step now
probes only goals that contain a function-sorted existential or a
symbol defined by such a Boolean definition.

The regression test hides the function variable inside a lambda, as
`sum (λi. a i * x^i)` does. It proves the goal when the constant
witness works, and must not prove it when the axiom makes the witness
useless.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,263 of 4,495** problems versus **2,265** at baseline: four raw gains
and six raw losses. Paired rechecks of all ten changed verdicts
confirmed **two gains and no losses**:

- `ANA122^1` went from timeout to **0.023 s**.
- `CAT038^2` (`∀X Y. ∃F. F X = Y ∧ F Y = X`) went from timeout to
  **0.034 s**. The constant-function instances give `X ≠ Y`, after
  which Z3 finds the swap function.

The other eight cases are 1.9–3.1 s boundary problems solved by both
binaries on recheck. Fast Vampire proofs missed by Z3 fell from 299
to 297 in the raw sweep. There were no contradictory verdicts or new
`BUG` results; Vampire measurements were reused.

### SEV478^1: split nested universals with a covering trigger

The conjecture is HOL Light's `CARD_CLAUSES` insertion case: for a finite
set `s`, `CARD (INSERT a s) = COND (a ∈ s) (CARD s) (SUC (CARD s))`.
Informally: `CARD s` is defined as `ITSET (λx n. SUC n) s 0`.
`FINITE_RECURSION` says that for any `f` satisfying the commutation
property `f x (f y b) = f y (f x b)` (for `x ≠ y`), `ITSET f` satisfies
the insertion recursion on finite sets. For `f = λx n. SUC n` the
commutation property is `SUC (SUC b) = SUC (SUC b)`, which holds
trivially. The recursion then gives the goal.

Vampire proves it in 0.033 s. It superposes the clause
`¬FINITE s ∨ ITSET f (INSERT a s) b = COND …` with `FINITE sK5` (`f34`),
and then with the `CARD` definition, binding `f` to the `SUC` lambda (`f37`).
Demodulation back to `CARD` (`f40`) closes the goal (`f41`).

Z3 timed out at 5 s. The axiom has the shape
`∀f b. ¬(∀x y c. comm) ∨ (ITSET f EMPTY b = b ∧ ∀a s. ¬FINITE s ∨ …)`.
The split added for `ANA111^1` did not fire: `f` and `b` are visible in
the first conjunct. The only trigger of the outer quantifier is
`ITSET f EMPTY b`, which never occurs in the problem. The useful term,
`ITSET f (INSERT a s) b`, lies under the nested universal, where the
outer quantifier cannot use it. Splitting unconditionally solved the
problem in 0.028 s.

**Change.** The nested-universal split now also fires when a nested
conjunct's body contains a non-Boolean term that mentions every outer
and inner variable. That term becomes a trigger of the split clause.
A first version also accepted Boolean atoms. On paired recheck it lost
`ANA079^1`, `ANA080^1` and `ANA091^1` (0.04–1 s to timeout): splitting
`SUP` made `IN x A` and `x ≤ sup A` into broad triggers. Requiring a
non-Boolean covering term, typically the left side of a recursion
equation, removed those losses.

The regression test adds a variant of the `ANA111^1` test in which the
outer variables stay visible in a conjunct whose term the goal never
mentions. The old binary times out on it.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,264 of 4,495** problems versus **2,263** at baseline: six raw gains
and five raw losses. Paired rechecks of all eleven changed verdicts
confirmed **one gain and no losses**:

- `SEV478^1` went from timeout to **0.029 s**.

The other ten cases are 2–3.4 s boundary problems solved by both
binaries on recheck. Fast Vampire proofs missed by Z3 stayed at 297 in
the raw sweep. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### NUM801^1: try defined constants as existential witnesses

The conjecture asks, over Church numerals, for `N` and `M` with
`mult N four = plus five M`. Informally: take `N = two` and `M = three`.
Both sides then denote `λf x. f⁸ x`.

Vampire proves it in 0.036 s. It unfolds the numeral and arithmetic
definitions in the negated goal (`f47`). After β-η normalization, higher-order
unification against the Skolemized extensionality literals (`f57`–`f64`)
finds the witnesses.

Z3 timed out at 5 s. The definitions of `zero` … `ten`, `plus` and
`mult` are eliminated as macros, so after preprocessing the problem is
the single universal `∀N M. ∃X. N(X⁴) ≠ λY. X⁵(M X Y)`. The constants
`two` and `three` no longer occur anywhere, so neither E-matching nor
MBQI has a candidate for `N` or `M`.

**Change.** A new preprocessing step, `tptp_definition_witness_simplifier`,
runs before macro elimination. For a closed goal `¬∃ys. B` with at most
three binders, it tries the defined constants of each binder's sort as
witnesses (at most 16 per sort, 512 tuples). It expands the definitions
in `B[ws]` and simplifies with Z3's rewriter. It adds the instance
`¬B[ws]` only when the body rewrites to `true`, so the instance refutes
the goal. Instances are always sound, and nothing is added when no
tuple works.

The regression test proves `∃N M. N + N = 1 + M` over Church numerals,
and does not prove the unsolvable `∃N. N + N = 3`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,267 of 4,495** problems versus **2,264** at baseline: ten raw gains
and seven raw losses. Paired rechecks of all seventeen changed verdicts
confirmed **three gains and no losses**:

- `NUM801^1` went from timeout to **0.023 s**.
- `NUM800^1` (`∃H. H two three = six ∧ …`, witness `mult`) went from
  timeout to **0.019 s**.
- `NUM021^1` (`∃Op. Op two three = five ∧ …`, witness `plus`) went from
  timeout to **0.019 s**.

The other fourteen cases are 2.3–3.5 s boundary problems solved by both
binaries on recheck. Fast Vampire proofs missed by Z3 fell from 297 to
294 in the raw sweep. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### SEV076^5: close goals whose hypothesis supplies the witnesses

The conjecture states that if `R` is transitive and every set `S` has a
least upper bound `U S` under `R`, then every set `S` has an upper bound
`b`: `∀S. ∃b. ∀z. S z → R z b`. Informally: take `b = U S`. The upper
bound half of the hypothesis is `∀S. ∀z. S z → R z (U S)`, which is
exactly the conclusion with `b` replaced by `U S`.

Vampire proves it in 0.026 s by a different route. Imitation instantiates
the upper-bound clause at `S := λ_. true` (`f19`), giving
`∀z. R z (U (λ_. true))` (`f22`). Superposition with the Skolemized goal
`∀b. ¬R (sK4 b) b` (`f9`) closes the proof (`f29`).

Z3 timed out at 5 s. After Skolemization the goal needs the hypothesis
instance at `S := sK3` together with the goal at `b := U sK3`. No ground
term `U sK3` ever appears, so E-matching cannot connect the two.

**Change.** A new check, `closes_skolem_witness`, handles a negated goal
`¬∀vs. ¬(H₁ ∧ …) ∨ C` whose conclusion `C` is `∀xs. ∃ys. Q`. It fixes
`vs` and `xs` with the same placeholder constants on both sides, then
looks for a conjunct of a hypothesis `∀xs. …` that matches `Q` with `ys`
bound to closed terms (here `b := U c`). The hypothesis then entails the
conclusion, so the negated goal is unsatisfiable and is replaced by
`false`. The check runs only when some conclusion has a `∀∃` or `∃`
prefix.

The regression test proves the upper-bound statement, and does not prove
the variant whose hypothesis reads `R (U S) z`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,258 of 4,495** problems versus **2,267** at baseline: four raw gains
and thirteen raw losses. The raw sweep was noisier than usual. Paired
rechecks of all seventeen changed verdicts confirmed **one gain and no
losses**:

- `SEV076^5` went from timeout to **0.023 s**.

The other sixteen cases are 1.8–3.3 s boundary problems solved by both
binaries on recheck. For the same reason, the raw count of fast Vampire
proofs missed by Z3 went from 294 to 295, although none of the raw
losses reproduced. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### PUZ140^1: close definition witnesses with unit hypotheses

The conjecture asks for a mixing function that always produces a hot
drink: `∃M. ∀S. ∃B. M coffee S = B ∧ hot B`, given `∀B. hot (heat B)`
and the definition `hot_mixture = λB S. heat (mix B S)`. Informally:
take `M := hot_mixture` and `B := heat (mix coffee S)`. Then
`hot (heat (mix coffee S))` is an instance of the axiom.

Vampire proves it in under 0.1 s. Equality resolution on the Skolemized
goal gives `¬hot (X coffee (sK0 X))` (`f20`). Constrained superposition
with the axiom (`f21`) unifies `X coffee (sK0 X)` with `heat _`, which
binds `X := λB S. heat (X' B S)`, and flex-flex simplification closes the
proof (`f23`). The witness is the defined constant `hot_mixture` up to the
choice of `X'`.

Z3 timed out at 5 s. The definition-witness pass from the NUM801^1 cycle
already tried `M := hot_mixture`. After expansion and rewriting, the body
became `∀S. hot (heat (mix coffee S))`, which is valid only with the
axiom, so the pass stayed silent. When given the witness directly, Z3
solves the problem instantly.

**Change.** The definition-witness check now uses unit hypotheses.
- Asserted formulas of the form `∀xs. A` or `∀xs. ¬A` are collected as
  facts, where `A` is a non-basic Boolean application such as a predicate
  or an HO `select`.
- If the expanded body does not rewrite to `true`, every atom that is an
  instance of a fact is replaced by `true` or `false`, and the result is
  rewritten again.
- Facts hold for all values of their variables, so matched atoms may
  contain variables bound in the body. The substitution is syntactic and
  never shifts variables. (`expr_safe_replace` shifts non-ground sources
  under binders and therefore missed these atoms.)
- As before, the negated instance is added only when the body closes, so
  the pass stays silent on other problems.

The regression test proves the hot-coffee statement, and does not prove
the variant whose axiom is `∀B. hot (heat (heat B))`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,271 of 4,495** problems versus **2,258** in the previous (noisy)
sweep: fourteen raw gains and one raw loss. Paired rechecks of all
fifteen changed verdicts confirmed **one gain and no losses**:

- `PUZ140^1` went from timeout to **0.021 s**.

The other fourteen cases are 1.7–3.1 s ITP, NUM and GRA boundary
problems solved by both binaries on recheck. Fast Vampire proofs missed
by Z3 fell from 295 to 294 in the raw sweep. There were no contradictory
verdicts or new `BUG` results; Vampire measurements were reused.

### SYO334^5: instantiate surjectivity hypotheses at goal terms

The conjecture says: if `h ∘ f = g`, `f` is onto, and `f` and `g` are
homomorphisms, then `h` is a homomorphism. All hypotheses are stated as
Leibniz equalities (`∀q. q s → q t`), which Z3 already turns into `s = t`.
Informally: given `x, y` pick `a, a'` with `f a = x` and `f a' = y`. Then
`h (x * y) = h (f (a * a')) = g (a * a') = g a * g a' = h x * h y`.

Vampire proves it in under 0.1 s. After Leibniz equality elimination, it
superposes the Skolemized surjectivity clause `f (sK3 Y) = Y` into the
goal terms and finishes with demodulation by the homomorphism equations.

Z3 timed out at 5 s, and so did a hand-written first-order version.
After Skolemization the surjectivity axiom reads `∀v. f (sk v) = v`. Its
only trigger mentions `sk`, which occurs nowhere else, so E-matching
never fires. MBQI picks counterexamples other than the goal constants
and stalls. Adding the two instances `f (sk x) = x` and `f (sk y) = y` by
hand gives unsat in 0.03 s.

**Change.** A new step, `instantiate_surjections`, handles hypotheses of
the form `∀v. ∃us. … ∧ s[us] = v ∧ …`.
- `v` is instantiated with the closed terms of its sort that occur in the
  Skolemized goal disequalities, at most eight per hypothesis.
- Hypotheses may be top-level axioms or conjuncts inside the negated
  conjecture. In the latter case the goal is replaced by its Skolemized
  form, as the goal-disequality instantiation already does.
- Goals are probed with placeholder constants before fresh Skolems are
  created. Before any probing, the step scans for a surjection-shaped
  quantifier without allocating terms.

The first version lacked that scan. It lost `ANA113^1`, `PUZ105^5` and
`SEV149^5`, none of which has the shape: the probe's placeholder terms
changed AST id reuse and perturbed later search. With the scan these
problems are untouched.

The regression test proves the homomorphism statement with the
hypotheses as separate axioms. It does not prove the variant where only
an unrelated function `k` is onto.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,272 of 4,495** problems versus **2,271** at baseline: five raw gains
and four raw losses. Paired rechecks of all nine changed verdicts
confirmed **one gain and no losses**:

- `SYO334^5` went from timeout to **0.025 s**.

The other eight cases are 2.2–3.1 s ITP, NUM and SEU boundary problems
solved by both binaries on recheck. Fast Vampire proofs missed by Z3 fell
from 294 to 291 in the raw sweep. There were no contradictory verdicts or
new `BUG` results; Vampire measurements were reused.

### SEV085^5: primitive equality witnesses for relation goals

The conjecture asks for a relation `R` on sets `$i > $o` that relates some
pair, fails to relate some pair, and is reflexive and transitive.
Informally: take `R := λX Y. X = Y`. Every set equals itself, equality is
transitive, and `λx. ⊤ ≠ λx. ⊥` gives the unrelated pair.

Vampire proves it in 0.027 s. Primitive instantiation binds the
predicate variable of the Skolemized goal clause to `λY0 Y1. Y0 = Y1`
(`f15`). After β-normalization and clausification (`f21`–`f26`), AVATAR
splits on `∀X Y. X = Y` (`f48`) and the proof closes from there.

Z3 timed out at 5 s. Nothing in the problem mentions equality on sets as
a term, so neither E-matching nor MBQI proposes it for `R`. Given the
witness directly, Z3 proves the problem in 0.02 s.

**Change.** A new pass, `tptp_primitive_witness_simplifier`, handles a
closed negated goal `¬∃ys. B` with a binder `R : A → A → o`, curried or
not.
- If `B` applies `R` reflexively (`R t t`), it adds the instance
  `¬∃ys'. B[R := λx y. x = y]`, keeping the other binders.
- Equality is the least reflexive relation, so it is the natural
  primitive substitution for such goals. The instance is always sound.
- The pass runs after the definition-witness pass.

The regression test proves the existence of a reflexive, transitive,
non-total relation on sets. It does not prove the same statement over
`$i`, which fails in a one-element domain.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,275 of 4,495** problems versus **2,272** at baseline: six raw gains
and three raw losses. Paired rechecks of all nine changed verdicts
confirmed **one gain and no losses**:

- `SEV085^5` went from timeout to **0.019 s**.

The other eight cases are 2.2–2.9 s GRA, ITP, NUM and SEU boundary
problems solved by both binaries on recheck. The raw count of fast
Vampire proofs missed by Z3 stayed at 291. There were no contradictory
verdicts or new `BUG` results; Vampire measurements were reused.

### SEV064^5: joint primitive witnesses for relations with extra arguments

The conjecture asks for two relations `R₂₇, R₂₈ : ($i>$o) → ($i>$o) → $i →
o` whose pointwise disjunction `R w := R₂₇ · · w ∨ R₂₈ · · w` is reflexive
and transitive at every `w`, yet fails to relate `λx. ⊤` and `λx. ⊥` at
some `w`. Informally: take both relations to be `λX Y w. X = Y`. The
disjunction is then equality, which is reflexive and transitive, and
`λx. ⊤ ≠ λx. ⊥`.

Vampire proves it in 0.015–0.029 s. The step numbers below come from
`vampire --mode casc -t 5 Problems/SEV/SEV064^5.p`. The negated conjecture is
clausified with the relation variables `X1 = R₂₇` and `X0 = R₂₈` still
universal. The Skolem terms depend on them:
- `sK5` at world `sK4` breaks reflexivity.
- `sK2`, `sK1` and `sK0` (`X`, `Y`, `Z`) at world `sK3` break
  transitivity.

The key inference is **primitive instantiation with equality**. It is
applied six times, each time binding a relation variable to
`λY0 Y1 Y2. Y0 = Y1`:

1. `f19`: `f13` with `R₂₇ := (=)`. After β-normalization (`f26`), the
   reflexivity literal becomes `sK5 ≠ sK5` and is deleted (`f27`–`f29`).
   This leaves `R₂₈ ⊤ ⊥ w ∨ ¬R₂₈ X Z sK3 ∨ (λ_. ⊤) = (λ_. ⊥)`.
2. AVATAR splits this clause (`f47`): `spl6_1` is the `R₂₈` part, and
   `spl6_2` is `(λ_. ⊤) = (λ_. ⊥)`.
3. `f78`–`f85` refute `spl6_2`. Argument congruence gives `⊥ = ⊤`
   pointwise.
4. `f158`: under `spl6_1`, `R₂₈ := (=)` turns the transitivity
   conclusion into `X ≠ Z` (`f178`).
5. `f308`/`f337` and `f466`/`f500` instantiate both relations in the two
   transitivity premises (clauses `f9` and `f11`). They give `Y = Z`
   (`f381`) and `Y = X` (`f542`).
6. Demodulation gives `X = Z` (`f544`), which contradicts `f178`. The SAT
   solver closes `spl6_1 ∨ spl6_2`, `¬spl6_2` and `¬spl6_1 ∨ spl6_2`
   (`f549`).

So the proof is exactly the informal argument. With both relations
replaced by equality:
- reflexivity is trivial;
- transitivity reduces to `X = Y ∧ Y = Z → X = Z`;
- the remaining goal is `λx. ⊤ ≠ λx. ⊥`.

The SEV085^5 pass did not fire here because it accepted only
`A → A → o` binders, not relations with a trailing world argument. It
also replaced just the first qualifying binder, while this proof needs
equality for both relations at once.

**Change.** `tptp_primitive_witness_simplifier` now:
- also accepts curried relations `A → A → Zs → o` and uses the witness
  `λx y zs. x = y`, which ignores the trailing arguments;
- instantiates all qualifying binders together in one instance and keeps
  the remaining binders existential, so disjunctions and conjunctions of
  reflexive relations are covered.

The regression test adds a disjunctive two-relation case with a world
argument. It is proved over sets and not over `$i`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,279 of 4,495** problems versus **2,275** at baseline: seven raw gains
and three raw losses. Paired rechecks of all ten changed verdicts
confirmed **five gains and no losses**:

- `SEV064^5`: timeout → **0.020 s** (Vampire 0.029 s)
- `SEV066^5`: timeout → **0.021 s** (Vampire 0.042 s)
- `SEV095^5`: timeout → **0.023 s** (Vampire 4.347 s)
- `SEV100^5`: timeout → **0.023 s** (Vampire 0.024 s)
- `SEV101^5`: timeout → **0.017 s** (Vampire 0.030 s)

The other five cases are 2.3–2.9 s GRA, ITP and NUM boundary problems
solved by both binaries on recheck. Fast Vampire proofs missed by Z3 fell
from 291 to 286 in the raw sweep. There were no contradictory verdicts or
new `BUG` results; Vampire measurements were reused.

### SYO276^5: primitive equality instances of universal hypotheses

The conjecture (Bledsoe–Feng) assumes an induction-like principle,
`∀A. (A 0 0 ∧ ∀x y. A x y → A (s x) (s y)) → A n m`, together with
`P n`, and concludes `P m`. Informally: take `A := λx y. x = y`. Then
`0 = 0` holds, and `x = y → s x = s y` holds, so the principle gives
`n = m`. Rewriting `P n` with it gives `P m`.

Vampire proves it in 0.029 s. The relation variable stays universal in
the hypothesis clauses (`f8`, `f9`, where Skolem terms `sK0 A`, `sK1 A`
witness a failing step). Primitive instantiation binds `A := (=)` in
`f9` (`f14`). After β-normalization and clausification this gives
`n = m ∨ sK1 (=) = sK0 (=)` (`f39`). AVATAR splits on the two disjuncts
(`f43`, `f47`), and the proof closes from there: `n = m` with `P n`
and `¬P m` is contradictory.

Z3 gave up (`GaveUp`) after 0.04 s. MBQI cannot construct the
equality relation for `A`, and no ground term suggests it. The
SEV085^5 pass did not apply because it only looked at negated
existential goals.

**Change.** `tptp_primitive_witness_simplifier` now also treats closed
universal hypotheses `∀ys. B` like negated goals `¬∃ys. B`.
- Every relation binder `R : A → A → Zs → o` used reflexively in `B` is
  replaced by `λx y zs. x = y`, and the instance `∀ys'. B[…]` is added.
- Any instance of a universal hypothesis is sound, and the reflexive-use
  gate keeps the pass silent on other hypotheses.

The regression test proves the Bledsoe–Feng statement. It does not
prove the variant whose principle concludes `A n n`, which yields
nothing about `m`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,278 of 4,495** problems versus **2,279** at baseline: four raw gains
and five raw losses. Paired rechecks of all nine changed verdicts
confirmed **one gain and no losses**:

- `SYO276^5` went from `GaveUp` to **0.025 s**.

The other eight cases are 2.4–2.9 s GRA, ITP and NUM boundary problems
solved by both binaries on recheck. Fast Vampire proofs missed by Z3 fell
from 286 to 284 in the raw sweep. There were no contradictory verdicts or
new `BUG` results; Vampire measurements were reused.

### SEV603^1: resolve goal disequalities against extensionality equivalences

The conjecture is the HOL4 lemma `INSERT_UNIV`: for every type `A` and
`x : A`, `insert x univ = univ`. The axioms are `IN_INSERT`
(`x ∈ insert y S ⇔ x = y ∨ x ∈ S`), `IN_UNIV` (`x ∈ univ`) and
`EXTENSION`, stated as a Boolean equation
`∀S T. (S = T) = (∀x. x ∈ S = x ∈ T)`. Informally: by extensionality
it suffices that every `z` is in both sets. `z ∈ univ` holds, and
`z ∈ insert x univ` follows from `IN_INSERT` and `z ∈ univ`.

Vampire proves it in 0.022 s by superposition. The Skolemized goal is
`univ sK1 ≠ insert sK1 sK2 (univ sK1)` (`f19`/`f25`). From `IN_INSERT`
and `IN_UNIV` it derives `∀x y. x ∈ insert y univ` (`f58`). The
extensionality direction with Skolem `sK0 S T` (`f21`, `f31`) resolved
with `IN_UNIV` gives `univ = S ∨ sK0 S univ ∉ S` (`f90`). Superposing
`f58` into it yields the lemma `univ = insert y univ` (`f110`), which
contradicts the goal (`f113`).

Z3 timed out at 5 s. Its preprocessed problem is unsat in 0.03 s with
default pattern inference. The TPTP frontend sets
`pi.avoid_skolems=false` for other gains, and passing just that setting
to the dump makes it time out. So with this setting, E-matching
never instantiates the Skolemized extensionality clause at the goal's
sets. The existing goal-disequality
pass would instantiate `EXTENSION` at the goal's two sides, but it only
accepted clauses `∀xs. l = r ∨ C`, not Boolean equations
`∀xs. (l = r) = Φ`.

**Change.** `instantiate_goal_disequalities` now also collects axioms
`∀xs. (l = r) = Φ[xs]`, with the equality on either side.
- When `(l, r)` matches the goal disequality `s ≠ t` and binds all of
  `xs`, the instance `(s = t) = Φσ` is added.
- With the Skolemized goal this forces `¬Φσ`, here
  `∃z. z ∈ insert c univ ≠ z ∈ univ`. Its Skolem witness then closes
  the proof by ground reasoning.
- As before, instances are added only when a match is found, so the
  pass stays silent on other problems.

The regression test is the polymorphic `INSERT_UNIV` problem. It is
proved with `IN_UNIV` and not proved without it.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,277 of 4,495** problems versus **2,278** at baseline: three raw gains
and four raw losses. Paired rechecks of all seven changed verdicts
confirmed **two gains and no losses**:

- `SEV603^1` went from timeout to **0.027 s** (Vampire 0.022 s).
- `DAT326^1` (HOL Light `SET_OF_LIST_APPEND`, a set equation closed by
  the same extensionality instance) went from timeout to **0.024 s**.
  Vampire times out on it.

The other five cases are 2.3–3.1 s GRA and ITP boundary problems solved
by both binaries on recheck. The raw count of fast Vampire proofs missed
by Z3 rose from 284 to 286, from raw-sweep noise. None of the raw losses
reproduced. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### NUM827^5: equational induction instances at the goal's sides

The conjecture proves `x + 0 = 0 + x` from three Boolean definitions:
`PA_1` (`x + 0 = x`), `PA_2` (`x + S y = S (x + y)`) and the equational
induction principle `PA_IND_EQ`:
`∀P Q : n → n. (P 0 = Q 0 ∧ ∀x. P x = Q x → P (S x) = Q (S x)) →
∀x. P x = Q x`. Informally: induct with `P := λx. x + 0` and
`Q := λx. 0 + x`.
- The base case is `0 + 0 = 0 + 0`.
- For the step, `S x + 0 = S x` by `PA_1`, and
  `0 + S x = S (0 + x) = S (x + 0) = S x` by `PA_2`, the induction
  hypothesis and `PA_1`.

Vampire proves it in 0.010–0.023 s.
1. Demodulation with `PA_1` turns the Skolemized goal into
   `0 + sK0 ≠ sK0` (`f55`).
2. Superposing it into the induction conclusion `P x = Q x` (`f52`) binds
   `P := (+) 0` (`f116`).
3. Projection binds `Q := λy. y` (`f168`).
4. The step and base cases close with `PA_2` and `PA_1`
   (`f189`–`f215`).

The witnesses are thus read off the two sides of the goal equation.

Z3 timed out at 5 s. Neither E-matching nor MBQI constructs the two
functions. The existing `instantiate_induction_goal` only handles
predicate induction `∀P. ¬premises ∨ ∀x. P x`, and it requires the rule
to be asserted directly. Here the rule is the body of the asserted
definition `PA_IND_EQ`.

**Change.** A new step, `instantiate_equational_induction_goal`, handles
a goal `¬∀x. l = r` with a non-Boolean equation.
- It looks for rules `∀P Q. ¬(premises) ∨ ∀x. P x = Q x`, either asserted
  or as the right side of `c = ∀…` with `c` asserted.
- It adds the instance with `P := λx. l` and `Q := λx. r`.
- After β-reduction, the conclusion is exactly the denied goal, so the
  instance reduces the goal to the base and step cases. These are then
  ground or first-order equational obligations.

The regression test proves `x + 0 = 0 + x` from a definitional
induction principle. It does not prove the false variant
`x + 0 = S 0 + x`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,281 of 4,495** problems versus **2,277** at baseline: eight raw gains
and four raw losses. Paired rechecks of all twelve changed verdicts
confirmed **one gain and no losses**:

- `NUM827^5` went from timeout to **0.031 s** (Vampire 0.023 s).

The other eleven cases are 2.2–3.2 s COM, GRA, ITP, NUM and SEU boundary
problems solved by both binaries on recheck. Fast Vampire proofs missed
by Z3 fell from 286 to 282 in the raw sweep. There were no contradictory
verdicts or new `BUG` results; Vampire measurements were reused.

### SEU897^5: identity projection instances of function binders

The conjecture states that inclusion of predicates is preserved by images:
`(∀x. R x → S x) ⇔ ∀F x. (∃t. R t ∧ x = F t) → ∃t. S t ∧ x = F t`.
Informally:
- `⇒`: if `x = F t` with `R t`, then `S t` and `x = F t`.
- `⇐`: take `F := λy. y`. For `R x`, the premise holds with `t := x`,
  so some `t` satisfies `S t ∧ x = t`, hence `S x`.

The only creative step is choosing the identity function for `F`.

Vampire proves it in under 0.2 s. Superposition between the Skolemized
clauses `f129` and `f130` unifies the flex term `X0 t` against a bare
variable and binds `X0 := λY0. Y0`. That gives `cS ((λY0. Y0) sK0)`
(`f163`), which β-reduces to the denied `cS sK0`.

Z3 gave up (`GaveUp`, 0.04 s). MBQI does not synthesize the identity as
a model-refuting instance. E-matching has no ground term of type `a → a`
to use.

**Change.** A new preprocessing pass, `tptp_projection_simplifier`,
handles a binder `F : A → A` whose body contains an equation
`v = F t` (in either orientation) between a bound variable and an
application of `F`. It rewrites
`∀F. Φ` to `(∀F. Φ) ∧ Φ[F := λy. y]` and `∃F. Φ` to `(∃F. Φ) ∨ Φ[F := λy. y]`.
- Both are equivalences, so the rewrite is sound at any polarity,
  including under `⇔`.
- There are at most eight instances per run.
- The pass is skipped when the problem has more than 300 expressions.
  The first sweep applied it everywhere and lost `SEU796^1` and
  `SEU797^1`: identity instances of the `image1E` axiom, inside a large
  set-theory library, perturbed search.

`SEV080^5` benefits from the same rewrite. It asks for a self-map `s` of a
set `X` that maps `X` into `X` and has a singleton preimage within `X`
for each `y ∈ X`. The identity is the witness.

The regression test proves the image statement with `x = F t`. It does
not prove the variant `x = F (F t)`, where the identity instance does not
apply.

**Full-corpus comparison.** The gated 16-worker, 5 s sweep solved
**2,285 of 4,495** problems versus **2,281** at baseline: six raw gains
and two raw losses. Paired rechecks of all eight changed verdicts
confirmed **two gains and no losses**:

- `SEU897^5` went from GaveUp to **0.027 s**.
- `SEV080^5` went from timeout to **0.041 s**.

The other six are 2.1–2.9 s COM, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. `SEU796^1` (0.08 s) and `SEU797^1`
(0.57 s) still solve with the gated pass. There were no contradictory
verdicts or new `BUG` results; Vampire measurements were reused.

### SEV256^5: empty family instances of set-family binders

The conjecture: if `OPEN` is closed under arbitrary unions, i.e.
`∀K. (∀X. K X → OPEN X) → OPEN (λx. ∃S. K S ∧ S x)`, then the empty set is
open. Informally: take the empty family `K := λS. ⊥`. Its premise holds
vacuously, and its union `λx. ∃S. ⊥ ∧ S x` is `λx. ⊥`, so `OPEN (λx. ⊥)`.

Vampire proves it in 0.02 s.
1. Clausifying the hypothesis gives `f9`.
2. Primitive instantiation binds `X0 := λY0. ⊥` (`f13`).
3. β-normalization and Boolean simplification yield
   `OPEN (λY0. ∃Y1. ⊥)` (`f29`–`f31`).
4. Constrained superposition with the denied goal `f7`, followed by
   negative extensionality and σ-clausification, closes the proof
   (`f34`–`f47`).

Z3 timed out at 5 s. MBQI gives up after its theory checks, because no
model-based instance proposes the constant predicate for `K`.

**Change.** The polarity-independent instance pass of `SEU897^5`
(`tptp_projection_cfg`) now proposes a second primitive witness.
- For a binder `K : (A → o) → o` whose body applies `K` to a bound set
  variable (`K S`, as in the index of a union), it adds `Φ[K := λS. ⊥]`.
- As before, `∀K. Φ` becomes `(∀K. Φ) ∧ Φ[w]` and `∃K. Φ` becomes
  `(∃K. Φ) ∨ Φ[w]`. Both are equivalences, under the same instance cap and
  the 300-expression problem gate.

`SEV257^5` states the same theorem inside the full topology axiom set and
is closed the same way.

The regression test proves `OPEN (λx. ⊥)` from closure under unions. It
does not prove `OPEN (λx. ⊤)`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,286 of 4,495** problems versus **2,285** at baseline: six raw gains
and five raw losses. Paired rechecks of all eleven changed verdicts
confirmed **two gains and no losses**:

- `SEV256^5` went from timeout to **0.019 s**.
- `SEV257^5` went from timeout to **0.019 s**.

The other nine are 2.4–3.2 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. There were no contradictory verdicts
or new `BUG` results; Vampire measurements were reused.

### SEV162^5: pair instances of functions observed through projections

The conjecture relates a relation `R : a → a → o` to Church-encoded pairs:
`(∀x y. R x y) ⇔ ∀P : (a → a → a) → a. R (P (λx y. x)) (P (λx y. y))`.
`P` stands for a pair, and the two closed functions extract its
components. Informally:
- `⇒`: `P (λx y. x)` and `P (λx y. y)` are just two elements of `a`.
- `⇐`: given `x`, `y`, take `P := λf. f x y`. Then
  `P (λx y. x) = x` and `P (λx y. y) = y`, so `R x y`.

Vampire proves it in 0.06 s.
1. AVATAR splits the two directions.
2. In the `⇐` branch, constrained superposition (`f49`) of the
   hypothesis `R (X4 π1) (X4 π2)` into the denied `¬R sK2 sK3` leaves
   the unification constraints `X4 π1 ≠ sK2` and `X4 π2 ≠ sK3`.
3. These are refuted (`f50`–`f54`) by the imitation
   `X4 := λf. f sK2 sK3`.

Z3 timed out at 5 s. Neither E-matching nor MBQI synthesizes a function
that inverts both projections.

**Change.** The polarity-independent instance pass
(`tptp_projection_cfg`) gets a third witness: the pair `λf. f u1 … un`.
- It applies to binders `P : (A1 → … → An → B) → B` whose every
  application has a closed λ-term argument.
- The fresh `u1 … un` become additional binders of the instance:
  `∀P. Φ` becomes `(∀P. Φ) ∧ ∀P us. Φ[P := λf. f us]`, and dually for
  `∃`. These are equivalences, at any polarity.
- β-reduction then turns `P (λx y. x)` into `u1`, so `R u1 u2` appears.
- It uses the existing instance cap and 300-expression problem gate,
  with at most four components.

`SEV164^5` is the existential variant. `SYO300^5` is a higher-order
unification problem: find `X : (ι → ι) → ι` with
`P (λU. U (X (λv. v))) X` given `∀z. P z z`. With `X := λf. f u`, we get
`X (λv. v) = u`, so `λU. U u = X`.

The regression test proves the pair equivalence. It does not prove the
variant where both observations use the first projection: its right side
only constrains the diagonal `R x x`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,283 of
4,495** problems versus **2,286** at baseline: four raw gains and seven
raw losses. Paired rechecks of all eleven changed verdicts confirmed
**three gains and no losses**:

- `SEV162^5` went from timeout to **0.028 s**.
- `SEV164^5` went from timeout to **0.027 s**.
- `SYO300^5` went from timeout to **0.029 s**.

The other eight are 2.2–3.2 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. The lower raw count is sweep noise at
the 5 s boundary. There were no contradictory verdicts or new `BUG`
results; Vampire measurements were reused.

### SYO262^5: lift function witnesses from universal facts

The conjecture denies the conjunction of
- `∀x. P x (E (λy. P x y))`, and
- `∀f. ¬P c_f (f c_f)` with `c_f = E (λx. ¬P x (f x))`.

`E` is an unconstrained choice-like operator. Informally:
- The first conjunct says `f := λx. E (λy. P x y)` satisfies
  `P x (f x)` for every `x`.
- The second conjunct, at this `f`, denies `P c_f (f c_f)`.
- This is a contradiction, whatever `c_f` is.

Vampire proves it in 0.06 s.
1. Constrained superposition (`f13`) of the hypothesis `f7` into the
   η-reduced fact `f11` (`∀x. P x (E (P x))`) imitates `E` under
   `X2`.
2. Equality factoring and β-normalization (`f98`–`f279`) instantiate the
   remaining flexible variables with projections, so that
   `X2 = λx. E (P x)`.
3. Forward demodulation (`f315`) closes the proof.

Z3 timed out at 5 s. E-matching never builds the λ-term
`λx. E (λy. P x y)`, and MBQI does not propose it.

**Change.** The polarity-independent instance pass
(`tptp_projection_cfg`) gets a fourth witness, lifted from unit facts.
- The pass collects asserted facts `∀x. [¬] p(… x … t[x] …)` with one
  bound variable, including those inside conjunctions.
- It matches applications `p(… u … F u …)` with the same head (a
  declaration or a curried constant) in the body of a binder
  `F : A → B`.
- When the fact has the bound `x` at `u`'s position and `t[x]` at the
  position of `F u`, it adds the instance `F := λx. t[x]`.
- As before, `∀F. Φ` becomes `(∀F. Φ) ∧ Φ[w]` and `∃F. Φ` becomes
  `(∃F. Φ) ∨ Φ[w]`, which is sound for any closed `w`. The match only
  selects which `w` to try.

The regression test proves the `SYO262^5` pattern. It does not prove
the variant whose fact is about another predicate `q`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,286 of
4,495** problems versus **2,283** at baseline: six raw gains and three
raw losses. Paired rechecks of all nine changed verdicts confirmed
**one gain and no losses**:

- `SYO262^5` went from timeout to **0.028 s**.

The other eight are 2.0–3.1 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. There were no contradictory verdicts
or new `BUG` results; Vampire measurements were reused.

### SYO383^5: forward triggers for demanded chain rules

The problem is first-order:
- facts `Q1 a b c`, `P a a`, `P b b`, `P c c`;
- the chain rule `∀x y. P x y → P (f x) y`;
- the rule
  `∀x y z u v w. Q1 x y z ∧ P (f x) u ∧ P (f y) v ∧ P (f z) w → Q2 u v w`;
- and `∀x y z. ¬Q2 x y z`.

Informally: the chain rule gives `P (f a) a`, `P (f b) b` and
`P (f c) c`. The second rule then gives `Q2 a b c`, which is
contradicted.

Vampire proves it in 0.07 s.
1. Resolving the chain rule with the three facts gives `P (f a) a`,
   `P (f b) b` and `P (f c) c`.
2. Resolution of the six-variable clause with `Q1 a b c` and with
   `¬Q2` (`f95`–`f96`) leaves three negative `P (f _) _` literals.
3. Subsumption resolution with those three units closes the AVATAR
   branches (`f108`–`f114`).

Z3 timed out at 5 s with thousands of E-matching instances and no
conflict. Pattern inference drops `P x y` as a trigger for the chain rule
because it matches the rule's own conclusion `P (f x) y`, a looping
pattern. It keeps only the backward trigger `P (f x) y`. Since nothing
ever creates a `P (f a) _` term, the rule never fires forward from
`P a a`. The consumer rule needs exactly such terms, and MBQI gets lost
in the remaining instances. With E-matching disabled, MBQI alone proves
it.

**First attempt, rejected.** In pattern inference, under
`pi.hypothesis_patterns`, I added the single covering hypothesis of any
one-hypothesis clause as an extra trigger.
- It gained `SYO383^5`, `SYO385^5` and five others.
- It also caused 13 paired losses:
  - variable-headed hypotheses such as `S x` matched every application;
  - Skolem predicates from the negated conjecture
    (`SYO294^5`, `SYO316^5`, `PUZ105^5`) lost fast `CounterSatisfiable`
    verdicts, because the chain kept the model from saturating;
  - several SEU and GRA problems slowed.

A per-quantifier test cannot tell `SYO383^5` apart from `SYO316^5`,
whose chain rule has the same shape. The difference is global: in
`SYO383^5` another rule consumes the chain's conclusions.

**Change.** A new last TPTP preprocessing pass,
`tptp_chain_trigger_simplifier`, sees all formulas.
- It finds chain rules `∀xs. ¬p(ts) ∨ p(ss)` whose hypothesis and
  conclusion each cover `xs`, with a declared non-Skolem head `p`.
- It requires `p` to be consumed in one of at least two hypotheses of
  another quantified clause.
- It annotates such a rule with both the forward trigger `{p(ts)}` and
  the backward trigger `{p(ss)}`.
- Triggers do not affect soundness. The forward chain grows by one term
  per instance and is bounded by instance generations.

The regression test proves the pattern. It does not prove the variant
without the fact `p c c`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved **2,292 of
4,495** problems versus **2,286** at baseline: ten raw gains and four
raw losses. Paired rechecks of all fourteen changed verdicts confirmed
**three gains and no losses**:

- `SYO383^5` went from timeout to **0.026 s**.
- `SYO385^5` went from timeout to **0.028 s**.
- `ITP060^1` went from timeout to **0.99 s**.

The other eleven are 2.0–3.1 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. There were no contradictory verdicts
or new `BUG` results; Vampire measurements were reused. `SYO386^5` and
`SYO387^5` chain three and four such levels through `Q2` and `Q3`, and
remain open.

**Open soundness issue.** `SEU927^5` is reported as
`CounterSatisfiable` by both the baseline and this cycle's binary, though
TPTP rates it a Theorem. `HOZ3.md` lists it as `BUG`. The rejected first attempt happened
to prove it. The wrong model should be investigated in a future cycle.

### SYO386^5: bounded hyperresolution over the ground Horn fragment

`SYO386^5` stacks three levels of the `SYO383^5` pattern, and
`SYO387^5`, `SYO388^5` and `SYO391^5` stack more. Each level `i` has:
- facts `P_i a a`, `P_i b b`, `P_i c c` and `∀x. P_i d x`;
- the chain rule `P_i x y → P_i (f x) y`;
- a consumer
  `Q_i x y z ∧ P_i (f x) u ∧ P_i (f y) v ∧ P_i (f z) w → Q_{i+1} u v w`.

The goal denies `Q_{n+1}`.

Informally, the chain gives `P_i (f a) a`, `P_i (f b) b` and
`P_i (f c) c`. The consumer then moves `Q_i a b c` to `Q_{i+1} a b c`.
After `n` levels this contradicts the goal. Vampire proves `SYO386^5` in
0.08 s with 21 constrained-superposition (resolution) steps.

Z3 still timed out with last cycle's chain triggers. The E-matching
search builds tens of thousands of clauses: `∀x. P_i d x` feeds the
forward trigger an `f (f … d)` tower, and the six-variable consumers
combine every such term. Raising the eager or lazy instantiation
thresholds does not help. MBQI alone proves `SYO386^5` in 3.4 s.

**Change.** A new final preprocessing pass,
`tptp_horn_saturation_simplifier`, performs bounded hyperresolution.
- **Rules:** closed Horn clauses `∀xs. ¬h1 ∨ … ∨ ¬hk [∨ c]`, where
  hypotheses may also be grouped as `¬(h1 ∧ … ∧ hk)`. Goals are clauses
  without a conclusion, a negated `∃xs. h1 ∧ …`, or a negated ground atom.
- **Facts:** ground atoms, whether first-order or curried `select`
  applications.
- **Saturation:** hypotheses are joined against facts by matching, and
  instantiated ground conclusions are added.
  - A conclusion is kept only when its argument depth stays within the
    depth used by the rules. This stops `f (f x)` chains.
  - Limits are 16 rounds, 2,000 facts, 200,000 join steps and problems of
    at most 4,000 expressions.
- **Output:** if a goal clause fires, the derived atoms are asserted.
  They are logical consequences, so this is sound. The core then refutes
  the goal by ground instantiation.
- Nothing is added when no goal fires, so saturating
  counter-satisfiable problems such as `SYO316^5` are unaffected.

The regression test builds a four-level chain. It does not prove the
variant missing `P_3 c c`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,295 of 4,495** problems versus **2,292** at baseline: seven raw gains
and four raw losses. Paired rechecks of all eleven changed verdicts
confirmed **four gains and no losses**:

- `SYO386^5` went from timeout to **0.032 s**.
- `SYO387^5` went from timeout to **0.024 s**.
- `SYO388^5` went from timeout to **0.028 s**.
- `SYO391^5` went from timeout to **0.027 s**.

The other seven are 2.3–3.1 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. There were no contradictory verdicts
or new `BUG` results; Vampire measurements were reused.

### SEU927^5: do not trust models of lambdas passed as arguments

This cycle fixes the open soundness issue noted for `SEU927^5`, which Z3
reported as `CounterSatisfiable` though it is a Theorem (Vampire,
0.016 s). The conjecture says that a predicate on functions that holds
for the identity and is closed under `j ↦ f ∘ j` holds for `f ∘ f`:
`P (λu. u) ∧ (∀j. P j → P (λx. f (j x))) → P (λx. f (f x))`.
Informally, `j := λu. u` gives `P (λx. f x)`, and `j := λx. f x` then
gives `P (λx. f (f x))`.

A four-line SMT-LIB reproducer, with `¬P f` as the goal, is also
reported `sat`, even with E-matching only. The model is wrong on the
ground facts:
- It interprets `λu. u` as the constant array `const a!val!1`.
- It evaluates `P (λu. u)` to false.

Root cause: an array model fixes a λ-term only at the points where it is
selected, plus a default. That is enough for β-redexes `(λx. t) s`, but
not when the λ is itself an argument: a `select` index, as in `P (λu. u)`,
or the argument of an uninterpreted function. The SMT context had a guard
for this (`context::has_lambda()`). It has been vacuous since λ-terms
became native enodes, because nothing registers them in
`context::m_lambdas` anymore. MBQI then accepted models whose λ-values
contradict their definitions. The array theory's own check
(`has_non_beta_as_array`) exempts every `select` parent, including the
index position.

**Change** (`smt_context.cpp`, `smt_internalizer.cpp`). A new
`context::has_lambda_argument()` detects relevant λ-enodes whose class is
used as a `select` index or as a non-β argument of a non-array, non-basic
function.
- When MBQI reports `SAT`, or the problem is quantifier-free, and such a
  λ exists, the sat claim is replaced by `unknown` (reason
  `incomplete lambdas`).
- Final checks still complete, so MBQI keeps producing instances from the
  approximate model. When MBQI returns `RESTART`, the search continues as
  before.
- MBQI's auxiliary context (fake array support) is exempt, since its
  candidate models are checked by the main context.

A first version also gave up after `RESTART` rounds. It lost 25 fast
theorems, such as `SYO530^1` and `SEU701^2`, whose proofs need a second
MBQI round. It was fixed before publication.

The regression test checks the SMT-LIB reproducer and the TPTP form of
`SEU927^5`. Neither may be reported `sat` or `CounterSatisfiable`.

**Full-corpus comparison.** The 16-worker, 5 s sweep solved
**2,291 of 4,495** problems versus **2,295** at baseline: four raw gains
and eight raw losses. Paired rechecks of all twelve changed verdicts
found one real change:
- `SYO328^5`, which is genuinely `CounterSatisfiable`, now gives up
  (0.03 s `CounterSatisfiable` → `GaveUp`).
- Its only countermodel interprets λ-terms passed to `cP_0`, so it is the
  same unverified kind of model that made `SEU927^5` unsound. This loss is
  the price of soundness.

The other eleven are 2.1–3.1 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. `SEU927^5` changed from `BUG` to
`GaveUp`, and `HOZ3.md` now has **no `BUG` rows**. Proving `SEU927^5`
needs higher-order matching of `P (λx. f (j x))` against `P (λu. u)`. It
remains a candidate for a later cycle.

**Process note.** This repair was not an eligible improvement cycle. When
it started, Z3 gave `SEU927^5` a definitive (wrong) answer, and it was
published with a confirmed loss (`SYO328^5`). It is kept as a soundness
fix. The next cycle, below, treats `SEU927^5` as a regular candidate:
after this repair, current Z3 gives up on it, which makes it eligible.

### SEU927^5: forward triggers for lambda chain steps

With the λ-argument repair in place, `SEU927^5` is eligible: Vampire
proves it in 0.010–0.016 s, and current Z3 (`z3-lambda-arg2`) gives up.
The conjecture:
`P (λu. u) ∧ (∀j. P j → P (λx. f (j x))) → P (λx. f (f x))`.

Informally:
1. The identity satisfies `P`.
2. The step at `j := λu. u` gives `P (λx. f x)`, that is, `P f`.
3. The step at `j := f` gives `P (λx. f (f x))`.

Vampire derives exactly this.
- Constrained superposition of the step clause `f11` into `P (λu. u)`
  (`f9`) gives `P (λY0. f ((λY1. Y1) Y0))` (`f14`).
- β/η-normalization turns it into `P f` (`f16`).
- A second constrained superposition (`f17`) gives `P (λY0. f (f Y0))`,
  which subsumption-resolves with the denied goal `f10` (`f19`).

Z3 gave up. Trigger inference rejects the hypothesis `P j` as a looping
trigger, because it matches the rule's own conclusion. It therefore picks
the conclusion `P (λx. f (j x))`, which contains a λ. E-matching cannot
match that against the ground `P (λu. u)`, so it creates no instances.
With the trigger `P j` given by hand, two instances prove the reproducer:
`λx. f ((λu. u) x)` simplifies to `f`.

**Change.** `tptp_chain_trigger_simplifier` now also handles chain steps
`∀xs. ¬p(xs) ∨ p(… λ… x …)`, at any depth of a formula.
- **Shape:** the hypothesis applies `p` to bound variables only. The
  conclusion has the same head `p` and wraps one of those variables in a
  λ. Here `p` may be a constant, or a variable bound outside the rule (as
  for the conjecture's `∀P`, which the frontend has not yet Skolemized).
- **Trigger:** the rule gets the single trigger `p(xs)`. Instances are
  β/η-reduced, so each step yields a small ground term such as `P f`
  rather than an unboundedly nested λ.
- **First sweep:** a looser shape (any rule whose conclusion contains a λ)
  also matched `in x {y} → in x (dsetconstr A (λz. …))`. That lost
  `SEU701^2` and `SEU703^2` (0.06 s → timeout). Requiring the bound
  variable inside the λ fixed both. It also dropped an incidental gain,
  `SYO873^1`.

The regression test proves the `SEU927^5` statement. It does not prove
the variant whose goal is `P (λx. g x)` for an unrelated `g`, and it never
reports `CounterSatisfiable`.

**Full-corpus comparison.** The gated 16-worker, 5 s sweep solved
**2,295 of 4,495** problems versus **2,291** at baseline: eight raw gains
and four raw losses. Paired rechecks of all twelve changed verdicts
confirmed **one gain and no losses**:

- `SEU927^5` went from GaveUp to a Theorem in **0.027 s** (Vampire
  0.016 s).

The other eleven are 2.3–3.3 s GRA, ITP, NUM and SEU boundary problems
solved by both binaries on recheck. `SEU701^2` (0.04 s) and `SEU703^2`
(0.05 s) still solve. There were no contradictory verdicts and no `BUG`
rows; Vampire measurements were reused.

### SYO309^5: witnesses found by matching the goal against a hypothesis

`SYO309^5`: Vampire proves it in 0.10 s, and Z3 (`z3-lambda-chain2`)
timed out. The problem:
- **Hypothesis:** `∀x. (∃u. R x (Q u)) ⇔ ¬∃v. R (S x) (Q v)`.
- **Conjecture:** `∃A. ∀x. A x ⇔ ¬A (S x)`.

**Informal proof.** Take `A := λx. ∃u. R x (Q u)`. After β-reduction, the
goal body is the hypothesis, letter for letter.

Vampire reaches this indirectly. It applies primitive instantiation
(`A := λy. ¬X y`) to the Skolemized negated goal, then runs a long
sequence of constrained superpositions, equality resolutions and AVATAR
splits (`f28`–`f898`). The unifier that closes the proof is the same
λ-term.

**Why Z3 timed out.** The negated goal `∀A. ∃x. ¬(A (S x) = A x)` needs a
predicate witness. None of the projection witnesses applied:
- the identity and empty-family witnesses have the wrong sort;
- no unit fact supplies values for `A`;
- `A` is not observed through closed functions.

MBQI and E-matching do not invent λ-terms over the formula `∃u. R x (Q u)`.

**Change.** The projection pass gets a fifth witness source: higher-order
pattern matching against asserted hypotheses.
- **Matching:** a quantified subformula of the body of a binder `F` is
  matched structurally against each closed quantified hypothesis (up to
  64), with an operation budget. Equations and binary connectives are
  tried in both orders. `F` is the only pattern variable.
- **Witness:** the first occurrence `F y1 … yn`, with distinct `ys` bound
  inside the subformula, against a hypothesis term `t` whose free
  variables are among the `ys`, gives `F := λys. t`. Non-pattern
  occurrences such as `A (S x)` are skipped while matching.
- **Verification:** the witness is kept only if the β-reduced
  `p[F := w]` equals the hypothesis again. This also checks the skipped
  occurrences.
- **Soundness:** as for the other witnesses, the rewrite is the
  equivalence `∀F.Φ ⇔ (∀F.Φ) ∧ Φ[w]`. The witness is a heuristic choice;
  the resulting formula is equivalent for any witness.

**First sweep, rejected.** Without the verification step, the sweep
(`e5345f163`, 'Hypothesis match witnesses') lost `PUZ105^5`, a correct
`CounterSatisfiable` in 0.03 s, to a timeout. There, the induction
binder `Xp` in `∀u. Xp u → Xp (s (s u))` matched a hypothesis about
`cCKB6_NUM` with `Xp (s (s u))` skipped. The unverified instance
`Xp := cCKB6_NUM` blocked model construction. With verification,
`PUZ105^5` gets no instance and stays `CounterSatisfiable`, and every
gain is kept.

The regression test proves the shape of `SYO309^5`. If the hypothesis
does not mention `s x`, the goal is not valid (`s` may have a fixed
point). No witness is then verified, and the goal is not proved.

**Full-corpus comparison.** The 16-worker, 5 s sweep (`619c1014a`)
solved **2,302 of 4,495** problems versus **2,295** at baseline: eleven
raw gains and four raw losses. Paired rechecks of all fifteen changed
verdicts confirmed **eight gains and no losses**:

| Problem | Before | After | Vampire | Matched witness |
| --- | --- | --- | --- | --- |
| `SYO309^5` | Timeout | Theorem 0.023 s | 0.099 s | `λx. ∃u. R x (Q u)` |
| `SYO239^5` | Timeout | Theorem 0.025 s | Timeout | `λx. ∃u. x = c* c2 u` |
| `SEV190^5` | Timeout | Theorem 0.027 s | 2.661 s | `λx. JOIN x x x` |
| `NUM808^5` | Timeout | Theorem 0.033 s | 0.470 s | `λx. r x x` |
| `NUM810^5` | Timeout | Theorem 0.044 s | 2.692 s | `λx. ∃y. DOUBLE x y` |
| `DAT312^1` | Timeout | Theorem 0.034 s | Timeout | list predicate |
| `DAT314^1` | Timeout | Theorem 0.034 s | 0.049 s | list predicate |
| `DAT325^1` | Timeout | Theorem 0.022 s | Timeout | list predicate |

Three of these (`SYO239^5`, `DAT312^1`, `DAT325^1`) are not solved by
Vampire within 5 s. The other seven verdict changes are 2.4–3.4 s GRA,
ITP and NUM boundary problems solved by both binaries on recheck. There
were no contradictory verdicts and no `BUG` rows; Vampire measurements
were reused.

**Reconciling the totals.** The raw net change is +7 (2,295 → 2,302),
one less than the eight confirmed gains, because the timing noise near
the 5 s limit did not cancel:

| Raw change | Count | Problems | Paired recheck |
| --- | ---: | --- | --- |
| Confirmed gains | +8 | the eight above | timeout → Theorem |
| Boundary raw gains | +3 | `GRA166^1`, `ITP140^2`, `NUM658^4` | solved by both (3.0–3.4 s) |
| Boundary raw losses | −4 | `GRA111^1`, `GRA167^1`, `ITP171^2`, `NUM657^4` | solved by both (2.4–3.3 s) |
| **Net** | **+7** | | |

The boundary changes net to −1. Counting only the paired-confirmed changes
against the baseline gives **2,303** solved. `HOZ3.md`, the history table
and the graphic keep the raw measured **2,302**, as for every earlier
sweep. The paired-adjusted figure is **2,303**.

### SEV009^5: triggers for quantifiers that guard their own Skolem witness

`SEV009^5` says a partition of a type determines an equivalence relation.
`P` is a family of sets such that every `x` lies in exactly one member;
"`x` and `y` share a member of `P`" must be reflexive, symmetric and
transitive. Vampire proves it in 0.025 s. Z3 timed out.

**Informal proof.** Let `p(x)` be the unique member containing `x`.
- *Reflexive:* `p(x)` contains `x`.
- *Symmetric:* the same member works with `x` and `y` swapped.
- *Transitive:* if `S1` contains `x, y` and `S2` contains `y, z`,
  uniqueness at `y` gives `S1 = p(y) = S2`. So `S2` contains `x` and `z`.

Vampire derives exactly this.
- It Skolemizes the hypothesis to `P(sK11 x)`, `sK11 x x`, and
  `P q ∧ q x → q = sK11 x` (clauses 21–23).
- For the reflexive case, it superposes the negated goal into clauses 21 and
  22 at the goal's point (`sK7`).
- For transitivity, it applies uniqueness to both sets at `y`, getting
  `sK4 = sK11 y = sK5` (clauses 85, 97 and 99). Argument congruence then
  transfers membership (clauses 100–231).
- AVATAR splits the three conjuncts.

**Why Z3 failed.** The TPTP frontend allows Skolem functions in triggers
(`pi.avoid_skolems=false`). After Skolemization, the hypothesis
`∀x. P(p!0 x) ∧ p!0 x x ∧ ∀q. …` gets the single trigger `p!0(x)`. A
ground `p!0(t)` term can only come from an instance of the same
quantifier, so E-matching never fires. MBQI is left to instantiate `x`. It
picks fresh model elements from array extensionality instead of the goal's
points, and diverges. Even the reflexive conjunct alone timed out. With
`pi.avoid_skolems=true`, plain Z3 pulls the nested `∀q` to get the trigger
`q x` and proves it with 5 instances.

**Change.** When Skolem functions are allowed and every inferred trigger
of a quantifier is a single Skolem witness applied to bound variables,
pattern inference now tries pulling the nested quantifiers. It searches
the pulled quantifier for Skolem-free triggers, keeping only single-term
triggers that do not apply an outer variable. If any remain, it uses the
pulled quantifier, which is logically equivalent. For `SEV009^5` this
gives `∀x q. … ` with trigger `q x`.

**Rejected versions:**
1. Caching `avoid_skolems` when the pattern-inference object was built
   ignored the frontend's later update. That silently re-enabled Skolem
   avoidance everywhere and scored **2,236** (88 losses, mostly `SEU^1`).
2. Keeping multi-triggers over pulled variables lost most `SEU^1` set
   theory problems. Their definitions pulled into up to 14-variable
   multi-triggers.
3. Keeping the trigger `phi y`, an outer predicate variable applied to a
   pulled one, lost `SEU509^1`. It matches every predicate application in
   the `exu` definition.

Restricting the attempt to quantifiers with array-sorted binders kept
`SEU509^1` slow and dropped the `ANA`/`SEV508` gains, so it was discarded.

**Latent crash.** `ITP020^3` segfaults while internalizing an instance
under the new build. The published baseline also crashes on it, with
`smt.random_seed` 2, 5 and 8, so the bug predates this change; this change
only shifts the search onto the failing path. The problem times out in
both binaries, so its result in the table does not change. It is a
candidate for a later cycle.

The regression test proves the transitive case with uniqueness. Without
uniqueness, sharing an element does not make two members equal, and the
test checks that the goal is not proved.

**Full-corpus comparison.** The 16-worker, 5 s sweep (`b1522ef77`)
solved **2,306 of 4,495** problems versus **2,302** at baseline: eight raw
gains and four raw losses. Paired rechecks of all twelve changed verdicts
confirmed **five gains and no losses**:

| Problem | Before | After | Vampire |
| --- | --- | --- | --- |
| `SEV009^5` | Timeout | Theorem 0.026 s | 0.025 s |
| `SEV008^5` | Timeout | Theorem 0.039 s | 0.030 s |
| `ANA076^1` | Timeout | Theorem 0.028 s | 0.019 s |
| `ANA088^1` | Timeout | Theorem 0.036 s | 0.019 s |
| `SEV508^1` | Timeout | Theorem 0.023 s | 0.066 s |

All five have Vampire proofs under 0.1 s. `ANA076^1` had previously been
skipped as a candidate. The other seven changes are 2.2–3.3 s GRA, ITP and
NUM problems that both binaries solve on recheck:
- raw gains `ITP171^2`, `NUM657^4`, `NUM659^4`;
- raw losses `GRA166^1`, `ITP140^2`, `ITP146^1`, `NUM658^4`.

Those near-limit changes net to −1, so the paired-adjusted total is
**2,307**. `HOZ3.md`, the history table and the graphic keep the measured
**2,306**. There were no contradictory verdicts and no `BUG` rows; Vampire
measurements were reused.

### SEU805^2: foundation instances (negative result, not published)

`SEU805^2` asks for an element `X` of a nonempty set `A` with
`X ∩ A = ∅`. The hypotheses are foundation, "nonempty sets have
elements", and "sets with no common element have empty intersection".
Vampire proves it in 0.021 s. Z3 times out.

**Informal proof.**
1. `A ≠ ∅`, so some `x ∈ A`.
2. By foundation, `A` has a member `B` with no element in common with `A`.
3. By disjointness, `B ∩ A = ∅`, so `X := B`.

Vampire's derivation:
- It Skolemizes foundation as `x ∉ A ∨ sK3(A) ∈ A` and
  `y ∉ sK3(A) ∨ y ∉ A ∨ x ∉ A` (clauses 68 and 74).
- Combining with nonemptiness, `A = ∅ ∨ sK3(A) ∈ A` (79).
- Superposing the disjointness Skolem `sK2` gives
  `A = ∅ ∨ sK3(A) ∩ A = ∅` (121).
- That refutes the negated goal at `sK7`.

**Why Z3 fails.** The previous cycle's fix does not apply. Foundation
reads `∀A. (∀x. x ∉ A) ∨ (B(A) ∈ A ∧ ∀y. ¬(y ∈ B(A) ∧ y ∈ A))`, and its
only trigger is the dead Skolem witness `B(A)`. Pulling *both* nested
quantifiers leaves no single trigger covering `A`, `x` and `y`, so the
pull is rejected and nothing instantiates foundation at the goal's set.

**Attempted change.** When the full pull fails, pull one top-level nested
universal at a time: `∀A. (∀x.φ) ∨ ψ ≡ ∀A x. φ ∨ ψ`. For foundation this
gives the trigger `x ∈ A`. The exploratory sweep solved **2,309** against
2,306. Paired rechecks found three gains and one loss:

| Problem | Before | After | Vampire |
| --- | --- | --- | --- |
| `SEU805^2` | Timeout | Theorem 0.023 s | 0.021 s |
| `SEU806^1` | Timeout | Theorem 0.83 s | Timeout |
| `SEU807^2` | Timeout | Theorem 0.16 s | 0.76 s |
| `SEU509^1` | Theorem 1.59 s | Timeout | 0.022 s |

`SEU509^1` ("a nonempty set has an element") does not need foundation.
But it includes foundation among 25 set axioms. There `x ∈ A` fires on
every membership atom, and each instance adds a witness term `B(A)` that
feeds the other axioms. With random seeds 0–7, the published binary proves
`SEU509^1` four times and the attempted change never does.

Delaying the pulled quantifier with weights 1–8 kept the three gains but
did not restore `SEU509^1`. Problem size cannot separate the cases either:
`SEU806^1` (700 formulas) gains while `SEU509^1` (65 formulas) loses.

The change is not published because it has a paired loss. A goal-directed
variant should keep the gains without the flooding: instantiate a
guarded-witness axiom only at sets the goal mentions. The AVATAR roadmap
below, which uses the ground assignment to select clauses, is another
route.

### SEU477^1: equations equal up to negation pushing

This cycle replaces the SEU805^2 negative result above with a published
solver change.

`SEU477^1` defines a well-founded relation:

```
term = λR. ∀A. (∃X. A X) → ∃X. A X ∧ ∀Y. A Y → ¬R X Y
```

It then conjectures the "no infinite descending chain" form:

```
term = λR. ¬∃A. (∃X. A X) ∧ ∀X. A X → ∃Y. A Y ∧ R X Y
```

Vampire proves it in 0.041 s. Z3 timed out.

**Informal proof.**
1. After unfolding `term`, both sides are predicates on `R`.
2. By extensionality, it is enough to show the two bodies are equivalent for
   an arbitrary `R`.
3. Push the negation in the goal through `∃A`, `∧`, `∀X`, `→` and `∃Y`. This
   gives `∀A. (∃X. A X) → ∃X. A X ∧ ∀Y. A Y → ¬R X Y`, which is the
   definition word for word.

Vampire's derivation:
- It applies extensionality at a Skolem `sK0`.
- It clausifies both directions of the resulting Boolean equivalence, with
  Skolems `sK1` and `sK2` for the inner sets and elements.
- It closes each direction by resolution.

**Why Z3 fails.** Preprocessing turns the negated conjecture into
`∀R. ¬(E = F)`, where `F` is the negation normal form of `¬E`. Ground
rewriting does not identify quantified formulas that differ only in where
negations sit. The equation reaches E-matching and MBQI as an opaque
`(= Bool Bool)` between two quantifiers, and neither engine finds the
instances that would close it.

**Change.** A new TPTP preprocessing pass,
`tptp_polarity_equivalence_simplifier` in `tptp_frontend.cpp`, compares
both sides of each Boolean equation in which both sides contain
quantifiers. The comparison `polar_equal(a, pa, b, pb)` works as follows:
- `¬` flips polarity.
- Two quantifiers match if their effective kinds agree (`∀` under positive
  polarity is `∃` under negative), they bind the same sorts, and their
  bodies match. Bound-variable names and quantifier ids are ignored.
- `∧`, `∨` and `→` are matched as conjunctions or disjunctions with the
  polarities of their arguments.
- Any other subterms must be identical atoms with equal polarity.

If the sides match, the equation becomes `true`. If the negation of one
side matches the other, it becomes `false`. `th_rewriter` then
re-simplifies the result. The pass does nothing when proofs are enabled.
This is a sound syntactic decision: matching formulas are equivalent in
every interpretation.

`SEV272^5` is the second gain. Its conjecture equates two λ-abstractions
that are alpha-equivalent: the induction predicate is called `P` on one
side and `S` on the other. After definition unfolding, the two
quantifiers are not hash-consed to the same term. The structural
comparison, which ignores names, identifies them.

**Test.** `test_tptp_polarity_equivalence` in `scripts/tests/test_shell.py`
uses a two-formula reduction of `SEU477^1`. It requires `Theorem` for the
`R @ X @ Y` form. It also checks that the swapped `R @ Y @ X` form is not
proved and that neither form is reported `CounterSatisfiable`. The test
fails on the previous binary.

**Sweep.** Commit `429fa1940` solved **2,312** against 2,306. All ten
changed verdicts were rechecked in pairs:

| Problem | Before | After | Vampire |
| --- | --- | --- | --- |
| `SEU477^1` | Timeout | Theorem 0.020 s | 0.041 s |
| `SEV272^5` | Timeout | Theorem 0.019 s | 0.163 s |

The other eight changes are 2.2–3.3 s GRA, ITP and NUM problems that both
binaries solve on recheck:
- raw gains `GRA111^1`, `GRA167^1`, `ITP173^2`, `ITP234^1`, `ITP234^3`,
  `NUM658^4`;
- raw losses `ITP038^2`, `NUM657^4`.

There were no paired losses, no contradictory verdicts and no `BUG` rows.
The noise nets to +4, so the paired-adjusted total is **2,308**. The table
and graphic keep the measured **2,312**.

**Still open.** `SEU546^1`, `SEU525^1`, `SEU545^1` and `SEU550^1` state
related relation properties and still time out. This pass does not apply
to them; their root causes have not been analyzed yet.

### SEV171^5: Leibniz projections and equation witnesses

`SEV171^5` asks for an injective `F : a → (a → a → a) → a` such that every
`F X` is a Church pair `λG. G X Y` for some `Y`. Vampire proves it in
0.049 s. Z3 gave up: its negated goal `∀F. ¬(inj F ∧ ∀X ∃Y. F X = λG. G X Y)`
needs a lambda instance of `F`, and nothing in the problem supplies one.

**Informal proof.**
1. Take `F := λX G. G X X`. Then `F X = λG. G X Y` holds with `Y := X`.
2. For injectivity, suppose `λG. G x x = λG. G y y`.
3. Apply both sides to the first projection `λa b. a`. This gives `x = y`.

**Vampire's derivation.**
- It Skolemizes the negated goal and applies negative extensionality to the
  disequation `(λG. G (sK0 F) X2) ≠ F (sK0 F)`.
- Equality resolution then unifies `F (sK0 F)` with the pair
  higher-order. Imitation binds `F` to `λY0 Y1. Y1 Y0 (X0 Y0 Y1)`.
- Injectivity closes once the projection `λY2 Y3. Y2` is substituted for
  the free function variable.

The two key steps are imitation, which reads `F` off the equation, and
projection, which observes a pair through a selector.

**Why Z3 failed.** The projection pass already offered identity, empty-set,
pair, fact and match witnesses. None of them applies to a binder that only
occurs in an equation `F X = t`. Even with the right `F`, Z3 could not
prove `(∀G : a→a. G x = G y) → x = y`, a Leibniz equality at a non-Boolean
sort. The identity witness required an equation between a variable and
`G t`, and the `leibniz_simplifier` handles only predicate variables.

**Change.** Two new witnesses extend `tptp_projection_cfg`. Both are tried
only after all existing witnesses, so problems that already received a
witness are unaffected.
- **Leibniz projection.** Applies when a binder `G : A1 → … → An → B` has
  as its *entire* body an equation `G s̄ = G t̄` between full applications.
  If the two sides differ at a position `i` with `Ai = B`, the instance is
  `G := λā. a_i`, which turns the congruence into `s_i = t_i`.
- **Equation witness.** Applies when the body contains an equation
  `F ȳ = t`, where `ȳ` are distinct variables bound inside the body and `t`
  does not mention `F`. The instance is `F := λȳ. t`. Any other local
  variable of `t` is replaced by an argument of the same sort; for the
  goal's existential `Y`, that choice is `Y := X`.

**Second round.** Beta-reducing an instance can create an equation between
lambdas. `th_rewriter` expands it by extensionality, for example to
`∀G. G x x = G y y`. The pass then runs a second witness round with a
fresh rewriter, skipping quantifiers that already have an instance, so the
new universal gets its projection.

Every instance is conjoined with its quantifier (`∀F. Φ ⟹ Φ[w]`), so the
pass is sound for any witness.

**First sweep and the NUN046^1 loss.** The first sweep found a paired loss
on `NUN046^1`: Theorem in 0.024 s before, Timeout after. That version
searched for Leibniz congruences anywhere in the body, so it also fired on
the commutativity law `A0 x y = A0 y x` of a monoid operation. The
projection instance `A0 := λa b. a` is useless there and disturbed the
search. Restricting the projection to binders whose whole body is the
congruence, the shape of Leibniz equality, removed the loss.

**Tests.** `test_tptp_projection_and_equation_witnesses` in
`scripts/tests/test_shell.py` has five cases:
- the unary and binary Leibniz congruences must be Theorems;
- a reduction of `SEV171^5` must be a Theorem;
- a congruence with identical arguments must not be a Theorem;
- a constant-pair variant must not be a Theorem (it fails on two-element
  domains).

The three positive cases fail on the previous binary.

**Sweep.** Commit `94292a986` solved **2,311** against 2,312. Paired
rechecks of all 13 changed verdicts:

| Problem | Before | After | Vampire |
| --- | --- | --- | --- |
| `SEV171^5` | GaveUp 0.038 s | Theorem 0.021 s | 0.049 s |
| `SEV005^5` | Timeout | Theorem 0.093 s | Timeout (4.94 s) |

The other 11 changes are 2.2–3.2 s GRA, ITP and NUM problems that both
binaries solve on recheck:
- raw gains `ITP038^2`, `ITP040^2`, `ITP146^1`, `NUM657^4`;
- raw losses `GRA111^1`, `ITP173^2`, `ITP180^2`, `ITP206^3`, `ITP214^2`,
  `ITP234^1`, `ITP234^3`.

There were no paired losses, no contradictory verdicts and no `BUG` rows.
Adding the two confirmed gains to the previous paired-adjusted total gives
**2,310**. The table and graphic keep the measured **2,311**.

**SEV005^5, an indirect gain.** `SEV005^5` is Dedekind's characterization
of modular lattices: a lattice is modular exactly when it has no pentagon
N5. Its TPTP rating is 0.92, and Vampire does not prove it in 5 s. The
equation witnesses `JOIN := λx y. x` and `MEET := λx y. y` come from the
pentagon's equations. The resulting instance is logically redundant:
refuting the goal still needs the original universal.

Yet the preprocessed problem with the instance is refuted in 20 conflicts,
while the same dump without it times out at 10 s. The extra conjunct
evidently guides instantiation rather than supplying the proof.

Soundness checks:
- Random seeds 1–3 all prove it.
- Negating the right-hand side of the `⟺` gives the correct
  `CounterSatisfiable` (the one-element lattice).
- Z3 does not prove the variant without the absorption laws.

### NUM696^1: trigger-less case splits at equation witnesses

`NUM696^1` is Landau's Satz 25 on the naturals: if `y > x` but not
`y > x + 1`, then `y = x + 1`. Here `a > b` means `∃u. a = b + u`. The
axioms are:
- `m`: `y > x`;
- satz24: every `X` is `1` or `1 + w`;
- satz19a: `>` is compatible with `+`;
- satz6: commutativity of `+`.

Vampire proves it in 0.019 s. Z3 timed out.

**Informal proof.**
1. By `m`, `y = x + u` for some `u`.
2. By satz24, `u = 1` or `u = 1 + w`.
3. If `u = 1`, then `y = x + 1`.
4. Otherwise satz19a gives `u + x > (1 + x)`, i.e.
   `u + x = (1 + x) + w'` for some `w'`.
5. Commutativity turns this into `y = (x + 1) + w'`, so `y > x + 1`. This
   contradicts the hypothesis.

**Vampire's derivation.** Skolemization gives `y = x + sK2` for `m`, and
the satz24 clause has a variable `X` that is compared only by equations.
Vampire then needs about ten constrained-superposition and demodulation
steps. Superposition unifies such a variable with any term, including the
witness `sK2`; E-matching cannot.

**Why Z3 failed.** In satz24 the variable `X` occurs only as an argument
of equations. No term contains it, so pattern inference finds no trigger
and E-matching never instantiates the axiom. The witness `u` is only
created when Z3 Skolemizes `m`. MBQI could find the instance `X := u`, but
it is starved by a matching loop in satz19a, whose pattern `pl ?y ?w`
matches every `+` term (40k instances in 3 s).

Adding the single instance `u = 1 ∨ u = 1 + w` by hand lets plain Z3 refute
the dump immediately.

**Change.** A new TPTP pass, `tptp_untriggered_instance_simplifier`, runs
after all other TPTP passes so that they still see the original formulas.
It applies to problems with at most 32 formulas.
- **Candidates:** top-level universals with at most two variables, all of
  uninterpreted sorts. Each variable must occur only as an argument of
  built-in operators such as equality, and the body must contain no lambda.
- **Witnesses:** top-level existentials whose body is a single positive
  equation, such as `∃u. y = x + u`, over the candidates' sorts. These are
  Skolemized to fresh constants, which preserves satisfiability.
- **Instances:** each candidate is instantiated at those witnesses, with at
  most 32 instances.

**First sweep.** The first version instantiated at every constant of the
sort and Skolemized every top-level existential. It gained `NUM696^1` but
had four paired losses:
- `QUA011^1` and `QUA012^1`: the variable occurred only inside a lambda
  argument of `sup`;
- `DAT312^1`: the negated conjecture was Skolemized and case-split on lists;
- `SEV210^5`: five case splits at plain constants made the search depend on
  the random seed.

Excluding lambda bodies, Skolemizing only equational witnesses, and
instantiating only at those witnesses removed all four losses. `NUM696^1`
now needs one instance.

**Test.** `test_tptp_untriggered_case_split` in `scripts/tests/test_shell.py`
uses a reduction with:
- the witness axiom `∃U. y = x + U`;
- the case split;
- the shift law `A + (1 + W) = (A + 1) + W`.

The goal `y = x + 1` must be a Theorem. The goal `y = 1 + x`, which does not
follow without commutativity, must not be. The positive case fails on the
previous binary.

**Sweep.** Commit `ce0ca4561` solved **2,316** against 2,311. Paired
rechecks of all 9 changed verdicts:

| Problem | Before | After | Vampire |
| --- | --- | --- | --- |
| `NUM696^1` | Timeout | Theorem 0.022 s | 0.019 s |

The other eight changes are 2.1–3.2 s GRA and ITP problems that both
binaries solve on recheck:
- raw gains `ITP140^2`, `ITP180^2`, `ITP206^3`, `ITP214^2`, `ITP234^1`,
  `ITP234^3`;
- raw losses `GRA167^1`, `ITP206^1`.

There were no paired losses, no contradictory verdicts and no `BUG` rows.
Adding the confirmed gain to the previous paired-adjusted total gives
**2,311**. The table and graphic keep the measured **2,316**.

**Not addressed.**
- `SYN386^5` (first-order) needs instances under Skolem functions that
  never occur as ground terms. Z3 times out even on its plain SMT-LIB dump,
  with or without MBQI.
- `ALG283^5` (right division in a group from left axioms) was only
  inspected; it looks like the same kind of problem.

Both fit the AVATAR roadmap below.

### SYO103^5: seed Horn saturation from a negative goal

`SYO103^5` asks whether modus ponens, the Hilbert axiom schemas, and a
counterexample to `p -> p` can all hold. The fresh Vampire run refutes
them in under 0.1 s; the pinned Z3 baseline times out at 5 s.

**Informal proof.** Write `T` for derivability and `->` for the
uninterpreted implication constructor. Let `p` be the purported
counterexample. The K schema gives both `T(p -> ((p -> p) -> p))`
and `T(p -> (p -> p))`. Instantiate the S schema with
`(p, p -> p, p)`. Applying modus ponens with the first K instance
gives `T((p -> (p -> p)) -> (p -> p))`; applying it with the
second gives `T(p -> p)`, contradicting the counterexample. The
axiom involving negation is not needed.

**Vampire's key inference.** It uses constrained superposition to combine
modus ponens and S (lines `f43`–`f45`), then resolves the first premise
against K (`f47`–`f55`). Another modus ponens step leaves a single
premise `T(p -> q)` (`f64`–`f66`), which unifies with a K-derived unit
clause. The resulting universal `T(p -> p)` closes against the
Skolemized negative goal (`f78`–`f93`).

**Change.** Z3's bounded ground Horn pass had no ground positive facts
to start from: K and S are universal units, and the negative goal only
exposes `p` and `p -> p` once its existential counterexample is named.
When the initial ground fact set is empty, the pass now tries
sort-correct instances of universal unit clauses over up to four terms
from a negative goal. The existing matcher joins modus ponens against
those instances. The depth limit includes the seed instances, so it
does not discard the intermediate implication above.

Unit instances are consequences of their universal clauses, a fresh
constant can name an existential counterexample, and each Horn join
preserves consequence. The pass returns a contradiction only if a
negative clause fires, and leaves the assertions unchanged otherwise.
It retains the existing fact, round and step bounds and is disabled
when proof production is enabled.

**Test.** `test_tptp_horn_saturation_seeds_from_goal` exercises the
K/S proof without a ground positive premise and checks that dropping
K does not produce a theorem.

**Sweep.** Commit `2b18b0325` solved **2,316 of 4,495**, unchanged
from the previous raw sweep. All six changed verdicts were rechecked
with both binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SYO103^5` | Timeout | Theorem 0.027 s | Theorem 0.022 s |

Both binaries solved the other five cases on recheck: the raw gains
`GRA111^1` and `GRA167^1`, and the raw losses `ITP038^2`, `ITP140^2`,
and `ITP206^3`. There were no paired losses, contradictory verdicts, or
new errors. The adjusted total is **2,312**, one above the previous
adjusted total; the table and graphic show the measured **2,316**.

### SEU940^5: guard comprehension witnesses

`SEU940^5` states that for every predicate `P` there is a set `M` of
functions that contains the identity, is closed under composition, and
whose members preserve `P`:

```
∀P. ∃M. M id ∧ ∀G H. M G ∧ M H → M (G ∘ H) ∧ ∀Y. P Y → P (G Y)
```

The pinned Vampire run proves it in 0.040 s; the previous Z3 binary timed
out at 5 s.

**Informal proof.** Let `M := λG. ∀Y. P Y → P (G Y)`, the set of
`P`-preserving functions.
1. The identity preserves `P`, so `M id`.
2. If `G` and `H` preserve `P` and `P Y`, then `P (H Y)` and so
   `P (G (H Y))`. Hence `G ∘ H` preserves `P`.
3. `G` preserves `P` by assumption.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SEU940-vampire.txt`) eliminates the Leibniz-style
occurrences of the identity (`f14`, `f25`). It then applies
*primitive instantiation* three times, substituting formula-valued
lambdas such as `λY0. ¬X3 Y0` for the set variable (`f152`), and closes
the cases with AVATAR splitting (`f108`, `f252`, `f384`). The witness is
found by guessing set comprehensions that the body forces.

**Why Z3 failed.** In the negated goal, `M` is a universal set variable
that only occurs as a guard `M G` and in `M id` and `M (G ∘ H)`. None of
the existing projection-pass witnesses (identity, empty family, pair,
fact, match, Leibniz projection, equation) applies, and E-matching cannot
produce a lambda.

**Change.** A new witness in `tptp_projection_cfg`, tried after all
existing ones, for binders `M : T → Bool`:
- Search the body for a universal `∀ḡ. B` and read `B` as a clause.
  Negative literals `M g`, with `g` among the quantifier's own variables,
  are guards.
- Each conjunct `ψ` of a positive literal that mentions exactly one
  guarded `g`, does not mention `M`, and has no other variable bound
  below `M` is a requirement on the members of `M`.
- The witness is `M := λx. ⋀ ψ[g := x]`. Variables bound above the
  universal, such as `P`, are shifted to the binder's scope.

As with the other witnesses, the instance is conjoined with the original
quantifier, so it is sound for any `ψ`.

**Test.** `test_tptp_guard_comprehension_witness` requires `Theorem` for
the closure goal. It also checks that a variant in which `M` must contain
a constant function, which need not preserve `P`, is not proved. The
positive case fails on the previous binary.

**Sweep.** Commit `3474412af` solved **2,311** against 2,316. All 13
changed verdicts were rechecked with both binaries at the same 5-second
limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEU940^5` | Timeout | Theorem 0.026 s | Theorem 0.040 s |

Both binaries solved the other 12 cases on recheck, in 1.9–3.0 s:
- raw gains `ITP038^2`, `ITP206^1`, `ITP206^3`;
- raw losses `GRA082^1`, `GRA111^1`, `GRA136^1`, `GRA138^1`, `GRA167^1`,
  `GRA173^1`, `ITP146^1`, `ITP171^2`, `ITP234^3`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,313**, one above the previous adjusted total; the
table and graphic show the measured **2,311**.

### NUM824^5: joint match witnesses

`NUM824^5` gives a mutual induction principle for even and odd numbers,

```
∀p q. p 0 ∧ (∀u. p u → q (S u)) ∧ (∀v. q v → p (S v))
      → (∀x. EVEN x → p x) ∧ (∀x. ODD x → q x)
```

together with `N 0` and `∀n. N n → N (S n)`, and asks for
`∀m. EVEN m ∨ ODD m → N m`. The pinned Vampire run proves it in 0.046 s;
the previous Z3 binary timed out at 5 s.

**Informal proof.** Take `p := N` and `q := N`. The premises become
`N 0` and two copies of `N u → N (S u)`, which hold. So every even and
every odd number is in `N`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/NUM824-vampire.txt`) uses no primitive instantiation:
17 constrained superposition steps with AVATAR splitting. Superposition
unifies the flex literals `p u` and `q (S u)` of the clausified induction
axiom with the rigid literals `N n` and `N (S n)`, which binds both
predicate variables to `N` in one step.

**Why Z3 failed.** The match witness of the projection pass treats one
binder at a time. Matching `∀u. p u → q (S u)` against
`∀n. N n → N (S n)` for `p` alone left `q` free, so verification
rejected it. For `q` alone, the occurrence `q (S u)` is not a
higher-order pattern, so abstraction failed. The pass then fell back to
the guard witness `p := λx. q (S x)`, which uses the binder's only
instance and does not help.

**Change.** Two additions to `tptp_projection_cfg`:
- **Joint match.** For a quantifier with two or more binders, a quantified
  subformula is matched against each closed hypothesis with every
  function-typed binder as a pattern variable. Each binder is matched in
  turn while applications of the others are wildcards. If at least two
  binders get witnesses, the simultaneous instance is beta-reduced and
  must equal the hypothesis. The joint instance is tried before the
  single-binder witnesses.
- **Rigid-head match.** When abstraction fails for an occurrence `F s̄`
  matched against `c t̄`, where `c` is a closed head of `F`'s sort and the
  arguments match pairwise, the witness is `F := c`. This is the
  first-order part of higher-order unification that Vampire uses here.

The instance is conjoined with the original quantifier, so the change is
sound for any witness.

**Test.** `test_tptp_joint_match_witness` uses a reduced version of the
problem with the closure axiom of `N`, and requires `Theorem`. Without
the closure axiom the goal does not follow and must not be proved. The
first case fails on the previous binary. The existing witness tests still
pass.

**Sweep.** Commit `f75823f0c` solved **2,318** against 2,311. All 11
changed verdicts were rechecked with both binaries at the same 5-second
limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `NUM824^5` | Timeout | Theorem 0.022 s | Theorem 0.046 s |

Both binaries solved the other 10 cases on recheck, in 1.9–3.4 s:
- raw gains `COM205^1`, `GRA082^1`, `GRA111^1`, `GRA136^1`, `GRA138^1`,
  `GRA166^1`, `ITP071^2`, `ITP171^2`;
- raw losses `ITP234^1`, `SEU757^1`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,314**, one above the previous adjusted total; the
table and graphic show the measured **2,318**.

### SEU875^5: singleton witnesses

`SEU875^5` is a domain lemma about finite sets. For a set `Xx` in a family
`A` with `t ∈ Xx`, it asks for a set `Xe` such that:
- `Xe` is finite, i.e. it lies in every family `X` that contains `∅`
  and is closed under adding an element of `Xe`;
- `Xe ⊆ Xx`;
- every `Xy ∈ A` with `Xe ⊆ Xy` contains `t`.

The pinned Vampire run proves it in 0.025 s; the previous Z3 binary timed
out at 5 s.

**Informal proof.** Take `Xe := {t}`.
1. From `X ∅`, adding `t` gives `X (∅ ∪ {t}) = X {t}`.
2. `{t} ⊆ Xx` because `t ∈ Xx`.
3. Any superset of `{t}` contains `t`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SEU875-vampire.txt`) uses *Leibniz equality
elimination* (`f169`). This replaces the set variable by the singleton
`(= @ X0)`, i.e. `λz. X0 = z`. *Imitation* (`f425`) then binds `X0` to
`t`. The witness is the singleton of a constant.

**Why Z3 failed.** The projection pass gave `Xe` the guard witness
`Xe := Xx`, read off `Xe ⊆ Xx`. Nothing shows that `Xx` is finite, so
that instance does not help, and no other witness offered `{t}`.

**Change.** A singleton witness in `tptp_projection_cfg`, tried before
the guard witness. It applies to a set binder `S : A → Bool`, where `A`
is not a function sort, that is applied in its body only to bound
variables. Such a set is observed only through membership guards
`∀x. S x → …`. The witness is `S := λz. z = c`, for the first
uninterpreted constant `c : A` in the body.

The restriction comes from the first sweep. With singletons for every set
binder, commit `7d4812c5d` lost four problems in paired rechecks:
`NUM817^5`, `PUZ105^5`, `QUA011^1` and `QUA012^1`. There the instance
went to induction predicates applied to terms (`P c0`, `P (s x)`).
A singleton instance of an induction axiom only adds noise. The first
check was also sort-based and was blocked by `Xx t` on the other set
binder. The final check follows the specific binder's de Bruijn index
through nested binders.

The instance is conjoined with the original quantifier, so the change is
sound for any constant.

**Test.** `test_tptp_singleton_witness` uses the problem's statement and
requires `Theorem`. It also checks that without `Xx t`, the goal is not
proved. The first case fails on the previous binary.

**Sweep.** Commit `1807fcda6` solved **2,323** against 2,318. All 13
changed verdicts were rechecked with both binaries at the same 5-second
limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEU875^5` | Timeout | Theorem 0.026 s | Theorem 0.025 s |

Both binaries solved the other 12 cases on recheck, in 2.0–3.5 s:
- raw gains `GRA167^1`, `GRA173^1`, `ITP140^2`, `ITP141^2`, `ITP234^1`,
  `ITP234^3`, `SEU735^1`, `SEU757^1`;
- raw losses `COM205^1`, `GRA166^1`, `ITP071^2`, `NUM657^4`.

There were no paired losses, contradictory verdicts, or new errors. The
four losses of the first sweep are solved again. The adjusted total is
**2,315**, one above the previous adjusted total; the table and graphic
show the measured **2,323**.

### PUZ094^5: uncurrying first-order problems

`PUZ094^5` (and its twin `PUZ031^5`) is Schubert's steamroller in THF.
- Wolves, foxes, birds, caterpillars and snails are animals, and there
  are some of each. Grain exists and is a plant.
- Every animal either eats all plants, or eats every smaller animal that
  eats some plant.
- Caterpillars and snails are smaller than birds, birds are smaller than
  foxes, and foxes are smaller than wolves.
- Wolves eat neither foxes nor grain. Birds eat caterpillars but not
  snails. Caterpillars and snails eat some plant.

The conjecture is that some animal eats an animal that eats grain.

The pinned Vampire run proves it in 0.021 s; the previous Z3 binary timed
out at 5 s. Everything in the problem is first-order: every predicate and
function symbol is a constant of function sort that only occurs fully
applied, and no variable ranges over functions.

**Informal proof.**
1. A snail `s` eats some plant and is smaller than a bird `b`, and `b`
   does not eat snails. So `b` eats all plants, in particular grain.
2. `b` is smaller than a fox `f` and eats a plant. So `f` eats all plants,
   or eats `b`.
3. If `f` eats `b`, then fox `f` eats bird `b`, which eats grain: done.
4. Otherwise `f` eats all plants, including grain. `f` is smaller than a
   wolf `w` and eats a plant, and wolves do not eat foxes. So `w` eats all
   plants, including grain. That contradicts the fact that wolves do not
   eat grain.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/PUZ094-vampire.txt`) treats the problem as first-order
clauses. It uses 27 constrained superposition steps, 4 AVATAR splits
(the case split of steps 3–4) and SAT conversion of the component
clauses, all in 0.034 s.

**Why Z3 failed.** The frontend encodes `eats : $i > $i > $o` as a
constant of sort `(Array $i (Array $i Bool))`, and `eats @ A @ P` as
`(select (select eats A) P)`. E-matching then works on nested array
selects:
- inferred patterns are partial applications such as `(select eats A)`
  combined into multi-patterns;
- every `select` term enters the array theory.

The search times out under every option tried. A hand-uncurried dump,
with `eats` as a binary uninterpreted function, is `unsat` in 0.05 s.

**Change.** A new pass, `tptp_uncurry_simplifier`, runs after Horn
saturation. Each uninterpreted constant `c : A1 → … → An → B` that occurs
only as the head of full curried applications is replaced by a fresh
first-order function `f_c(a1, …, an)`. The model trail maps `c` back to
`λx1 … λxn. f_c(x1, …, xn)`. This renaming is equisatisfiable, so both
`Theorem` and `CounterSatisfiable` answers stay sound. A test checks a
`CounterSatisfiable` answer with the model conversion.

The first full sweep applied the pass to every such constant. It
gained 348 problems and lost 180, and the losses showed where the array
encoding matters:

| Case | Example | Reason | Guard |
| --- | --- | --- | --- |
| Function-sort variable | `CSR123^1`: `?[P:i>i>o]` | `P := likes` needs `likes` as a term | no bound variable of function sort |
| Polymorphic instance | `ANA068^1`: `FINITE<real>` | axioms instantiated later in the core refer to the curried instance | skip polymorphic instances |
| Higher-order argument | `SYO531^1`: `eps @ (^[X]: …)` | array-based instantiation of the choice operator | first-order arguments only |
| Mixed with curried constants | `NUM686^1`: `pl` with partially applied `diffprop` | triggers move to the uninterpreted `pl` and miss the instance | all constants qualify, or none |

The final pass applies only when the whole problem is first-order in this
sense, which removes all paired losses. A bridge axiom
`∀xs. c xs = f_c(xs)` for polymorphic instances did not recover their
gains. `tptp.uncurry=false` disables the pass.

**Tests.** `test_tptp_uncurry_first_order_constants` checks four things:
- a steamroller encoding (Pelletier 47) must be `Theorem`; it times out
  on the previous binary;
- without the eating rule, the steamroller is not proved and gives
  `CounterSatisfiable`;
- a goal `?[P:i>i>o]` with witness `likes` must be `Theorem`; this fails
  on the first, unguarded build `d0adf5cc5`;
- a `NUM686`-like problem that mixes a first-order sum with a partially
  applied relation must be `Theorem`; this fails on the second build
  `48952aa81`.

`test_tptp_curried_patterns` and `test_tptp_bounded_equational_overlaps`
check that disabling their features loses the goal. Uncurrying now proves
those goals anyway, so their ablation runs also pass `tptp.uncurry=false`.

**Sweep.** Commit `ffd6513f2` solved **2,355** against 2,323. All 38
changed verdicts were rechecked with both binaries at the same 5-second
limit. The 29 confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `PUZ031^5` | Timeout | Theorem 0.036 s | Theorem 0.023 s |
| `PUZ094^5` | Timeout | Theorem 0.036 s | Theorem 0.021 s |
| `SEU805^2` | Timeout | Theorem 0.13 s | Theorem 0.021 s |
| `SEU807^2` | Timeout | Theorem 0.09 s | Theorem 0.759 s |
| `GEG002^1` | Timeout | Theorem 1.0 s | Theorem 2.908 s |
| 24 GRA problems | Timeout | Unsatisfiable 0.2–2.8 s | Timeout |

The 24 GRA problems are graph-theory problems that Vampire does not
solve within 5 s: `GRA127`–`GRA135^1`, `GRA137^1`, `GRA139`–`GRA142^1`,
`GRA144^1`, `GRA145^1`, `GRA149^1`, `GRA150^1`, `GRA153`–`GRA156^1`,
`GRA168^1` and `GRA174^1`.

Both binaries solved the other nine changed problems on recheck:
- raw gains `GRA146^1`, `GRA166^1`, `GRA170^1`, `GRA171^1` (now under
  1.1 s instead of 3.3–4.7 s), `NUM657^4` and `SYO038^1.003.003`
  (0.045 s instead of 3.7 s);
- raw losses `ITP141^2`, `ITP234^1` and `NUM658^4`, all at 2.3–3.2 s.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,344**, 29 above the previous adjusted total; the
table and graphic show the measured **2,355**.

**Further gains.** The first sweep shows more potential:
- 43 gains in problems with function-sort variables, against 8 losses;
- 266 gains in TH1 problems (`GEO`, `RAL`, `LIN`, `NUN`, `ANA`, …).
  Renaming polymorphic instances cuts them off from the polymorphic
  axioms. That works as a sound but incomplete relevance filter: a
  refutation of the weakened problem refutes the original.

Both need a selection criterion (or a portfolio slice) that keeps the
complete encoding where it is needed.

### ALG282^5: narrowing witnesses for equational goals

**Problem.** A group is given only by left axioms: associativity, a left
unit `e·x = x` and a left inverse `J(x)·x = e`. The goal is
`∀X Y ∃W. W·X = Y`, which says every equation `W·a = b` has a solution.
Vampire proves it in 0.022 s; Z3 timed out.

**Informal proof.** Take `W := b·J(a)`. Then
`(b·J(a))·a = b·(J(a)·a) = b·e = b`. The last step needs a right unit,
which follows from the left axioms:
1. Associativity and the left inverse give `J(x)·(x·y) = y`.
2. With `x := J(x)` this gives `J(J(x))·(J(x)·y) = y`. Put `y := x`:
   the left inverse turns it into `J(J(x))·e = x`.
3. Step 1 with `x := J(x)` and `y := x·y` gives `J(J(x))·y = x·y`.
   With `y := e` and step 2, `x·e = x`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/ALG282-vampire.txt`) first derives `J(x)·(x·y) = y`,
`J(J(x))·y = x·y` and `x·e = x` by superposition between the axioms. It
then superposes into the negated goal `W·a ≠ b`:
- associativity, which instantiates `W := W1·W2`;
- the inverse, which instantiates `W2 := J(a)`;
- the right unit, which leaves `W1·e ≠ b`, so `W1 := b`.

These steps are narrowing: they instantiate the goal's variable while
rewriting, so the witness `b·J(a)` is built step by step.

**Why Z3 failed.** E-matching and MBQI never build the term `b·J(a)`. It
is not a ground term of the problem, and no trigger instantiates the
goal with a product. Z3 timed out even with `x·e = x` and
`J(x)·(x·y) = y` added as axioms. The existing bounded overlap pass
derived junk such as `x = e·(e·x)` and hit its limit of 48 equations
before reaching the right unit.

**Change.**
1. A new pass, `tptp_narrowing_simplifier`, runs after the equational
   pass (`tptp.narrowing=false` disables it):
   - it rewrites a goal `∃ws. s = t` in a negative position, or
     `∀ws. s ≠ t` in a positive one;
   - it narrows `s = t` with the problem's universal and ground
     equations, in both orientations, until the two sides unify;
   - it uses iterative deepening to depth 4, with bounds on nodes, term
     size and problem size;
   - the outer variables of the goal stay rigid.

   A ground witness `u` adds the instance as a disjunct `s[u] = t ∨ ∃ws.
   s = t` (or a conjunct in the positive case). This is an equivalence, so
   it is sound for every answer.
2. The equational overlap pass now demodulates derived equations with
   shrinking rules. For example, it turns `x = e·(e·x)` into a tautology.
   It also accepts a shrinking result whose larger side is no bigger than
   the premises'. It now derives `x·e = x`, `J(J(x)) = x` and
   `x·J(x) = e`.
3. A fix in `substitution`. When unification fails the occurs check,
   `acyclic()` returned early and left entries on its work stack, and
   `reset()` did not clear the stack. The next `apply()` then visited
   stale and possibly freed expressions. The first sweep hit this as an
   assertion failure on `NUM925^1`, which was proved in 0.03 s before.
   `acyclic()` and `reset()` now clear the stack.

**Tests.**
- `test_tptp_narrowing_witness` proves the group problem. Without the
  inverse axiom it is not proved. It fails on the previous binary.
- The ablation run of `test_tptp_bounded_equational_overlaps` now
  expects `Theorem`, because demodulation alone proves that goal.
- `tst_substitution` covers the stack fix. It makes the occurs check
  fail, frees the cyclic term, then applies a substitution. Without the
  fix it fails with the same assertion as `NUM925^1`.

**Sweep.** Commit `7b2533c8f` solved **2,350** against 2,355 for the
previous binary. All 11 changed verdicts were rechecked with both
binaries at the same 5-second limit. The three confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `ALG282^5` | Timeout | Theorem 0.06 s | Theorem 0.022 s |
| `ALG283^5` | Timeout | Theorem 0.055 s | Theorem 0.021 s |
| `ALG285^5` | Timeout | Theorem 0.055 s | Theorem 0.025 s |

Both binaries proved all eight raw losses on recheck: `ITP040^2`,
`ITP140^2`, `ITP180^2`, `ITP206^3`, `ITP234^3`, `NUM417^1`, `NUM657^4`
and `SEU735^1`, all at 2.3–3.2 s. The drop in the measured total is
noise near the time limit. There were no paired losses, contradictory
verdicts, or new errors. The adjusted total is **2,347**, 3 above the
previous adjusted total; the table and graphic show the measured
**2,350**.

**Open.** `ALG271`–`ALG274^5`, `ALG278^5` and `ALG294^5` in the same
family are still unsolved. Their goals are conjunctions of equations,
or their hypotheses sit inside higher-order definitions that the
narrowing pass does not unfold.

### SEV028^5: triggers for Skolem set witnesses

**Problem.** Suppose every element `x` lies in a unique nonempty
`Q`-class `P`, that is, a set with `P x` such that
`∀u. P u → ∀y. (P y ⇔ Q u y)`. Show that `Q` is reflexive, symmetric
and transitive. Vampire proves it in 0.24 s; Z3 crashed with a
segmentation fault after 0.2 s.

**Informal proof.** Let `P` be the class of `x`.
1. Reflexive: `P x`, so `P x ⇔ Q x x`, which gives `Q x x`.
2. Symmetric: from `Q x y` and `P x` we get `P y`. Then `P y` gives
   `P x ⇔ Q y x`, so `Q y x`.
3. Transitive: from `Q x y` we get `P y`, and `P y` with `Q y z` gives
   `P z`. Then `P x` gives `P z ⇔ Q x z`, so `Q x z`.

Uniqueness of the class is not needed.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SEV028-vampire.txt`) Skolemizes the class as a binary
predicate `sK9 x`. It gets the clauses `sK9 x x` and
`¬sK9 x u ∨ (sK9 x y ⇔ Q u y)`, and splits the three goals with AVATAR.
Each case is then a few first-order resolution steps.

**Why Z3 failed.** There were two problems:
1. **Crash.** The projection pass matches goal subformulas against
   hypotheses. Its matcher compared arguments of two applications with
   the same declaration, but `and` and `or` take any number of
   arguments. Matching a 3-way conjunction against a 4-way one read past
   the argument array. The demodulation matcher added for ALG282^5 had
   the same flaw for `+`.
2. **Starving trigger.** With the crash fixed, Z3 timed out. The frontend
   lets pattern inference use Skolem functions (`pi.avoid_skolems=false`).
   The hypothesis `∀x. ∃P. …` becomes `∀x. (∀u y. …) ∧ P!0(x) x`, and its
   only triggers are the Skolem terms `P!0(x)` and `Z!0(x)`. Such terms
   only arise from instances of this same quantifier, so it never fires.
   MBQI does not recover it either, because of the nested quantifier.
   With `pi.avoid_skolems=true`, the dumped SMT-LIB problem is `unsat`
   immediately.

   Pattern inference already pulled the nested quantifiers when all
   triggers were Skolem witnesses, and switched to single Skolem-free
   terms. Here the outer `x` occurs only under `P!0`, so no single term
   covers all variables, and it kept the starving triggers.

**Change.**
- Both TPTP matchers require equal argument counts.
- In `pattern_inference`, when the escape finds no single Skolem-free
  trigger and some trigger is a Skolem set witness (an array with Boolean
  range), the pulled quantifier now gets the patterns `avoid_skolems`
  would give it: Skolem-free multi-patterns, or none, which leaves it to
  MBQI.

The rule had to be this narrow. A first version applied to every Skolem
witness and lost 83 problems, mostly `SEU5xx`–`SEU7xx^1`. Those use
first-order and relation-valued witnesses, such as the closure relation
`S!11(x)` in `SEU490^1`, and siblings of the quantifier do produce those
terms. Restricting the rule to array witnesses still lost `SEU490^1`;
restricting it to set witnesses removed all losses.

**Tests.** `test_tptp_skolem_witness_patterns` states the problem in its
own words and must give `Theorem`. Without the conjunct `P x` it must
not be proved, since an empty class allows any `Q`. The previous binary
crashes on both variants (exit -11).

**Sweep.** Commit `be783cb9b` solved **2,356** against 2,350 for the
previous binary. All 16 changed verdicts were rechecked with both
binaries at the same 5-second limit. The three confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV028^5` | Crash (exit -11) | Theorem 0.03 s | Theorem 0.237 s |
| `SEV010^5` | Timeout | Theorem 0.036 s | Theorem 1.611 s |
| `SEV032^5` | Timeout | Theorem 0.67 s | Timeout |

`SEV010^5` is the converse: the classes of an equivalence relation form
such a partition. Vampire does not solve `SEV032^5` within 5 s.

Both binaries solved the other 13 changed problems on recheck:
- raw gains `GRA147^1`, `ITP040^2`, `ITP141^2`, `ITP146^1`, `NUM417^1`,
  `NUM657^4`, `NUM658^4` and `SEU735^1`;
- raw losses `ITP193^2`, `ITP202^2`, `ITP205^2`, `ITP227^3` and
  `NUM659^4`, all at 1.2–2.6 s.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,350**, 3 above the previous adjusted total; the
table and graphic show the measured **2,356**.

### SEV429^1: left inverses of injective functions

**Problem.** If `f : $i → $i` is injective, it has a left inverse: some
`G` with `G (f x) = x` for all `x`. Vampire proves it in 0.17 s; Z3
timed out. `SEV431^1` is the same statement with two types, and
`SEU953^5` states it with lambdas inside the conjecture.

**Informal proof.** Define `G y` as the `x` with `f x = y` when there is
one, and anything otherwise. Injectivity makes `x` unique, so
`G (f x) = x`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SEV429-vampire.txt`) applies Vampire's `injectivity`
rule. The clause `f x ≠ f y ∨ x = y` yields a fresh function `inv_f`
with `inv_f (f x) = x`. One superposition into the negated goal
`G (f (sK0 G)) ≠ sK0 G` with `G := inv_f` gives `sK0 inv_f ≠ sK0 inv_f`,
which closes the proof.

**Why Z3 failed.** Z3 had no symbol to use for `G`. Even with the inverse
given as an axiom `g (f x) = x`, it timed out. The projection pass has a
witness verified against hypotheses, and it would find `G := g`. However,
`mk_witness` returns only its first candidate, and because `G` has equal
domain and range, the identity guess `λy. y` came first.

**Change.**
1. A new pass, `tptp_injectivity_simplifier`, runs before the projection
   pass (`tptp.injectivity=false` disables it). For a top-level axiom or
   hypothesis `∀x y. ¬(f x = f y) ∨ x = y` it adds a fresh, hidden array
   constant `inv` with `∀x. inv (f x) = x`. Here `f` is a closed array or
   a unary uninterpreted function. Sorts are nonempty, so the extension
   is conservative.
2. `mk_witness` tries the hypothesis-verified match witness before the
   identity and the other guesses.

**Tests.** `test_tptp_injective_inverse` checks four cases:
- with the injectivity axiom the goal is `Theorem`;
- without it, the goal is not proved;
- with `tptp.injectivity=false` it is not proved;
- with an explicit inverse axiom and `tptp.injectivity=false` it is
  `Theorem`, which checks the witness order.

The previous binary fails the first and fourth cases (and does not know
the new parameter).

**Sweep.** Commit `cbd534832` solved **2,355** against 2,356 for the
previous binary. All 21 changed verdicts were rechecked with both
binaries at the same 5-second limit. The four confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV429^1` | Timeout | Theorem 0.021 s | Theorem 0.169 s |
| `SEV431^1` | Timeout | Theorem 0.025 s | Theorem 0.138 s |
| `SEU953^5` | Timeout | Theorem 0.021 s | Theorem 0.131 s |
| `GRA148^1` | Timeout | Unsatisfiable 1.5 s | Timeout |

Both binaries solved the other 17 changed problems on recheck, at
1.0–4.9 s. There were no paired losses, contradictory verdicts, or new
errors. The adjusted total is **2,354**, 4 above the previous adjusted
total; the table and graphic show the measured **2,355**.

**Slowdowns.** The pass also fires on graph problems with an injective
successor `s`: the predecessor axiom `inv (s x) = x` adds E-matching
work. Repeated runs show this is deterministic:
- `GRA148^1` speeds up from 5.1 s to 1.06 s;
- `GRA155^1` slows from 0.97 s to 3.95 s;
- `GRA146^1` slows from 0.87 s to 2.2 s.

`GRA155^1` and `GRA146^1` still solve within the limit, but `GRA155^1` is
now close to it, so it may show up as noise in later sweeps.

**Open.** `SEU950^5` and `SEU951^5` ask for a surjection
`∃G. ∀Y. ∃X. G X = Y` from an injective `h`. They need `G := inv_h`
together with `X := h Y`, which the projection pass does not combine yet.

### SYO883^1: unification witnesses by projection and imitation

**Problem.** The axiom is
`∀F. F a b c c c c c c c ≠ f b a c c c c ∨ F c a c c c c c c c ≠ f a c c c c c`,
where `F` takes 9 arguments and `f` takes 6. It is refuted by a single
`F` that satisfies both equations. Vampire refutes it in 0.057 s; Z3
timed out. `SYO884^1` is the same with 12 arguments. The five
`SYO885^1` problems ask the dual question: `∃F. ⋀ᵢ F s̄ᵢ = tᵢ`, with up
to 330 equations over 10 constants.

**Informal proof.** Take `F := λx1 … x9. f x2 x1 x3 x4 x5 x6`. Then
`F a b c … = f b a c c c c` and `F c a c … = f a c c c c c`, which
contradicts the axiom.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SYO883-vampire.txt`) splits the two disequations with
AVATAR. It then solves each by higher-order unification, whose steps
include imitation of `f` and projection bindings such as
`λY0 … Y8. Y0`. Equality resolution and beta-eta normalization close
both branches.

**Why Z3 failed.** E-matching cannot instantiate a function variable with
a term that does not exist yet, and MBQI does not search for lambda
terms. None of the existing witness passes covered equations
`F s̄ = t` where the arguments `s̄` are constants rather than bound
variables.

**Change.** A new pass, `tptp_unification_witness_simplifier`, runs after
narrowing (`tptp.unification_witnesses=false` disables it). It handles a
goal `∃F. ⋀ᵢ F s̄ᵢ = tᵢ` in a negative position, or an axiom
`∀F. ⋁ᵢ F s̄ᵢ ≠ tᵢ` in a positive one, where all `s̄ᵢ` and `tᵢ` are
closed. It builds `λx̄. b` position by position:
- **projection** `b := x_j` when `s_ij = tᵢ` for all `i`;
- **imitation** `b := g(b1, …, bk)` when every `tᵢ` is an application of
  the same `g`, solving each argument position in turn.

The beta-reduced instance is added as an equivalent disjunct (or
conjunct), so the rewrite is sound whatever the answer.

**Tests.** `test_tptp_unification_witnesses` checks four cases:
- the goal form with `F := λx y z. f y x z` is `Theorem`;
- the axiom form is `Unsatisfiable`;
- a variant that needs `f a a a = f b a a` is not proved;
- with `tptp.unification_witnesses=false` the goal is not proved.

The previous binary times out on the first two.

**Sweep.** Commit `505aa9ddd` solved **2,372** against 2,355 for the
previous binary. All 19 changed verdicts were rechecked with both
binaries at the same 5-second limit. The six confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SYO883^1` | Timeout | Unsatisfiable 0.020 s | Unsatisfiable 0.057 s |
| `SYO884^1` | Timeout | Unsatisfiable 0.024 s | Unsatisfiable 0.050 s |
| `SYO885^1.010.010` | Timeout | Theorem 0.022 s | Theorem 0.157 s |
| `SYO885^1.010.030` | Timeout | Theorem 0.026 s | Theorem 3.737 s |
| `SYO885^1.055.005` | Timeout | Theorem 0.017 s | Theorem 0.037 s |
| `SYO885^1.330.100` | Timeout | Theorem 0.032 s | Theorem 0.086 s |

Both binaries solved the other 13 changed problems on recheck, at
0.8–5.0 s. There were no paired losses, contradictory verdicts, or new
errors. The adjusted total is **2,360**, 6 above the previous adjusted
total; the table and graphic show the measured **2,372**.

**Perturbation.** The pass never fires on the `GRA` problems, but their
timings flip back to how they were before the injectivity pass.
Repeated runs are stable, and `tptp.unification_witnesses=false`
restores the previous timings:
- `GRA148^1` goes from 1.05 s to 4.5 s;
- `GRA155^1` goes from 4.0 s to 2.0 s.

The likely cause is that the pass keeps the goal-shaped quantifiers it has
visited alive, which shifts AST ids and therefore hash order in the
search. Both problems still solve, but `GRA148^1` is now near the limit.

**Open.** `SYO882^1` needs a Boolean projection: `Y b = g $false` and
`Y a = g $true` with `a ≠ b` give `Y := λz. g (z = a)`. The synthesis
does not build equality tests yet.

### SYO535^1: lifting lambdas with existential bodies

**Problem.** `SYO535^1` defines two dependent choices from choice
operators `eps : ($i>$o)>$i` and `epsii : (($i>$i)>$o)>$i>$i`:
`epsa R := eps (λX. ∃Y. R X Y)` and
`epsb R := epsii (λY. R (epsa R) Y)`. It asks to show
`(∃X Y. R X Y) ⇒ R (epsa R) (epsb R)`. Vampire proves it in 0.148 s;
Z3 timed out. `SYO536^1` and `SYO537^1` permute the argument sorts, and
`SYO534^1` is the one-level version.

**Informal proof.** Fix `R` with `R x₀ y₀`, and write
`S := λX. ∃Y. R X Y` and `e := eps S`.
1. `S x₀` holds (witness `y₀`), so choice for `eps` gives `S e`, that is,
   `∃Y. R e Y`.
2. Choice for `epsii` on `R e` then gives `R e (epsii (R e))`, which is
   the goal `R (epsa R) (epsb R)`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/SYO535-vampire.txt`) unfolds the two definitions,
beta-eta normalizes `epsb` to `λR. epsii (R (epsa R))`, and clausifies
the choice axioms to `P (eps P) ∨ ¬P X`. Superposition then instantiates
`P` with the set `λX. ∃Y. R X Y`. Vampire's clausifier names
the quantified body, so the existential becomes an ordinary Skolem term.

**Why Z3 failed.** Z3 has the right ground triggers: `eps S` and
`epsii (R (eps S))` occur in the negated goal. However, the instance of
the choice axiom for `P := S` beta-reduces `S (eps S)` during search to
the quantified atom `∃Y. R e Y`. The SMT core treats quantifiers created
during search as atoms: it neither Skolemizes a true existential nor
relates `∃Y. R e Y` to the universal `∀Y. ¬R e Y` from the second
choice instance. Replacing `S` by an opaque constant in the dumped
problem makes Z3 prove it at once.

**Change.** A new last preprocessing pass,
`tptp_lambda_lifting_simplifier` (`tptp.lift_lambdas=false` disables
it), lifts such lambdas. It replaces `λx̄. body` by `f(ȳ)` for a fresh
`f` over the lambda's free variables `ȳ`, and adds the definition of `f`
as two quantifiers:
- `∀ȳ x̄. f(ȳ)[x̄] ⇒ body`, triggered on `f(ȳ)[x̄]`;
- `∀ȳ x̄. body ⇒ f(ȳ)[x̄]`.

Preprocessing Skolemizes and clausifies both like any other axiom. A
single equivalence instead loses its trigger in NNF and does not work.
Arrays are extensional, so `f(ȳ) = λx̄. body` follows and the
replacement is an equivalence. The first version lifted every Boolean
lambda with a quantified body: it gained 36 problems but lost 7 on
paired recheck, and so was not published. The losses fixed these
restrictions:

| Restriction | Problems that motivated it |
| --- | --- |
| The body has an outer existential in effect (`∃` positive or `∀` negative). A true universal atom is instantiated by the SMT core; lifting it only adds instances. | `ITP219^1`, `ITP219^3`, `NUM635^4`, `SYO879^1` |
| Some quantifier in the body uses the lambda's own variables. Otherwise the quantifiers are fixed truth values. | `SYO556^1` |
| No free variable is a universal of higher-order sort. An instance with a set, such as the empty set, simplifies the lambda but not `f(ȳ)`. | `QUA011^1`, `QUA012^1` |
| A top-level definition `c = λx̄. body` over sets is kept, as is any lambda equated to such a `c` (bodies are still lifted). Model construction needs the lambda, as does extensionality in `c ≠ λx̄. body₂`. | `SEV304^5` (CounterSatisfiable), `SEV293^5`, `SEV300^5` |

Two implementation details also mattered:
- A lambda lifted in one formula is replaced in all formulas, in a second
  round if needed. A definition and the goal that repeat a subformula
  then stay identical (`SEU667^2`).
- The pass releases all visited terms afterwards. Keeping them alive
  shifted AST ids and lost `SEV212^5` and `SYO341^5`, even with nothing
  lifted.

**Tests.** `test_tptp_lift_quantified_lambdas` checks three cases:
- the nested-choice goal is `Theorem`;
- without the premise `∃X Y. R X Y` it is not proved;
- with `tptp.lift_lambdas=false` it is not proved.

The previous binary times out on the first case.

**Sweep.** Commit `27765efe9` solved **2,398** against 2,372 for the
previous binary. All 36 changed verdicts were rechecked with both
binaries at the same 5-second limit. The 28 confirmed gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `ITP037^1` | Timeout | Theorem 0.072 s | Theorem 0.060 s |
| `ITP089^1` | Timeout | Theorem 0.114 s | Theorem 0.400 s |
| `ITP089^2` | Timeout | Theorem 0.172 s | Theorem 0.395 s |
| `ITP090^1` | Timeout | Theorem 0.104 s | Theorem 0.370 s |
| `ITP090^2` | Timeout | Theorem 0.162 s | Theorem 0.364 s |
| `ITP091^1` | Timeout | Theorem 0.097 s | Theorem 0.371 s |
| `ITP091^2` | Timeout | Theorem 0.163 s | Theorem 0.379 s |
| `ITP178^1` | Timeout | Theorem 0.109 s | Theorem 0.278 s |
| `SEV021^5` | Timeout | Theorem 0.040 s | Timeout |
| `SEV021^6` | Timeout | Theorem 0.037 s | Timeout |
| `SEV021^7` | Timeout | Theorem 0.040 s | Timeout |
| `SEV025^5` | Timeout | Theorem 0.032 s | Timeout |
| `SEV030^5` | Timeout | Theorem 0.041 s | Timeout |
| `SEV238^5` | Timeout | Theorem 0.036 s | Timeout |
| `SEV243^5` | Timeout | Theorem 0.033 s | Theorem 1.555 s |
| `SEV244^6` | Timeout | Theorem 0.040 s | Theorem 1.464 s |
| `SEV246^5` | Timeout | Theorem 0.106 s | Theorem 1.389 s |
| `SEV246^6` | Timeout | Theorem 0.045 s | Theorem 1.384 s |
| `SEV252^5` | Timeout | Theorem 0.039 s | Theorem 1.561 s |
| `SEV254^5` | Timeout | Theorem 0.031 s | Timeout |
| `SEV299^5` | Timeout | Theorem 0.031 s | Theorem 0.529 s |
| `SEV472^1` | Timeout | Theorem 0.023 s | Timeout |
| `SEV486^1` | Timeout | Theorem 0.021 s | Theorem 0.082 s |
| `SYO325^5` | Timeout | Theorem 0.034 s | Theorem 1.391 s |
| `SYO534^1` | Timeout | Theorem 0.027 s | Theorem 0.154 s |
| `SYO535^1` | Timeout | Theorem 0.023 s | Theorem 0.148 s |
| `SYO536^1` | Timeout | Theorem 0.020 s | Theorem 0.150 s |
| `SYO537^1` | Timeout | Theorem 0.024 s | Theorem 0.156 s |

Eight of these are problems that Vampire does not solve within 5 s. They
are set-theory facts such as `SEV021^5`, which characterizes partitions
by the lambda `λXs. (∃Xz. Xs Xz) ∧ ∀Xx. …`. Both binaries solved the
other 8 changed problems (`ITP140^2`, `ITP141^2`, `ITP146^1`,
`ITP180^2`, `ITP234^1`, `NUM656^4`, `NUM657^4`, `SEU735^1`) on recheck,
at 2.2–3.3 s. There were no paired losses, contradictory verdicts, or
new errors. The adjusted total is **2,388**, 28 above the previous
adjusted total; the table and graphic show the measured **2,398**.

**Open.** The unrestricted pass also proved `SEV189^5`, `SEV289^5`,
`SEV295^5`, `SEV302^5`, `SEV303^5`, `SEV310^5`, `ALG294^5`, `SYO873^1`
and the `ITP078`/`ITP098`/`ITP155^1` problems. These need lambdas with
universal bodies, such as `cNAT := λXn. ∀Xp. … ⇒ Xp Xn`, or lambdas over
higher-order universals. That is the same shape as the losses above. A
criterion that separates the two (for example, lift a universal body
only when its lambda is an argument of an uninterpreted symbol in the
goal) is the next step.

### NUM636^1: induction with the abstracted goal

**Problem.** `NUM636^1` (Landau's `satz2`) proves `suc x ≠ x` for a
constant `x : nat` from Peano-style axioms. Sets are a separate sort `set`
with membership `esti`, and comprehension `setof : (nat>$o)>set` is
characterized by `esti y (setof P) ⇔ P y`. Induction is stated over sets:
`∀S. esti n_1 S ⇒ (∀y. esti y S ⇒ esti (suc y) S) ⇒ ∀y. esti y S`. The
other axioms are `suc y ≠ n_1` and injectivity of `suc`. Vampire proves
it in 0.168 s; Z3 timed out. `NUM637^1` (`satz3`) proves
`x ≠ n_1 ⇒ ∃u. x = suc u` from the same axioms.

**Informal proof.** Take `S := setof (λy. suc y ≠ y)`.
1. Base: `suc n_1 ≠ n_1` is an axiom.
2. Step: if `suc y ≠ y`, then injectivity gives `suc (suc y) ≠ suc y`.
3. So every `y` is in `S`, in particular `x`, which contradicts the
   negated goal `suc x = x`.

For `satz3`, the set must also include the hypothesis about `x`:
`S := setof (λy. ¬(y ≠ n_1 ∧ ∀u. y ≠ suc u))`.

**Vampire's key inference.** The refutation (saved as
`/root/hoz3-data/NUM636-vampire.txt`) clausifies the induction axiom with
a Skolem function `sK0(S)` for the step witness. It then resolves the
conclusion `esti X S` against the comprehension clause, unifying `S` with
`setof P` and `P x` with the negated goal. Higher-order unification thus
produces `P := λy. suc y ≠ y`.

**Why Z3 failed.** The induction set `setof (λy. suc y ≠ y)` does not
occur anywhere, so E-matching cannot instantiate `S`. The existing
induction pass only handles a predicate variable and a universally
quantified goal; here the variable ranges over a separate sort and the
goal is ground. Instantiating the axiom by hand with the raw lambda still
timed out, whereas a defined constant `P0` with
`∀y. P0[y] ⇔ suc y ≠ y` made the problem unsat at once.

**Change.** A new pass, `tptp_goal_induction_simplifier`
(`tptp.goal_induction=false` disables it), recognizes induction rules
`∀V. ¬base ∨ ¬step ∨ ∀x:T. Q(x, V)`, where `Q` is an atom `V[x]` or
`mem(x, V)`. `V` must range over `T → o`, or over a sort `S` with a
comprehension function `(T → o) → S` that occurs in the problem.

For each constant `c : T`, the pass then:
- takes `F`, the conjunction of all small closed facts about `c`, so that
  hypotheses about `c` enter the property;
- defines a fresh predicate `p` by `∀y. p[y] ⇔ ¬F[c := y]` (two
  implications);
- adds the rule instance `V := p` or `V := comp(p)`.

Instances of universals are sound, and `p` is a fresh, defined symbol.
Three restrictions came from testing:
- Only constants of the conjecture, or fresh Skolem constants, are
  considered. Abstracting the empty-set axiom in `SYO879^1` added noise
  and lost the problem.
- Constants of the rule itself, such as its base element `n_1`, are
  skipped.
- Facts that are themselves rules are excluded.

Using a single conjunction per constant, instead of also each fact
alone, avoided a timeout on the Leibniz induction test.

**Tests.**
- `test_tptp_goal_induction` checks three cases:
  - `s c ≠ c` with set induction and comprehension is `Theorem`;
  - without injectivity of `s` it is not proved;
  - with `tptp.goal_induction=false` it is not proved.

  The previous binary times out on the first case.
- `test_tptp_leibniz_variable_instance` now also disables
  `tptp.goal_induction` in its ablation, since the new pass proves that
  goal independently.

**Sweep.** A first version without the conjecture-constant restriction
gained `NUM636^1` and `NUM637^1` but lost `SYO879^1` on paired recheck,
so it was not published. Commit `80dcf2ee1` solved **2,401** against
2,398 for the previous binary. All 7 changed verdicts were rechecked with
both binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `NUM636^1` | Timeout | Theorem 0.026 s | Theorem 0.168 s |
| `NUM637^1` | Timeout | Theorem 0.027 s | Theorem 0.160 s |

Both binaries solved the other 5 changed problems (`ITP146^1`,
`ITP193^2`, `ITP234^1`, `NUM656^4`, `SEU735^1`) on recheck, at
2.2–3.1 s. There were no paired losses, contradictory verdicts, or new
errors. The adjusted total is **2,390**, 2 above the previous adjusted
total; the table and graphic show the measured **2,401**.

**Open.** Facts are recognized syntactically as small closed formulas
that mention `c`. Goals that need a generalization, such as strengthening
`c + 0 = c` to `∀z. c + z = z + c`, are out of reach. So are induction
rules stated as Boolean definitions (`c_nat = λn. ∀P. …`).

## Cycle: Cantor diagonal witnesses (SET557^1, SYO219^5)

**Problem.** `SET557^1` (Vampire 0.700 s) and `SYO219^5` (Vampire
0.141 s) are forms of Cantor's theorem: no `G : A → (A → B)` is
surjective, `¬∃G. ∀F. ∃X. G X = F`. In `SET557^1`, `B` is `o`. In
`SYO219^5`, `B` carries a function with no fixed point, so that
`∀M. f M ≠ M` holds. Z3 timed out on both.

**Informal proof.** Assume `G` is surjective. Take the diagonal
`D = λx. d(G x x)`, where `d` is negation over `o`, or the fixpoint-free
`f`. By surjectivity, some `X` satisfies `G X = D`. Applying both sides
to `X` gives `G X X = d(G X X)`, which contradicts `d` having no fixed
point.

**Vampire's key inference.** Vampire skolemizes `G` and the witness
`X0(F)`, then uses equality factoring and extensionality resolution on
`sK0 (X0 F) = F`. The derivation instantiates `F` with the diagonal
`λY0. ¬(sK0 Y0 (X0 Y0))` in `SET557^1`, or with a composition through
`cS` in `SYO219^5`, and closes by resolution. Everything depends on
guessing that one higher-order instance of `F`.

**Why Z3 failed.** Neither E-matching nor MBQI produces the lambda term
`λx. d(G x x)`. The only ground `F` terms come from the problem, and none
of them is diagonal. Adding the instance by hand makes both problems
unsat at once.

**Change.** A new pass, `tptp_diagonal_simplifier`
(`tptp.diagonal_witnesses=false` disables it), runs before goal
induction. It matches quantifiers `QF:(A → B). φ(F)`, where `φ` contains
an equation `Q'X:A. t(X) = F` and `t(X)` mentions `X` but not `F`. It
builds `diag = λx. d(t(x) x)` and beta-reduces it. `d` is:
- `not`, when `B` is `o`;
- `f M`, when some axiom `∀M. f M ≠ M` is present.

The pass then adds the instance:
- `∀F. φ(F)` becomes `(∀F. φ(F)) ∧ φ(diag)`;
- `∃F. φ(F)` becomes `(∃F. φ(F)) ∨ φ(diag)`.

The rewrite is sound because it only adds an instance of a quantifier
that remains in the formula. The substitution passes every outer bound
variable explicitly, so the instance stays well scoped when the
quantifier is nested.

**Tests.** `test_tptp_diagonal_witnesses` checks four cases:
- the Boolean Cantor problem is `Theorem`;
- the fixpoint-free version is `Theorem`;
- without the fixpoint-free axiom it is not proved;
- with `tptp.diagonal_witnesses=false` it is not proved.

The previous binary times out on the first two cases.

**Sweep.** Commit `b978cd9ae` solved 2,400 problems, against 2,401 for
the previous binary. All 17 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SET557^1` | Timeout | Theorem 0.028 s | Theorem 0.700 s |
| `SYO208^5` | Timeout | Theorem 0.024 s | Theorem 0.822 s |
| `SYO209^5` | Timeout | Theorem 0.029 s | Theorem 1.210 s |
| `SYO213^5` | Timeout | Theorem 0.026 s | Theorem 1.145 s |
| `SYO219^5` | Timeout | Theorem 0.025 s | Theorem 0.141 s |

The other 12 changed verdicts were timing noise; both binaries solved
them on recheck, at 2.5–3.1 s:
- 9 sweep losses: `GRA111^1`, `GRA153^1`, `ITP141^2`, `ITP171^2`,
  `ITP180^2`, `NUM654^4`, `NUM655^4`, `NUM658^4`, `SEU735^1`;
- 3 sweep gains: `ITP193^2`, `ITP234^1`, `NUM657^4`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,395**, 5 above the previous adjusted total; the
table and graphic show the measured **2,400**.

**Open.** The pass only recognizes a diagonal when the surjectivity
equation `t(X) = F` is syntactically visible. Cantor variants stated
through set membership or an injective `F ↦ G F` still need a new
witness pattern.

## Cycle: extremal set and retraction instances (QUA005^1, QUA006^1)

**Problem.** `QUA005^1` (Vampire 0.038 s) and `QUA006^1` (Vampire
0.041 s) state that zero annihilates multiplication in a quantale,
`x · 0 = 0` and `0 · x = 0`. The axioms of `QUA001^0.ax` define the
following:
- `0 = sup ∅`;
- `sup {x} = x`;
- `sup X · sup Y = sup (X ⊗ Y)`, where
  `X ⊗ Y = λz. ∃x y. X x ∧ Y y ∧ z = x · y`.

Z3 timed out on both.

**Informal proof.** Write `x = sup {x}` and `0 = sup ∅`. Then
`x · 0 = sup {x} · sup ∅ = sup ({x} ⊗ ∅)`. No `y` lies in `∅`, so
`{x} ⊗ ∅` is empty, and `x · 0 = sup ∅ = 0`. `QUA006^1` is symmetric.

**Vampire's key inference.** Vampire uses constrained superposition of
`0 = sup (λy. ⊥)` into the product axiom. This gives
`X ⊗ Y ≠ ∅ ∨ sup X · sup Y = 0`, a clause with a unification constraint
on the set argument. Negative extensionality and clausification reduce
the constraint to `X ⊗ (λy. ⊥)` being empty, which yields
`∀X. sup X · 0 = 0`. A last superposition uses `sup (= x) = x`
backwards, unifying `sup X` with the goal's Skolem `x`, and closes the
proof.

**Why Z3 failed.** Two higher-order steps are missing.
- **The empty product.** Preprocessing names the quantified body of the
  set-builder lambda `z3name!0(A, Y, X)`. An E-matching instance with
  `Y = ∅` is then `sup (λA. z3name!0(A, ∅, {x}))`. It equals `sup ∅`
  only after an extensionality case split on the two arrays, which the
  SMT core never makes. With the rewritten instance, where
  `λA. ∃x y. … ∧ ⊥ ∧ …` becomes `const false`, congruence closes the
  proof at once.
- **The retraction.** The axiom `sup {x} = x` has the left side
  `sup (λu. u = x)`. No ground term matches that pattern, so the axiom
  is never instantiated with the goal's Skolem constant.

Adding both instances by hand makes `QUA005^1` unsat; either one alone
times out.

**Change.** A new pass, `tptp_extremal_instance_simplifier`
(`tptp.extremal_instances=false` disables it), runs after the diagonal
pass and adds two kinds of instance:
- **Extremal sets.** A closed universal with a set variable
  `Y : T → o` is instantiated with `Y := ∅` and `Y := T`. An instance
  is kept only when rewriting it reduces the number of quantifiers
  nested under lambdas, that is, when a set-builder lambda collapses.
- **Retractions.** For an axiom `∀x. s[x] = x` whose left side contains
  a lambda over `x`, top-level existentials over the sort of `x`, such
  as the negated conjecture, are Skolemized. The axiom is then
  instantiated with the conjecture's constants and the new Skolem
  constants.

Instances of universals are sound, and Skolemization preserves
satisfiability. Limits are 64 formulas, 4 binders, 16 instances and 8
constants per sort.

**Refinement.** The first sweep (commit `fd807a5b7`) accepted any
extremal instance that removed a quantifier. On recheck it had 4 gains
(`QUA005^1`, `QUA006^1`, `SEV276^5`, `SYO873^1`) and 2 losses:
- `SEV021^7` lost because the instance `Xp := ∅` turned a hypothesis
  existential `∃z. Xp z` into a ground fact;
- `SYO879^1` lost for the same reason.

A first validation run also showed that retraction instances of
triggerable axioms such as `plus X z = X` stall an equational induction
test, which is why retractions require a lambda on the left side. The
final version (commit `d0a985040`) only counts quantifiers under
lambdas. With it, both losses are solved again, and `SEV276^5` is no
longer gained.

**Tests.** `test_tptp_extremal_instances` uses a small quantale-style
problem with `sup`, `0 = sup ∅`, and the product axiom, and checks three
cases:
- with `sup {x} = x` the goal `x · 0 = 0` is `Theorem`;
- without that axiom it is not proved;
- with `tptp.extremal_instances=false` it is not proved.

The previous binary times out on the first case.

**Sweep.** Commit `d0a985040` solved 2,412 problems, against 2,400 for
the previous binary. All 12 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `QUA005^1` | Timeout | Theorem 0.030 s | Theorem 0.038 s |
| `QUA006^1` | Timeout | Theorem 0.025 s | Theorem 0.041 s |
| `SYO873^1` | Timeout | Theorem 0.087 s | Theorem 3.665 s |

The other 9 changed verdicts were sweep gains that were timing noise;
both binaries solved them on recheck, at 2.6–3.5 s: `GRA153^1`,
`ITP140^2`, `ITP141^2`, `ITP171^2`, `ITP173^2`, `ITP180^2`,
`NUM654^4`, `NUM655^4`, `NUM658^4`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,398**, 3 above the previous adjusted total; the
table and graphic show the measured **2,412**.

**Open.** Extremal instances only use the empty and the full set. Other
set constants, such as the singletons of goal constants, could collapse
set-builder lambdas in the same way. A more general approach would let
the SMT core make the extensionality case split on array arguments of
congruent terms.

## Cycle: surjection instances at goal constants (SET741^4)

**Problem.** `SET741^4` (Vampire 0.020 s) states that if `h ∘ g ∘ f` is
injective and `f ∘ h ∘ g` and `g ∘ f ∘ h` are surjective, then `h` is
bijective. Composition, injectivity and surjectivity are definitions in
`SET008^1.ax`. Z3 timed out.

**Informal proof.** For injectivity, assume `h a = h b`. By surjectivity
of `g ∘ f ∘ h`, `a = g(f(h a'))` and `b = g(f(h b'))` for some `a'` and
`b'`. Then `(h ∘ g ∘ f)(h a') = h a = h b = (h ∘ g ∘ f)(h b')`, so
`h a' = h b'` by injectivity, and therefore `a = b`. For surjectivity,
take any `c`. By surjectivity of `f ∘ h ∘ g`, `f c = f(h(g c'))` for some
`c'`. Applying `h ∘ g` to both sides and using injectivity of
`h ∘ g ∘ f` gives `c = h(g c')`.

**Vampire's key inference.** After Skolemizing the surjections as
`f(h(g(r y))) = y`, Vampire superposes this unit equation into the
injectivity clause and applies equality resolution. This gives the
left-inverse law `h(g(r(f x))) = x`; AVATAR then splits the two goals.

**Why Z3 failed.** Z3 Skolemizes each surjection as
`∀y. y = f(h(g(r y)))`. The only trigger is the Skolem term `r y`, which
no ground term ever matches, so E-matching never instantiates the
axiom. MBQI does instantiate it, but with arbitrary model values. Adding
the instances at the goal constants `a`, `b` and `c`, and at `f c`,
makes the problem unsat at once.

**Change.** `tptp_extremal_instance_simplifier` (disabled by
`tptp.extremal_instances=false`) gains a third kind of instance.
- **Trigger.** The formulas must contain both a surjection
  `∀y ∃xs. y = t` and an injectivity property
  `∀x y. s[x] = s[y] → x = y`. This check does not allocate.
- **Expose the goal constants.** Existentials in positive positions that
  are not under another quantifier are Skolemized, including those of
  the negated conjecture, and conjunctions are split.
- **Instantiate.** Each closed surjection `∀y ∃xs. y = h(u)`, where `h`
  is a unary function or a closed array, is instantiated at every goal
  constant `c` and at `h(c)`.
- **Replace.** Only the formulas that the Skolemization or splitting
  changed are replaced.

Instances are sound, and Skolemization preserves satisfiability.

**Refinement.** The first sweep (commit `c65aecc6d`) ran the
Skolemization on a copy of every problem and replaced all formulas.
- It had 3 paired gains (`SET741^4`, `SEU496^1`, `GRA083^1`) and 15
  paired losses.
- Many losses went from about 0.03 s to a timeout, including
  `SEV054^5`, `SEU579^2` and `ANA113^1`. They lost even though no
  surjection instance was added: building the Skolemized copy shifted
  AST ids and fresh-name counters, which changed the search.
- The final version (commit `9f64bf545`) checks for the surjection and
  injectivity shapes without allocating first, and replaces only the
  changed formulas. All 15 losses are solved again, and `SEU496^1` is no
  longer gained.

**Tests.** `test_tptp_surjection_goal_instances` states the problem with
SET008-style definitions and checks three cases:
- with all three hypotheses, the goal is `Theorem`;
- with only one surjection, it is not proved;
- with `tptp.extremal_instances=false`, it is not proved.

The previous binary times out on the first case. A first version of the
test reused the name of an existing test and was silently overridden;
the new name avoids that.

**Sweep.** Commit `9f64bf545` solved 2,416 problems, against 2,412 for
the previous binary. All 4 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SET741^4` | Timeout | Theorem 0.026 s | Theorem 0.020 s |

The other 3 changed verdicts were solved by both binaries on recheck:
`GRA083^1` (4.95 s → 1.94 s), `GRA088^1` (4.02 s → 1.46 s) and
`SEU735^1` (2.7 s both).

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,399**, 1 above the previous adjusted total; the
table and graphic show the measured **2,416**.

**Open.** The instances need the surjection's head to be a unary
function or a closed array. A general approach would derive Vampire's
left-inverse lemma directly: an injective composite through `f`, plus a
right inverse of `f`, makes that right inverse two-sided.

## Cycle: un-Skolemizing partially applied function variables (SYO244^5)

**Problem.** `SYO244^5` (Vampire 0.044 s) states a set equality for a
family of families `A`:
`(λx. ∀Xa∈A. ∃Xb∈Xa. Xb x) = (λx. ∃Xf. ∀Xa∈A. Xa(Xf Xa) ∧ Xf Xa x)`.
The left side says that every member of `A` has a member containing `x`.
The right side says that one choice function `Xf` picks such a member for
every `Xa ∈ A` at once. The problem includes a choice hypothesis. Z3
timed out.

**Informal proof.** By extensionality, fix `x`. Right to left: given
`Xf`, the set `Xf Xa` is the member of `Xa` that contains `x`. Left to
right: for each `Xa ∈ A`, pick a member `Xb_Xa ∈ Xa` with `Xb_Xa x`; the
function `Xa ↦ Xb_Xa` is the required `Xf`. This is the axiom of choice
in its pointwise form, `(∀a. ∃b. P a b) → ∃f. ∀a. P a (f a)`, with
set-valued `b`.

**Vampire's key inference.** Vampire never uses the choice hypothesis.
After extensionality it Skolemizes the left side's `∃Xb` into a function
`sK8 : Xa ↦ Xb`. Unifying the right side's `Xf` with `sK8` then closes
the goal in a few resolution steps.

**Why Z3 failed.** `eliminate_pointwise_function` (enabled by
`tptp.choice`) already rewrites `∃F. ∀xs. B(xs, F xs)` to
`∀xs. ∃y. B(xs, y)`, a sound use of choice. However, it required `F` to
be applied to exactly all its arguments. Here `Xf : set-family → set` is
applied as `Xf Xa x`, with one argument too many, so the rewrite did not
fire. Z3 was then left with a higher-order existential over functions
under a negated goal, and MBQI never found the witness.

**Change.** `eliminate_pointwise_function` now peels exactly `n` array
layers for `n` point variables, so the value `F xs` may itself be a
function or set that is applied further, as in `F xs y`. The observation
`F xs` is replaced by a first-order existential of the value sort.

**Refinement.** The first sweep (commit `671524a2e`) had 5 paired gains
and 1 paired loss: `SEV218^5` went from 0.076 s to a timeout. There, the
set-valued `∃Xf` is a hypothesis, so it is effectively existential, and
Z3's own Skolemization gives a function symbol that E-matching uses
well. The gained problems have `∃F` effectively universal, in a negated
conjecture or under a lambda, where Z3 cannot Skolemize.
- The final version (commit `5a806f8e1`) marks the quantifiers that
  preprocessing will Skolemize. These are the quantifiers that are
  existential in effect and reachable through `not`, `and`, `or`,
  `implies` and other quantifiers, but not through lambdas, `iff`,
  equality or `ite`.
- The partial-application case is skipped for these marked quantifiers.
  The fully applied case is unchanged.
- The marks are recomputed before each rewrite round.

**Tests.** `test_tptp_pointwise_set_function_choice` states the
SYO244-style equivalence and expects `Theorem`; with `tptp.choice=false`
it is not proved. The previous binary times out.

**Sweep.** Commit `5a806f8e1` measured 2,411 against 2,416 for the
previous binary. Every one of the 17 changed verdicts was rechecked with
both binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SYO244^5` | Timeout | Theorem 0.027 s | Theorem 0.044 s |
| `SYO246^5` | Timeout | Theorem 0.034 s | Theorem 0.098 s |
| `SYO287^5` | GaveUp | Theorem 0.031 s | Timeout |
| `SYO288^5` | Timeout | Theorem 0.018 s | Timeout |
| `SYO514^1` | Timeout | Theorem 0.036 s | Theorem 0.386 s |

The 11 measured losses (`ITP040^2`, `ITP140^2`, `ITP141^2`, `ITP171^2`,
`ITP173^2`, `ITP193^2`, `NUM654^4`, `NUM656^4`, `NUM658^4`, `NUM659^4`
and `SEU735^1`), and the measured gain `ITP071^2`, are load noise. All
of them take 2.4–3.5 s and are solved by both binaries on recheck.
`SEV218^5` is solved in this sweep.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,404**, 5 above the previous adjusted total; the
table and graphic show the measured **2,411**.

**Open.** The marks only follow Boolean structure. An existential under
`iff` or `ite` that Z3 Skolemizes after case splitting is still
rewritten. A cost-based choice between Skolemizing and using choice
would generalize this.

## Cycle: Skolemizing function variables into first-order functions (SEV019^5)

**Problem.** `SEV019^5` (Vampire 0.088 s) assumes that every `x` lies in
a nonempty set `P` that is a `Q`-class of each of its members:
`∀x ∃P. (∃z. P z) ∧ (∀x0. P x0 → ∀y. P y ↔ Q x0 y) ∧ P x`. It concludes
that `Q` is reflexive, symmetric and transitive. Z3 timed out.

**Informal proof.** Let `P_x` be the set for `x`. Since `x ∈ P_x`, the
class condition at `x0 := x` gives `P_x = Q x`.
- Reflexivity: `x ∈ P_x = Q x`.
- Symmetry: if `Q x y`, then `y ∈ P_x`, so `P_x = Q y`, and `x ∈ P_x`
  gives `Q y x`.
- Transitivity: if `Q x y` and `Q y z`, then `y ∈ P_x`, so `Q y = P_x`.
  Hence `z ∈ P_x = Q x`.

**Vampire's key inference.** Vampire Skolemizes `P` as a binary symbol
`sK6(x, y)` and clausifies the class condition into first-order clauses
`¬sK6(x, x0) ∨ (Q x0 y ⇔ sK6(x, y))`. AVATAR splits the three goals, and
each closes by a few resolution steps with `sK6(x, x)`. After
Skolemization the problem is purely first-order.

**Why Z3 failed.** `tptp_uncurry_simplifier` turns problems that are
first-order in curried clothing into uninterpreted functions, for
example `Q x y` instead of `select(select(Q, x), y)`. It refused this
problem because it has a bound variable of function sort, `∃P`. Z3's own
Skolemization then made `P` an array-valued function `sk(x)`, and
E-matching over `select(sk(x), y)` and `select(select(Q, x0), y)` cycled
through about 27k conflicts without the right instances. Disabling
E-matching (pure MBQI) proves it. A hand-written first-order version is
unsat in 0.35 s.

**Change.** The uncurry pass now Skolemizes function variables itself:
- **Select.** A quantifier is selected when it is effectively
  existential (`∃` at positive or `∀` at negative polarity), is
  reachable from the root through `not`, `and`, `or`, `implies` and
  quantifiers only, and is never reached in a position of the other
  polarity. Its function variables must occur only fully applied and
  have first-order flattened sorts. This check does not allocate.
- **Skolemize.** Each variable becomes a fresh first-order function of
  the enclosing binders and its own arguments, so `P @ y` becomes
  `sk_P(x, y)`. The binder is removed and the remaining de Bruijn
  indices are renumbered.
- **Uncurry.** The usual uncurrying then applies, because no bound
  variable of function sort remains.

Skolemization preserves satisfiability, so the change is sound.

**Refinement.** The first sweep (commit `90d8a54ac`) had 18 paired gains (all but `GRA113^1`)
and 5 paired losses: `ALG277^5`, `ALG279^5`, `SEV000^5`, `SEV001^5`
(Theorem → Timeout) and `SYN995^1` (CounterSatisfiable → GaveUp).
- In all 5, Skolemization fired but no curried constant was uncurried.
  The pass only renamed function variables that Z3 Skolemizes anyway,
  and this lost the array form that other parts of the solver use, such
  as the Leibniz handling in `SYN995^1`.
- All gains also uncurry constants: `cQ` in `SEV019^5`, and the colour
  relations `r` and `b` in the GRA problems, whose infinity axiom
  `∃F. inj F ∧ ¬surj F` binds a function variable.
- The final version (commit `d403fe8d4`) Skolemizes only when curried
  constants are uncurried too. All 5 losses are solved again.

**Tests.**
- `test_tptp_uncurry_skolemized_function_variables` checks three cases:
  - the SEV019 problem is `Theorem`;
  - without the conjunct `P @ X`, it is not proved, since `Q` need not
    be reflexive;
  - with `tptp.uncurry=false`, it is not proved.

  The previous binary fails the first case.
- `test_tptp_pointwise_predicate_elimination` now also accepts a kept
  `P` that is Skolemized into a first-order `P!n`.

**Sweep.** Commit `d403fe8d4` solved 2,441 problems, against 2,411 for
the previous binary. All 30 changed verdicts were rechecked with both
binaries at the same 5-second limit; 19 are paired gains:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV019^5` | Timeout | Theorem 0.056 s | Theorem 0.088 s |
| `GRA086^1` | Timeout | Unsatisfiable 0.170 s | Timeout |
| `GRA089^1` | Timeout | Unsatisfiable 1.008 s | Timeout |
| `GRA090^1` | Timeout | Unsatisfiable 0.317 s | Timeout |
| `GRA091^1` | Timeout | Unsatisfiable 0.672 s | Timeout |
| `GRA092^1` | Timeout | Unsatisfiable 0.927 s | Timeout |
| `GRA096^1` | Timeout | Unsatisfiable 0.156 s | Timeout |
| `GRA097^1` | Timeout | Unsatisfiable 1.614 s | Timeout |
| `GRA098^1` | Timeout | Unsatisfiable 1.313 s | Timeout |
| `GRA099^1` | Timeout | Unsatisfiable 1.104 s | Timeout |
| `GRA100^1` | Timeout | Unsatisfiable 1.140 s | Timeout |
| `GRA105^1` | Timeout | Unsatisfiable 0.647 s | Timeout |
| `GRA106^1` | Timeout | Unsatisfiable 1.501 s | Timeout |
| `GRA107^1` | Timeout | Unsatisfiable 0.501 s | Timeout |
| `GRA108^1` | Timeout | Unsatisfiable 1.781 s | Timeout |
| `GRA109^1` | Timeout | Unsatisfiable 0.541 s | Timeout |
| `GRA112^1` | Timeout | Unsatisfiable 0.426 s | Timeout |
| `GRA113^1` | Timeout | Unsatisfiable 0.688 s | Timeout |
| `GRA114^1` | Timeout | Unsatisfiable 1.059 s | Timeout |

The GRA problems are Ramsey-style colouring problems. Vampire times out
on all of them within 5 s.

The other 11 measured gains are solved by both binaries on recheck:
- `GRA102^1` and `GRA111^1` were already solved, in 3.5 s and 4.9 s;
  they now take 0.8 s.
- `ITP040^2`, `ITP140^2`, `ITP141^2`, `ITP171^2`, `ITP173^2`,
  `ITP193^2`, `NUM654^4`, `NUM656^4` and `NUM658^4` take 2.6–3.7 s with
  both binaries; their measured changes are load noise.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,423**, 19 above the previous adjusted total; the
table and graphic show the measured **2,441**.

**Open.** Problems with function variables but no curried constants
keep the array form. Other passes that work on the array form, such as
the Leibniz and witness passes, should be taught to use first-order
Skolem functions before Skolemization is applied more widely.

## Cycle: point induction with goal-abstracted predicates (PUZ108^5)

**Problem.** `PUZ108^5` (Vampire 0.103 s) defines `E2 x y` as: every set
`P` that contains `x` and is closed under `s ∘ s` contains `y`. That is,
`y` is reached from `x` by an even number of `s`-steps. The goal is
`E2 x y → E2 (s x) (s y)`. Z3 timed out.

**Informal proof.** Let `P` contain `s x` and be closed under `s ∘ s`;
we show `P(s y)`. Apply the hypothesis `E2 x y` to the set
`Q = λz. P(s z)`. Then `Q x = P(s x)` holds, and `Q` is closed under
`s ∘ s`: from `P(s u)`, closure of `P` at `s u` gives
`P(s(s(s u)))`, which is `Q(s(s u))`. So `Q y`, which is `P(s y)`.

**Vampire's key inference.** After Skolemizing the negated goal, with
`sK3` the set `P` and `sK1` the point `y`, the hypothesis is
`∀X. ¬X(sK0) ∨ ¬closed(X) ∨ X(sK1)`. Constrained superposition between
this rule and the step clause of `sK3` builds the unifier
`X := λz. sK3(s z)`, and equality resolution closes the proof.

**Why Z3 failed.** The induction set `λz. P(s z)` does not occur in the
problem, so E-matching cannot build it. The existing goal induction
needs a rule with a universal conclusion `∀x. V x`. Here the rule
concludes at one point, `V y`, and the whole problem sits inside a
single negated conjecture.

**Change.** `tptp_extremal_instance_simplifier` gains point-induction
instances, enabled by `tptp.goal_induction`.
- **Rules.** A rule is a top-level `∀V. ¬premises ∨ V[t]` over a
  predicate `V` whose premises include a step: `V` is applied inside a
  nested quantifier to one of that quantifier's variables.
- **Goal facts.** Outer existentials, including those of the negated
  conjecture, are Skolemized and conjunctions split. The small closed
  facts `F` that mention the conclusion term `t` form the goal, and `t`
  must mention a goal or Skolem constant.
- **Instance.** The rule is instantiated with `V := λy. ¬F[t := y]` and
  beta-reduced. Instances of universals are sound, and Skolemization
  preserves satisfiability.

In `PUZ108^5`, `t` is the Skolem `y`, `F = ¬P(s y)`, and the instance
uses `λz. P(s z)`, which is exactly Vampire's unifier.

**Refinement.** The first sweep (commit `f8713831f`) had 10 paired gains
and 2 paired losses.
- `SEV222^5` (0.04 s → timeout) got no instance. The precheck still
  built the Skolemized copy, which perturbed the search through AST ids
  and fresh names.
- `PUZ105^5` (CounterSatisfiable 0.03 s → timeout) got the instance
  `λy. ¬(P(s(s y)) ∧ ¬P y)`. Its facts include the positive base
  `P(s(s x))`, so the property is not the negated goal. The instance only
  burdened model construction.

The final version (commit `51f1fcfcb`) fixes both:
- An allocation-free check simulates Skolemizing and splitting. It
  tracks which Skolemized binder each piece's variables refer to and
  predicts whether an instance is added. The copy is built only then.
- A term `t` with a positive atomic fact is skipped.
- The step condition is required.

Both losses are solved again, and all 10 gains remain. A variant that
used only single negative goal literals lost 8 of the 10 gains: those
need conjunctions with quantified facts, as in `SEU872^5`.

**Tests.** `test_tptp_point_induction` checks three cases:
- the `E2` shift problem is `Theorem`;
- shifting only `y`, which is invalid, is not proved;
- with `tptp.goal_induction=false`, the problem is not proved.

The previous binary times out on the first case.

**Sweep.** Commit `51f1fcfcb` solved 2,454 problems, against 2,441 for
the previous binary. All 13 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `PUZ108^5` | Timeout | Theorem 0.024 s | Theorem 0.103 s |
| `PUZ115^5` | Timeout | CounterSatisfiable 0.031 s | Timeout |
| `SEU872^5` | Timeout | Theorem 0.034 s | Timeout |
| `SEU929^5` | Timeout | Theorem 0.023 s | Timeout |
| `SEU948^5` | Timeout | Theorem 0.026 s | Theorem 4.381 s |
| `SEU960^5` | Timeout | Theorem 0.026 s | Theorem 4.249 s |
| `SEU968^5` | Timeout | Theorem 0.024 s | Theorem 4.339 s |
| `SEV132^5` | Timeout | Theorem 0.023 s | Timeout |
| `SEV291^5` | Timeout | Theorem 0.035 s | Timeout |
| `SEV295^5` | Timeout | Theorem 0.027 s | Timeout |

The other 3 measured gains (`ITP174^2`, `NUM659^4` and `SEU735^1`)
take 2.8–3.6 s with both binaries; they are load noise.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,433**, 10 above the previous adjusted total; the
table and graphic show the measured **2,454**.

**Open.** The precheck handles conclusion terms that are Skolemized
variables or closed terms, not compound terms over Skolem variables
such as `V(s y)`. Rules hidden under `iff`, or reached only after
unfolding a definition during search, are not exposed. Vampire's
unifier is more general: it can also project onto arguments.

## Cycle: singleton sorts (SEU961^5)

**Problem.** `SEU961^5` (Vampire 0.119 s) assumes that `$i` has a single
element (`∀a b. a = b`) and function extensionality. For functions `j`
and `k` on `$i`, it shows that `k` lies in every set of functions that
contains `j` and is closed under composition with `j`. The second
hypothesis, about `k ∘ j`, is irrelevant. Z3 timed out.

**Informal proof.** Any two functions `$i → $i` agree at the only
element, so by extensionality all such functions are equal. Hence
`k = j`, and every set containing `j` contains `k`.

**Vampire's key inference.** Vampire resolves the extensionality clause
`f = g ∨ f(sK4(f, g)) ≠ g(sK4(f, g))` with `∀a b. a = b`, which gives
`∀f g. f = g`. Superposing this into `P(j)` and `¬P(k)` gives
`∀f. P(f)` and `∀f. ¬P(f)`, a contradiction.

**Why Z3 failed.** E-matching has no trigger for `∀a b. a = b`. Deriving
`j = k` needs the extensionality hypothesis instantiated at `j` and `k`,
whose premise is itself a universal. MBQI's models keep `j` and `k`
distinct as arrays over the one-element sort, so the needed instance is
never found.

**Change.** A new pass, `tptp_singleton_sort_simplifier` (parameter
`tptp.singleton_sorts`, on by default), runs right after the first
rewriting step.
- **Detect.** A walk that does not allocate looks for axioms
  `∀x y:S. x = y` or `∀x:S. x = t`, with `t` closed. They must sit at
  conjunctive positions: through `and`, `not`, negated `or` and negated
  `implies`, and across quantifiers. Such an axiom makes the
  uninterpreted sort `S` a singleton. By extensionality, every function
  sort `A1 → … → S` is then a singleton too.
- **Collapse.** Every term of a singleton sort, including bound
  variables and lambdas, is replaced by one fresh constant of that sort.
  Every model of the input interprets all these terms as the same
  element, so a refutation of the result refutes the input.
- **Keep the axiom.** A copy of each axiom is added, so that models of
  the result also have singleton sorts. "Not a theorem" answers
  therefore stay sound.

For `SEU961^5` the goal becomes `P(one) ∧ ¬P(one)`.

**Tests.** `test_tptp_singleton_sorts` states the `SEU961^5` conjecture
and checks four cases:
- as stated, it is a `Theorem`;
- without the singleton axiom, it is not proved;
- with `tptp.singleton_sorts=false`, it is not proved;
- with a single element, the conjecture `∃P. P c ∧ ¬P d` is not proved.

The previous binary fails the first case.

**Sweep.** Commit `e3880a6cc` measured 2,453 against 2,454 for the
previous binary. All 5 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEU961^5` | Timeout | Theorem 0.023 s | Theorem 0.119 s |

The other 4 changed verdicts (`ITP047^2`, `ITP173^2`, `ITP174^2` and
`NUM417^1`) take 2.3–3.0 s with both binaries; they are load noise.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,434**, 1 above the previous adjusted total; the
table and graphic show the measured **2,453**.

**Open.** Only explicit cardinality-one axioms are detected. Bounds such
as `∀x y z. x = y ∨ y = z ∨ x = z`, and singletons that are implied
rather than stated, are not used. Finite-domain reasoning in general
would cover them.

## Cycle: lambda instances of predicate quantifiers (SET598^5)

**Problem.** `SET598^5` (Vampire 0.398 s) states that `X` is the
intersection of `Y` and `Z` exactly when it is their largest common
subset:
`X = (λx. Y x ∧ Z x) ⇔ (X ⊆ Y ∧ X ⊆ Z ∧ ∀V. (V ⊆ Y ∧ V ⊆ Z) → V ⊆ X)`.
Z3 gave up with "incomplete (theory array)".

**Informal proof.**
- (⇒) If `X = Y ∩ Z`, then `X ⊆ Y` and `X ⊆ Z`. Any `V` inside both `Y`
  and `Z` is inside their intersection.
- (⇐) Take `V := Y ∩ Z`. It is a common subset, so `Y ∩ Z ⊆ X`.
  Conversely, `X ⊆ Y` and `X ⊆ Z` give `X ⊆ Y ∩ Z`. By extensionality,
  `X = Y ∩ Z`.

**Vampire's key inference.** Vampire splits the iff with AVATAR. For the
backward direction, it instantiates `V` with the singleton set `(= x)`, a
primitive instantiation with equality, rather than with the
intersection. For each `x ∈ Y ∩ Z`, the set `{x}` is a common subset, so
`x ∈ X`. The extensionality goal `X sK11 ≠ (Y ∩ Z) sK11` then closes
pointwise.

**Why Z3 failed.** The needed instance of `∀V` sits inside the iff, so
the quantifier is not a top-level clause. E-matching has no ground term
of sort `a → $o` to offer except `X`, `Y` and `Z`, and none of them works.
MBQI over the array theory gives up.

**Change.** A new pass, `tptp_lambda_instance_simplifier` (parameter
`tptp.lambda_instances`, on by default), runs after the singleton-sort
pass.
- **Equivalences.** `∀V. φ ≡ (∀V. φ) ∧ φ[V := L]` and
  `∃V. φ ≡ (∃V. φ) ∨ φ[V := L]` hold for any term `L`, so the rewrite
  stays sound inside an iff.
- **Sites.** Unary predicate quantifiers that occur once, at an
  effectively universal position (`∀` positive or `∃` negative).
  Positions under an iff count as both polarities.
- **Instances.** Lambdas of the same sort from the same formula, whose
  free variables are bound around the site, with at most 32 nodes and a
  quantifier-free body, and that are not eta-expansions. Free variables
  are remapped to the site's binders. At most 8 instances are made per
  formula.
- **No allocation before matching.** The walk and the matching check do
  not allocate, so formulas without a match stay untouched.

The first validation run lost `test_tptp_point_induction`. There, the
partial application `λy. ∀P. …` of a definition was used as an instance.
Its body quantifies over predicates again, which perturbs the
point-induction pass. Lambdas whose bodies contain quantifiers are now
skipped.

For `SET598^5`, `V := λx. Y x ∧ Z x` is added beside the quantifier on the
right of the iff.

**Tests.** `test_tptp_lambda_instances` states `SET598^5` and checks
three cases:
- as stated, it is a `Theorem`;
- without `X ⊆ Z`, it is not proved;
- with `tptp.lambda_instances=false`, it is not proved.

The previous binary fails the first case.

**Sweep.** Commit `dfb6fb2f8` measured 2,441 against 2,453 for the
previous binary. All 18 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SET598^5` | GaveUp | Theorem 0.022 s | Theorem 0.398 s |
| `SET597^5` | Timeout | Theorem 0.033 s | Theorem 1.573 s |

`SET597^5` is the dual statement for union, with instance
`V := λz. Y z ∨ Z z`. The other 16 changed verdicts take 2.0–3.4 s with
both binaries; they are load noise:
- `GRA155^1`;
- `ITP047^2`, `ITP071^2`, `ITP141^2`, `ITP146^1`, `ITP171^2`,
  `ITP180^2`, `ITP214^4`, `ITP234^1`, `ITP234^3`;
- `NUM417^1`, `NUM654^4`, `NUM655^4`, `NUM657^4`, `NUM658^4`,
  `NUM659^4`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,436**, 2 above the previous adjusted total; the
table and graphic show the measured **2,441**.

**Open.**
- Only lambdas that occur in the formula are used. Vampire's
  primitive instantiations, such as singletons `(= x)`, complements, and
  the constant sets `λx. ⊤` and `λx. ⊥`, would cover goals that never
  mention the needed set.
- Instances are not shared across formulas.

## Cycle: complement instances for well-founded induction (SEV382^5)

**Problem.** `SEV382^5` (Vampire 0.193 s) derives induction from
well-foundedness. Assume that every nonempty set `S` has an `R`-minimal
element, that is, some `y ∈ S` with no `w ∈ S` where `R w y`. Assume also
the induction step: `P x` holds whenever `P y` holds for all
`R`-predecessors `y` of `x`. Then `P` holds everywhere. Z3 timed out.

**Informal proof.** Suppose `P x₀` fails. Then the complement
`S := {y | ¬P y}` is nonempty, so it has an `R`-minimal element `y`. Every
`R`-predecessor `w` of `y` lies outside `S`, so `P w` holds. By the
induction step `P y` holds, which contradicts `y ∈ S`.

**Vampire's key inference.** Vampire's proof has 31 steps. The decisive
step is a *primitive instantiation* of the clause for the set variable
`Xs` with `λy. ¬X y`, where `X` is a fresh variable. Resolution then
unifies `X` with the Skolem predicate `sK1` (the goal's `P`). The rest is
first-order reasoning about the minimal element `sK2(λy. ¬sK1 y)`.

**Why Z3 failed.** The needed set `λy. ¬P y` does not occur in the
problem, so neither E-matching nor the lambda instances of the previous
cycle could supply it. MBQI cannot construct it from models.

**Change.** `tptp_lambda_instance_simplifier` (parameter
`tptp.lambda_instances`) also instantiates predicate quantifiers with
**complements**.
- **Candidates.** For a site `∀V. φ` at an effectively universal
  position, take every predicate `Q` of `V`'s sort bound around the site
  by an effectively existential quantifier. These are exactly the
  predicates that become Skolem constants, such as the goal's `P`.
- **Instance.** `V := λy. ¬Q y` is added in place, with the equivalences
  of the previous cycle, so the rewrite stays sound anywhere.
- **Gate.** `V` must occur only as the head of applications. Variables
  that occur in equations, such as `P = λx. t` or `R = P`, get their
  instances from the equation. Without this gate, the first validation
  run lost `test_tptp_defined_lambda_witnesses` and
  `test_tptp_skolem_witness_patterns`.
- **No allocation before matching.** The candidate check reads only binder
  sorts, the walk's polarities, and the site body.

For `SEV382^5`, the hypothesis `∀Xs` gets the instance `Xs := λy. ¬P y`.

**Tests.** `test_tptp_complement_instances` states the `SEV382^5`
conjecture and checks three cases:
- as stated, it is a `Theorem`;
- without the induction step, it is not proved;
- with `tptp.lambda_instances=false`, it is not proved.

The previous binary fails the first case.

**Sweep.** Commit `f691f882d` measured 2,451 against 2,441 for the
previous binary. All 12 changed verdicts were rechecked with both
binaries at the same 5-second limit:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV382^5` | Timeout | Theorem 0.026 s | Theorem 0.193 s |

The other 11 changed verdicts take 2.0–3.0 s with both binaries; they are
load noise. They include the only apparent loss, `NUM656^4`:
- `GRA155^1`;
- `ITP146^1`, `ITP171^2`, `ITP180^2`, `ITP214^4`, `ITP234^3`;
- `NUM654^4`, `NUM655^4`, `NUM656^4`, `NUM657^4`, `NUM658^4`.

There were no paired losses, contradictory verdicts, or new errors. The
adjusted total is **2,437**, 1 above the previous adjusted total; the
table and graphic show the measured **2,451**.

**Open.**
- Only complements are generated. Vampire also tries other primitive
  instantiations with fresh variables: `λy. ⊤`, `λy. ⊥`, `λy. X y ∧ Y y`,
  `λy. X y ∨ Y y` and `λy. y = X`.
- Complements of predicates that are universally bound, rather than
  Skolem constants, are not tried.

## Cycle: witness sets for relativized induction (SEV384^5)

**Problem.** `SEV384^5` assumes every nonempty set has an `R`-minimal
element and, for every `x`, that `P x` follows when every `R`-successor
of `x` in `s` satisfies `P`. It concludes `∀x. s x → P x`. Vampire
proved it in 0.649 s; the previous Z3 binary timed out.

**Informal proof.** If the conclusion fails, the set
`S = {x | s x ∧ ¬P x}` is nonempty. Let `y` be its `R`-minimal
element. Every `R`-successor of `y` that is in `s` lies outside `S`,
and therefore satisfies `P`. The induction assumption gives `P y`,
contradicting `y ∈ S`.

**Vampire's inference.** Its derivation uses primitive instantiation
with `λy. ¬X y`, then unifies `X` with `P`. Superposition combines
minimality with the induction step and derives `∀x. P x`, contradicting
the negated goal. Z3 instead uses the more specific counterexample set
`λy. s y ∧ ¬P y`.

**Change.** The lambda-instance simplifier collects small, closed,
quantifier-free witness sets from effectively existential formulas and
instantiates predicate variables with matching domain sorts, including
variables in multi-declaration quantifiers. It keeps the original
quantifier and conjoins a universal instance or disjoins an existential
instance, preserving equivalence. Witness-set instances are restricted
to strictly universal sites whose predicate is only applied, and witness
bodies must mention only conjecture constants or symbols introduced by
preprocessing. These are heuristic restrictions, not proof conditions.
The existing `tptp.lambda_instances` option controls the pass.

**Tests.** `test_tptp_witness_set_instances` exercises the benchmark
pattern, a missing-induction-step counterexample and option ablation;
the previous binary fails the positive case. The refined build passes
153 native tests and the shell suite except for the pre-existing
`test_log_extension_diagnostic` failure. Basic solving, Python bindings
and CLI help also work.

**Sweep.** The initial commit `2af78a0ed` had four paired losses
(`ITP028^1`, `ITP157^1`, `PUZ105^5`, `PUZ115^5`), so it was refined
in `da86de2fc`. The final sweep measured 2,447 solves versus 2,451 in
the previous sweep. All six changed verdicts were rechecked with both
binaries at the same five-second timeout:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV384^5` | Timeout | Theorem 0.022 s | Theorem 0.649 s |

The other five (`ITP040^2`, `ITP180^2`, `ITP193^2`, `ITP234^3`,
`NUM658^4`) were solved by both binaries on recheck. There were no
paired losses, contradictory verdicts, or new errors. The adjusted
total is **2,438**; the table and graphic show the measured 2,447.

## Cycle: Church-pair congruence (SEV166^5)

**Problem.** `SEV166^5` asks whether the Church-encoded pairs
`λg. g x y` and `λg. g u v` are equal exactly when `x = u` and `y = v`.
The pinned Vampire run took 0.420 s; the previous Z3 binary gave up or
timed out.

**Informal proof.** If the encoded pairs are equal, apply both to
`λa b. a` to obtain `x = u`, and to `λa b. b` to obtain `y = v`.
Conversely, substituting equal components gives equal encoded pairs.

**Vampire's inference.** Its derivation applies argument congruence to
the lambda equality, beta-reduces, and uses equality factoring with
the two projections to derive the component equalities.

**Change.** The TPTP projection simplifier replaces
`∀F. F s₁ … sₙ = F t₁ … tₙ` by the conjunction of component equalities
when the argument sorts all equal the final result sort, so each
projection exists. The arguments must not depend on `F`; outer
variables are shifted when its binder is removed. Congruence proves
the reverse implication, making the replacement an equivalence even
under negation. Existential quantifiers and incompatible sorts are
not rewritten.

**Tests.** `test_tptp_projection_congruence` covers the Church-pair
equivalence, an existential constant-function counterexample, and a
singleton result sort. The previous binary fails the positive case.
The refined solver passes all 153 native tests and the shell suite
except the pre-existing `test_log_extension_diagnostic` failure.
Basic solving, Python bindings and CLI help also work.

**Sweep.** Commit `c417251ee` measured 2,447 solves, the same as the
previous sweep. All ten changed verdicts were rechecked with both
binaries at the five-second timeout:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEV166^5` | Timeout | Theorem 0.017 s | Theorem 0.420 s |

The other nine (`GRA155^1`, `ITP140^2`, `ITP173^2`, `ITP193^2`,
`ITP214^2`, `ITP234^1`, `ITP234^3`, `SEU734^1`, `SEU735^1`) were
solved by both binaries on recheck. There were no paired losses,
contradictory verdicts, or new errors. The adjusted total is **2,439**;
the table and graphic show the measured 2,447.

## Cycle: noncommutative operations on functions (SEU995^5)

**Problem.** `SEU995^5` says that if `u ≠ v`, there is a
noncommutative binary operation on functions `U → U`. Vampire's pinned
time is 0.218 s; the previous Z3 binary gave up.

**Informal proof.** Let `f = λx. u`, `g = λx. v`, and let
`G = λf g. f`. Since `u ≠ v`, the functions `f` and `g` differ.
Thus `G f g = f ≠ g = G g f`.

**Vampire's inference.** Its derivation applies argument congruence to
the negated commutativity conjecture and uses constrained superposition,
equality resolution and beta-eta normalization to refute `u ≠ v`.
The projection witness above gives Z3 a direct route to the same result.

**Change.** The TPTP projection pass detects a commutativity equation
`G x y = G y x` over two distinct variables bound inside the formula,
and tries `G := λx y. x`. It retains the original quantifier, adding
the instance as a conjunct for a universal or a disjunct for an
existential, so the transformation is an equivalence. The witness is
restricted to operations whose arguments and result are the same
function sort.

**Tests.** `test_tptp_commutativity_projection` checks the target,
an unrestricted one-element-domain counterexample and the existence
of commutative operations. The old binary fails the positive case.
The final build passes 153 native tests and the shell suite except the
pre-existing `test_log_extension_diagnostic` failure; basic solving,
Python bindings and CLI help also work.

**Sweep.** The initial commit `84d4a524e` gained `SEU995^5` but lost
`NUN046^1` in paired rechecks because it instantiated a first-order
monoid axiom. Commit `057af86ae` restricts the witness to higher-order
domains; `NUN046^1` again proves in 0.02 s.

The refined sweep measured 2,451 solves versus 2,447 in the previous
sweep. All ten changed verdicts were rechecked with both binaries at
the five-second timeout:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEU995^5` | GaveUp 0.475 s | Theorem 0.023 s | Theorem 0.218 s |

The other nine (`GRA155^1`, `ITP040^2`, `ITP140^2`, `ITP173^2`,
`ITP193^2`, `ITP214^2`, `NUM417^1`, `NUM658^4`, `SEU734^1`) were
solved by both binaries on recheck. There were no paired losses,
contradictory verdicts, or new errors. The adjusted total is **2,440**;
the table and graphic show the measured 2,451.

## Cycle: commuting endofunctions (SEU918^5)

**Problem.** `SEU918^5` states that if `a ≠ b`, there are two
endofunctions whose compositions do not commute. Vampire's pinned
time is 0.842 s; the previous Z3 binary gave up.

**Informal proof.** Choose `f = λx. a` and `g = λx. b`.
For every `x`, `f (g x) = a` and `g (f x) = b`, so the
compositions differ. Conversely, on a singleton domain all
endofunctions commute.

**Vampire's inference.** Its derivation applies argument congruence
and beta-eta normalization to obtain pointwise commutativity, then
uses constrained superposition with the disequality `a ≠ b` and
constant-function terms. Flex-flex simplification closes the proof.

**Change.** The TPTP projection pass recognizes the universal formula
`∀f g x. f (g x) = g (f x)` for endofunctions and replaces it by
`∀u v. u = v`. This is an equivalence: applying the original formula
to constant functions proves the latter, and on a singleton the
original is true. The match requires exactly three distinct bound
variables, identical endofunction sorts and the same point `x`.
Existential quantifiers and other shapes are not replaced.

**Tests.** `test_tptp_endofunction_commutativity` checks the target,
the singleton-domain counterexample and existentially chosen commuting
functions. The previous binary fails the positive case. The new build
passes 153 native tests and the shell suite except the pre-existing
`test_log_extension_diagnostic` failure; basic solving, Python bindings
and CLI help also work.

**Sweep.** Commit `92be8aed6` measured 2,450 solves versus 2,451 in
the previous sweep. All 15 changed verdicts were rechecked with both
binaries at the five-second timeout:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `SEU918^5` | GaveUp 0.399 s | Theorem 0.024 s | Theorem 0.842 s |

The other 14 (`ITP141^2`, `ITP146^1`, `ITP180^2`, `ITP193^2`,
`ITP214^2`, `ITP234^1`, `ITP234^3`, `ITP239^1`, `NUM417^1`,
`NUM655^4`, `NUM656^4`, `NUM657^4`, `NUM658^4`, `SEU735^1`) were
solved by both binaries on recheck. There were no paired losses,
contradictory verdicts, or new errors. The adjusted total is **2,441**;
the table and graphic show the measured 2,450.

## Cycle: surjective endofunction encodings (COM024^5)

**Problem.** `COM024^5` assumes an evaluator `E : U → (U → U)` and
encoder `T : (U → U) → U` satisfying `E(T(g)) = g` for every
endofunction `g`. It asks for every `F : U → U` to have an `n` with
`E(F(n)) = E(n)`. Vampire's pinned time is 0.311 s; the previous Z3
binary timed out.

**Informal proof.** Define `D(x) = T(E(F(E(x)(x))))`, `d = T(D)`, and
`n = E(d)(d)`. Since `E(d) = D`, we have
`n = D(d) = T(E(F(n)))`; the encoder axiom then gives
`E(n) = E(F(n))`.

**Vampire's inference.** Its derivation uses argument congruence on the
encoder axiom. From the negated conclusion it derives that the
counterexample function has no fixed point, then uses constrained
superposition and equality resolution with the surjectivity axiom to
derive a contradiction.

**Change.** The singleton-sort pass recognizes closed, conjunctively
asserted right-inverse axioms `∀g. E(T(g)) = g` for endofunctions on
an uninterpreted sort `U`. Such an axiom forces `U` to be a singleton:
if `a ≠ b`, let `h(x)` be `b` when `E(x)(x) = a`, and `a` otherwise.
For `d = T(h)`, `E(d)(d) = h(d)` is impossible. The existing pass
then collapses terms of the singleton sort and retains the original
axiom. The new detection is limited to problems of at most 300
expression nodes to avoid perturbing large libraries.

**Tests.** `test_tptp_surjective_endofunction_singletons` checks the
target, missing and disabled assumptions, a non-conjunctive occurrence,
and a singleton counterexample to the negated axiom. The old binary
fails the positive case. The final build passes 153 native tests and
the shell suite except the pre-existing `test_log_extension_diagnostic`
failure; basic solving, Python bindings and CLI help also work.

**Sweep.** The initial commit `1d0bfb672` gained `COM024^5` but lost
`ITP137^1` in paired rechecks. Commit `7126036c6` adds the size gate;
`ITP137^1` again proves in 0.15 s. The initial sweep also gained
`SCT170^3`; the restricted binary timed out on a subsequent isolated
run, so it is not counted as a final gain.

The refined sweep measured 2,453 solves versus 2,450 in the previous
sweep. All 13 changed verdicts were rechecked with both binaries at
the five-second timeout:

| Problem | Before | After | Vampire (pinned) |
| --- | --- | --- | --- |
| `COM024^5` | Timeout | Theorem 0.022 s | Theorem 0.311 s |

The other 12 (`GRA153^1`, `ITP040^2`, `ITP140^2`, `ITP141^2`,
`ITP146^1`, `ITP180^2`, `ITP214^2`, `ITP234^1`, `ITP234^3`,
`ITP239^1`, `NUM655^4`, `NUM657^4`) were solved by both binaries on
recheck. There were no paired losses, contradictory verdicts, or new
errors. The adjusted total is **2,442**; the table and graphic show
the measured 2,453.

## Roadmap: AVATAR-style superposition inside the SMT core

The preprocessing rewrites above each close a narrow pattern. Many of
the remaining fast Vampire proofs (for example `SYO257^5.p` before its
rewrite, and `SEU844^5.p`) are short superposition derivations that
instantiate a function variable by unification against a ground
literal. A more general alternative is to run superposition inside Z3
when the ground abstraction is satisfiable:

- **Placement.** A `quantifier_manager_plugin` (or theory solver)
  hooks `final_check_eh` (`src/smt/smt_quantifier.h`), where MBQI runs
  today. It is invoked only when the SMT core has a ground-satisfiable
  assignment.
- **AVATAR split.** Quantified clauses are split into variable-disjoint
  components, each named by a Boolean atom owned by the SMT core, as in
  Vampire's AVATAR. The SAT/SMT core then decides component
  assignments, and conflicts become ordinary learned clauses over the
  component atoms.
- **Clause selection by the ground model.** The current assignment
  prunes the superposition search. Only components whose name atoms are
  asserted participate, and the assigned ground literals (with their
  E-graph classes) serve as unit clauses. Given-clause selection
  prefers clauses that unify with literals in the current model.
- **Higher-order inferences.** Use Vampire's rules adjusted for
  higher-order terms: constrained superposition with deferred
  unification constraints, imitation and projection for flex heads
  (the constant-function witnesses above are the projection-free
  imitation case), argument congruence and negative extensionality.
- **Results.** A derived empty clause under assumptions becomes a
  conflict clause over the component atoms and any assigned ground
  literals used by the derivation. Ground consequences of short
  derivations become new instances for the SMT core, like E-matching
  instances. Exhausting the superposition budget does not establish
  satisfiability; the existing quantifier checks still have to accept
  the model.

This would subsume several of the frontend rewrites and could address
the remaining fast misses that need multi-step equational reasoning.
It is a multi-cycle project. A first milestone is a bounded first-order
unit-superposition prototype in the final check, measured on the same
5-second suite. `SEU619^2` gives a concrete test: with the frontend
witness pass disabled, the prototype should resolve the constructor
disequality and close the branch using the two membership units.
