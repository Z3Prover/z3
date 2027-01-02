# Z3Checker: a verified, compiled checker for Z3 refutations

`Z3Checker.check : Cert → Result` checks a certificate of unsatisfiability, and
`Z3Checker.check_sound` (in `Proof/Sound.lean`) proves it sound: if `check c` derives the
empty clause, no assignment of integers, rationals (for Real variables) and truth values, and
no interpretation of the uninterpreted function symbols,
satisfies the certificate's assertions together with the obligations it reports. `check_unsat` states the case without
obligations. Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Pieces

| File | What it holds |
|---|---|
| `Basic.lean` | linear forms (`Lin.tighten`, `Lin.noIntRoot`: an integer-valued form divided by the gcd of its coefficients), key nodes, the graph and its semantics (`value`, `holds`; `ReadOverWrite`: two function symbols are the `select` and the `store` of arrays) |
| `Keys.lean` | the normal forms of comparisons (`normLe`, `normLt`, `normEq`), the hash-consed key table, the forward pass over the graph, `implies`, `valid` |
| `Check.lean` | steps, Farkas and split lemmas, congruence (`congrLit`, `argsEq`, `propsEq`), equality chains (`chainLit`, `linksEq`, `nodesEq`; the path search `chainPath` is not trusted), the array axioms (`storeLit`, `readOk`, `argsDiff`), the product step (`prodOk`, `prodLin`, `factors`; `productsInt`: no certificate with a product that is not integer-valued is accepted), reverse unit propagation, the index of the assertions' conjuncts (a cache: `conjunctOf` checks every answer; a key once per assertion, at most `indexFactor` times the key table in all), `check` |
| `Parse.lean` | the `z3cert 1` text format |
| `Main.lean` | the `z3check` executable |
| `Proof/*.lean` | the soundness proof; `Proof/StoreModel.lean`: `ReadOverWrite` has a model (`readOverWrite_model`) |

The certificate format is described at the top of `lean/checker/z3cert.py`, the untrusted
normalizer that writes it from an SMT-LIB input and a Z3 `sat.smt` clause log.
The Lean Proof Checker also uses `legacy_certificate` to read selected propositional and
Int/Real arithmetic `asserted` cut-outs of a legacy proof DAG, with checked assumptions and
RUP for the closing refutation. It does not translate legacy arithmetic theory lemmas.
`lean/checker/refcheck.py` is a Python reference checker with the same semantics, for
differential testing.

## Use

Run from the top of the z3 tree, with z3 built in `build/` and the Lean side built once:

```sh
(cd lean && lake build z3check Z3Checker Z3Checker.Proof)   # executable, precompiled libraries, proof
export PYTHONPATH=$PWD/lean/python:$PWD/build/python
P=PATH/TO/z3test/regressions/smtlib-sample/QF_IDL/non-incremental/QF_IDL/Averest/binary_search/BinarySearch_safe_bgmc002.smt2
D=lean/checker/demo
```

`P` can be any unsatisfiable problem over Booleans, integer difference logic (QF_IDL) or
linear real arithmetic (QF_LRA), for example the `boolean_*.smt2` and `lra_*.smt2` files in
z3test `regressions/proofs/lean`. Applications of uninterpreted functions with Int, Real and
Bool arguments and an Int or Real value may occur in the terms: an application is a node of the
graph, valued by an interpretation of its function symbol at the values of its arguments
(`Funs` in `Basic.lean`), and a term of its own in the linear forms. Congruence is a step of
its own (`c`, `congrLit` in `Check.lean`): a clause with the positive literal of an equality of
two applications of one function symbol, both Int-valued or both Real-valued, whose arguments
are equal pairwise: one node twice, or two terms with linear forms whose equality has the key
`true` or the key of a premise (the complement of another literal of the clause), so `x = y`,
`y = x` and `x + 1 = y + 1` all serve for the arguments `x` and `y`; or two formulas with one
truth value (`propsEq`): they have one key (`x = y` and `y = x`, `x <= y` and `y >= x`), or
both keys are true under the premises (the key of a premise, or the constant `true`), or the
complements of both are. A formula here is a node of any formula kind but `ite`
(`Node.isProp`): its value is 0 with its truth value, so one truth value is one value, while
an `ite` has the value of a branch, and the graph does not say that a branch is a formula.
Nothing else relates an
application to its arguments. Z3 logs a congruence lemma with the hint `euf` and one `cc` term
per congruence; `z3cert.py` (`Normalizer.congruence`) writes a `c` step for each `cc` over an
uninterpreted function, with the argument equalities that no premise states derived by linear
steps (transitivity is a Farkas sum) over equality nodes it adds to the graph, and with the
literals of the lemma that make two Bool arguments both true or both false (Z3's congruence
closure merges an assigned Bool term with `true` or `false`). For `ite` arguments, congruence
also compares spellings that differ by negating the guard and swapping branches, or by removing
one double negation from either branch. Both negation references in a branch must be backward
and the underlying node must be a formula, so the full value is preserved (`iteArgsEq`).
Matching only the truth key would not check the numeric part of an `ite` with a term branch.
Not covered: general `ite` equivalences, Bool arguments that
are equal by a congruence of their own while neither truth value is known (`f (= x 12)` against `f (= z 12)`
under `x = z`), and congruence with a Bool-valued conclusion. Bool-valued uninterpreted
applications are `fb` formula nodes: their truth value is whether the interpretation returns
1 at the given arguments (any predicate can be represented by returning 1 or 0). The
checker treats each such node as an atom in propositional steps, including Tseitin clauses.

To Z3's congruence closure an equality atom is an application of `=`, and a congruence of two
atoms that a refutation has used ten times becomes a clause of its own (dynamic
Ackermannization): `(not (= a b))` or `(= (= c a) (= c b))`, hint `(euf (= a b) (not I) (cc
I))` for the conclusion `I`, an equivalence of two formulas that Z3 then uses through its gate
clauses. This needs no step of its own, and no `c` step either
(`Normalizer.equality_atoms`): with `P` the other literals and `E`, `F` the two atoms, `P or
(not E) or F` and `P or E or (not F)` are linear lemmas (transitivity with one disequality: `s`
steps), `I or E or F` and `I or (not E) or (not F)` are tautologies by the key of the
equivalence (`t` steps), and two unit propagations give the lemma. Z3 leaves a premise that is
true at level 0 out of the logged clause and keeps it in the hint (`(infer I (euf (= a b) (not
I) (cc I)))`; in untrimmed logs, Z3 keeps the clause whole in trim mode): then the clause the hint
lists is derived this way and the logged clause follows from it by unit propagation. Nothing
is asserted and the hint is not believed: whichever clause is tried is derived by these
checked steps, so a clause that is no congruence has no such linear lemmas and stays a failed
step, and a premise the hint names that is no unit leaves the logged clause underived. Not
read: atoms over formulas (an equivalence of two equivalences) and an equivalence with a
negated side.

Z3 rewrites the terms of the input before its sat.smt core sees them, and the log has the
rewritten terms: `(f (+ y 1))` of the input is `(f (+ 1 y))` in the log, `(- x y)` is `(+ x (*
(- 1) y))`. A linear term is its linear form to the checker, but an application is a node, a
term of its own for each spelling of its arguments, so the log's clause over `(f (+ 1 y))` has
another key than the assertion. `z3cert.py` reads an application of the log as the first
application of that function whose arguments have the same linear forms (constants included,
over the applications inside read the same way; a formula argument by its key), which is the
input's when the input has one (`Normalizer.representative`): the clause is then the assertion
by its key, an `a` step. The assertions themselves are read as they are spelled, so an input
that spells one application in two ways, `(f (- x y))` in one assertion and `(f (+ (- y) x))`
in another, has two nodes, and the log's clause over the first does not follow from the
assertion over the second by keys. There the normalizer writes a `c` step for the equality of
the two, which needs no premise when the arguments have one linear form (for arguments that
have one form only over applications spelled two ways, the equality of the arguments is a
linear step from the equalities of those, and the premise), and derives the clause from the
assertion and these equalities by its case search with linear lemmas
(`Normalizer.respelled_assumption`). Nothing of this is believed: the reading only chooses
which nodes the steps are written over, and the checker checks each step over the nodes it
names. The reading is not right for every log. Z3 keeps some spellings apart, a sum of
variables in another order (`(f (+ x y))` and `(f (+ y x))`) and `(mod x 3)` against `(+ x (*
(- 3) (div x 3)))`: its log has both applications and relates them by lemmas of its own (`comm`
and `cc` hints, the definition of `mod`), from which the normalizer writes congruence steps.
With both read as one node such a lemma is `(= A A)`, and a later congruence, array or
input-clause step over the input's other spelling is not justified. If neither run with
respelling is justified and either used it, `z3cert.certificate` retries with both the log
reading and `respelled_assumption` disabled. It takes the first justified result. This can
cost up to four runs, including retries without `unit_resolved_assumption`. The fallback
does not combine respelling for one application with Z3's own lemma for another.
Not covered either: Bool arguments spelled in another order (`(k (or p q))` against `(k (or q
p))`: two keys), arguments that differ by an `ite` with a flipped condition, and stores that Z3
rebuilds.

Equality chains are a step of their own too (`e`, `chainLit` in `Check.lean`): a clause with the
positive literal of an equality `x = y` whose sides are linked by a path `x = t1`, `t1 = t2`,
..., `tk = y`, each link a pair that `argsEq` would accept as one pair of arguments (one node
twice, linear forms equal as they stand or by a premise, two formulas with one truth value), so
`r = 1` and `q = r` give `q = 1` with no Farkas sum and no split. The line is `e ID LITS`, with
no hint: `z3check` finds the path itself, a breadth-first search over the equalities the
clause's negative literals state, then, when that finds none, also between any two of their
sides that are equal by a premise (`y + 1` to `z` under `y = z - 1`). The search is not trusted
(`chainPath`): the path it returns is checked link by link (`linksEq`), and the soundness proof
(`chainLit_sound` in `Proof/Chain.lean`) holds for any path. `z3cert.py` does not write `e`
steps yet, and `refcheck.py` does not read them; `checker/demo/Chain.lean` checks hand-written
certificates with them (`chain/`), run as `RouteB.lean` is below.

Uninterpreted sorts (`(declare-sort U 0)`) need nothing of the checker, whose graph
has no sorts: `z3cert.py` writes a constant of a sort as an integer variable of its own (`iv
NAME SORT`, one node for each name and sort) and a function to a sort as an integer-valued
application (`fi`; the function number is one name and signature, the sorts by name), so an
equality lemma over a sort is a linear step and a congruence a `c` step (see "What the theorem
does not cover" for why integers will do). Array variables read with `select` need nothing of
the checker either: `z3cert.py` reads an array sort as a sort of its own (`iv A (Array Int
Int)`) and `(select A i)` as the application of a function `select` of that sort of which
nothing is known, which is how Z3 reasons about them too when the input builds no array (the
congruences of `select` are `c` steps). `(store a i v)` is the application of a function
`store` of the array sort, and the two read-over-write axioms are a step of the checker (`w`,
`storeLit` in `Check.lean`). What the step rests on is a formula of the graph, the node `arr
SEL STO`: the function symbols `SEL` and `STO` are the `select` and the `store` of arrays
(`ReadOverWrite` in `Basic.lean`: for every array `a`, indices `i..` and value `v`, the read of
`STO a i.. v` at `i..` is `v`, and at any other indices `j..` it is the read of `a` there).
`z3cert.py` writes that node for each array sort with a `store` and asserts it (an `A` line
after the input's assertions), and a `w` step names the assertion, as an `a` step names its
assertion. The step accepts a clause with the positive literal of an equality, in either
order, of a read `SEL [S, j..]` of a written array `S = STO [a, i.., v]` (below the read, and
Int-valued, as an array is) with either
`v`, when every `j` is the `i` at its place (one node twice, or equal as a congruence step
compares arguments) and, under an Int-valued read, `v` has an integer-valued linear form (an
Int-valued application is its function's value rounded down); or `SEL [a, j..]`, Int-valued as
the read is, when for some place the disequality of `i` and `j` has the key `true` (two
numerals, `x` and `x + 1`) or the key of a premise (the complement of another literal of the
clause, the `i = j` of Z3's lemma). Two indices are told apart by their linear forms only
(`argsDiff`), so the second axiom at a Bool index (`(Array Bool Int)`: `p` and `q` with
`(not (= p q))`) is not accepted, and a refutation that needs it has a failed step (`array
lemma not justified`); two Bool indices with one truth value are equal for the first axiom, as
for a congruence. Z3 logs each instance as a lemma with the hint `array`,
and leaves `i = j` out of the clause when it is false at level 0: `z3cert.py`
(`Normalizer.read_over_write`) writes the `w` step for the logged clause, or else for the
negated literals of the hint, or for the hint's own, whichever the test accepts, then the
logged clause by unit propagation. Extensionality needs nothing of the checker. Z3 decides
that two arrays `a` and `b` are equal by naming an index where they would differ, the term
`((_ array-ext 0) a b)` (one term for each index of an array of several, `(_ array-ext 1)`
and so on), and logs the lemma `a = b` or `(select a k) != (select b k)` at that index `k`
with the hint `array`. `z3cert.py` reads the term as the application of a function of the
array sort and the place (as `select` and `store`, no declared function), and for two array
terms of the input it adds the instance `(or (= a b) (not (= (select a k..) (select b
k..))))` to the graph and asserts it, after the input's assertions and the `arr` nodes
(`Graph.extensionality`). The lemma is then an `a` step that names that assertion (the
checker tests that the assertion implies the clause, as for an input clause), and the logged
clause, where Z3 left `a = b` out, follows by unit propagation
(`Normalizer.extensionality`). What is asserted is an instance, never an axiom over all
arrays of a sort, and only for terms of the input, never for one that only the log has: see
"What the theorem does not cover" for both. A lemma about any other two arrays is a failed
step (`array lemma not justified`). Constant arrays, `map`, lambdas and arrays with Bool
elements are refused (`unsupported`): each needs an axiom of its own, and none is taken on
trust. `z3cert.py` reads `(_ BitVec 1)` constants, projection with `(_ bit2bool 0)`, and
equality between such constants as Boolean variables, their values, and equivalence.
`z3check` uses its existing Boolean rules. Other bit-vector terms and unsupported sorts,
including datatypes and parametric uninterpreted sorts, are refused. Linear integer
arithmetic (QF_LIA) is checked as far as Farkas
sums of integer atoms go: the key of an integer atom is divided by the gcd of its coefficients,
its constant rounded (`Lin.tighten`: `3x - 3y <= 2` and `x - y <= 0` are one key, `2x + 6y = 5`
is false), which covers the atoms Z3 divides before it logs them and the `cut` lemmas that
round each premise by itself. A lemma that holds only after a sum of several premises is
rounded (a `cut` over `x + y = 3`, `x - y = 2`, whose sum is `2x = 5`; an `euf` or `implied-eq`
lemma that concludes an equality without an integer root, `3y = 12x` and `3 = 3y` give
`3 = 12x`; a Gomory cut) has no key that carries the sum. The checker has no rule for it and
needs none: `z3cert.py` (`Normalizer.rounded`) adds an atom `d.x <= k` to the graph, a node no
assertion mentions, and writes the lemma as two Farkas steps, one over the lemma and the atom
and one over the lemma and its complement, and a unit propagation; the rounding is in the key
of the atom's complement, `d.x >= k + 1`. The atom is a sum of the premises' equalities that
has no integer root (integer elimination), or a bound that the equalities round (`x = 4y` and
`1 <= x + 4z <= 3` give `y + z <= 0`), or else a bound `x <= k` of a variable with a
fractional value in a rational solution, and then each side may need atoms of its own (branch
and bound, at most 256 atoms for a lemma and 32 on a branch). A lemma the search does not
refute is an unjustified step and the certificate is rejected; that is the case of a lemma
that rounds a sum of several bounds, none of them tight, over unbounded variables.
Integer `div` and `mod` by a numeral that is not 0 are nodes of the graph, `div A K` and
`mod A K D`, valued by Euclidean division (`value` in `Basic.lean`: Lean's `/` and `%` on
`Int`, which is what SMT-LIB defines: `x = k * (div x k) + (mod x k)` and
`0 <= (mod x k) < |k|`). For an argument with an integer-valued linear form, the quotient is
an integer term `q` of its own with the definition `k * q <= a` and `a <= k * q + |k| - 1`
(`divInfo` in `Keys.lean`), and a `d` step checks a clause against it, as for an arithmetic
`ite`. The remainder is the linear form `a - k * q`, where `q` is the quotient node `D` its
node line names; the checker looks `D` up (`modLin`: the node `div A K`, below the remainder
and above `A`), and a remainder that names anything else is a term nothing is known about. So
the lemmas Z3 logs for a quotient or a remainder with the hint `arith` are a tautology (the
identity) and two `d` steps (the bounds of the remainder), and the bounds Z3 derives from them
are linear lemmas over the quotient's two bounds as unit clauses (`d` steps;
`Normalizer.quotient_definition`). Z3 reorders sums, so `z3cert.py` reads a quotient of the
log that is not a node of the input as the input's quotient by the same divisor whose
argument has the same linear form, and failing that as one by another divisor
(`Normalizer.quotient_argument`). A divisor that is 0 or not a numeral is refused by
`z3cert.py` (`unsupported divisor`), and a node with the
divisor 0 by the parser: SMT-LIB leaves `(div x 0)` open, and Lean's `x / 0` is 0. Not
covered: `rem`, `abs`, and inputs that Z3 decides before it logs anything (`(> (mod x 3) 2)`:
the log is `(assume false)`, an obligation).
A product of two or more Int terms is a node of the graph, `prod A B..`, valued by the product
of the values of its factors (`value` in `Basic.lean`) and an integer term of its own in the
linear forms, so a refutation that is linear in its products (`x * y >= 4` against `x * y <=
3`) needs nothing more. `z3cert.py` (`mul_node`) writes one node for the ways Z3 writes one
product: the numeral factors and the scales of scaled factors go into a `* Q` around the
node, the factors of a factor that is a product are spliced in, and the factors are sorted; a
factor that is a sum stays one factor. One step relates a product to its factors (`m`,
`prodOk` in `Check.lean`): an equality `P = 0` that is a premise of the clause (the
complement of a literal), multiplied by a term node `T`, is the equality `P * T = 0`, and the
clause has a literal with that key. The line is `m ID LITS ; T W..`: for each term `c * a` of
`P`, in the order of its key, the next `W` is the node of `a * T`, which the checker tests by
the factors (`factors`: those of a `prod` node, or the node itself): those of `W` are those of
`a` and those of `T`, in any order. The node of `a` has to have an integer-valued linear form
(its variable in `P` is then its value), `W` and `T` linear forms without a denominator, and
the constant of `P` is multiplied by the form of `T`. The checker makes no node: a product
that the graph does not have is not in a key. Z3 logs this lemma with the hint `nla` when its
search gives a factor a value (`(not (= x 2))` or `(= (+ (* x y) (* (- 2) y)) 0)`; the hint's
polynomial refutation is not read) and as a congruence of `*` with the hint `euf` (`(not (= x
z))` or `(= (* x y) (* z y))`); `z3cert.py` (`Normalizer.product`) looks for `T` among the
terms of the clause's equalities and their factors and names the nodes. Not covered: the
other lemmas of Z3's nonlinear solver (a product of two bounds, signs, monotonicity: `nla`
with premises, `nla-unsupported`, `nlsat-assumed`, and the `cut` lemmas that need one), a
factor that is a sum equal to a numeral (`x + z = 2` for `(x + z) * y`), two congruences of
`*` in one lemma, and products of Real terms (see below). Other
theories are not supported yet: `z3cert.py` stops with `unsupported operator` or
`unsupported sort`, and at a quantifier with `unsupported term`.
Each run writes `ex.*` into `D`, overwriting the
previous one.

Make the certificate (Python, untrusted; both checks below read it):

```sh
python3 lean/checker/z3log.py build/z3 $P $D/ex                # Z3 clause log -> ex.log, ex.trim.log
python3 lean/checker/z3cert.py $P $D/ex.trim.log $D/ex.cert     # normalize -> ex.cert
```

Check it with the Python reference checker:

```sh
python3 lean/checker/refcheck.py $D/ex.cert
# checked in 0.0s: empty clause derived; steps {('a', True): 3, ('r', True): 16, ('t', True): 1529}
```

Check it with the compiled Lean checker, the executable `z3check`:

```sh
lean/.lake/build/bin/z3check $D/ex.cert
# empty clause derived; steps checked 1548, failed 0, obligations 0
```

Or obtain a theorem inside Lean, without trusting the executable. `checker/demo/RouteB.lean`
proves, by `native_decide` and `check_unsat`, that the assertions in `ex.cert` (next to it) are
unsatisfiable:

```sh
cd lean; L=.lake/build/lib/lean; X=$([ "$(uname)" = Darwin ] && echo dylib || echo so)
lake env lean $(for m in Basic Keys Check Parse; do echo --load-dynlib=$L/z3__proofs_Z3Checker_$m.$X; done) checker/demo/RouteB.lean
# 'unsat' depends on axioms: [propext, Classical.choice, Quot.sound, accepted._native.native_decide.ax_1_1]
```

This adds the `native_decide` axiom (the Lean compiler is trusted). `Z3Checker` is built with
`precompileModules`, and the `--load-dynlib` flags make `native_decide` run the checker as
native code (shared libraries: `.dylib` on macOS, `.so` on Linux); a module built by `lake`
that imports `Z3Checker` loads them itself. Without them
Lean interprets the checker, about 40 times slower (PO4-10-PO4: 168 s instead of 4.7 s). Kernel
`decide` does not work: the checker uses primitives the kernel does not reduce (string
operations, hashing).

## What the theorem does not cover

The assertions are the certificate's graph. That this graph is the SMT-LIB input is not
proved: the normalizer builds it from Z3's parse of the input (`from_z3`: a node for each
term, read from z3's handle by its declaration kind, its arguments and, where the operator
does not give it, its sort; never from how z3 prints it). The normalizer reads `to_real`
as the same rational value as its Int operand and uses the original sorts for overload
selection. It does not erase `to_int`, which changes the value.

Real variables and Real-valued functions range over the rationals. For linear arithmetic
this loses nothing: a set of linear constraints with rational coefficients that has a real
solution has a rational one, so the assertions are unsatisfiable over the reals as well. With
functions the same holds: keep from a real model the truth values of the Boolean terms and the
values of the Int-sorted terms (applications included), and which Real-sorted terms are equal.
What remains are linear constraints with rational coefficients on the Real-sorted variables and
applications, the equalities and disequalities between arguments among them, and a rational
solution of all of them gives the functions consistent rational values on the finitely many
arguments that occur. (This argument is not formalized.)

A product of Int terms keeps this argument: its value is among the values of the Int-sorted
terms, which are kept. A product of two Real terms does not: `u * u = 2` has a real solution
and no rational one, so "no rational assignment" would say less than SMT-LIB's `unsat`.
Products of Real terms are therefore outside the checker, on both sides: `z3cert.py` refuses
an input or a log with one (`unsupported product of Real terms`), and `check` derives nothing
from a certificate with a `prod` node that has a factor without an integer-valued linear form
(`productsInt`: every step counts as failed), whatever its steps are. `z3check` and
`refcheck.py` end their summary of such a certificate with `refused: a product with a factor
that is not integer-valued`. The two tests are not the same one. `z3cert.py` goes by the sort
of the product (Z3's sort of the term in the input, the sort the log declares for it), not by
the sorts of the factors' nodes: an Int and a Real term of one form, `(ite p 1 2)` and `(ite p
1.0 2.0)`, are one node. The checker goes by the linear forms of the factors, and its test is
the one that the theorem rests on: a log that declares a product of Real variables as an Int
term gets a `prod` node from `z3cert.py` and a refusal from `check`.

An element of an uninterpreted sort is an integer in the certificate (an `iv` node, an `fi`
application). For a refutation this loses nothing. A quantifier-free input uses a sort only
through `=`, `distinct`, `ite` and uninterpreted functions and constants; `z3cert.py` reads
nothing else over a sort, and no sort that is not uninterpreted. From a model of the input,
map the finitely many elements that the input's terms denote to distinct integers, one map
for each sort, and give each function the same values on the tuples of arguments that occur
(anything elsewhere). Equalities between terms of a sort keep their truth values, so the
result is a model of the graph; no model of the graph means no model of the input. This is
about the reading of the graph, like the argument for the reals above, with which it
composes (elements first), and it is not formalized. It needs two constants, or two
functions, of the input to be two nodes, or two numbers: SMT-LIB lets one name be declared at
several sorts, so `z3cert.py` makes a variable of a name and its sort, and a function number
of a name and its signature with the sorts by name, and refuses an input in which one name
stands for two sorts (the instances of a parametric sort, as Z3 prints them). A sort is read by
its kind in Z3, never by how it is printed: only Bool, Int, Real, an uninterpreted sort and an
array sort are sorts of the graph, and a term or a function over any other sort is refused
where it is met. (A declared sort may be named `Array(Int, Int)` or `BitVec(2)`, which is how
Z3 prints the array and the bit-vector sort; were the printed text the name, a constant of the
declared sort and one of the array sort would be one node.)

An array is an element of a sort of its own in the certificate, `select` a function over that
sort and `store` a function to it: one sort for each array sort, one `select` and one `store`
for each. Of `select` alone nothing is said. Where an array sort has a `store`, the
certificate asserts the node `arr SEL STO`, which holds of an interpretation exactly when its
two functions satisfy the two read-over-write axioms (`holds_arr`, `ReadOverWrite`), so the
theorem then says: no model of the input's assertions in which these two functions are the
`select` and the `store` of arrays. That assertion is part of the reading, like the rest of
the graph: the checker's proof does not show that it is the right thing to assert, only that
every `w` step follows from it. It is the right thing because a model of the input gives a
model of the graph in which it holds. `ReadOverWrite` asks for the two axioms at every
argument the two functions can be given, not only at the arrays, index tuples and elements of
an array sort: at index lists of every length, at values as `value` gives them (a number and a
truth value each; the value written counts by its number), and at an `a` that is no array's
number. So take the arrays of the model, with elements and indices already numbers (the
arguments for sorts above and for the reals; a Bool index is its truth value), as functions
from all lists of such values to numbers: an array of the model is 0 at every list that is no
index tuple of its sort. Close the finitely many arrays that the input's terms denote under
writing any number to one cell, at any list, which gives countably many functions; number
them, each array an integer of its own, and give an array variable the number of its array.
Let the `store` function write a cell of the array with the given number (of some fixed array
when the first argument is no array's number: no integer, another integer, or with the truth
value `true`) and return the result's number, and let `select` read a cell of the array found
the same way. Then `store` and `select` terms have the values the model gives them (writing a
cell and extending by 0 commute), equalities between arrays keep their truth values (one
array, one number), the other functions keep their values on the arguments that occur, and
the two axioms hold at every argument, as `ReadOverWrite` asks. (This argument, that the
models of the input are kept, is not formalized. What Lean does check is that the assertion
can hold at all: `readOverWrite_model` in `Proof/StoreModel.lean` gives one interpretation in
which every pair of a `select` and a `store` symbol satisfies `ReadOverWrite`, with an array
the numbered list of its writes; so the theorem is not empty for a certificate with `arr`
nodes on their account.) An application has a number for its
value, so an array with Bool elements cannot be read this way (two stores that differ in the
truth value written would be one number), and `z3cert.py` refuses it. It reads nothing else
over an array but extensionality (the next paragraph): an input with a constant array, a
lambda or `map` is refused, not read with those terms dropped or taken for one of their
arguments. What is lost is completeness only. In `z3cert.py` an
array sort is the tuple of its parts (index sorts, value sort), each a sort of the graph,
and an uninterpreted sort is its name, a string: `(Array Int |my sort|)` and `(Array Int my
sort)`, an array of two indices, are two tuples, and no sort an input declares (`|(Array Int
Int)|`) is an array sort. The `select` and the `store` of an array sort are function numbers
of their own kind, whatever functions named `select` and `store` the input declares (Z3 lets
none have the builtin's argument sorts; one over an array sort and other sorts, `(declare-fun
select ((Array Int Int) Bool) Int)`, is that declared function, in the input and in the log),
and only the builtin pair of an array sort is asserted to satisfy the axioms. A declared sort named as Z3 prints an array sort of the same input
(`|Array(Int, Int)|`) is still refused.

Extensionality is in the certificate as assertions too, one for each pair of arrays whose
lemma the log has: `(or (= a b) (not (= (select a k..) (select b k..))))` with `k..` the
terms `((_ array-ext I) a b)`, applications of a function of the array sort and the place
`I` that is no declared function (an input may declare `|(_ array-ext 0)|`; Z3 lets none
declare `array-ext`). Like `arr SEL STO` the assertion is part of the reading, and the
checker's proof says only what follows from it. It is the right thing to assert because a
model of the input gives a model of the graph in which it holds: the arrays of the model are
functions, two that are not equal differ at an index tuple, and such a tuple is what the
terms `k..` are by Z3's documentation (`Z3_OP_ARRAY_EXT`: "an index, such that the arrays are
different if they are different on the index") and to the core that writes the clause log
(`sat.smt`). An input may state them (the unit tests of the Lean Proof Checker do; no SMT-LIB input
does), and is then read with that meaning: the theorem for such an input is about the models
in which the function is that. Z3's default solver does not always take a stated term so. It
leaves it a free function until it decides whether the two arrays differ, and answers `sat`
on `(= (select A 0) 1)`, `(= (select B 0) 2)`, `(= (select A k) (select B k))` with `k` the
index of `A` and `B`, which has no model as read here and which this route certifies
`unsat` on Z3's own clause log
(`test_an_index_stated_by_the_input_is_where_its_arrays_differ`). For any other input, give
the function such a tuple's component at every two arrays that differ. In the model of the graph described above the
terms `a` and `b` have the numbers of their arrays, `(= a b)` its truth value, the reads the
values at the tuple, and the function its values on the arguments that occur, so the
instance holds. (An index of a Real sort is a Real-sorted application as any other in the
argument for the reals above. Not formalized, as the rest of this section.) To Z3 the index of `a` and `b`
is that of `b` and `a`; here the two are two terms, an instance has the terms of its pair in
one order, and nothing rests on their being equal: a refutation that needs it has a failed
step.

Two restrictions make that argument hold, and `test_proof_to_lean_checker_extensionality.py`
has what goes wrong without each. Only instances are asserted, not a formula about the
function symbols as `arr SEL STO` is: `ReadOverWrite` holds at index lists of every length
and at every value, so under it a write at a list that is no index tuple of the sort gives
an array with another number that reads the same at every index tuple, and an axiom "two
arrays with the same reads at every index tuple are equal" would have no model beside it
(the theorem would be empty, and a certificate could derive `false` from the two). And the
instances are over terms of the input only, which `z3cert.py` decides where it makes the
instance, not where it reads the log. The log is not trusted, and its terms are not
sort-checked (the graph has one node for `1` and `1.0`): `(store A 0.5 5)` over an array from
Int is a store node. With the instance for that node and `A` asserted, the index where the
two differ is an integer, read-over-write gives equal reads there, so the two are equal and
`A` holds 5 at 1/2; the same with 6 refutes any input. A term of the input has the sorts Z3
checked, and its value in the model above is the number of an array of the input's model,
for which the instance is true. (Z3's parser takes `(store A 0.5 5)` in an input, as `(store
A (to_int 0.5) 5)`. `z3cert.py` refuses `to_int`; were it read one day, it has to be read as
a function, never as its argument, or the store at 1/2 is a term of the input.) What this
costs is completeness: a lemma about an array that Z3 built while simplifying the input, and
that the input does not have, is not justified. An instance that a lemma asks for and that
does not justify it is taken back, so a certificate asserts an instance only where a step
names it.

An application's function is a number in the certificate, and the congruence step identifies
applications by it; the name after ` ; ` on its node line is for the reader. `z3check` refuses
(a parse error) a certificate in which one number has two names, so that two applications the
reader sees under different names are never one function to the checker. The name is all the
text after the first ` ; ` of the line. Two numbers may share a name (overloads). The check is
on names only: the graph has no sorts, so one number applied to an Int variable here and to a
Real variable there, which a reader may take for two overloads of one name, is one function to
the checker. `z3cert.py` gives each name and signature its own number. That a number stands
for the function of the input its name says is, like the rest of the graph, the normalizer's
work.
