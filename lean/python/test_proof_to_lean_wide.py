############################################
# Copyright (c) 2026 Microsoft Corporation
#
# End-to-end tests for wide n-ary Boolean connectives: certificates through
# both cores, Lean reconstruction, and kernel checks with the pinned Lean
# toolchain. SMT-LIB benchmarks routinely assert conjunctions and
# disjunctions over hundreds of operands (for example the QF_UF benchmark
# NEQ004_size4 in z3test's smtlib-sample asserts one conjunction of 338
# literals); every operand count Z3 solves must be certified, not only the
# small ones.
############################################
from collections import Counter
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean import make_certificate
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Above Lean's default maxRecDepth (512) for the right-nested And/Or chain a
# connective of this many operands renders to; each case below is solved by
# Z3 in milliseconds.
WIDTH = 260
# The clause log eliminates every conjunct of an asserted conjunction, so its
# Lean check is the most expensive; this width is already rejected today.
CLAUSE_LOG_CONJUNCTION_WIDTH = 200
# Outlined, the proof steps project the assertions out of one conjunction;
# at this many assertions a right-nested conjunction exhausts maxHeartbeats
# (isDefEq on the chain of 600 projections), a balanced one checks in 20 s.
OUTLINED_WIDTH = 600
# The widest conjunction that is not defined in chunks, and outlined when
# every operand is eliminated: its lemmas bind its tails.
OUTLINED_TAIL_WIDTH = proof_to_lean._CHUNKED_OPERANDS
# Below _OUTLINE_PROOF_STEPS proof steps when every operand is eliminated
# (three per operand), so the steps are checked in the theorem itself.
INLINE_CHAIN_WIDTH = 150
# Its middle operand, the one refuted, lies past the first tail.
LOCAL_TAIL_WIDTH = 80


def wide_conjunction(width):
    """(and p0 ... p(n-1)) refuted by the negation of its middle operand."""
    source = "".join("(declare-const p%d Bool)\n" % index for index in range(width))
    source += "(assert (and %s))\n" % " ".join("p%d" % index for index in range(width))
    source += "(assert (not p%d))\n(check-sat)\n" % (width // 2)
    return source


def implication_chain_conjunction(width):
    """(and p0 (=> p0 p1) ... (not p(n-2))): the refutation eliminates every operand."""
    source = "".join("(declare-const p%d Bool)\n" % index for index in range(width - 1))
    operands = ["p0"] + ["(=> p%d p%d)" % (index, index + 1) for index in range(width - 2)]
    source += "(assert (and %s (not p%d)))\n(check-sat)\n" % (" ".join(operands), width - 2)
    return source


def wide_disjunction(width):
    """(or p0 ... p(n-1)) refuted by one negated unit per operand."""
    source = "".join("(declare-const p%d Bool)\n" % index for index in range(width))
    source += "(assert (or %s))\n" % " ".join("p%d" % index for index in range(width))
    source += "".join("(assert (not p%d))\n" % index for index in range(width))
    return source + "(check-sat)\n"


def shared_units_among_assertions(unused, links=150, uses=6):
    """A chain of clauses whose every unit is used by the next `uses` of them, among `unused` other assertions.

    The shape of the QF_IDL benchmark 20210312-Bouvier/vlsat3_c27 in z3test's
    smtlib-sample, reduced: its refutation uses 579 of 15,332 assertions, and
    its outlined lemmas name one another 316,556 times. Here p0 to p(uses-1)
    are asserted, each clause derives the next unit from the `uses` before
    it, and the last unit is refuted; a unit used more than once is a lemma
    of its own, named by every lemma that uses it. The other assertions,
    fresh atoms, stand before and after the chain.
    """
    source = "".join("(declare-const p%d Bool)\n" % index for index in range(links + uses))
    source += "".join("(declare-const q%d Bool)\n" % index for index in range(unused))
    source += "".join("(assert q%d)\n" % index for index in range(unused // 2))
    source += "".join("(assert p%d)\n" % index for index in range(uses))
    source += "".join("(assert (or %s p%d))\n" % (
        " ".join("(not p%d)" % (index + offset) for offset in range(uses)), index + uses) for index in range(links))
    source += "(assert (not p%d))\n" % (links + uses - 1)
    source += "".join("(assert q%d)\n" % index for index in range(unused // 2, unused))
    return source + "(check-sat)\n"


def wide_uf_conjunction(width):
    """A conjunction of predicate applications over an uninterpreted sort, as in NEQ004_size4."""
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun P (U) Bool)\n"
    source += "".join("(declare-const a%d U)\n" % index for index in range(width))
    source += "(assert (and %s))\n" % " ".join("(P a%d)" % index for index in range(width))
    source += "(assert (not (P a%d)))\n(check-sat)\n" % (width // 2)
    return source


def wide_uf_disjunction(width):
    """A disjunction of equalities over an uninterpreted sort, each refuted by a unit disequality."""
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n"
    source += "".join("(declare-const a%d U)\n(declare-const b%d U)\n" % (index, index) for index in range(width))
    source += "(assert (or %s))\n" % " ".join("(= a%d b%d)" % (index, index) for index in range(width))
    source += "".join("(assert (not (= a%d b%d)))\n" % (index, index) for index in range(width))
    return source + "(check-sat)\n"


def guarded_conjunction(width):
    """(or p (and b0 ... b(n-1))) with p and the last operand refuted.

    Z3 assumes the clause (or p b(n-1)), which the exporter ties to the
    first assertion by a cnf lemma: its proof refutes the conjunction from
    the refutation of its last operand.
    """
    atoms = ["b%d" % index for index in range(width)]
    source = "(set-logic QF_UF)\n(declare-const p Bool)\n"
    source += "".join("(declare-const %s Bool)\n" % atom for atom in atoms)
    source += "(assert (or p (and %s)))\n(assert (or p (not %s)))\n(assert (not p))\n" % (" ".join(atoms), atoms[-1])
    return source + "(check-sat)\n"


def last_operands_conjunction(width):
    """(and b0 ... b(n-1)) refuted by a clause over its last two operands: and-elim of both."""
    atoms = ["b%d" % index for index in range(width)]
    source = "(set-logic QF_UF)\n" + "".join("(declare-const %s Bool)\n" % atom for atom in atoms)
    source += "(assert (and %s))\n(assert (or (not %s) (not %s)))\n" % (" ".join(atoms), atoms[-1], atoms[-2])
    return source + "(check-sat)\n"


def distinct_through_ites(count):
    """A distinct over count constants and two ite terms over its last two, equal under a function.

    The shape of the QF_UF benchmark 2018-Goel-hwbench/QF_UF_sokoban.3.prop1_ab_br_max in
    z3test's smtlib-sample (a distinct over 209 constants, the values of
    ite terms): Z3 does not expand a distinct this wide into its pairs but
    logs, for each equality between two of its constants that it meets, the
    lemma (or (not (distinct ...)) (not (= a b))).
    """
    names = ["c%d" % index for index in range(count)]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    source += ("(declare-const p Bool)\n(declare-const q Bool)\n(declare-const x U)\n(declare-const y U)\n"
               "(declare-fun f (U) U)\n")
    source += "(assert (distinct %s))\n" % " ".join(names)
    source += "(assert (= x (ite p %s %s)))\n(assert (= y (ite q %s %s)))\n" % (
        names[-1], names[-2], names[-2], names[-1])
    source += "(assert (= (f x) %s))\n(assert (= (f y) %s))\n(assert (= p (not q)))\n" % (names[0], names[1])
    return source + "(check-sat)\n"


def distinct_with_equalities(count):
    """A distinct over count constants and three clauses, each with an equality between two of them.

    Z3 assumes the negated equalities as units, and one cnf lemma ties
    them to the distinct, which it holds true: the proof projects the
    three pairs out of it.
    """
    names = ["c%d" % index for index in range(count)]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    source += "(declare-const p Bool)\n(declare-const q Bool)\n(assert (distinct %s))\n" % " ".join(names)
    source += "(assert (or p (= %s %s)))\n(assert (or q (= %s %s)))\n" % (names[-2], names[-1], names[-3], names[-1])
    source += "(assert (or (not p) (not q) (= %s %s)))\n" % (names[1], names[-1])
    return source + "(check-sat)\n"


def distinct_with_last_equality(count):
    """A distinct over count constants, and its last two equal."""
    names = ["c%d" % index for index in range(count)]
    source = "(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    return source + "(assert (distinct %s))\n(assert (= %s %s))\n(check-sat)\n" % (
        " ".join(names), names[-2], names[-1])


def boolean_distinct(count):
    """A distinct over count Boolean constants: its pairs are negated equivalences."""
    names = ["b%d" % index for index in range(count)]
    source = "".join("(declare-const %s Bool)\n" % name for name in names)
    return source + "(assert (distinct %s))\n(check-sat)\n" % " ".join(names)


def distinct_or_its_pairs(count):
    """A distinct over count constants or the conjunction of its pairs written out, and its last two equal.

    The two disjuncts are different nodes that read alike: one structure
    to the propositional prover, which refutes it from the last pair.
    """
    names = ["c%d" % index for index in range(count)]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    pairs = ["(not (= %s %s))" % (left, right) for index, left in enumerate(names) for right in names[index + 1:]]
    source += "(declare-const p Bool)\n(declare-const q Bool)\n"
    source += "(assert (or (and (and %s) p) (and (distinct %s) q)))\n" % (" ".join(pairs), " ".join(names))
    return source + "(assert (= %s %s))\n(check-sat)\n" % (names[-2], names[-1])


def wide_resolution(count, cuts, negated=(), false=()):
    """A hand-made certificate: a clause of count literals resolved with the units of the positions in cuts.

    Literal k is pk, (not pk) for k in negated, and false for k in false;
    its unit is (not pk), or pk for k in negated. The first unit resolution
    keeps the other literals in their order (a false literal is cut without
    a unit), the second one resolves them away. Returns (source, certificate).
    """
    literals = ["false" if index in false else "(not p%d)" % index if index in negated else "p%d" % index
                for index in range(count)]
    source = "".join("(declare-const p%d Bool)" % index for index in range(count))
    source += "(assert (or %s))" % " ".join(literals)
    source += "".join("(assert %s)" % ("p%d" if index in negated else "(not p%d)") % index for index in range(count))
    kept = [index for index in range(count) if index not in cuts and index not in false]
    steps = [("unit-resolution", [0] + [1 + index for index in sorted(cuts)],
              "(or %s)" % " ".join(literals[index] for index in kept)),
             ("unit-resolution", [count + 1] + [1 + index for index in kept], "false")]
    return source, make_certificate(source, steps)


def wide_resolution_term(count, cuts, negated=(), false=()):
    """The Lean term of wide_resolution's first resolution, the clause's step named c and the unit of literal k uk."""
    text = proof_to_lean.reconstruct(*wide_resolution(count, cuts, negated, false))
    lets = re.findall(r"^  let (_step_\d+)(?: : .*)? :=\n    (.*)$", text, flags=re.M)
    assert len(lets) == count + 3, len(lets)
    names = {name: "c" if index == 0 else "u%d" % (index - 1) for index, (name, _) in enumerate(lets[:count + 1])}
    return re.sub(r"_step_\d+", lambda match: names[match.group(0)], lets[count + 1][1])


def wide_clause_under_a_unit(count, position=0):
    """One assertion: not b, b or 1 <= x0 or ... or 1 <= x(n-1), and every xi < 1.

    Z3 simplifies the clause under the unit before it logs it, so the
    refutation starts with a unit resolution that cuts b and keeps the count
    bounds, which no unit complements as written. b is the clause's
    disjunct at position (0, first, unless given).
    """
    lines = ["(set-logic QF_LRA)", "(declare-const b Bool)"]
    lines += ["(declare-const x%d Real)" % index for index in range(count)]
    disjuncts = ["(<= 1.0 x%d)" % index for index in range(count)]
    disjuncts.insert(position, "b")
    lines.append("(assert (and (not b) (or %s) %s))" % (
        " ".join(disjuncts), " ".join("(< x%d 1.0)" % index for index in range(count))))
    return "\n".join(lines + ["(check-sat)", ""])


def distinct_under_an_or(count):
    """A distinct over count constants as a disjunct of an assertion whose other disjunct is false, its last two equal.

    Below the root, the sat.smt core ties the distinct d to some_eq, the or of
    its pairwise equalities, by the two alldiff gate clauses (or d some_eq)
    and (or (not d) (not some_eq)). The refutation uses the second one: d
    holds since p is false, and some_eq since the last two constants are
    equal. The reconstruction proves that clause as a def_axiom lemma from d
    and some_eq both held (_distinct_gate_contradiction), each disjunct of
    some_eq refuted by its pair's conjunct of d.
    """
    names = ["c%d" % index for index in range(count)]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    source += "(declare-const p Bool)\n(assert (or p (distinct %s)))\n(assert (not p))\n" % " ".join(names)
    return source + "(assert (= %s %s))\n(check-sat)\n" % (names[-2], names[-1])


def distinct_after_its_pairs(count, denied, flipped):
    """A distinct over count constants below the root, after assertions that write its pairs' equalities.

    Z3 builds the distinct's some_eq from the equality nodes the input already
    has, so the pair at a position for which flipped holds is the disjunct
    (= b a) of some_eq. Denied: the pairs' disequalities, then (or p (not
    d)) and (not p); the refutation builds d from some_eq refuted, by the gate
    clause (or d some_eq). Otherwise (or q e...) of the pairs' equalities,
    (not q), (or p d) and (not p); the refutation refutes some_eq from d by
    (or (not d) (not some_eq)).
    """
    names = ["c%d" % index for index in range(count)]
    equalities = ["(= %s %s)" % ((right, left) if flipped(position) else (left, right))
                  for position, (left, right) in enumerate(
                      (left, right) for index, left in enumerate(names) for right in names[index + 1:])]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    source += "(declare-const p Bool)\n(declare-const q Bool)\n"
    distinct = "(distinct %s)" % " ".join(names)
    if denied:
        source += "".join("(assert (not %s))\n" % equality for equality in equalities)
        source += "(assert (or p (not %s)))\n" % distinct
    else:
        source += "(assert (or q %s))\n(assert (not q))\n(assert (or p %s))\n" % (" ".join(equalities), distinct)
    return source + "(assert (not p))\n(check-sat)\n"


def distinct_denied_before_its_pairs(count):
    """A distinct over count constants denied below the root, then its pairs' disequalities.

    (or p (not d)) and (not p) deny d; the pairs' disequalities, asserted
    after d (so Z3 builds some_eq of the pairs in order, none flipped), refute
    it by the gate clause (or d some_eq): the reconstruction builds d from
    some_eq refuted. Unlike distinct_after_its_pairs(count, True, ...), whose
    pairs come first and which Z3 refutes without the gate clause from about
    24 constants on, this reaches the clause at any width.
    """
    names = ["c%d" % index for index in range(count)]
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join("(declare-const %s U)\n" % name for name in names)
    source += "(declare-const p Bool)\n(assert (or p (not (distinct %s))))\n(assert (not p))\n" % " ".join(names)
    source += "".join("(assert (not (= %s %s)))\n" % (left, right)
                      for index, left in enumerate(names) for right in names[index + 1:])
    return source + "(check-sat)\n"


def true_disjunction_of_false_atoms(count):
    """q equivalent to (or a0 ... a(n-1)), q asserted, and every ai denied.

    Z3 refutes it by the or gate's clause (or (not S) a0 ... a(n-1)) of S =
    (or a0 ... a(n-1)), a def-axiom: S holds since q does, and each disjunct
    is refuted by its unit. Up to 3,200 atoms at least (2026-12-05) the
    refutation uses that clause, its literals in the order of S's disjuncts.
    """
    names = ["a%d" % index for index in range(count)]
    source = "(declare-const q Bool)\n" + "".join("(declare-const %s Bool)\n" % name for name in names)
    source += "(assert (= q (or %s)))\n(assert q)\n" % " ".join(names)
    source += "".join("(assert (not %s))\n" % name for name in names)
    return source + "(check-sat)\n"


def false_conjunction_of_true_atoms(count):
    """q equivalent to (and a0 ... a(n-1)), q denied, and every ai asserted.

    Z3 refutes it by the and gate's clause (or S (not a0) ... (not a(n-1)))
    of S = (and a0 ... a(n-1)), a def-axiom: S is false since q is, and each
    operand holds by its unit. From 3 to 1,600 atoms at least (2026-12-05)
    the refutation uses that clause, S first and then the operands' negations
    in the order of S's operands.
    """
    names = ["a%d" % index for index in range(count)]
    source = "(declare-const q Bool)\n" + "".join("(declare-const %s Bool)\n" % name for name in names)
    source += "(assert (= q (and %s)))\n(assert (not q))\n" % " ".join(names)
    source += "".join("(assert %s)\n" % name for name in names)
    return source + "(check-sat)\n"


def denied_conjunction_of_true_equalities(count):
    """(or p (not (and (= x0 y0) ... (= x(n-1) y(n-1))))), (not p), and every equality asserted.

    The conjunction of equalities over an uninterpreted sort is denied below
    the root; Z3 refutes it by the and gate's clause of the conjunction, as
    false_conjunction_of_true_atoms(n) does (from 3 to 1,600 equalities at
    least, 2026-12-05, the same order of literals).
    """
    source = "(set-logic QF_UF)\n(declare-sort U 0)\n" + "".join(
        "(declare-const x%d U)\n(declare-const y%d U)\n" % (index, index) for index in range(count))
    source += "(declare-const p Bool)\n(assert (or p (not (and %s))))\n(assert (not p))\n" % " ".join(
        "(= x%d y%d)" % (index, index) for index in range(count))
    source += "".join("(assert (= x%d y%d))\n" % (index, index) for index in range(count))
    return source + "(check-sat)\n"


def false_disjunction_of_a_true_last_atom(count):
    """q equivalent to (or a0 ... a(n-1)), q denied, and the last atom asserted.

    Z3 refutes it by the or gate's short clause (or S (not a(n-1))) of S =
    (or a0 ... a(n-1)), a def-axiom: S is false since q is, and a(n-1)
    holds. Its lemma proves S from a(n-1), the last of S's n disjuncts (from
    10 to 32,000 atoms at least, 2026-12-05; from 2,000 atoms on Z3 writes
    the clause's two literals the other way around).
    """
    names = ["a%d" % index for index in range(count)]
    source = "(declare-const q Bool)\n" + "".join("(declare-const %s Bool)\n" % name for name in names)
    source += "(assert (= q (or %s)))\n(assert (not q))\n(assert %s)\n" % (" ".join(names), names[-1])
    return source + "(check-sat)\n"


def denied_disjunction_of_a_true_last_atom(count):
    """(or p (not (or a0 ... a(n-1)))), (not p), and the last atom asserted.

    The or S is denied below the root, and the refutation rests on a cnf
    lemma over the three assertions, the clause (or (not (or p (not S))) (not
    (not p)) (not a(n-1))): its proof derives S from a(n-1), the last of its
    n disjuncts (from 10 to 32,000 atoms at least, 2026-12-05).
    """
    names = ["a%d" % index for index in range(count)]
    source = "(declare-const p Bool)\n" + "".join("(declare-const %s Bool)\n" % name for name in names)
    source += "(assert (or p (not (or %s))))\n(assert (not p))\n(assert %s)\n" % (" ".join(names), names[-1])
    return source + "(check-sat)\n"


def short_or_gate_clauses(certificate):
    """(disjuncts of S, position of a in S) for each def-axiom clause (or S (not a)) of an or S the refutation uses.

    Either order of the two literals."""
    nodes, declarations = certificate["nodes"], certificate["declarations"]

    def name(index):
        return declarations[nodes[index]["declaration"]]["name"]

    seen, stack, found = set(), [certificate["proof"]], []
    while stack:
        index = stack.pop()
        if index in seen:
            continue
        seen.add(index)
        if name(index) == "def-axiom":
            clause = nodes[index]["arguments"][-1]
            literals = nodes[clause]["arguments"] if name(clause) == "or" else []
            if len(literals) == 2 and name(literals[0]) == "not":
                literals = literals[::-1]
            if len(literals) == 2 and name(literals[0]) == "or" and name(literals[1]) == "not":
                disjuncts = nodes[literals[0]]["arguments"]
                negated = nodes[literals[1]]["arguments"][0]
                if negated in disjuncts:
                    found.append((len(disjuncts), disjuncts.index(negated)))
        stack.extend(nodes[index]["arguments"])
    return found


def widest_def_axiom(certificate):
    """The most literals of a def-axiom clause the refutation uses (a node reachable from its root)."""
    nodes, declarations = certificate["nodes"], certificate["declarations"]
    seen, stack, widest = set(), [certificate["proof"]], 0
    while stack:
        index = stack.pop()
        if index in seen:
            continue
        seen.add(index)
        node = nodes[index]
        if declarations[node["declaration"]]["name"] == "def-axiom":
            clause = nodes[node["arguments"][-1]]
            if declarations[clause["declaration"]]["name"] == "or":
                widest = max(widest, len(clause["arguments"]))
        stack.extend(node["arguments"])
    return widest


def longest_run(text, step):
    """The most consecutive repetitions of step in text."""
    return max((len(run) // len(step) for run in re.findall("(?:%s)+" % re.escape(step), text)), default=0)


def fun_nesting(text):
    """The most `fun` terms nested inside one another in one line of text.

    The reconstruction writes each proof term of a lemma on a line of its
    own (a `have`, a let value, a tactic). A `fun` reaches to the
    parenthesis that closes around it, or to the end of its line. Lean
    elaborates and checks each binder under all the ones around it, so its
    cost on a term grows faster than this depth, whatever the term's size.
    """
    deepest = 0
    for line in text.split("\n"):
        opened, level = [], 0
        for match in re.finditer(r"\(|\)|\bfun\b", line):
            token = match.group(0)
            if token == "(":
                level += 1
            elif token == ")":
                while opened and opened[-1] >= level:
                    opened.pop()
                level -= 1
            else:
                opened.append(level)
                deepest = max(deepest, len(opened))
    return deepest


def lemma_texts(text):
    """The th_lemma_* theorems of a reconstructed text, each up to the next declaration."""
    return re.findall(r"^private theorem th_lemma_\d+ .*?(?=^\S)", text, flags=re.M | re.S)


class _WideLeanIntegration(unittest.TestCase):
    def export(self, source, core):
        if core == "legacy":
            return proof_certificate.export_certificate(source)
        return proof_certificate.export_clause_log_certificate(source)

    def check(self, source, core, fragment, width=WIDTH, edit=None):
        """Export, kernel-check once, and return (certificate, axioms of unsat).

        With edit, Lean checks edit(the reconstructed text) instead of the text."""
        certificate = self.export(source, core)
        self.assertEqual(certificate["fragment"], fragment)
        text = None if edit is None else edit(proof_to_lean.reconstruct(source, certificate))
        try:
            text, report = lean_test_support.check(self, source, certificate, text=text)
        except self.failureException as error:
            raise self.failureException("the %s certificate of a %d-operand connective: %s"
                                        % (core, width, error)) from None
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertNotIn("_hyp", statement)
        if ".unsat' does not depend on any axioms" in report:
            return certificate, set()
        axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
        return certificate, {name.strip() for name in axioms.split(",")}


class TestWidePropositionalLegacyCore(_WideLeanIntegration):
    """The legacy proof object: propositional refutations stay axiom-free at any width."""

    def test_wide_conjunction_is_checked_without_axioms(self):
        certificate, axioms = self.check(wide_conjunction(WIDTH), "legacy", "propositional")
        self.assertIn("and-elim", certificate["rule_counts"])
        self.assertEqual(axioms, set())

    def test_wide_disjunction_is_checked_without_axioms(self):
        certificate, axioms = self.check(wide_disjunction(WIDTH), "legacy", "propositional")
        self.assertEqual(certificate["rule_counts"]["asserted"], WIDTH + 1)
        self.assertEqual(axioms, set())

    def test_outlined_wide_disjunction_projects_each_assertion_at_logarithmic_depth(self):
        # Outlined, every proof step receives the assertions as one
        # hypothesis, Inputs, and projects assertion k by field notation.
        # Right-nested, the last of the 601 assertions sat under 600
        # projections and elaborating the chain exhausted maxHeartbeats (as
        # it did for z3test's QF_LIA BART-PT-002/RF-00.smt2, 1,211
        # assertions); balanced, no assertion is more than ten deep: five
        # to its chunk of 32 assertions among the 19, five inside it.
        source = wide_disjunction(OUTLINED_WIDTH)
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0):
            certificate, axioms = self.check(source, "legacy", "propositional", OUTLINED_WIDTH)
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(axioms, set())
        self.assertIn("private structure Inputs", text)
        size = proof_to_lean._INPUT_CHUNK
        full, rest = divmod(OUTLINED_WIDTH + 1, size)  # 18 chunks of 32 and one of 25
        self.assertTrue(full and rest)
        chunks = re.findall(r"^private def Inputs_c\d+ .* : Prop := (.*)$", text, re.M)
        self.assertEqual([chunk.count("formula_") for chunk in chunks], [size] * full + [rest])
        field = re.search(r"^private structure Inputs .* : Prop where\n  all : (.*)$", text, re.M).group(1)
        self.assertEqual(re.findall(r"\w+_c?\d+", field), ["Inputs_c%d" % index for index in range(full + 1)])
        paths = re.findall(r"_inputs\.all((?:\.[12])+)", text)
        self.assertEqual(len(paths), text.count("_inputs."))
        self.assertEqual(len(set(paths)), OUTLINED_WIDTH + 1)
        self.assertEqual(max(path.count(".") for path in paths), OUTLINED_WIDTH.bit_length())

    def check_shared_units(self, unused, heartbeats):
        """Check the refutation among `unused` assertions with each outlined lemma under `heartbeats`."""
        source = shared_units_among_assertions(unused)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(len(certificate["assertions"]), unused + 157)
        text = proof_to_lean.reconstruct(source, certificate)
        proof_to_lean.modules(text, 0, proof_to_lean._MODULE_SIZE)
        lemmas = re.findall(r"^private theorem proof_step_\d+ .*?(?=^\S)", text, flags=re.M | re.S)
        named = [len(re.findall(r"\bproof_step_\d+ _inputs\b", lemma)) for lemma in lemmas]
        # Every unit derived is a lemma that takes the assertions, names
        # the six before it, and projects its clause out of the assertions.
        self.assertEqual(len(lemmas), 154)
        self.assertEqual(Counter(named).most_common(1), [(6, 148)])
        self.assertEqual(sum(named), 893)
        self.assertTrue(all("    (_inputs : Inputs _atoms)\n" in lemma for lemma in lemmas))
        self.assertEqual(text.count("_inputs.all."), 157)
        self.assertEqual(text.count("_inputs."), 157)
        self.assertEqual(len(re.findall(r"^private def Inputs_c\d+ ", text, re.M)),
                         -(-(unused + 157) // proof_to_lean._INPUT_CHUNK))
        marker = "\nprivate theorem proof_step_"
        limited = text.replace(marker, "\nset_option maxHeartbeats %d in" % heartbeats + marker)
        self.assertEqual(limited.count("\nset_option maxHeartbeats %d in\n" % heartbeats), len(lemmas))
        _, report = lean_test_support.check(self, source, text=limited)
        self.assertIn(".unsat' does not depend on any axioms", report)

    def test_lemmas_naming_one_another_do_not_pay_for_the_assertions(self):
        # Inputs was a definition of the whole conjunction of the assertions,
        # and at every `proof_step_N _inputs` Lean's elaborator unfolded it
        # twice, copying the conjunction: QF_IDL vlsat3_c27 (z3test's
        # smtlib-sample; 15,332 assertions, 316,556 such references) took 26
        # s of Lean for each MB of its 128 MB of lemmas and had no verdict
        # after 40 minutes; with Inputs a structure it verifies in 517 s.
        # Here, among 4,157 assertions: as a definition, more than 100 of the
        # 154 lemmas needed more than 240,000 heartbeats each (maxHeartbeats
        # counts thousands), and some more than 320,000. Now every lemma is
        # within 100,000. Lean's default limit, 200,000 thousand, is far above
        # either: what the limit below pins is that a reference to a lemma
        # no longer costs the assertions.
        self.check_shared_units(4000, 160)

    @lean_test_support.slow("19 s of Lean: 16,157 assertions, most of it the theorem's own binders")
    def test_lemmas_among_sixteen_thousand_assertions_stay_within_their_heartbeats(self):
        # Every lemma within 200,000 heartbeats; as a definition more than
        # 100 of them needed over 800,000 each, four times those of 4,157
        # assertions.
        self.check_shared_units(16000, 400)

    def test_projection_of_another_assertion_is_rejected(self):
        # What a projection out of Inputs proves is checked by Lean: through
        # another chunk, or to its chunk's other half, a step proves another
        # assertion than its type says; and so does the theorem's own proof
        # of Inputs with two hypotheses exchanged. Each is a type mismatch,
        # and the text they are made from is accepted: a text Lean rejected
        # for another reason would not show it.
        source = wide_disjunction(70)
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0):
            text = proof_to_lean.reconstruct(source, proof_certificate.export_certificate(source))
        _, accepted = lean_test_support.check(self, source, text=text)
        self.assertIn(".unsat' does not depend on any axioms", accepted)
        self.assertEqual(len(re.findall(r"^private def Inputs_c\d+ ", text, re.M)), 3)
        (use,) = re.findall(r"\n +_inputs\.all\.1\.2\.1\.1\.1\.1\.1\n", text)
        term = text[text.index("(Inputs.mk "):]
        self.assertIn("(And.intro _h0 _h1)", term)
        mutants = {"another chunk": text.replace(use, use.replace(".all.1.2.", ".all.1.1.")),
                   "another assertion of the chunk": text.replace(use, use.replace(".1\n", ".2\n")),
                   "hypotheses exchanged": text.replace("(And.intro _h0 _h1)", "(And.intro _h1 _h0)")}
        for name, mutant in mutants.items():
            with self.subTest(mutant=name), tempfile.TemporaryDirectory() as directory:
                self.assertNotEqual(mutant, text)
                output = Path(directory) / "mutant.lean"
                output.write_text(mutant)
                result = lean_test_support.run_check_lean(output)
                report = result.stdout + result.stderr
                self.assertNotEqual(result.returncode, 0, report)
                errors = [line for line in report.split("\n") if "error:" in line]
                self.assertTrue(errors, report)
                self.assertTrue(all("mismatch" in line for line in errors), report)

    def check_every_operand_eliminated(self, width, outlined):
        source = implication_chain_conjunction(width)
        certificate, axioms = self.check(source, "legacy", "propositional", width)
        self.assertEqual(certificate["rule_counts"]["and-elim"], width)
        self.assertEqual(axioms, set())
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual("private structure Inputs" in text, outlined)
        # No projection starts more than a stride of operands before its own:
        # a tail is a stride past the one before, and an operand at most a
        # stride minus one past its tail. The tails of a conjunction defined
        # in chunks are its tail theorems, applied to the proof projected.
        stride = proof_to_lean._AND_ELIM_STRIDE
        chunked = width > proof_to_lean._CHUNKED_OPERANDS
        tails = re.findall(r"let _tail_\d+_\d+ := _(?:step_\d+|tail_\d+_\d+)((?:\.2)*)\n", text)
        self.assertEqual({path.count(".") for path in tails}, set() if chunked else {stride})
        start = r"_step_\d+|_tail_\d+_\d+|\(proof_step_\d+ _inputs\)"
        if chunked:
            start += r"|\(formula_\d+_t\d+ _atoms (?:_step_\d+|\(proof_step_\d+ _inputs\))\)"
        projections = re.findall(r"\n    (%s)((?:\.2)*)\.1\n" % start, text)
        self.assertEqual(len(projections), width - 1)
        self.assertEqual(max(path.count(".") for _, path in projections), stride - 1)
        theorems = {int(chunk) for chunk in re.findall(r"\(formula_\d+_t(\d+) _atoms ", "".join(
            source for source, _ in projections))}
        self.assertEqual(theorems, set(range(1, (width + stride - 1) // stride)) if chunked else set())
        return text

    def test_outlined_conjunction_with_every_operand_eliminated_is_checked(self):
        # Each operand was projected from the start of the conjunction, one
        # `.2` per operand before it: an outlined lemma eliminating 250 of
        # 600 operands held 94,000 projections and exhausted maxHeartbeats.
        # Then every lemma bound the rest of the conjunction once per 32
        # operands and projected from the nearest of those tails. This
        # conjunction is defined in chunks, so its tails are theorems and
        # no lemma binds one (QF_IDL parity 13.400: 253 lemmas with 25,553
        # such bindings, three quarters of the file's time in Lean).
        text = self.check_every_operand_eliminated(OUTLINED_WIDTH, outlined=True)
        self.assertNotIn("let _tail_", text)

    def test_outlined_lemmas_bind_the_tails_of_a_conjunction_that_is_not_chunked(self):
        text = self.check_every_operand_eliminated(OUTLINED_TAIL_WIDTH, outlined=True)
        self.assertGreater(text.count("let _tail_"), OUTLINED_TAIL_WIDTH // proof_to_lean._AND_ELIM_STRIDE)

    def test_inline_conjunction_with_every_operand_eliminated_is_checked(self):
        text = self.check_every_operand_eliminated(INLINE_CHAIN_WIDTH, outlined=False)
        self.assertEqual(text.count("let _tail_"), (INLINE_CHAIN_WIDTH - 1) // proof_to_lean._AND_ELIM_STRIDE)

    def test_outlined_lemma_binds_tails_after_a_local_premise(self):
        # A conjunction eliminated once is used once, so its proof is a step
        # of the lemma that eliminates from it rather than a lemma of its
        # own: the tails follow that step inside the lemma.
        source = wide_conjunction(LOCAL_TAIL_WIDTH)
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0):
            certificate, axioms = self.check(source, "legacy", "propositional", LOCAL_TAIL_WIDTH)
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(certificate["rule_counts"]["and-elim"], 1)
        self.assertEqual(axioms, set())
        self.assertIn("private structure Inputs", text)
        tail = re.search(r"\n  let _tail_(\d+)_32 := _step_\1(?:\.2){32}\n", text)
        self.assertIsNotNone(tail)
        premise = tail.group(1)
        self.assertNotIn("proof_step_%s " % premise, text)
        self.assertLess(text.index("\n  let _step_%s : " % premise), tail.start())
        self.assertIn("\n    _tail_%s_32%s.1\n" % (premise, ".2" * (LOCAL_TAIL_WIDTH // 2 - 32)), text)

    def test_and_elim_under_a_hypothesis_starts_from_the_tail_theorems(self):
        # Steps written by hand: no proof of Z3's in these tests eliminates
        # from a chunked conjunction under a hypothesis. The conjunction is
        # the hypothesis itself, which the and-elim names by its binder, or
        # a step that follows from one, whose type is inferred. (A premise
        # under hypotheses used to be projected from its start, one `.2`
        # per operand.)
        stride = proof_to_lean._AND_ELIM_STRIDE
        atoms = ["b%d" % index for index in range(WIDTH)]
        conjunction, operand = "(and %s)" % " ".join(atoms), atoms[-2]
        declarations = "".join("(declare-const %s Bool)" % atom for atom in atoms) + "(declare-const p Bool)"
        guarded = "(assert (or (not p) %s))(assert p)" % conjunction
        cases = [
            ("_hyp\\d+", False, declarations + "(assert (not %s))(assert %s)" % (operand, conjunction), [
                ("hypothesis", [], conjunction),
                ("and-elim", [2], operand),
                ("unit-resolution", [0, 3], "false"),
                ("lemma", [4], "(not %s)" % conjunction),
                ("unit-resolution", [5, 1], "false")]),
            ("_step_\\d+", False, declarations + "(assert (not %s))" % operand + guarded, [
                ("hypothesis", [], "p"),
                ("unit-resolution", [1, 3], conjunction),
                ("and-elim", [4], operand),
                ("unit-resolution", [0, 5], "false"),
                ("lemma", [6], "(not p)"),
                ("unit-resolution", [7, 2], "false")]),
        ]
        # Eliminated twice, the conjunction that follows from the hypothesis
        # is a step of its own, a function of the hypothesis that each
        # and-elim applies inside the theorem's application; outlined, that
        # step is a lemma (the text passes that put the application there
        # rewrite the premise's name inside the parentheses).
        shared = (declarations + "(assert (or (not %s) (not %s)))" % (atoms[-1], operand) + guarded, [
            ("hypothesis", [], "p"),
            ("unit-resolution", [1, 3], conjunction),
            ("and-elim", [4], atoms[-1]),
            ("and-elim", [4], operand),
            ("unit-resolution", [0, 5, 6], "false"),
            ("lemma", [7], "(not p)"),
            ("unit-resolution", [8, 2], "false")])
        # Since iter-160 an outlined text binds it once inside the block of
        # the lemma step's premise instead, where the hypothesis is bound
        # (_absorbed_steps), and the and-elims name it ("absorbed"); the
        # outlined lemma is the case of a step no single derivation holds,
        # taken here with no step absorbed.
        cases += [("\\(_step_\\d+ _hyp\\d+\\)", outlined) + shared for outlined in (False, True)]
        cases.append(("_step_\\d+", "absorbed") + shared)
        for premise, outlined, source, steps in cases:
            candidates = (proof_to_lean._derivation_candidates if outlined == "absorbed"
                          else lambda *arguments: ({}, {}))
            with self.subTest(premise=premise, outlined=outlined), \
                    patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS",
                                 0 if outlined else proof_to_lean._OUTLINE_PROOF_STEPS), \
                    patch.object(proof_to_lean, "_derivation_candidates", candidates):
                text, _ = lean_test_support.check(self, source, make_certificate(source, steps))
                self.assertNotIn("_tail_", text)
                self.assertEqual("private structure Inputs" in text, bool(outlined))
                imports = re.findall(r"\n  let _step_\d+ := proof_step_\d+ _inputs\n", text)
                self.assertEqual(len(imports), int(outlined is True))
                self.assertRegex(text, r"\n    \(formula_\d+_t%d _atoms %s\)%s\.1\n" % (
                    (WIDTH - 2) // stride, premise, r"\.2" * ((WIDTH - 2) % stride)))


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestWidePropositionalClauseLog(_WideLeanIntegration):
    """The sat.smt clause log: the replay's theory lemmas and resolution chains over wide clauses."""

    def test_wide_conjunction_is_checked(self):
        # The core splits the conjunction into its conjuncts, and the replay ties
        # them to the assertion by and-elim steps, and the one clause no
        # conjunct is by a th-lemma over the leaf conjunct that implies it
        # (the conjunction is above _LEAF_FIRST_SOURCES; that lemma was over
        # the whole conjunction): every conjunct is and-eliminated once.
        source = wide_conjunction(CLAUSE_LOG_CONJUNCTION_WIDTH)
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", float("inf")):
            certificate, axioms = self.check(source, "clause-log", "propositional", CLAUSE_LOG_CONJUNCTION_WIDTH)
        self.assertEqual(certificate["rule_counts"]["and-elim"], CLAUSE_LOG_CONJUNCTION_WIDTH)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        # Trimmed, the default since 2026-10-27, the core is the empty clause
        # Z3 assumes once preprocessing reduces the conjunction against the
        # unit to false (until then the trimmer wrote a cyclic core for it).
        # Its lemma is over the unit and the one conjunct it contradicts,
        # and-eliminated from the assertion (over both whole assertions
        # before the leaves came first).
        certificate, axioms = self.check(source, "clause-log", "propositional", CLAUSE_LOG_CONJUNCTION_WIDTH)
        self.assertEqual((certificate["rule_counts"]["th-lemma"], certificate["rule_counts"]["and-elim"]), (1, 1))
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)

    def test_wide_disjunction_is_checked(self):
        certificate, axioms = self.check(wide_disjunction(WIDTH), "clause-log", "propositional")
        self.assertEqual(certificate["rule_counts"]["asserted"], WIDTH + 1)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)


class TestWideUninterpretedLegacyCore(_WideLeanIntegration):
    def test_wide_predicate_conjunction_is_checked(self):
        certificate, axioms = self.check(wide_uf_conjunction(WIDTH), "legacy", "qf_uf")
        self.assertIn("and-elim", certificate["rule_counts"])
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestWideUninterpretedClauseLog(_WideLeanIntegration):
    def test_wide_equality_disjunction_is_checked(self):
        certificate, axioms = self.check(wide_uf_disjunction(WIDTH), "clause-log", "qf_uf")
        self.assertEqual(certificate["rule_counts"]["asserted"], WIDTH + 1)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)


def formula_definitions(text):
    """The bodies of the formula definitions of a reconstructed text, by name."""
    return dict(re.findall(r"^def (formula_\w+) .*? : Prop := (.*)$", text, flags=re.M))


def chunked_definitions(definitions):
    """The names of the conjunctions defined in chunks, among the definitions of a text."""
    return [name for name in definitions if name + "_c1" in definitions]


def unfolded(test, definitions, name):
    """The body of a definition with its chunks substituted, each of which the one before names once."""
    body, chunk = definitions[name], 1
    while "%s_c%d" % (name, chunk) in definitions:
        applied = re.findall(r"\(%s_c%d [^()]*\)" % (name, chunk), body)
        test.assertEqual(len(applied), 1, "chunk %d of %s is not named once by the chunks before it" % (chunk, name))
        body = body.replace(applied[0], definitions["%s_c%d" % (name, chunk)])
        chunk += 1
    return body


def reconstruct_written_out(source, certificate):
    """The text with every conjunction written out in its definition, as before the chunks."""
    with patch.object(proof_to_lean, "_CHUNKED_OPERANDS", float("inf")):
        return proof_to_lean.reconstruct(source, certificate)


class TestChunkedConjunctionDefinitions(unittest.TestCase):
    """A conjunction above _CHUNKED_OPERANDS operands is defined in chunks (_formula_definitions)."""

    def test_a_conjunction_above_the_limit_is_defined_in_chunks_that_unfold_to_it(self):
        stride, limit = proof_to_lean._AND_ELIM_STRIDE, proof_to_lean._CHUNKED_OPERANDS
        for width in (limit, limit + 1, limit + stride, 1000):
            source = wide_conjunction(width)
            certificate = proof_certificate.export_certificate(source)
            text = proof_to_lean.reconstruct(source, certificate)
            with patch.object(proof_to_lean, "_CHUNKED_OPERANDS", width):
                whole = proof_to_lean.reconstruct(source, certificate)
            flat, chunked = formula_definitions(whole), formula_definitions(text)
            (name,) = [name for name, body in flat.items() if body.count("(And ") == width - 1]
            chunks = [chunk for chunk in chunked if chunk.startswith(name + "_c")]
            count = (width + stride - 1) // stride if width > limit else 1
            with self.subTest(width=width):
                # Chunk k is written before chunk k - 1, which names it, and all before the conjunction.
                self.assertEqual(chunks, ["%s_c%d" % (name, chunk) for chunk in reversed(range(1, count))])
                self.assertEqual(set(chunked) - set(chunks), set(flat))
                if width <= limit:
                    self.assertEqual(text, whole)
                    continue
                # Every chunk but the last holds a stride of operands and then the next chunk;
                # with the chunks unfolded, the definition is the conjunction written out.
                body = chunked[name]
                for chunk in reversed(chunks):
                    applied = "(%s _atoms)" % chunk
                    self.assertEqual(body.count("(And "), stride)
                    self.assertTrue(body.endswith(applied + ")" * stride), chunk)
                    body = chunked[chunk]
                self.assertEqual(unfolded(self, chunked, name), flat[name])
                # Theorem k proves chunk k from the conjunction by a stride of projections of chunk k - 1.
                theorems = re.findall(r"^theorem (\w+) \(_atoms : Nat -> Prop\) \(_h : \((\w+) _atoms\)\) : "
                                      r"\((\w+) _atoms\) := (.*)$", text, flags=re.M)
                self.assertEqual(theorems, [
                    ("%s_t%d" % (name, chunk), name, "%s_c%d" % (name, chunk),
                     ("_h" if chunk == 1 else "(%s_t%d _atoms _h)" % (name, chunk - 1)) + ".2" * stride)
                    for chunk in range(1, count)])
                # What the proof says of the conjunction is unchanged but for the and-elim of its
                # middle operand: only its definition differs, and the tail the projection starts
                # from is the theorem of the operand's chunk, where the conjunction written out
                # has its tails bound up to there.
                rest = [line for line in text.split("\n")
                        if not re.match(r"(?:def|theorem) %s(?:_[ct]\d+)? " % name, line)]
                written = [line for line in whole.split("\n") if not line.startswith("def %s " % name)]
                self.assertNotIn("let _tail_", text)
                base = width // 2 // stride * stride
                self.assertEqual(sum(line.startswith("  let _tail_") for line in written), base // stride)
                written = [line for line in written if not line.startswith("  let _tail_")]
                self.assertEqual(len(rest), len(written))
                ((chunked_step, written_step),) = [pair for pair in zip(rest, written) if pair[0] != pair[1]]
                path = r"\.2" * (width // 2 - base) + r"\.1"
                self.assertRegex(written_step, r"^    _tail_\d+_%d%s$" % (base, path))
                self.assertRegex(chunked_step, r"^    \(%s_t%d _atoms _step_\d+\)%s$" % (name, base // stride, path))

    def test_a_distinct_and_the_conjunction_of_its_pairs_are_chunked_alike(self):
        # The legacy core relates a distinct to the conjunction of its pairs by two
        # def-axioms; over 24 constants (276 pairs) both are defined in chunks, and the
        # proofs between them project and build the conjunctions through the chunks' names.
        stride = proof_to_lean._AND_ELIM_STRIDE
        source = distinct_with_last_equality(24)
        certificate = proof_certificate.export_certificate(source)
        self.assertIn("def-axiom", certificate["rule_counts"],
                      "the legacy core no longer relates this distinct to the conjunction of its pairs by def-axioms")
        text, report = lean_test_support.check(self, source, certificate)
        self.assertIn(".unsat' does not depend on any axioms", report)
        definitions, flat = formula_definitions(text), formula_definitions(reconstruct_written_out(source, certificate))
        chunked = chunked_definitions(definitions)
        self.assertEqual(len(chunked), 2, "expected the distinct and the conjunction of its pairs, both in chunks")
        for name in chunked:
            chunks = [name] + ["%s_c%d" % (name, chunk) for chunk in range(1, (276 + stride - 1) // stride)]
            self.assertEqual([chunk for chunk in definitions if chunk == name or chunk.startswith(name + "_c")],
                             chunks[:0:-1] + [name])
            self.assertEqual(sum(definitions[chunk].count("(And ") for chunk in chunks), 275)
            self.assertEqual(unfolded(self, definitions, name), flat[name])
        # One of the two is the distinct, over the terms.
        self.assertEqual(sum(self.pairs_in_order(flat[name], 24, r"\(Not \(%s = %s\)\)", r"\(term_\d+ [^()]*\)")
                             for name in chunked), 1)

    def pairs_in_order(self, body, count, pair, operand):
        """Whether a conjunction is the pairs of a distinct over count arguments: by the first, then the second."""
        pairs = re.findall(pair % (("(%s)" % operand,) * 2), body)
        if len(pairs) != body.count("(And ") + 1:
            return False  # a conjunction of something else
        arguments = [pairs[0][0]] + [right for _, right in pairs[:count - 1]]
        self.assertEqual(len(set(arguments)), count)
        self.assertEqual(pairs, [(left, right) for index, left in enumerate(arguments)
                                 for right in arguments[index + 1:]])
        return True

    def test_the_chunks_of_a_distinct_unfold_to_its_pairs_in_order(self):
        # No Lean: the definitions. 24 arguments are the fewest whose pairs (276) are defined in
        # chunks; 25 leave a last chunk that is not full; through both cores.
        stride, limit = proof_to_lean._AND_ELIM_STRIDE, proof_to_lean._CHUNKED_OPERANDS
        self.assertLessEqual(23 * 22 // 2, limit)
        for count, core in ((24, "clause-log"), (25, "legacy"), (25, "clause-log")):
            if core == "clause-log" and not _z3_available():
                continue
            source = distinct_with_last_equality(count)
            certificate = (proof_certificate.export_certificate(source) if core == "legacy"
                           else proof_certificate.export_clause_log_certificate(source))
            definitions = formula_definitions(proof_to_lean.reconstruct(source, certificate))
            flat = formula_definitions(reconstruct_written_out(source, certificate))
            with self.subTest(count=count, core=core):
                chunked = chunked_definitions(definitions)
                self.assertTrue(chunked)
                self.assertEqual(set(definitions) - {name for name in definitions if re.search(r"_c\d+$", name)},
                                 set(flat))
                for name in chunked:
                    self.assertIn("%s_c%d" % (name, (count * (count - 1) // 2 - 1) // stride), definitions)
                    self.assertEqual(unfolded(self, definitions, name), flat[name])
                self.assertEqual(sum(self.pairs_in_order(flat[name], count, r"\(Not \(%s = %s\)\)",
                                                         r"\(term_\d+ [^()]*\)") for name in chunked), 1)

    def test_a_boolean_distinct_is_chunked_over_its_negated_equivalences(self):
        # Over Booleans the pairs are negated equivalences; 24 arguments have no model, which
        # the proof shows from pairs it projects through the chunks' theorems.
        source = boolean_distinct(24)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "propositional")
        text, report = lean_test_support.check(self, source, certificate)
        self.assertIn(".unsat' does not depend on any axioms", report)
        definitions, flat = formula_definitions(text), formula_definitions(reconstruct_written_out(source, certificate))
        chunked = chunked_definitions(definitions)
        self.assertEqual(len(chunked), 1, "expected the distinct alone to be defined in chunks")
        name = chunked[0]
        self.assertEqual(unfolded(self, definitions, name), flat[name])
        self.assertTrue(self.pairs_in_order(flat[name], 24, r"\(Not \(Iff %s %s\)\)", r"\(formula_\d+ [^()]*\)"))
        self.assertRegex(text, r"\(%s_t\d+ _atoms _f\d+\)" % name)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestChunkedConjunctionsClauseLog(_WideLeanIntegration):
    """Proofs reach an operand of a conjunction defined in chunks through the chunks' theorems.

    A projection out of a conjunction written out costs Lean's elaborator
    the size of what is left of the conjunction (measured; And.right takes
    the two sides as implicit arguments): reaching operand k of n took
    time k * n, and the 71 lemmas of z3test's QF_UF sokoban.3 that each
    refute a distinct over 209 constants (21,736 pairs) from one pair ran
    out of heartbeats on 21,735 steps of mt And.right, 480,000 characters
    each.
    """

    def structural(self, lemma):
        """The lemma's first alternative: the proof over the gates, before the unfolded fallback."""
        return lemma.split("    | (unfold", 1)[0]

    def test_distinct_over_209_constants_is_refuted_from_single_pairs(self):
        # The reduced form of sokoban.3: with the distinct written out the
        # first of these lemmas ran out of 1,000,000 heartbeats at `whnf`.
        stride = proof_to_lean._AND_ELIM_STRIDE
        source = distinct_through_ites(209)
        certificate, axioms = self.check(source, "clause-log", "qf_uf", 209)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        text = proof_to_lean.reconstruct(source, certificate)
        chunks = (209 * 208 // 2 + stride - 1) // stride
        self.assertEqual(len(re.findall(r"^theorem formula_\d+_t\d+ ", text, flags=re.M)), chunks - 1)
        lemmas = [self.structural(lemma) for lemma in lemma_texts(text) if "_conj" in lemma]
        self.assertGreaterEqual(len(lemmas), 2)
        # One pair is the last of the distinct: the last chunk's theorem and less than a chunk's projections.
        self.assertTrue(any(re.search(r"\(formula_\d+_t%d _atoms _m _conj\)(?:\.2)*\)\n" % (chunks - 1), lemma)
                            for lemma in lemmas))
        self.assertLess(max(len(lemma) for lemma in lemmas), 1000)
        self.assertLessEqual(longest_run(text, ".2"), stride)
        self.assertLess(longest_run(text, "(mt (@And.right _ _) "), stride)

    def test_cnf_lemma_projects_the_pairs_of_a_true_distinct_from_its_tail_theorems(self):
        stride = proof_to_lean._AND_ELIM_STRIDE
        source = distinct_with_equalities(60)
        certificate, axioms = self.check(source, "clause-log", "qf_uf", 60)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        lemmas = [self.structural(lemma) for lemma in lemma_texts(proof_to_lean.reconstruct(source, certificate))]
        projected = 0
        for lemma in lemmas:
            projections = re.findall(r"have _f\d+ := \(formula_\d+_t(\d+) _atoms _m (_f\d+)\)((?:\.2)*)(?:\.1)?\n",
                                     lemma)
            if not projections:
                continue
            projected += len(projections)
            self.assertEqual(len({proof for _, proof, _ in projections}), 1)  # from the distinct's own proof
            self.assertLess(max(len(path) // 2 for _, _, path in projections), stride)
            # No tail of the distinct is bound in the proof: the theorems are the tails.
            self.assertIsNone(re.search(r"have _f\d+ := _f\d+(?:\.2){%d}\n" % stride, lemma))
        self.assertGreater(projected, 0, "no lemma of Z3's clause log for this input projects a pair out of the "
                           "true distinct any more: the test needs another input")
        self.assertLessEqual(projected, 3)  # at most one per equality

    def test_distinct_and_the_conjunction_of_its_pairs_are_one_structure_in_a_lemma(self):
        # Two nodes that read alike are one structure to the prover, named by
        # one of their definitions (_structure_names): the tail theorems it
        # projects with must be those of that definition. Here the distinct
        # and the conjunction of its 276 pairs are both defined in chunks,
        # and the lemma refutes the structure from its last pair.
        source = distinct_or_its_pairs(24)
        certificate, axioms = self.check(source, "clause-log", "qf_uf", 276)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        with patch.object(proof_to_lean, "_structure_names", wraps=proof_to_lean._structure_names) as named:
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(len(chunked_definitions(formula_definitions(text))), 2)
        shared = 0
        for (graph, memo), _ in named.call_args_list:
            alike = {}
            for node, structure in memo.items():
                if node in graph.wide_conjunctions:
                    alike.setdefault(structure, []).append(node)
            shared += sum(len(nodes) > 1 for nodes in alike.values())
        self.assertGreater(shared, 0, "no lemma of Z3's clause log for this input reads the distinct and the "
                           "conjunction of its pairs together any more: the test needs another input")
        refutations = re.findall(r"\(fun \(_conj : \((formula_\d+) _atoms _m\)\) => [^\n]*?"
                                 r"\((formula_\d+)_t(\d+) _atoms _m _conj\)", text)
        self.assertTrue(refutations)
        for named_by, tails_of, chunk in refutations:
            self.assertEqual(named_by, tails_of)
            self.assertEqual(int(chunk), 275 // proof_to_lean._AND_ELIM_STRIDE)  # the last pair's chunk

    def test_unfolding_a_chunked_distinct_names_its_chunks(self):
        # The fallback of a theory lemma unfolds the definitions down to the
        # terms: the chunks follow the distinct, in their order.
        stride = proof_to_lean._AND_ELIM_STRIDE
        source = distinct_with_last_equality(24)
        certificate, axioms = self.check(source, "clause-log", "qf_uf", 24)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        text = proof_to_lean.reconstruct(source, certificate)
        definitions = formula_definitions(text)
        chunked = chunked_definitions(definitions)
        self.assertTrue(chunked)
        unfolded_somewhere = False
        for name in chunked:
            chunks = [name] + ["%s_c%d" % (name, chunk) for chunk in range(1, (276 + stride - 1) // stride)]
            unfolds = [line for line in text.split("\n") if re.search(r"\bunfold\b.* %s " % name, line)]
            unfolded_somewhere = unfolded_somewhere or bool(unfolds)
            for line in unfolds:
                self.assertIn(" %s " % " ".join(chunks), line)
        self.assertTrue(unfolded_somewhere, "no lemma of this input unfolds the distinct any more")

    def refutations(self, text):
        """The structural proofs of the lemmas that refute a conjunction defined in chunks from one operand."""
        lemmas = [self.structural(lemma) for lemma in lemma_texts(text)]
        lemmas = [lemma for lemma in lemmas if "(fun (_conj : " in lemma]
        self.assertTrue(lemmas, "no lemma of Z3's clause log for this input refutes the conjunction from one "
                        "of its operands any more: the test needs another input")
        return lemmas

    def check_guarded_conjunction(self, width):
        source = guarded_conjunction(width)
        certificate, axioms = self.check(source, "clause-log", "propositional", width)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        text = proof_to_lean.reconstruct(source, certificate)
        return text, max(self.refutations(text), key=len)

    def test_wide_conjunction_is_refuted_from_its_last_operand(self):
        self.check_guarded_conjunction(2000)

    def test_refuting_a_wide_conjunction_from_its_last_operand_is_linear(self):
        # No Lean: the text. The proof was one mt And.right per operand before
        # the refuted one (22 characters each), and Lean's time on it grew
        # with the square of the width.
        stride = proof_to_lean._AND_ELIM_STRIDE
        sizes = {}
        for width in (1000, 2000, 4000):
            source = guarded_conjunction(width)
            text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
            self.assertLess(max(len(lemma) for lemma in self.refutations(text)), 1500)
            self.assertLessEqual(longest_run(text, ".2"), stride)
            self.assertEqual(longest_run(text, "(mt (@And.right _ _) "), 0)
            sizes[width] = len(text)
        self.assertLess(sizes[4000], 2.1 * sizes[2000])
        self.assertLess(sizes[2000], 2.1 * sizes[1000])

    @lean_test_support.slow("a 16,000-operand conjunction refuted from its last operand, 2.2 MB of Lean")
    def test_conjunction_of_16000_operands_is_refuted_from_its_last(self):
        # With the conjunction written out the lemma ran out of heartbeats
        # at `whnf` after 33 s; at 8,000 operands it took 17 s.
        text, lemma = self.check_guarded_conjunction(16000)
        self.assertLess(len(lemma), 1500)

    def check_last_operands(self, width):
        source = last_operands_conjunction(width)
        certificate, axioms = self.check(source, "clause-log", "propositional", width)
        self.assertEqual(certificate["rule_counts"]["and-elim"], 2)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        return proof_to_lean.reconstruct(source, certificate)

    def test_and_elim_out_of_a_chunked_conjunction_starts_from_its_tail_theorems(self):
        # The reduced QF_IDL parity 10.700 (z3test's smtlib-sample): 36
        # and-elims out of one assertion of 115,040 operands. The theorem
        # bound the assertion's tail every 32 operands up to the last one
        # eliminated, 3,339 lets, and ran out of heartbeats at operand 52,832.
        # At the first width the last operand is alone in the last chunk,
        # which the chunk's theorem proves as it stands, and the one before
        # it is the last of its chunk; at the second the last chunk is full
        # and both are in it, the last one with no `.1`. (In whichever order
        # the log needs the two operands.)
        stride = proof_to_lean._AND_ELIM_STRIDE
        for width in (proof_to_lean._CHUNKED_OPERANDS + 1, proof_to_lean._CHUNKED_OPERANDS + stride):
            with self.subTest(width=width):
                theorem = self.check_last_operands(width).split("\ntheorem unsat ")[1]
                self.assertNotIn("_tail_", theorem)
                tails = re.findall(r"\n    \(formula_%d_t(\d+) _atoms _step_\d+\)((?:\.2)*(?:\.1)?)\n" % width, theorem)
                self.assertEqual(sorted(tails), sorted(
                    (str(position // stride), ".2" * (position % stride) + (".1" if position < width - 1 else ""))
                    for position in (width - 2, width - 1)))

    def test_and_elim_from_another_chunk_or_of_another_operand_is_rejected(self):
        # What an and-elim out of a chunked conjunction rests on is checked
        # by Lean: started from the theorem of the chunk before, or one
        # projection short, the step proves another operand than its type
        # says. (The text as exported is the one the test above checks.)
        stride = proof_to_lean._AND_ELIM_STRIDE
        width = proof_to_lean._CHUNKED_OPERANDS + 1
        source = last_operands_conjunction(width)
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        chunk, path = width // stride - 1, r"\.2" * (stride - 1) + r"\.1"
        (use,) = re.findall(r"\n    \(formula_%d_t%d _atoms _step_\d+\)%s\n" % (width, chunk, path), text)
        mutants = {"another chunk": use.replace("_t%d _atoms" % chunk, "_t%d _atoms" % (chunk - 1)),
                   "another operand": use.replace(".2.1\n", ".1\n")}
        for name, mutant in mutants.items():
            with self.subTest(mutant=name), tempfile.TemporaryDirectory() as directory:
                self.assertNotEqual(mutant, use)
                output = Path(directory) / "mutant.lean"
                output.write_text(text.replace(use, mutant))
                result = lean_test_support.run_check_lean(output)
                report = result.stdout + result.stderr
                self.assertNotEqual(result.returncode, 0, report)
                errors = [line for line in report.split("\n") if "error:" in line]
                self.assertTrue(errors, report)
                self.assertIn("Type mismatch", errors[0])

    def test_and_elim_far_into_a_conjunction_binds_nothing(self):
        # No Lean: the text. The theorem grew by a let of 110 characters per
        # 32 operands before the last one eliminated (13,500 characters at
        # 4,000 operands).
        for width in (1000, 2000, 4000):
            source = last_operands_conjunction(width)
            text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
            self.assertNotIn("_tail_", text)
            self.assertEqual(len(re.findall(r"\n    \(formula_%d_t%d _atoms _step_\d+\)" % (
                width, (width - 1) // proof_to_lean._AND_ELIM_STRIDE), text)), 2)
            self.assertLess(len(text.split("\ntheorem unsat ")[1]), 1000)

    @lean_test_support.slow("and-elim of the last operands of an 8,000-operand conjunction, 1 MB of Lean")
    def test_last_operands_of_a_conjunction_of_8000_are_eliminated(self):
        # Written out, each projection walked what was left of the
        # conjunction and the theorem ran out of heartbeats at `isDefEq`
        # (5.6 s at 4,000 operands); the tails are the chunks, by their names.
        self.check_last_operands(8000)

    @lean_test_support.slow("and-elim of the last operands of a 128,000-operand conjunction, 16 MB of Lean")
    def test_last_operands_of_a_conjunction_of_128000_are_eliminated(self):
        # With the tails bound by 3,999 lets the theorem ran out of
        # heartbeats at `whnf` (79 s; 68 s at 64,000 operands, 24 s at
        # 32,000); from the tail theorems the file takes 47 s, 23 s, 13 s.
        text = self.check_last_operands(128000)
        self.assertLess(len(text.split("\ntheorem unsat ")[1]), 1000)


class TestWideUnitResolution(_WideLeanIntegration):
    """A unit resolution that keeps many literals of its clause, in their order."""

    @staticmethod
    def passed_over(count, function, subject="c"):
        """function applied past count kept literals of the proof subject."""
        return "(" + "(Or.imp_right " * count + function + ")" * count + " %s)" % subject

    def test_a_resolution_that_keeps_its_literals_in_order_injects_none(self):
        # No Lean: the term. Cuts in front are resolved away by field
        # notation, and with no cut left the proof at hand is the
        # conclusion. Cuts further on are one function applied to it,
        # composed literal by literal with no binder: Or.imp_right passes
        # over a kept literal, resolve_first cuts one, id keeps what follows
        # the last cut, resolve_rest cuts everything after the last kept
        # literal by a refutation of those literals.
        term = wide_resolution_term
        self.assertEqual(term(12, {0}), "(c.resolve_left u0)")
        self.assertEqual(term(12, {0, 1}), "((c.resolve_left u0).resolve_left u1)")
        self.assertEqual(term(12, {0}, negated={0}), "(c.neg_resolve_left u0)")
        self.assertEqual(term(12, {5}), self.passed_over(5, "(resolve_first u5 id)"))
        self.assertEqual(term(12, {11}), self.passed_over(10, "(resolve_rest u11)"))
        self.assertEqual(term(12, {10, 11}), self.passed_over(9, "(resolve_rest (resolve_first u10 u11))"))
        self.assertEqual(term(14, {0, 1, 6, 12, 13}), self.passed_over(
            4, "(resolve_first u6 %s)" % self.passed_over(4, "(resolve_rest (resolve_first u12 u13))", "")[1:-2],
            "((c.resolve_left u0).resolve_left u1)"))
        # A literal (not p) cut by the unit p, and a false literal, which
        # no unit cuts.
        self.assertEqual(term(12, {5, 11}, negated={5, 11}), self.passed_over(
            5, "(resolve_first (not_not_intro u5) %s)" % self.passed_over(
                4, "(resolve_rest (not_not_intro u11))", "")[1:-2]))
        self.assertEqual(term(12, {10}, false={5, 11}), self.passed_over(
            5, "(resolve_first not_false %s)" % self.passed_over(
                3, "(resolve_rest (resolve_first u10 not_false))", "")[1:-2]))
        # Up to _RESOLUTION_SPLITS kept literals the term is the case split
        # per kept literal that the certificates checked so far hold, an
        # injection in each case: the identity, literal by literal.
        splits = proof_to_lean._RESOLUTION_SPLITS
        narrow = term(splits + 1, {0})
        self.assertEqual(narrow.count("(Or.elim "), splits - 1)
        self.assertIn("(fun _literal => (Or.inr (Or.inr (Or.inl _literal))))", narrow)
        self.assertEqual(term(splits + 2, {0}), "(c.resolve_left u0)")
        # Linear in the clause, wherever the cuts are: 14 bytes and a
        # parenthesis for a kept literal that is passed over, about 25 for
        # a cut. With a case split each, the kept literal at position k took
        # k injections: 8 bytes times half the square of the kept literals.
        for cuts in (lambda count: {count // 2}, lambda count: set(range(0, count, 2)),
                     lambda count: set(range(2, count, 3)), lambda count: {0, count // 3, count - 1}):
            sizes = []
            for count in (100, 200, 400):
                wide = term(count, cuts(count))
                self.assertEqual(wide.count("("), wide.count(")"))
                for absent in ("Or.in", "Or.elim", "fun "):
                    self.assertNotIn(absent, wide)
                sizes.append(len(wide))
            self.assertLess(sizes[1], 2.1 * sizes[0])
            self.assertLess(sizes[2], 2.1 * sizes[1])
            self.assertLess(sizes[2], 30 * 400)
        self.assertEqual(term(400, {0, 1, 2}), "(((c.resolve_left u0).resolve_left u1).resolve_left u2)")
        # The two helpers are written once, in a text that names one.
        text = proof_to_lean.reconstruct(*wide_resolution(12, {5}))
        self.assertEqual(text.count("\nprivate theorem resolve_first {p q r : Prop} (n : Not p) (f : q -> r) "
                                    ": p \\/ q -> r :=\n  fun h => f (h.resolve_left n)\n"), 1)
        self.assertEqual(text.count("\nprivate theorem resolve_rest {p q : Prop} (n : Not q) : p \\/ q -> p :=\n"
                                    "  fun h => h.resolve_right n\n"), 1)
        self.assertNotIn("private theorem resolve_", proof_to_lean.reconstruct(*wide_resolution(12, {0})))

    def test_resolutions_that_keep_their_literals_in_order_are_checked_without_axioms(self):
        # Cuts in front, in the middle, at the end, in runs, of negated and
        # of false literals, and every other literal of 200 and of 800 (as
        # a function per cut, each under the ones before it, Lean ran out
        # of heartbeats at 200; with the case splits it does at 800): Lean
        # accepts each certificate, and the propositional slice stays
        # axiom-free.
        cases = [(12, {0}, (), ()), (12, {5}, (), ()), (12, {11}, (), ()), (12, {10, 11}, (), ()),
                 (14, {0, 1, 6, 12, 13}, (), ()), (12, {0, 5, 11}, {0, 3, 5, 11}, ()), (12, {10}, (), {5, 11}),
                 (12, {3}, {3}, {0, 6}), (40, set(range(2, 40, 3)), set(range(0, 40, 4)), ()),
                 (200, {100}, (), ()), (200, set(range(0, 200, 2)), (), ()), (800, set(range(0, 800, 2)), (), ())]
        for count, cuts, negated, false in cases:
            with self.subTest(count=count, cuts=sorted(cuts)[:6], negated=sorted(negated)[:6], false=sorted(false)):
                source, certificate = wide_resolution(count, cuts, negated, false)
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(".unsat' does not depend on any axioms", report)

    def test_resolutions_through_the_helpers_verify_as_a_chain_of_modules(self):
        # A text above proof_to_lean._MODULE_CHARS is checked as a chain of
        # modules, `private` dropped: the helpers are declared in an earlier
        # module and the steps that apply them are in later ones. The limit
        # is lowered so that this small certificate splits into four or more.
        source, certificate = wide_resolution(40, set(range(2, 40, 3)) | {39}, set(range(0, 40, 4)))
        text, _ = lean_test_support.check(self, source, certificate)
        self.assertIn("\nprivate theorem resolve_first ", text)
        self.assertIn("\nprivate theorem resolve_rest ", text)
        limit = len(text) // 5
        modules = proof_to_lean.modules(text, limit)
        self.assertGreaterEqual(len(modules), 4)
        declared = next(index for index, (_, module) in enumerate(modules) if "theorem resolve_first " in module)
        for helper in ("(resolve_first ", "(resolve_rest "):
            self.assertTrue(any(helper in module for _, module in modules[declared + 1:]), helper)
        with patch.object(proof_to_lean, "_MODULE_CHARS", limit):
            _, chained = lean_test_support.check(self, source, text=text)
        self.assertEqual(chained.count("Checking "), len(modules))
        self.assertIn(".unsat' does not depend on any axioms", chained)

    def test_a_resolution_that_cuts_another_literal_or_keeps_another_clause_is_rejected(self):
        # What the term proves is checked by Lean against the clause its
        # step states: a kept literal passed over too few or too many, the
        # unit of another literal, a cut left out, and a clause that is not
        # its premise's tail are type mismatches (the texts they are made
        # from are accepted in the test above).
        text = proof_to_lean.reconstruct(*wide_resolution(12, {5}))
        (term,) = re.findall(r"^    (\(\(Or\.imp_right .*)$", text, flags=re.M)
        function, clause = term[1 + len("(Or.imp_right ") * 5:-1].split("))))) ")
        self.assertEqual(term, self.passed_over(5, function, clause))
        unit = re.fullmatch(r"\(resolve_first (_step_\d+) id\)", function).group(1)
        other = "_step_%d" % (int(unit[len("_step_"):]) + 1)
        self.assertIn("\n  let %s : " % other, text)
        mutants = {
            "one literal too few passed over": text.replace(term, self.passed_over(4, function, clause)),
            "one literal too many passed over": text.replace(term, self.passed_over(6, function, clause)),
            "the unit of another literal": text.replace(term, term.replace(unit, other)),
            "the cut left out": text.replace(term, clause),
            "the rest cut too": text.replace(term, term.replace(function, "(resolve_rest %s)" % unit)),
        }
        front = proof_to_lean.reconstruct(*wide_resolution(12, {0}))
        (term,) = re.findall(r"^    (\(_step_\d+\.resolve_left _step_\d+\))$", front, flags=re.M)
        mutants["a cut in front left out"] = front.replace(
            "\n    %s\n" % term, "\n    %s\n" % term[1:].split(".")[0])
        tail = proof_to_lean.reconstruct(*wide_resolution(12, {0, 1}))
        (term,) = re.findall(r"^    \((\(_step_\d+\.resolve_left _step_\d+\))\.resolve_left _step_\d+\)$", tail,
                             flags=re.M)
        mutants["a tail one literal longer"] = re.sub(
            r"\n    \(%s\.resolve_left _step_\d+\)\n" % re.escape(term), "\n    %s\n" % term, tail)
        for name, mutant in mutants.items():
            with self.subTest(mutant=name), tempfile.TemporaryDirectory() as directory:
                self.assertNotIn(mutant, (text, front, tail))
                self.assertEqual(mutant.count("("), mutant.count(")"))
                output = Path(directory) / "mutant.lean"
                output.write_text(mutant)
                result = lean_test_support.run_check_lean(output)
                report = result.stdout + result.stderr
                self.assertNotEqual(result.returncode, 0, report)
                errors = [line for line in report.split("\n") if "error:" in line]
                self.assertTrue(errors, report)
                self.assertTrue(all("mismatch" in line for line in errors), report)

    def check_clause_under_a_unit(self, count):
        source = wide_clause_under_a_unit(count)
        # The resolution below follows a cnf lemma over the whole assertion.
        # Above _LEAF_FIRST_SOURCES the replay ties the clause to the two
        # leaves that imply it, (not b) and the clause with b, before it
        # checks the and (at 400 bounds: no such resolution, 736 kB of Lean
        # that verifies), so the ands are checked first here.
        with patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", proof_clause_log._CHECKED_CONJUNCTS):
            certificate, axioms = self.check(source, "clause-log", "qf_lra", count)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        text = proof_to_lean.reconstruct(source, certificate)
        # The resolution that cuts b: the clause's tail as it stands. Each
        # kept bound was a case, injected at its position: a line of 13 kB
        # at 48 bounds, 192 kB at 200, 745 kB at 400.
        self.assertEqual(len(re.findall(r"^    \(_step_\d+\.neg_resolve_left _step_\d+\)$", text, flags=re.M)), 1)
        # No case split per literal, and no Or.elim at all: the one left was
        # the cnf lemma's elimination of the clause's true disjunct, an Or.elim
        # per line, point-free since iter-149 (TestWideDisjunctionElimination).
        self.assertEqual(max(line.count("(Or.elim ") for line in text.split("\n")), 0)
        self.assertNotIn("(fun _literal => (Or.inr (Or.inr ", text)
        self.assertLess(max(len(line) for line in text.split("\n")), 64 * count)
        return text

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_clause_simplified_under_a_unit_keeps_its_other_literals_as_they_stand(self):
        text = self.check_clause_under_a_unit(48)
        source = wide_clause_under_a_unit(96)
        twice = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.assertLess(len(twice), 2.1 * len(text))  # 89 and 182 kB; 102 and 229 kB with the cases

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a unit resolution that keeps 400 literals, 0.8 MB of Lean, about 10 s at 1.1 GB, "
                            "and the default certificate, 0.74 MB, about 7 s")
    def test_a_unit_resolution_that_keeps_four_hundred_literals_verifies(self):
        # With a case per kept literal the resolution was a line of 745 kB
        # in a text of 1.57 MB, and its outlined lemma ran out of the
        # default 200,000 heartbeats at `isDefEq` (Lean rejected the file
        # after 17 s).
        text = self.check_clause_under_a_unit(400)
        self.assertLess(len(text), 900000)
        # By default (the leaves before the and) the clause is tied to (not
        # b) and the clause with b, and there is no such resolution: that
        # certificate, the one users get, verifies too (736 kB, 6.6 s at
        # 1.05 GB on 2026-12-04).
        source = wide_clause_under_a_unit(400)
        certificate, axioms = self.check(source, "clause-log", "qf_lra", 400)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(len(re.findall(r"^    \(_step_\d+\.neg_resolve_left _step_\d+\)$", text, flags=re.M)), 0)
        self.assertLess(len(text), 900000)


class TestWideDisjunctionElimination(_WideLeanIntegration):
    """A cnf lemma that takes the one true disjunct of a wide clause whose other disjuncts are refuted.

    wide_clause_under_a_unit(n), as the exporter ties it by default (to (not b)
    and the clause with b): the cnf lemma refutes its clause, so it has b or
    1 <= x0 or ... or 1 <= x(n-1) true and each bound refuted, and takes b.
    The propositional prover writes that step (_eliminate_or) as one Or.elim
    chain with a `fun _tail =>` per disjunct, each binder under all the ones
    before it. The text is linear (2 kB a bound in all), but Lean's time on
    the certificate is not (2026-12-04, one file, --memory=8192):

        bounds        100      200      400      800      1,600
        Lean text     0.17     0.39     0.74     1.49     3.00 MB
        Lean          1.1 s    3.1 s    6.8 s    39.2 s   359.0 s
        peak          0.55     0.71     1.06     2.12     5.29 GB

    The profiler puts 23.3 s of the 39.2 s at 800 bounds in that one `have`;
    written point-free instead, a helper `a \\/ (b \\/ c) -> Not b -> a \\/ c`
    applied once per refuted disjunct, 32 to a `have`, the certificate
    verifies in 4.1, 11.2, and 42.7 s at 400, 800, and 1,600 bounds (0.95,
    1.68, 3.62 GB), and with the `have` stubbed out 1,600 bounds take 41.7 s.
    In the smtlib-sample the deepest such nesting is 48 binders (QF_UF
    QG-classification iso_brn043, a rewrite) and the deepest chain of
    `fun _tail =>` in a cnf lemma 28 (QF_LRA simple_startup_15nodes).
    """

    # More `fun` terms nested in one line than any text of the smtlib-sample
    # has (48), and than a chunk of _AND_ELIM_STRIDE disjuncts needs.
    NESTING = 2 * proof_to_lean._AND_ELIM_STRIDE

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_true_disjunction_is_eliminated_without_a_binder_per_disjunct(self):
        # Lean checks the 100-bound certificate (about a second); the 400-bound
        # text is only reconstructed. Today the lemma nests 100 and 400
        # binders, one per bound.
        source = wide_clause_under_a_unit(100)
        certificate, axioms = self.check(source, "clause-log", "qf_lra", 100)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        wider = wide_clause_under_a_unit(400)
        texts = {100: proof_to_lean.reconstruct(source, certificate),
                 400: proof_to_lean.reconstruct(wider, proof_certificate.export_clause_log_certificate(wider))}
        for count, text in texts.items():
            lemmas = lemma_texts(text)
            self.assertTrue(lemmas, count)
            depth = max(fun_nesting(lemma) for lemma in lemmas)
            self.assertLessEqual(depth, self.NESTING,
                                 "the cnf lemma of %d bounds nests %d `fun` binders in one term" % (count, depth))
            self.assertLessEqual(fun_nesting(text), self.NESTING, count)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("1,600 bounds under a unit, 3.0 MB of Lean: 359 s at 5.3 GB on 2026-12-04, "
                            "about 43 s once the disjunction is eliminated without a binder per disjunct")
    def test_a_clause_of_sixteen_hundred_bounds_under_a_unit_verifies_within_three_minutes(self):
        # A wide margin both ways: 359.0 s (5.29 GB) for this certificate on
        # 2026-12-04, 42.7 s (3.62 GB) with the elimination written point-free,
        # 32 refuted disjuncts to a `have` (a scratch rewrite of the same text).
        # Lean is killed at the deadline, so today the test fails after 180 s.
        source = wide_clause_under_a_unit(1600)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text, report = lean_test_support.check(self, source, certificate, timeout=180)
        self.assertNotIn("sorryAx", report)
        self.assertLessEqual(fun_nesting(text), self.NESTING)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_true_disjunct_is_taken_at_any_position(self):
        # The disjuncts before b are cut off the front (Or.resolve_left), those
        # after it by resolve_second, and the last by Or.resolve_right, a
        # `have` every _AND_ELIM_STRIDE cuts: b first, in the middle of 41
        # disjuncts, and last. The helper is declared once, before the lemmas,
        # when used. Lean checks each text with the grind fallback of the cnf
        # lemma that holds the cuts dropped: the fallback proves the lemma
        # whatever the cuts are, so with it a wrong cut (two refutations
        # exchanged, say) would pass unnoticed.
        def uses(text):
            return tuple(text.count("(%s " % name) for name in ("Or.resolve_left", "resolve_second",
                                                                 "Or.resolve_right"))

        def structural(text):
            blocks, dropped = [], 0
            for block in text.split("\n\n"):
                if "theorem th_lemma_" in block and re.search(r"\((?:Or\.resolve_left|resolve_second) ", block):
                    block, count = re.subn(r"\n    \| \(unfold [^\n]*\n       grind \(splits := 64\)\)", "", block)
                    dropped += count
                blocks.append(block)
            self.assertEqual(dropped, 1)
            return "\n\n".join(blocks)

        for position, expected in ((0, (0, 39, 1)), (20, (20, 19, 1)), (40, (40, 0, 0))):
            source = wide_clause_under_a_unit(40, position)
            certificate, axioms = self.check(source, "clause-log", "qf_lra", 40, edit=structural)
            self.assertLessEqual(axioms, _STANDARD_AXIOMS)
            text = proof_to_lean.reconstruct(source, certificate)
            self.assertEqual(uses(text), expected, position)
            self.assertEqual(uses(structural(text)), expected, position)
            self.assertNotIn("fun _tail", text)
            self.assertEqual(text.count("\nprivate theorem resolve_second "), 1 if expected[1] else 0)
            if expected[1]:
                self.assertLess(text.index("\nprivate theorem resolve_second "), text.index("theorem th_lemma_"))
        # Up to a stride of disjuncts the elimination is the Or.elim chain as
        # before, and the helper is not declared.
        narrow = wide_clause_under_a_unit(proof_to_lean._AND_ELIM_STRIDE - 1)
        text = proof_to_lean.reconstruct(narrow, proof_certificate.export_clause_log_certificate(narrow))
        self.assertIn("(fun _tail => Or.elim _tail", text)
        self.assertNotIn("resolve_second", text)


# The grind fallback of a cnf lemma's structural proof (`first | (...) | (unfold ...; grind)`).
_CNF_FALLBACK = re.compile(r"\n    \| \(unfold [^\n]*\n       grind \(splits := 64\)\)")


def binders(lemma):
    """The names a lemma's proof binds one inside the other: its `have` and `let` steps.

    Each step's value and the rest of the proof are checked under every name
    bound before it, so a proof of n such steps is n binders deep.
    """
    return len(re.findall(r"\b(?:have|let) _", lemma))


class TestWideClauseRefutation(_WideLeanIntegration):
    """The cnf lemma that refutes every disjunct of a wide negated clause, and its cost.

    The cnf lemma of wide_clause_under_a_unit(n) states the clause `not (the
    assertion) \\/ not (b \\/ 1 <= x0 \\/ ...) \\/ 1 <= x0 \\/ ... \\/ 1 <= x(n-1)`
    and proves it by contradiction: the prover refutes each of the n + 2
    disjuncts of the negated clause (_PropositionalProver._refuted_tails, a
    tail every _AND_ELIM_STRIDE disjuncts, disjunct i from its stride's tail
    by i mod 32 steps of `mt (@Or.inr _ _)`), takes b out of the true wide
    disjunction against those refutations (_resolve_disjunct), and refutes
    `not b`. Each refutation is a `have` of its own, so the proof is a
    tactic block of about one `have` a bound, each checked under all the
    ones before it, and about 400 characters a bound (2026-12-05, build of
    a47c2550d, one Lean at a time, --memory=8192):

        bounds                       800       1,600     2,400     3,200
        cnf lemma                    324 kB    650 kB    977 kB    73 kB, grind alone
        its `have` steps             854       1,704     2,554     none
        lemma and definitions        9.4 s     39.3 s    95.8 s
          peak                       1.47 GB   3.18 GB   5.50 GB
        definitions alone            1.8 s     3.2 s               7.5 s
        whole certificate                      44.4 s    102.5 s   FAILS
          peak                                 3.61 GB   6.25 GB   8.01 GB

    Time and memory grow with the square of the bounds. Past about 2,450
    bounds the structural proof exceeds the prover's
    _STRUCTURAL_REWRITE_CHARS (1,000,000) and is not written: the lemma is
    left to its fallback, grind over the unfolded clause, and the 3,200-bound
    certificate fails after 100 s at 8.0 GB (the lemma out of 1,000,000
    heartbeats at `transform`, then kernel memory). Shorter text alone does
    not help: a scratch exporter that binds a tail per disjunct (143
    characters a bound, 3,254 `have` steps at 1,600 bounds) keeps the
    structural proof at 3,200 bounds, whose lemma then runs the kernel out of
    memory (8.30 GB after 170 s); with each refutation written in its one use
    instead of a `have` (the base text, 102 `have` steps at 3,200 bounds),
    the lemma and the definitions verify in 4.3, 9.3, and 24.5 s at 800,
    1,600, and 3,200 bounds (1.09, 1.85, 2.86 GB), but that text is still
    over the prover's budget at 3,200 bounds (1.14 MB).
    """

    # One name bound for every this many bounds at most, where the lemma binds
    # 1.07 a bound today (111 at 100 bounds, 429 at 400). A scratch exporter
    # that binds a tail every 8 refuted disjuncts and writes each refutation
    # where it is used binds 18 and 65 (0.16 a bound, 502 at 3,200 bounds),
    # and its 3,200-bound certificate verifies in 50.5 s at 2.92 GB.
    BOUNDS_A_BINDER = 2

    def lemma(self, text, count):
        """The certificate's one cnf lemma, which must keep its structural proof."""
        lemmas = lemma_texts(text)
        self.assertEqual(len(lemmas), 1, count)
        if "refine Classical.byContradiction" not in lemmas[0]:
            self.fail("the cnf lemma of %d bounds is its grind fallback alone (%d characters): %s ..."
                      % (count, len(lemmas[0]), lemmas[0][:200]))
        return lemmas[0]

    def structural(self, text):
        """The text with the cnf lemma's grind fallback dropped, so that Lean checks the structural proof alone."""
        text, dropped = _CNF_FALLBACK.subn("", text)
        self.assertEqual(dropped, 1)
        return text

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_refutations_of_a_wide_negated_clause_are_not_a_binder_each(self):
        # Lean checks the 100-bound certificate with the lemma's fallback
        # dropped (about a second); the 400-bound text is only reconstructed.
        # Today the lemma binds 111 and 429 names, one after the other.
        source = wide_clause_under_a_unit(100)
        certificate, axioms = self.check(source, "clause-log", "qf_lra", 100, edit=self.structural)
        self.assertLessEqual(axioms, _STANDARD_AXIOMS)
        wider = wide_clause_under_a_unit(400)
        texts = {100: proof_to_lean.reconstruct(source, certificate),
                 400: proof_to_lean.reconstruct(wider, proof_certificate.export_clause_log_certificate(wider))}
        for count, text in texts.items():
            lemma = self.lemma(text, count)
            self.assertLessEqual(binders(lemma), count // self.BOUNDS_A_BINDER,
                                 "the cnf lemma of %d bounds binds %d names one inside the other"
                                 % (count, binders(lemma)))
            self.assertLessEqual(fun_nesting(lemma), TestWideDisjunctionElimination.NESTING, count)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("3,200 bounds under a unit: today the cnf lemma's structural proof is over the prover's "
                            "budget and its grind fallback fails (100 s, 8.0 GB on 2026-12-05); about 50 s of "
                            "Lean once its refutations are not a binder each")
    def test_a_clause_of_thirty_two_hundred_bounds_under_a_unit_verifies(self):
        # Export and reconstruction take 10 to 40 s. A wide margin: the
        # certificate of a scratch exporter (a tail every 8 refuted disjuncts,
        # the refutations written in their uses, 154 characters a bound in the
        # lemma) verified in 50.5 s at 2.92 GB; a structural proof that binds
        # a name a bound ran the kernel out of memory after 170 s. Today the
        # lemma is the fallback alone, and Lean fails after 100 s at 8.0 GB.
        count = 3200
        source = wide_clause_under_a_unit(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text = proof_to_lean.reconstruct(source, certificate)
        lemma = self.lemma(text, count)
        self.assertLessEqual(binders(lemma), count // self.BOUNDS_A_BINDER)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)


class TestDistinctGateClauses(_WideLeanIntegration):
    """The alldiff gate clause of a distinct below the root, and its cost.

    distinct_under_an_or(n): the refutation uses the gate clause (or (not d)
    (not some_eq)) of a distinct d over n constants, n(n-1)/2 pairs, and
    some_eq, the or of their equalities in the order of the pairs. Its
    def_axiom lemma holds d and some_eq. Until 2026-12-05 it refuted some_eq
    one disjunct at a time (_distinct_gate_contradiction, which still does for
    a some_eq whose disjuncts are not the pairs in order): one Or.elim per
    disjunct, each under a `fun _tail =>` nested in the one before, and each
    disjunct refuted by its pair's conjunct projected out of d from d's root
    (`And.left (And.right (... d))`, as deep as the pair's position). So the
    lemma was one line whose length was the square of the pairs, under as
    many nested binders as pairs (build of dda870ff6, the "today" of the
    first two tests' comments; one Lean at a time, `lake env lean --trust=0
    -DwarningAsError=true --memory=8192`, one file):

        constants (pairs)    20 (190)    30 (435)    40 (780)    60 (1,770)   80 (3,160)
        Lean text            0.28 MB     1.29 MB     3.92 MB     19.40 MB     60.98 MB
        the def_axiom lemma  0.24 MB                 3.74 MB
        nested `fun`         190         435         780
        Lean                 10.8 s      FAILS 21.9 s FAILS 24.6 s
          peak               0.78 GB     1.45 GB     2.24 GB

    From 30 constants on the lemma runs out of the default 200,000 heartbeats
    ("(deterministic) timeout at `isDefEq`"). A scratch reconstruction
    (state/iter-153/scratch/dg_proto.py, not the fix) writes the refutation
    point-free instead, a helper `(k : r -> Not t) : (Not a /\\ r) -> Not (a
    \\/ t)` applied once per pair, `(step (step (... id))) d some_eq`, so
    each pair's conjunct is the head of the tail the step before passed on:

        Lean text            0.05 MB     0.11 MB     0.19 MB     0.43 MB      0.77 MB
        the def_axiom lemma  4.2 kB                  15.4 kB
        nested `fun`         2           2           2           2            2
        Lean                 0.5 s                   1.5 s       5.0 s        13.4 s
          peak               0.42 GB                 0.54 GB     0.82 GB      1.35 GB

    The reconstruction (_distinct_pairs_chain, 2026-12-05) writes that chain
    ascribed the type of its distinct side, `d -> _`, which spares Lean the
    metavariables of every step's implicit arguments (the lemma of 3,160
    pairs 10 s -> 0.3 s):

        Lean                 0.5 s       0.7 s       0.9 s       1.7 s        3.1 s
          peak               0.42 GB     0.46 GB     0.52 GB     0.68 GB      0.89 GB

    From 120 constants on the text fails in the or gate of some_eq instead
    (its clause (or some_eq (not e)) for the last pair: e injected by as many
    Or.inr as pairs, 1.0 s at 80 constants, out of heartbeats at 120).

    No smtlib-sample text has a def_axiom lemma over more than 30 literals
    (state/iter-153/scratch/defax_scan.py); the sample's wide distincts
    (QF_UF sokoban, 209 constants) are asserted at the root, whose pairs Z3
    logs one lemma each.
    """

    # The whole text, a pair: the prototype writes 240 to 260 bytes a pair at
    # 20 to 80 constants, the pairs' definitions (an equality, a conjunct of the
    # distinct, a disjunct of some_eq) about 200 of them; today 1,490 at 20
    # constants and 5,020 at 40.
    BYTES_A_PAIR = 600

    def reconstructed(self, count):
        source = distinct_under_an_or(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        return source, certificate, proof_to_lean.reconstruct(source, certificate)

    def assert_linear(self, count, text):
        pairs = count * (count - 1) // 2
        self.assertLessEqual(len(text), self.BYTES_A_PAIR * pairs,
                             "the certificate of a distinct of %d constants (%d pairs) under an or is %d characters"
                             % (count, pairs, len(text)))
        self.assertLessEqual(fun_nesting(text), TestWideDisjunctionElimination.NESTING,
                             "%d constants: `fun` terms nested in one line" % count)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clause_of_a_distinct_of_thirty_constants_under_an_or_verifies(self):
        # Today: 1.29 MB of text, its gate lemma 435 binders deep, and Lean out
        # of heartbeats in that lemma after 22 s. The 40-constant text (3.92 MB
        # today) is only reconstructed. The prototype checks 30 constants in
        # about a second.
        for count in (40, 30):
            source, certificate, text = self.reconstructed(count)
            self.assert_linear(count, text)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a distinct of 80 constants (3,160 pairs) under an or: today the gate lemma's text is "
                            "quadratic in the pairs (3.92 MB of text at 40 constants, Lean fails from 30 on); "
                            "13.4 s of Lean once its refutation is linear")
    def test_the_gate_clause_of_a_distinct_of_eighty_constants_under_an_or_verifies(self):
        # Export and reconstruction take a few seconds. A wide margin: the
        # prototype's 0.77 MB certificate verified in 13.4 s at 1.35 GB.
        count = 80
        source, certificate, text = self.reconstructed(count)
        self.assert_linear(count, text)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)

    def test_only_the_pairs_in_order_make_a_chain(self):
        # Disjunct i of some_eq equating pair i, for every pair: one step a
        # pair, the flipped ones by the symmetric step, the last by id or the
        # flip of its disequality. Any other some_eq (reordered, a pair
        # missing or repeated) keeps the proof a disjunct at a time.
        chain = proof_to_lean._distinct_pairs_chain
        steps = proof_to_lean._DISTINCT_REFUTE
        self.assertEqual(chain([(0, False), (1, True), (2, False)], 3, steps),
                         "(distinct_or_step (distinct_or_symm id))")
        self.assertEqual(chain([(0, True), (1, True)], 2, proof_to_lean._DISTINCT_BUILD),
                         "(distinct_and_symm distinct_ne_symm)")
        self.assertEqual(chain([(0, False)], 1, steps), "id")
        for matches in ([(1, False), (0, False), (2, False)], [(0, False), (1, False)],
                        [(0, False), (1, False), (1, False)], [(0, False), (1, False), (2, False), (2, True)]):
            self.assertIsNone(chain(matches, 3, steps), matches)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clauses_of_a_distinct_whose_pairs_are_written_first_verify(self):
        # Both gate clauses, some_eq's disjuncts in the pairs' orientation, all
        # flipped, or every other one flipped (its last pair not): each helper
        # of the chains, checked in Lean, with the standard axioms at most.
        cases = [(True, lambda position: False, {"distinct_and_step"}),
                 (True, lambda position: True, {"distinct_and_symm", "distinct_ne_symm"}),
                 (False, lambda position: position % 2 == 1, {"distinct_or_step", "distinct_or_symm"}),
                 (False, lambda position: True, {"distinct_or_symm", "distinct_ne_symm"})]
        inputs = []
        for denied, flipped, helpers in cases:
            source = distinct_after_its_pairs(6, denied, flipped)
            certificate = proof_certificate.export_clause_log_certificate(source)
            self.assertEqual(certificate["fragment"], "qf_uf")
            text = proof_to_lean.reconstruct(source, certificate)
            written = set(re.findall(r"^private theorem (distinct_\w+)", text, re.M))
            self.assertLessEqual(helpers, written, source)
            # Neither proof a disjunct at a time is left.
            self.assertNotIn("(fun _eq =>", text, source)
            inputs.append((source, certificate))
        lean_test_support.prefetch(inputs)
        for source, certificate in inputs:
            _, report = lean_test_support.check(self, source, certificate)
            self.assertNotIn("sorryAx", report)
            if ".unsat' does not depend on any axioms" not in report:
                axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
                self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("both gate chains of a distinct of 24 constants (276 pairs) across the chunks of its "
                            "conjunction: about 4 s of Lean")
    def test_the_chains_of_a_distinct_of_twenty_four_constants_cross_its_chunks(self):
        # Above proof_to_lean._CHUNKED_OPERANDS (256) pairs d is defined by
        # chunks (formula_N, then its tail formula_N_c1), which a step of the
        # chain unfolds where it reaches one. Both directions over all 276
        # pairs: d built from some_eq refuted (the pairs' disequalities after d
        # is denied; 15 s of Lean on 2026-12-05, most of it some_eq's tseitin
        # clause, 0.8 s since its direct proof, _or_gate_lemma), and some_eq
        # refuted from d, every third disjunct flipped (3 s).
        count = 24
        steps = count * (count - 1) // 2 - 1
        chain = r"\((?:\(distinct_%s_(?:step|symm) ){%d}(?:id|distinct_ne_symm)\){%d} : " % ("%s", steps, steps)
        cases = [(distinct_denied_before_its_pairs(count),
                  (chain % "and") + r"_ -> \((formula_\d+) _atoms _m\)\) ", "(distinct_and_step "),
                 (distinct_after_its_pairs(count, False, lambda position: position % 3 == 1),
                  (chain % "or") + r"\((formula_\d+) _atoms _m\) -> _\) ", "(distinct_or_symm ")]
        for source, pattern, step in cases:
            certificate = proof_certificate.export_clause_log_certificate(source)
            self.assertEqual(certificate["fragment"], "qf_uf")
            text = proof_to_lean.reconstruct(source, certificate)
            match = re.search(pattern, text)
            self.assertIsNotNone(match, "no chain over the %d pairs" % (steps + 1))
            self.assertIn(step, match.group(0))
            self.assertIn("def %s_c1 " % match.group(1), text, "d is not chunked")
            self.assertNotIn("(fun _eq =>", text)
            _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
            self.assertNotIn("sorryAx", report)
            if ".unsat' does not depend on any axioms" not in report:
                axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
                self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)


class TestWideOrGateClauses(_WideLeanIntegration):
    """The or gate's clause (or (not S) d1 ... dn) of a wide or S, and its cost.

    The clause says that S implies one of its disjuncts; Z3's sat.smt core
    adds it for an or below the root, and the refutation uses it when S holds
    and every disjunct is refuted. The exporter makes it a def-axiom node,
    and `proof_to_lean._def_axiom_lemma` proves it by contradiction: it binds
    every literal's refutation, `let _litK : Not dK := fun _value =>
    _not_clause (Or.inr (... (Or.inl _value)))`, an injection K deep into
    the clause, then refutes S by one `Or.elim` a disjunct, each under a
    `fun _tail =>` nested in the one before (`_gate_contradiction`, a true
    or). So the lemma's text is the square of the width, and Lean's time on
    it about the cube (0.5, 3.8, 15.5 s at 100, 200, 300 atoms below).

    true_disjunction_of_false_atoms(n): q = (or a0 ... a(n-1)), q, every ai
    denied (fragment propositional). distinct_denied_before_its_pairs(n):
    some_eq of a distinct over n constants, the or of its n(n-1)/2 pairs'
    equalities, whose pairs are asserted unequal; the clause has a literal a
    pair and one more. Measured 2026-12-05 on the build of e7a850620, one
    Lean at a time (`lake env lean --trust=0 -DwarningAsError=true
    --memory=8192`, one file; the lemma's time is the profiler's):

        atoms                   100        200        300        400        800       3,200
        Lean text               0.09 MB    0.27 MB    0.54 MB    0.91 MB    3.38 MB   48.12 MB
        the def_axiom lemma     0.06 MB    0.21 MB    0.44 MB    0.77 MB    2.98 MB   46.49 MB
        Lean                    1.1 s      4.8 s      17.6 s     FAILS 6.4 s
          the lemma             0.5 s      3.8 s      15.5 s     out of heartbeats
          peak                  0.48 GB    0.70 GB    1.00 GB    1.13 GB

        constants (pairs)       16 (120)   20 (190)   24 (276)   30 (435)   40 (780)  80 (3,160)
        Lean text               0.14 MB    0.28 MB    0.52 MB    1.12 MB    3.37 MB   47.51 MB
        the def_axiom lemma     0.08 MB    0.19 MB    0.38 MB    0.91 MB    2.84 MB   45.35 MB
        Lean                    1.6 s      4.9 s      15.3 s     FAILS 6.5 s
          the lemma             1.0 s      3.8 s      13.4 s     out of heartbeats
          peak                  0.54 GB    0.71 GB    1.02 GB    1.16 GB

    The failures are "(deterministic) timeout at `isDefEq`, maximum number of
    heartbeats (200000)" at the def_axiom lemma. A scratch rewrite of the
    same texts (state/iter-154/scratch/proto.py, mode direct; not the fix),
    for a clause whose literals after (not S) are S's disjuncts in order, as
    in both families: `_not_clause (Or.inr s)`, s the proof of S by
    contradiction from `_not_clause (Or.inl _)`, and no literal bound:

        atoms                   400        800        1,600      3,200
        Lean text               0.14 MB    0.40 MB    0.81 MB    1.63 MB
        Lean                    0.9 s      1.3 s      3.4 s      8.0 s
          peak                  0.47 GB    0.60 GB    0.77 GB    1.20 GB

        constants (pairs)       16 (120)   30 (435)   40 (780)   56 (1,540) 80 (3,160)
        Lean text               0.06 MB    0.21 MB    0.53 MB    1.05 MB    2.16 MB
        Lean                    0.5 s      1.1 s      1.5 s      4.1 s      10.0 s
          peak                  0.43 GB    0.53 GB    0.68 GB    0.88 GB    1.44 GB

    No smtlib-sample text has a def_axiom lemma over 30 literals
    (state/iter-153/scratch/defax_scan.py).

    Since 2026-12-05 `proof_to_lean._or_gate_lemma` writes that direct
    proof. Measured the same way: 400 atoms 0.14 MB, 0.9 s, 0.47 GB; 3,200
    atoms 1.63 MB, 5.1 s, 1.31 GB; 30 constants 0.21 MB, 1.1 s, 0.52 GB; 80
    constants 2.16 MB, 6.5 s, 1.60 GB.
    """

    # The whole text, a disjunct of the clause: the scratch rewrite writes 340
    # to 510 bytes a disjunct (atoms) and 490 to 690 (pairs, with each pair's
    # equality, disequality, conjunct of the distinct and outlined proof step);
    # before _or_gate_lemma 4,230 at 800 atoms and 4,320 at 780 pairs.
    BYTES_A_DISJUNCT = 1200

    def certified(self, source, width, fragment):
        """Export source, check that its refutation uses the or gate's clause of width + 1 literals, and reconstruct."""
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        self.assertEqual(widest_def_axiom(certificate), width + 1,
                         "the refutation no longer uses the or gate's clause over all %d disjuncts" % width)
        return certificate, proof_to_lean.reconstruct(source, certificate)

    def assert_linear(self, width, text, what):
        self.assertLessEqual(len(text), self.BYTES_A_DISJUNCT * width,
                             "the certificate of %s (an or of %d disjuncts) is %d characters"
                             % (what, width, len(text)))
        self.assertLessEqual(fun_nesting(text), TestWideDisjunctionElimination.NESTING,
                             "%s: `fun` terms nested in one line" % what)

    def assert_verifies(self, source, certificate, text):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    def atoms(self, count):
        source = true_disjunction_of_false_atoms(count)
        certificate, text = self.certified(source, count, "propositional")
        self.assert_linear(count, text, "%d false atoms" % count)
        return source, certificate, text

    def pairs(self, count):
        source = distinct_denied_before_its_pairs(count)
        pairs = count * (count - 1) // 2
        certificate, text = self.certified(source, pairs, "qf_uf")
        self.assert_linear(pairs, text, "some_eq of a distinct of %d constants" % count)
        return source, certificate, text

    def test_only_the_clause_in_the_order_of_the_or_is_proved_directly(self):
        # _or_gate_lemma decides from the graph: the literals after (not S)
        # must be S's arguments in order. Any other order keeps the proof a
        # literal at a time (Lean checks both orders of (or (not (or p q r)) p
        # q r) in test_all_def_axiom_gate_schemas_and_literal_orders), and a
        # clause short of a disjunct is still rejected.
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(assert false)"
        direct = re.compile(r"\n  _not_clause \(Or\.inr \(@Decidable\.byContradiction \(formula_(\d+) _atoms\) _df\1 "
                            r"\(fun _value => _not_clause \(Or\.inl _value\)\)\)\)\n")
        for clause, expected in (("(or (not (or p q r)) p q r)", True), ("(or (not (or p q)) p q)", True),
                                 ("(or (not (or p q r)) r q p)", False), ("(or (not (or p q r)) p r q)", False),
                                 ("(or p q r (not (or p q r)))", False)):
            with self.subTest(clause=clause):
                text = proof_to_lean.reconstruct(source, make_certificate(
                    source, [("def-axiom", [], clause), ("asserted", [], "false")]))
                self.assertEqual(bool(direct.search(text)), expected)
                self.assertEqual("  let _lit" in text, not expected)
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
            proof_to_lean.reconstruct(source, make_certificate(
                source, [("def-axiom", [], "(or (not (or p q r)) p q)"), ("asserted", [], "false")]))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clause_of_an_or_of_four_hundred_false_atoms_verifies(self):
        # Before _or_gate_lemma the 800-atom text (only reconstructed) was
        # 3.38 MB, its lemma 799 binders deep, and Lean ran out of heartbeats
        # in the 400-atom lemma after 6.4 s. The direct proof checks 400 atoms
        # in 0.9 s.
        self.atoms(800)
        self.assert_verifies(*self.atoms(400))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("an or of 3,200 false atoms: its gate clause's lemma was 46.5 MB of text (quadratic) "
                            "and Lean failed from 400 atoms on before _or_gate_lemma; about 5 s of Lean now")
    def test_the_gate_clause_of_an_or_of_thirty_two_hundred_false_atoms_verifies(self):
        # Export and reconstruction take about 7 s. A wide margin: the direct
        # proof's 1.63 MB verified in 5.1 s at 1.31 GB.
        self.assert_verifies(*self.atoms(3200))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clause_of_some_eq_of_a_distinct_of_thirty_constants_verifies(self):
        # Before _or_gate_lemma the 40-constant text (only reconstructed) was
        # 3.37 MB, and Lean ran out of heartbeats in the 30-constant lemma
        # (435 pairs) after 6.5 s. The direct proof checks 30 constants in
        # 1.1 s.
        self.pairs(40)
        self.assert_verifies(*self.pairs(30))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("some_eq of a distinct of 80 constants (3,160 pairs): its gate clause's lemma was "
                            "45.4 MB of text and Lean failed from 30 constants on before _or_gate_lemma; about 7 s "
                            "of Lean now")
    def test_the_gate_clause_of_some_eq_of_a_distinct_of_eighty_constants_verifies(self):
        # Export and reconstruction take about 6 s. A wide margin: the direct
        # proof's 2.16 MB verified in 6.5 s at 1.60 GB.
        self.assert_verifies(*self.pairs(80))


class TestWideAndGateClauses(_WideLeanIntegration):
    """The and gate's clause (or S (not a1) ... (not an)) of a wide and S, and its cost.

    The clause says that S holds once each of its operands does; Z3's
    sat.smt core adds it for an and below the root, and the refutation uses
    it when S is false and every operand holds. The exporter makes it a
    def-axiom node. Before `proof_to_lean._and_gate_lemma` (2026-12-05,
    last paragraph), when `_or_gate_lemma` (iter-154) proved only the or
    gate's clause directly, `_def_axiom_lemma` proved this one the general
    way: it bound every literal's refutation, `let _litK : Not (Not aK) :=
    fun _value => _not_clause (Or.inr (... (Or.inl _value)))`, an injection
    K deep into the clause, then built S by And.intro over each operand by
    contradiction from its `_litK` and refuted it by `_lit0`. So the lemma's
    text was the square of the width, and Lean's time on it grew faster
    still (2.5, 9.1 s at 200, 300 atoms below).

    false_conjunction_of_true_atoms(n): q = (and a0 ... a(n-1)), (not q),
    every ai asserted (fragment propositional).
    denied_conjunction_of_true_equalities(n): (or p (not (and (= x0 y0)
    ...))), (not p), every equality asserted (fragment qf_uf). In both the
    clause has a literal an operand and one more. Measured 2026-12-05 on the
    build of 7bf9a338e, one Lean at a time (`lake env lean --trust=0
    -DwarningAsError=true --memory=8192`, one file; the lemma's time is the
    profiler's):

        atoms                   100        200        300        400        800        3,200
        Lean text               0.11 MB    0.30 MB    0.59 MB    0.97 MB    3.64 MB    49.19 MB
        the def_axiom lemma     0.07 MB    0.22 MB    0.47 MB    0.81 MB    3.05 MB    46.78 MB
        Lean                    0.9 s      3.5 s      11.1 s     FAILS 6.8 s
          the lemma             0.4 s      2.5 s      9.1 s      out of heartbeats
          peak                  0.48 GB    0.70 GB    1.06 GB    1.18 GB

        equalities              200        300        400        800
        Lean text               0.36 MB    0.68 MB    1.09 MB    3.77 MB
        the def_axiom lemma     0.22 MB    0.47 MB    0.81 MB    3.06 MB
        Lean                    3.9 s      12.2 s     FAILS 7.0 s
          the lemma             2.7 s      9.9 s      out of heartbeats
          peak                  0.75 GB    1.13 GB    1.20 GB

    The failures are "(deterministic) timeout at `whnf`" (atoms) and "at
    `isDefEq`" (equalities), "maximum number of heartbeats (200000)", at the
    def_axiom lemma. A scratch rewrite of the same texts
    (state/iter-155/scratch/proto.py; not the fix): `_not_clause (Or.inl
    ((chain : _ -> S) (fun _tail => _not_clause (Or.inr _tail))))`, the
    chain one helper step an operand, each building the operand from the
    head of the clause's tail by its decidability (`and_gate_step _df1
    (... (and_gate_last _dfn))`), and no literal bound:

        atoms                   400        800        1,600      3,200
        Lean text               0.19 MB    0.64 MB    1.31 MB    2.64 MB
        the def_axiom lemma     28 kB      55 kB      112 kB     227 kB
        Lean                    1.1 s      2.1 s      5.4 s      16.3 s
          peak                  0.54 GB    0.81 GB    1.45 GB    3.24 GB

        equalities              400        800        1,600
        Lean text               0.31 MB    0.77 MB    1.56 MB
        Lean                    1.5 s      2.5 s      7.0 s
          peak                  0.61 GB    0.93 GB    1.67 GB

    (Most of the 3,200-atom check is the theorem unsat, 8.2 s, not the
    lemma.) The tests assert what any linear proof gives: the whole text
    within a bound per operand, no deep `fun` nesting, and Lean's verdict.

    Since 2026-12-05 `proof_to_lean._and_gate_lemma` writes that chain.
    Measured the same way: 300 atoms 0.15 MB, 0.9 s, 0.49 GB; 400 atoms
    0.19 MB, 1.2 s, 0.54 GB; 3,200 atoms 2.64 MB, 16.6 s, 3.24 GB; 400
    equalities 0.31 MB, 1.5 s, 0.61 GB; 1,600 equalities 1.56 MB, 7.0 s,
    1.67 GB.
    """

    # The whole text, an operand of the clause: the chain writes 480 to 830
    # bytes an operand (atoms) and 750 to 970 (equalities, with each
    # equality's terms and outlined proof steps); before _and_gate_lemma 2,430
    # at 400 atoms, 4,550 at 800, and 4,720 at 800 equalities.
    BYTES_AN_OPERAND = 1500

    def certified(self, source, width, fragment):
        """Export source, check that its refutation uses the and gate's clause of width + 1 literals, and reconstruct."""
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        self.assertEqual(widest_def_axiom(certificate), width + 1,
                         "the refutation no longer uses the and gate's clause over all %d operands" % width)
        return certificate, proof_to_lean.reconstruct(source, certificate)

    def assert_linear(self, width, text, what):
        self.assertLessEqual(len(text), self.BYTES_AN_OPERAND * width,
                             "the certificate of %s (an and of %d operands) is %d characters"
                             % (what, width, len(text)))
        self.assertLessEqual(fun_nesting(text), TestWideDisjunctionElimination.NESTING,
                             "%s: `fun` terms nested in one line" % what)

    def assert_verifies(self, source, certificate, text):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    def atoms(self, count):
        source = false_conjunction_of_true_atoms(count)
        certificate, text = self.certified(source, count, "propositional")
        self.assert_linear(count, text, "%d true atoms" % count)
        return source, certificate, text

    def equalities(self, count):
        source = denied_conjunction_of_true_equalities(count)
        certificate, text = self.certified(source, count, "qf_uf")
        self.assert_linear(count, text, "%d true equalities" % count)
        return source, certificate, text

    def test_only_the_clause_in_the_order_of_the_and_is_proved_directly(self):
        # _and_gate_lemma decides from the graph: the literals after S must
        # be the negations of S's arguments in order. Any other clause keeps
        # the proof a literal at a time (Lean checks both orders of (or (and p
        # q r) (not p) (not q) (not r)) in
        # test_all_def_axiom_gate_schemas_and_literal_orders), an operand's
        # negation written without its double negation among them, and a
        # clause short of an operand is still rejected.
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(assert false)"
        direct = re.compile(r"\n  _not_clause \(Or\.inl \(\((?:\(and_gate_step _df\d+ )+\(and_gate_last _df\d+\)\)+ "
                            r": _ -> \(formula_\d+ _atoms\)\) \(fun _tail => _not_clause \(Or\.inr _tail\)\)\)\)\n")
        for clause, expected in (("(or (and p q r) (not p) (not q) (not r))", True),
                                 ("(or (and p q) (not p) (not q))", True),
                                 ("(or (and p q r) (not r) (not q) (not p))", False),
                                 ("(or (and p q r) (not p) (not r) (not q))", False),
                                 ("(or (not p) (not q) (not r) (and p q r))", False),
                                 ("(or (and (not p) q) p (not q))", False)):
            with self.subTest(clause=clause):
                text = proof_to_lean.reconstruct(source, make_certificate(
                    source, [("def-axiom", [], clause), ("asserted", [], "false")]))
                self.assertEqual(bool(direct.search(text)), expected)
                self.assertEqual("  let _lit" in text, not expected)
                self.assertEqual("private theorem and_gate_step " in text, expected)
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
            proof_to_lean.reconstruct(source, make_certificate(
                source, [("def-axiom", [], "(or (and p q r) (not p) (not q))"), ("asserted", [], "false")]))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clause_of_an_and_of_four_hundred_true_atoms_verifies(self):
        # Before _and_gate_lemma the 800-atom text (only reconstructed) was
        # 3.64 MB, its lemma 801 lets each injected as deep as its position,
        # and Lean ran out of heartbeats in the 400-atom lemma after 6.8 s.
        # The chain checks 400 atoms in 1.2 s.
        self.atoms(800)
        self.assert_verifies(*self.atoms(400))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("an and of 3,200 true atoms: its gate clause's lemma was 46.8 MB of text (quadratic) "
                            "and Lean failed from 400 atoms on before _and_gate_lemma; about 17 s of Lean now")
    def test_the_gate_clause_of_an_and_of_thirty_two_hundred_true_atoms_verifies(self):
        # Export and reconstruction took about 6 s before the chain, 5 s now.
        # A wide margin: its 2.64 MB verified in 16.6 s at 3.24 GB.
        self.assert_verifies(*self.atoms(3200))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_gate_clause_of_a_denied_and_of_four_hundred_equalities_verifies(self):
        # Before _and_gate_lemma the 800-equality text (only reconstructed)
        # was 3.77 MB, and Lean ran out of heartbeats in the 400-equality
        # lemma after 7.0 s. The chain checks 400 equalities in 1.5 s.
        self.equalities(800)
        self.assert_verifies(*self.equalities(400))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a denied and of 1,600 equalities: its gate clause's lemma was quadratic and Lean "
                            "failed from 400 equalities on before _and_gate_lemma; about 7 s of Lean now")
    def test_the_gate_clause_of_a_denied_and_of_sixteen_hundred_equalities_verifies(self):
        # A wide margin: the chain's 1.56 MB verified in 7.0 s at 1.67 GB.
        self.assert_verifies(*self.equalities(1600))


class TestDeepDisjunctInjection(_WideLeanIntegration):
    """A proof of a wide or S from one of its disjuncts far into it, and its cost.

    Wherever a proof establishes S from its disjunct k, the reconstruction
    writes the injection `Or.inr (Or.inr (... (Or.inl d)))`, k `Or.inr`
    deep (`proof_to_lean._inject`). Until 2026-12-05 S was one flat
    definition, formula_N := (Or d0 (Or d1 (... dn))): unlike a conjunction
    above `_CHUNKED_OPERANDS` operands, which was defined in chunks
    (`_formula_definitions`), an or of any width was written out. Lean
    elaborated each `Or.inr` against what was left of S, assigning a
    metavariable that tail of S, so the injection cost it about the square
    of k. The text was linear (130 to 140 bytes an atom below), the
    elaboration was not. Since then an or above `_CHUNKED_OPERANDS`
    disjuncts is defined in chunks of 32 too
    (TestChunkedDisjunctionDefinitions), and what Lean assigns a step is at
    most a chunk and the next one's name. The measurements below are of the
    flat definitions.

    false_disjunction_of_a_true_last_atom(n): q = (or a0 ... a(n-1)), (not
    q), a(n-1): the refutation uses the or gate's short clause (or S (not
    a(n-1))), whose def_axiom lemma refutes `Not S` by `a(n-1)` injected
    n - 1 deep (`_gate_contradiction`, a false or). Measured 2026-12-05 on
    the build of d8e53e37b, one Lean at a time (`lake env lean --trust=0
    -DwarningAsError=true --memory=8192`, one file; the lemma's time is the
    profiler's):

        atoms                   2,000      4,000      8,000          32,000
        Lean text               0.26 MB    0.53 MB    1.06 MB        4.39 MB
        Lean                    1.2 s      2.7 s      FAILS 7.5 s    FAILS 21.8 s
          the def_axiom lemma   0.3 s      1.2 s      4.7 s, out     5.6 s, out
          peak                  0.56 GB    0.75 GB    1.11 GB        2.69 GB

    ("out": "(deterministic) timeout at `isDefEq`, maximum number of
    heartbeats (200000)" in the lemma.)

    denied_disjunction_of_a_true_last_atom(n): (or p (not S)), (not p),
    a(n-1): a cnf lemma, whose prover proof states `have _f : S := (Or.inr
    ...)` the same way, under the lemma's 1,000,000 heartbeats: 8.0 s at
    8,000 atoms (1.06 MB; 4.7 s of it that `refine`), and at 32,000 atoms
    (4.38 MB) Lean FAILS after 49.0 s at 2.71 GB, out of those heartbeats
    ("at `whnf`").

    distinct_under_an_or(n) reaches the same injection in the or gate of
    some_eq, the or of the distinct's pairs (TestDistinctGateClauses): at
    120 constants (7,140 pairs, 1.73 MB) Lean FAILS after 9.7 s, out of
    heartbeats in the def_axiom lemma of (or some_eq (not e)) for the last
    pair (5.1 s).

    A scratch rewrite of the same texts (state/iter-156/scratch/chunk_or.py;
    not the fix) defines each or over more than 256 disjuncts in chunks of
    32, the chunk's last disjunct the next chunk by name, as wide
    conjunctions are, and leaves every proof as it is:

        false_disjunction_of_a_true_last_atom   8,000: 3.0 s, 1.05 GB   32,000: 20.5 s, 3.10 GB
        denied_disjunction_of_a_true_last_atom  32,000: 22.4 s, 3.17 GB
        distinct_under_an_or                    120: 5.0 s, 1.48 GB

    The one smtlib-sample text with an or over 256 disjuncts, QF_LIA
    bofill-scheduling ex2360_2400_100 (303, injected 302 deep), verifies
    either way (14.0 and 12.4 s, 2.90 GB).

    (8.4 s of each 32,000-atom check is Lean parsing the cnf lemma's grind
    fallback, one `unfold` of 32,000 names.) The tests assert Lean's verdict,
    a linear text, and that no budget was raised to get there (the def_axiom
    lemmas keep Lean's default 200,000 heartbeats, no declaration has more
    than 1,000,000); nothing about how S or the injection is written.
    """

    # The most heartbeats a declaration may set (the cnf lemmas' budget).
    MOST_HEARTBEATS = 1000000

    # The whole text, an atom (or a pair of the distinct): 130 to 140 bytes
    # with the flat ors for both atom families at 8,000 and 32,000 atoms, 243
    # a pair for the distinct of 120 constants; with the chunks 2% more. A
    # margin for a few names a chunk.
    BYTES_AN_ATOM = 250
    BYTES_A_PAIR = 400

    def assert_within_budgets(self, text):
        lines = text.splitlines()
        for index, line in enumerate(lines):
            if "maxHeartbeats" not in line:
                continue
            budget = re.fullmatch(r"\s*set_option maxHeartbeats (\d+) in", line)
            self.assertIsNotNone(budget, line)
            self.assertTrue(0 < int(budget.group(1)) <= self.MOST_HEARTBEATS, line)
            following = index + 1
            while lines[following].lstrip().startswith("set_option "):
                following += 1
            self.assertNotIn("theorem def_axiom_", lines[following])

    def assert_verifies(self, source, certificate, text):
        self.assert_within_budgets(text)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=300)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    def reconstructed(self, source, count, bound, fragment="propositional", certificate=None):
        if certificate is None:
            certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLessEqual(len(text), bound * count, "%d: the certificate is %d characters" % (count, len(text)))
        return source, certificate, text

    def short_gate(self, count):
        source = false_disjunction_of_a_true_last_atom(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        # The refutation keeps using the gate clause of the last disjunct.
        self.assertIn((count, count - 1), short_or_gate_clauses(certificate))
        return self.reconstructed(source, count, self.BYTES_AN_ATOM, certificate=certificate)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_an_or_of_eight_thousand_atoms_from_its_last_verifies(self):
        # With the flat or: 1.06 MB, and Lean out of heartbeats in the
        # def_axiom lemma of (or (not a7999) S) after 7.5 s (4.7 s in that
        # lemma; 1.2 s at 4,000 atoms). With the or in chunks of 32 the text
        # checks in 3.1 s.
        self.assert_verifies(*self.short_gate(8000))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("an or of 32,000 atoms proved from its last: with a flat or Lean ran out of heartbeats in "
                            "the gate lemma's injection from 8,000 atoms on; about 21 s of Lean in chunks")
    def test_an_or_of_thirty_two_thousand_atoms_from_its_last_verifies(self):
        # Export and reconstruction take about 20 s. With the flat or Lean
        # failed after 21.8 s (heartbeats, the def_axiom lemma). A wide
        # margin: in chunks, 4.49 MB verified in 21.6 s at 3.10 GB.
        self.assert_verifies(*self.short_gate(32000))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a denied or of 32,000 atoms, its cnf lemma proving the or from its last disjunct: "
                            "with a flat or Lean ran out of the lemma's heartbeats; about 23 s of Lean in chunks")
    def test_a_denied_or_of_thirty_two_thousand_atoms_from_its_last_verifies(self):
        # Export and reconstruction take about 7 s. With the flat or Lean
        # failed after 49.0 s (the cnf lemma's 1,000,000 heartbeats). A wide
        # margin: in chunks, 4.49 MB verified in 23.4 s at 3.18 GB.
        count = 32000
        self.assert_verifies(*self.reconstructed(denied_disjunction_of_a_true_last_atom(count), count,
                                                 self.BYTES_AN_ATOM))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("some_eq of a distinct of 120 constants (7,140 pairs) proved from its last pair: with a "
                            "flat or Lean ran out of heartbeats in that gate lemma; about 5 s of Lean in chunks")
    def test_the_or_gate_of_some_eq_of_a_distinct_of_one_hundred_twenty_constants_verifies(self):
        # Export and reconstruction take about 3 s. With the flat or Lean
        # failed after 9.7 s (heartbeats, the def_axiom lemma of (or some_eq
        # (not e)), 5.1 s). A wide margin: in chunks, 1.76 MB verified in 5.0
        # s at 1.48 GB.
        count = 120
        pairs = count * (count - 1) // 2
        self.assert_verifies(*self.reconstructed(distinct_under_an_or(count), pairs, self.BYTES_A_PAIR, "qf_uf"))


class TestChunkedDisjunctionDefinitions(_WideLeanIntegration):
    """An or above _CHUNKED_OPERANDS disjuncts is defined in chunks, as a wide conjunction is (_formula_definitions).

    Chunk k ends in chunk k + 1 by its name, so a proof of the or from a
    disjunct far into it is linear in Lean (TestDeepDisjunctInjection); an
    `unfold` of the or names its chunks after it, in order (_formula_names).
    """

    def test_an_or_above_the_limit_is_defined_in_chunks_that_unfold_to_it(self):
        # No Lean: the definitions, through the legacy core.
        stride, limit = proof_to_lean._AND_ELIM_STRIDE, proof_to_lean._CHUNKED_OPERANDS
        for width in (limit, limit + 1, limit + stride, 1000):
            source = wide_disjunction(width)
            certificate = proof_certificate.export_certificate(source)
            text = proof_to_lean.reconstruct(source, certificate)
            with patch.object(proof_to_lean, "_CHUNKED_OPERANDS", width):
                whole = proof_to_lean.reconstruct(source, certificate)
            flat, chunked = formula_definitions(whole), formula_definitions(text)
            (name,) = [name for name, body in flat.items() if body.count("(Or ") == width - 1]
            chunks = [chunk for chunk in chunked if chunk.startswith(name + "_c")]
            count = (width + stride - 1) // stride if width > limit else 1
            with self.subTest(width=width):
                # Chunk k is written before chunk k - 1, which names it, and all before the or.
                self.assertEqual(chunks, ["%s_c%d" % (name, chunk) for chunk in reversed(range(1, count))])
                self.assertEqual(set(chunked) - set(chunks), set(flat))
                if width <= limit:
                    self.assertEqual(text, whole)
                    continue
                # Every chunk but the last holds a stride of disjuncts and then the next chunk;
                # with the chunks unfolded, the definition is the or written out. No theorems.
                body = chunked[name]
                for chunk in reversed(chunks):
                    self.assertEqual(body.count("(Or "), stride)
                    self.assertTrue(body.endswith("(%s _atoms)" % chunk + ")" * stride), chunk)
                    body = chunked[chunk]
                self.assertEqual(body.count("(Or "), (width - 1) % stride)
                self.assertEqual(unfolded(self, chunked, name), flat[name])
                self.assertNotIn("theorem %s_t" % name, text)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_unfolded_fallback_of_a_cnf_lemma_reaches_into_the_chunks_of_an_or(self):
        # denied_disjunction_of_a_true_last_atom(300) with the cnf lemma's
        # structural proof withheld: the lemma is the unfolded fallback
        # alone, and grind needs the last disjunct of S, in S's last chunk.
        # With S's chunks left out of the `unfold`, Lean rejected the lemma
        # (2026-12-05): the disjunct a299, folded in S's last chunk, was not
        # there for `unfold` to unfold.
        count, stride = 300, proof_to_lean._AND_ELIM_STRIDE
        source = denied_disjunction_of_a_true_last_atom(count)
        certificate = self.export(source, "clause-log")
        found = proof_to_lean._cnf_refutation
        with patch.object(proof_to_lean, "_cnf_refutation",
                          lambda *args, **kwargs: (None,) + found(*args, **kwargs)[1:3] + (None,)):
            text = proof_to_lean.reconstruct(source, certificate)
        (name,) = chunked_definitions(formula_definitions(text))
        chunks = [name] + ["%s_c%d" % (name, chunk) for chunk in range(1, (count + stride - 1) // stride)]
        (lemma,) = lemma_texts(text)
        self.assertNotIn("first", lemma)
        self.assertIn(" %s " % " ".join(chunks), lemma.split("\n  unfold ", 1)[1].split("\n", 1)[0] + " ")
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertNotIn("sorryAx", report)


if __name__ == "__main__":
    unittest.main()
