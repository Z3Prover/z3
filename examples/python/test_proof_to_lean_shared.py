############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Boolean gates shared by several parents in the Lean
# reconstruction: circuit benchmarks bind every gate with let and read it in
# several places, so an assertion of a few kilobytes is a DAG whose
# expansion as a tree is exponential in its depth. The reconstruction must
# take time in the size of the DAG, not of the tree.
############################################
import json
from pathlib import Path
import subprocess
import sys
import textwrap
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

# Seconds a reconstruction may take in its own process. Every input below
# reconstructs in well under a second when the shared gates cost once each.
_RECONSTRUCTION_SECONDS = 60

# A gate of each chain reads the gate below it, b, twice or three times
# once Boolean ites and xors are expanded as proof_to_lean reads them
# (_boolean_connective): (ite c t e) is (or (and c t) (and (not c) e)).
GATES = {
    # b in both branches.
    "ite": "(ite p{k} (or b{k} q{k}) (and b{k} r{k}))",
    # b as the condition and in a branch: three readings.
    "ite_condition": "(ite b{k} p{k} (and b{k} q{k}))",
    # b under both polarities of a conjunction of clauses.
    "clauses": "(and (or b{k} q{k}) (or (not b{k}) r{k} p{k}))",
    # (xor b p) reads b twice, the conjunction once more.
    "xor": "(or (xor b{k} p{k}) (and b{k} q{k}))",
}


def shared_gate_chain(gate, depth):
    """One assertion of depth let-bound gates over (<= x y), each reading the one below it more than once.

    With every p true and every q false each gate is equivalent to the one
    below it (or to its negation, for xor, so depth is even), and (> x y)
    refutes the chain. Z3 logs the asserted chain as an assumption it
    clausified, which the exporter ties to the assertion with a cnf lemma
    over the chain's Boolean structure.
    """
    lines = ["(set-logic QF_LIA)", "(declare-const x Int)", "(declare-const y Int)"]
    for k in range(depth):
        lines += ["(declare-const p%d Bool)" % k, "(declare-const q%d Bool)" % k, "(declare-const r%d Bool)" % k]
    body = "(<= x y)"
    for k in range(depth):
        body = "(let ((b%d %s)) %s)" % (k, body, GATES[gate].format(k=k))
    lines.append("(assert %s)" % body)
    for k in range(depth):
        lines += ["(assert p%d)" % k, "(assert (not q%d))" % k]
    lines += ["(assert (> x y))", "(check-sat)"]
    return "\n".join(lines) + "\n"


_CHILD = textwrap.dedent("""\
    import json, sys
    sys.path.insert(0, sys.argv[1])
    import proof_to_lean
    job = json.load(sys.stdin)
    sys.stdout.write(proof_to_lean.reconstruct(job["source"], job["certificate"]))
""")


def reconstruct_within(test, source, certificate, seconds=_RECONSTRUCTION_SECONDS):
    """proof_to_lean.reconstruct in a process of its own, failing the test if it takes more than seconds.

    The reconstruction runs elsewhere because a computation that expands
    the sharing (hashing or comparing a nested tuple per tree node) runs in
    C and is not interrupted by a signal: in the test's own process it
    would hang the test, and the CI shard with it, instead of failing.
    """
    job = json.dumps({"source": source, "certificate": certificate})
    try:
        result = subprocess.run([sys.executable, "-c", _CHILD, str(_EXAMPLES)], input=job, text=True,
                                capture_output=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        raise test.failureException("the reconstruction did not finish within %d s" % seconds) from None
    if result.returncode != 0:
        raise test.failureException("the reconstruction failed:\n%s" % result.stderr[-3000:])
    return result.stdout


def _cnf_lemmas(certificate):
    declarations = certificate["declarations"]
    return [index for index, node in enumerate(certificate["nodes"])
            if declarations[node["declaration"]]["name"] == "th-lemma"
            and declarations[node["declaration"]]["parameters"] == ["cnf"]]


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestSharedGateChains(unittest.TestCase):
    """Chains of 40 gates: 2**40 or 3**40 nodes as trees, a few hundred as DAGs."""

    DEPTH = 40

    def check_chain(self, gate):
        source = shared_gate_chain(gate, self.DEPTH)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assertEqual(len(_cnf_lemmas(certificate)), 1)  # over the whole chain
        text = reconstruct_within(self, source, certificate)
        # Every gate is defined once and named where it is read: the text
        # grows with the depth, not with the tree.
        self.assertLess(len(text), 20000 * self.DEPTH)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_ite_chain_verifies(self):
        self.check_chain("ite")

    def test_ite_condition_chain_verifies(self):
        self.check_chain("ite_condition")

    def test_clause_chain_verifies(self):
        self.check_chain("clauses")

    def test_xor_chain_verifies(self):
        self.check_chain("xor")


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestSharedCircuit(unittest.TestCase):
    def test_ten_frame_circuit_reconstructs_in_time(self):
        # SMT-LIB QF_IDL RTCL/b13_tf_10/ckt_PROP1_tf_10: the cnf lemma's
        # Boolean structure has 3,664 distinct nodes and 2.7e11 as a tree.
        # The two test_proof_to_lean_lia tests of this input
        # (test_circuit_cnf_lemma_*) ran for more than 100 minutes in
        # _structure_names, hashing the structures, under Python 3.12,
        # which does not cache the hash of a tuple; with the hashes cached
        # the reconstruction takes about a second.
        source = (_EXAMPLES / "data" / "QF_IDL_ckt_PROP1_tf_10.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = reconstruct_within(self, source, certificate, seconds=120)
        self.assertIn("private theorem th_lemma_", text)



# Gates over Int comparisons whose branches read the gate below them: the
# legacy core's rewriter normalizes each comparison ((< x y) to (not (>= (+ x
# (* -1 y)) 0))) and reshapes each ite ((ite (not c) a b) to (ite c b a)), and
# logs one rewrite per gate whose two sides read the same gates below it.
ATOM_GATES = {
    "ite": "(ite (< x{k} y{k}) (or b{k} (< y{k} z{k})) (and b{k} (< z{k} x{k})))",
    "iff": "(or (= b{k} (< x{k} y{k})) (and b{k} (< y{k} z{k})))",
    # An iff whose sides both read the gate below: the legacy rewriter
    # pushes the negation of each comparison out of the iff, ((= (not X) Y)
    # to (not (= X Y))), over X and Y that both sides share.
    "iff_gate": "(= b{k} (or (< x{k} y{k}) (and b{k} (< y{k} z{k}))))",
}


def shared_atom_chain(gate, depth):
    """One QF_LIA assertion of depth let-bound gates over comparisons, refuted by x >= y >= z at every level.

    Every gate reads the one below it in two places (the ite in both
    branches; the iff's disjunction in both disjuncts), so the chain is a
    DAG of a few nodes per level and a tree of 2**depth.
    """
    lines = ["(set-logic QF_LIA)"]
    for k in range(depth):
        lines += ["(declare-const %s%d Int)" % (name, k) for name in "xyz"]
    body = "(< x0 z0)"
    for k in range(depth):
        body = "(let ((b%d %s)) %s)" % (k, body, ATOM_GATES[gate].format(k=k))
    lines.append("(assert %s)" % body)
    lines += ["(assert (>= x%d y%d))" % (k, k) for k in range(depth)]
    lines += ["(assert (>= y%d z%d))" % (k, k) for k in range(depth)]
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


class TestSharedGateRewrites(unittest.TestCase):
    """Legacy rewrites between two forms of a circuit that share the gates below the one rewritten.

    A rewrite over at most 16 theory atoms went to the unfolded theory
    tactic: `unfold` of every definition below both sides, the shared gates
    included, and grind over the expansion (QF_IDL BinarySearch: heartbeats,
    then kernel memory). Above 16 normalizable atoms it went to the
    normalized rewrite, whose propositional lemma states both sides as one
    tree (_render_structure): 2**depth in the size of the Lean text. Both
    rewrites hold by the Boolean structure of their sides alone, every
    comparison and every gate the two sides share a leaf.
    """

    DEPTH = 16
    # Characters of Lean per level of the chain, well above what a proof
    # linear in the DAG takes (about 27 kB) and far below the tree (the
    # 16-level ite chain was 59.7 MB, the iff chain 17.5 MB).
    CHARS_PER_LEVEL = 125000

    def check_chain(self, gate):
        source = shared_atom_chain(gate, self.DEPTH)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lia")
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLess(len(text), self.CHARS_PER_LEVEL * self.DEPTH)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_legacy_ite_chain_verifies(self):
        self.check_chain("ite")

    def test_legacy_iff_chain_verifies(self):
        self.check_chain("iff")

    def test_legacy_short_ite_chain_verifies(self):
        # Five levels, 16 comparisons: the rewrites stay under the
        # normalized rewrite's threshold and went to the unfolded theory
        # tactic, which ran out of heartbeats (92 kB of Lean, rejected).
        source = shared_atom_chain("ite", 5)
        certificate = proof_certificate.export_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        rewrites = [part for part in text.split("\n\n") if "private theorem rewrite_" in part]
        # A rewrite that unfolds the gate below both of its sides expanded it.
        unfolded = [part for part in rewrites if "\n  unfold " in part.split("\n  first", 1)[0]
                    and len(part.split("\n  unfold ", 1)[1].split("\n", 1)[0].split()) > 60]
        self.assertEqual(len(unfolded), 0, "rewrites unfolding more than 60 definitions before any other attempt")
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)


class TestSharedCircuitRewrites(unittest.TestCase):
    def test_binary_search_circuit_verifies_through_the_legacy_core(self):
        # SMT-LIB QF_IDL Averest/binary_search/BinarySearch_safe_bgmc002
        # (7.5 kB; z3 refutes it in 0.02 s). Its legacy certificate
        # reconstructed to 16.5 MB of Lean, ten normalized rewrites of 1.7 to
        # 2.3 MB each, their statements written as trees, and Lean stopped on
        # kernel memory after 671 s; the clause log's certificate verifies in
        # 2 s. With the shared gates as leaves the text is about 1.6 MB and
        # Lean takes about 9 s.
        source = (_EXAMPLES / "data" / "QF_IDL_BinarySearch_safe_bgmc002.smt2").read_text()
        certificate = proof_certificate.export_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLess(len(text), 4000000)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)


class TestSharedGatesAsLeaves(unittest.TestCase):
    """Legacy rewrites whose two sides read the same gates: those gates are leaves of the proof.

    Over the iff chain (ATOM_GATES["iff_gate"]) the legacy core logs, per
    level, a rewrite (= (not X) Y) to (not (= X Y)) over gates X and Y that
    both sides read, each the root of the whole chain below. The structural
    proof (_leaf_equivalence) read X and Y down to the comparisons, so it
    split on every leaf below: rewrite_N grew about 2.7 times per level (62,
    172, 468 kB, then 1.27 MB at depth 8). Past that the prover gave up,
    and the rewrite went to the normalized rewrite, whose propositional
    lemma states both sides as one tree and is proved by grind: 9.3 MB for
    one statement at depth 16. Read as leaves, the shared gates leave a
    three-leaf equivalence per level.

    Measured on the current build, against a prototype that makes the
    compound gates both sides reach leaves (not the negations): depth 8,
    2.2 MB and 16 s of Lean against 162 kB and 1.9 s; depth 16, 21 MB
    against 358 kB and 3.8 s.
    """

    # Characters of Lean per level: about 22 kB in the prototype.
    CHARS_PER_LEVEL = 40000

    def check_chain(self, depth):
        source = shared_atom_chain("iff_gate", depth)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lia")
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLess(len(text), self.CHARS_PER_LEVEL * depth)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_legacy_iff_gate_chain_verifies(self):
        self.check_chain(8)

    def test_deep_legacy_iff_gate_chain_verifies(self):
        self.check_chain(16)


def negated_conjunction_chain(depth):
    """QF_UF over Booleans: p0 and not (p1 and not (p2 and ... pdepth)), with every pi asserted.

    depth is odd, so the nesting asks for pdepth false and the units refute it.
    """
    lines = ["(set-logic QF_UF)"] + ["(declare-const p%d Bool)" % index for index in range(depth + 1)]
    body = "p%d" % depth
    for index in reversed(range(depth)):
        body = "(and p%d (not %s))" % (index, body)
    lines.append("(assert %s)" % body)
    lines += ["(assert p%d)" % index for index in range(depth + 1)]
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


class TestSharedGatesOfPropositionalRewrites(unittest.TestCase):
    """Legacy propositional rewrites whose sides share a gate: the gate is a leaf, decided without axioms.

    Over negated_conjunction_chain the legacy core logs, per level, rewrites
    such as (not (not X)) to X, whose sides share X, the gate of the whole
    chain below. _structural_equivalence (the propositional rewrites, which
    stay axiom-free) reads X down to its atoms and splits on each of them
    with Decidable.em: rewrite_N grows with the depth below it, the text
    with its square. Depth 41 is 4.6 MB and 12.3 s of Lean, depth 101 is 93
    MB (10 s to reconstruct), depth 201 is 287 MB; the clause log's
    certificate of depth 1,501 is 1.3 MB. Read as a leaf, X needs its own
    decidability (Decidable.em over the gate's definition, which the
    refutation can assume as it does for the def-axiom gates,
    refute_with_decidable), and the rewrite is a few lines.
    """

    # Characters of Lean per level: well above a proof of constant size per
    # rewrite (definitions, def-axioms, and the refutation are about 3 kB
    # per level), far below the quadratic growth (111 kB per level at depth 41).
    CHARS_PER_LEVEL = 12000

    def check_chain(self, depth):
        source = negated_conjunction_chain(depth)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "propositional")
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLess(len(text), self.CHARS_PER_LEVEL * depth)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn("does not depend on any axioms", report)

    def test_legacy_negated_conjunction_chain_verifies(self):
        self.check_chain(41)

    def test_deep_legacy_negated_conjunction_chain_verifies(self):
        self.check_chain(101)

if __name__ == "__main__":
    unittest.main()
