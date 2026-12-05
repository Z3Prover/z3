############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for legacy proof objects whose arithmetic lemmas cite theory_lra's LP
# context. When the simplex solver's conflict has a derivation
# (src/ast/proofs/lp_proof.cpp), each th-lemma of hint lp-input, lp-linear,
# ... takes as its first premise one th-lemma of hint lp-context, whose
# declaration parameters encode every LP column: about eight per column, ten
# thousand on a Petri-net reachability query of a few hundred places. The
# exporter drops that context (proof_certificate._proof_arguments) and Lean
# re-proves the lemmas without it, so its parameters are never needed beyond
# the two symbols that name the hint. The export must not read them once per
# lemma that cites the context.
############################################
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import textwrap
import unittest

import z3
import z3.z3
import z3.z3core

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
# SMT-LIB QF_LIA 20220307-SMPT (z3test smtlib-sample), both unsat: 13 KB and
# 66 KB, an LP context of 2,377 and 10,283 parameters.
_IOTP = _EXAMPLES / "data" / "QF_LIA_SMPT_IOTPpurchase-PT-C03M03P03D03_RC-14.smt2"
_BART = _EXAMPLES / "data" / "QF_LIA_SMPT_BART-PT-002_RF-00.smt2"

# The z3 API functions that read one parameter of a declaration (FuncDeclRef.params
# calls the kind and then the value of each parameter).
_PARAMETER_READERS = [name for name in dir(z3.z3core) if name.startswith("Z3_get_decl_")
                      and name.endswith(("_parameter", "_parameter_kind", "_parameter_bytes"))]


@contextmanager
def counted_parameter_reads():
    """Count the calls to z3's per-parameter readers, wherever the exporter calls them from."""
    reads = [0]
    saved = []
    for module in (z3, z3.z3, z3.z3core):
        for name in _PARAMETER_READERS:
            original = getattr(module, name, None)
            if original is None:
                continue

            def counting(*arguments, _original=original):
                reads[0] += 1
                return _original(*arguments)

            saved.append((module, name, original))
            setattr(module, name, counting)
    try:
        yield reads
    finally:
        for module, name, original in saved:
            setattr(module, name, original)


def _hint(decl):
    """The second parameter of a th-lemma declaration (its hint, after the theory), read alone, or None."""
    ctx, ast = decl.ctx_ref(), decl.as_ast()
    if (decl.kind() != z3.Z3_OP_PR_TH_LEMMA or z3.Z3_get_decl_num_parameters(ctx, ast) < 2
            or z3.Z3_get_decl_parameter_kind(ctx, ast, 1) != z3.Z3_PARAMETER_SYMBOL):
        return None
    return z3.z3core.Z3_get_symbol_string(ctx, z3.Z3_get_decl_symbol_parameter(ctx, ast, 1))


def lp_context_shape(proof):
    """(parameters of the largest lp-context declaration, lemmas citing a context, proof nodes)."""
    seen, pending, largest, citing = set(), [proof], 0, 0
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        children = expr.children()
        pending.extend(children)
        if _hint(expr.decl()) == "lp-context":
            largest = max(largest, z3.Z3_get_decl_num_parameters(expr.ctx_ref(), expr.decl().as_ast()))
        elif children and z3.is_app(children[0]) and _hint(children[0].decl()) == "lp-context":
            citing += 1
    return largest, citing, len(seen)


_CHILD = textwrap.dedent("""\
    import json, sys
    sys.path.insert(0, sys.argv[1])
    import proof_certificate
    sys.stdout.write(json.dumps(proof_certificate.export_certificate(sys.stdin.read())))
""")


def export_within(test, source, seconds):
    """proof_certificate.export_certificate in a process of its own, failing the test after seconds."""
    try:
        result = subprocess.run([sys.executable, "-c", _CHILD, str(_EXAMPLES)], input=source, text=True,
                                capture_output=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        raise test.failureException("the legacy export did not finish within %d s" % seconds) from None
    if result.returncode != 0:
        raise test.failureException("the legacy export failed:\n%s" % result.stderr[-3000:])
    return json.loads(result.stdout)


class TestLpContextExport(unittest.TestCase):
    def test_lp_context_parameters_are_not_read_per_citing_lemma(self):
        # IOTPpurchase RC-14: 36 lemmas cite one LP context of 2,377
        # parameters, and each check of the context (_proof_arguments:
        # `context.decl().params()[:2]`) read all of them, once per lemma
        # and once more per expansion: 348,100 reads (kind and value) for
        # 2,527 parameters on all th-lemma declarations together.
        # Reading each declaration's parameters a bounded number of times
        # (or only the two symbols of the context's hint) is linear.
        source = _IOTP.read_text()
        proofs = []
        original = proof_certificate._certificate_from_proof

        def capture(source, assertions, proof, query=0):
            proofs.append(proof)
            return original(source, assertions, proof, query)

        proof_certificate._certificate_from_proof = capture
        try:
            with counted_parameter_reads() as reads:
                certificate = proof_certificate.export_certificate(source)
        finally:
            proof_certificate._certificate_from_proof = original
        self.assertEqual(certificate["fragment"], "qf_lia")
        largest, citing, nodes = lp_context_shape(proofs[0])
        # The shape that makes the export quadratic: a large context cited by many lemmas.
        self.assertGreater(largest, 2000)
        self.assertGreater(citing, 20)
        # Every parameter's kind and value once, for every th-lemma declaration
        # (the context's included), plus a few reads per proof node.
        bound = 2 * 3000 + 4 * nodes
        self.assertLess(reads[0], bound, "%d parameter reads for a context of %d parameters cited by %d lemmas"
                        % (reads[0], largest, citing))
        _, report = lean_test_support.check(self, source, certificate)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_large_lp_context_exports_in_seconds(self):
        # BART RF-00: 148 lp-input lemmas cite a context of 10,283
        # parameters. The legacy export took 14 s, 12 of them reading
        # the context's parameters three million times, and the boundary
        # probe reported "native certificate production timed out" at its
        # 10 s limit (z3 solves the input in 0.05 s, and the clause log's
        # certificate verifies). Read once, the export takes under 2 s.
        certificate = export_within(self, _BART.read_text(), seconds=6)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assertGreater(certificate["rule_counts"]["th-lemma"], 100)


if __name__ == "__main__":
    unittest.main()
