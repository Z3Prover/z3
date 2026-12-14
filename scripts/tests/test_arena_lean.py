"""In-repository Lean replay and report-column regressions."""

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import arena_lean


class ArenaLeanTests(unittest.TestCase):
    def test_native_shared_dag_is_reconstructed_without_a_new_solver_proof(self):
        proof = ("(let ((a!1 ((_ rewrite not) (= (not (not p)) p)))) "
                 "(trans a!1 (symm a!1 (= p (not (not p)))) "
                 "(= (not (not p)) (not (not p)))))")
        source, certificate, text = arena_lean.prepare(
            {"prelude": "(declare-const p Bool)"}, proof, "(not (not p))", "(not (not p))")
        self.assertIn("(assert (not (= (not (not p)) (not (not p)))))", source)
        self.assertEqual(certificate["rule_counts"], {
            "rewrite": 1, "symm": 1, "trans": 1, "asserted": 1, "unit-resolution": 1,
        })
        self.assertIn("theorem unsat", text)
        self.assertNotIn("sorry", text)

    def test_arithmetic_native_rewrite_uses_the_existing_integer_fragment(self):
        _, certificate, text = arena_lean.prepare(
            {"prelude": "(declare-const x Int)"},
            "((_ rewrite +) (= (+ x 0) x))", "(+ x 0)", "x")
        self.assertEqual("qf_lia", certificate["fragment"])
        self.assertIn("Int", text)

    def test_wrong_native_root_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "advertised"):
            arena_lean.prepare({"prelude": "(declare-const p Bool)"},
                               "(rewrite (= p p))", "p", "(not p)")

    def test_root_matching_does_not_confuse_snapshot_numeral_folding_with_corruption(self):
        with patch.object(arena_lean.proof_to_lean, "reconstruct", return_value="Lean"):
            _, certificate, _ = arena_lean.prepare(
                {"prelude": ""}, "((_ rewrite to_real) (= (to_real 3) 3.0))",
                "(to_real 3)", "3.0")
        self.assertEqual(1, certificate["rule_counts"]["rewrite"])

    @unittest.skipUnless(sys.platform == "linux" and shutil.which("elan"),
                         "Lean integration requires Linux and elan")
    def test_lean_kernel_accepts_native_rewrite_and_rejects_corruption(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            native = output / "native"
            native.mkdir()
            for index, before, after, outcome in (
                (1, "(not (not p))", "p", "SUCCESS"),
                (2, "p", "(not p)", "FAILURE"),
            ):
                identifier = f"r{index:04}"
                for suffix, text in (
                    (".proof", f"(rewrite (= {before} {after}))"),
                    (".source.smt2", before), (".actual.smt2", after),
                ):
                    (native / (identifier + suffix)).write_text(text)
                item = dict(row=index, id=identifier, rule="rewrite", status="PASS",
                            prelude="(declare-const p Bool)")
                with patch.dict(os.environ, Z3_LEAN_SKIP_BUILD="1"):
                    result = arena_lean.replay((item, output, 30))
                self.assertEqual(outcome, result["outcome"], result.get("detail"))

    def test_bv_is_not_abstracted_as_boolean_or_borrowed_from_sea(self):
        with self.assertRaises(arena_lean.proof_certificate.ProofExportError):
            arena_lean.prepare({"prelude": "(declare-const x (_ BitVec 8))"},
                               "(rewrite (= (bvadd x #x00) x))", "(bvadd x #x00)", "x")

    def test_strict_lean_verdict(self):
        self.assertEqual("SUCCESS", arena_lean.verdict({
            "returncode": 0, "stdout": "Checking proof.lean\nLean checks passed.\n",
        }))
        for code, output in ((1, "Lean checks passed."), (0, "checked"),
                             (0, "not Lean checks passed.")):
            self.assertEqual("FAILURE", arena_lean.verdict({"returncode": code, "stdout": output}))
        self.assertEqual("TIMEOUT", arena_lean.verdict({"timeout": True}))

    def test_report_preserves_all_previous_cells_and_is_idempotent(self):
        original = (
            "# Report\n\n## Table of contents\n\n- [Matrix](#matrix)\n\n## Matrix\n"
            "| Rule | Legacy | Arena | Certified | Certified unit test | Pulse replay | "
            "Carcara | Carcara ms | sea-arena-lean | sea-arena-lean ms |\n"
            "|---|---|---|---|---|---:|---|---:|---|---:|\n"
            "| rule | \u2713 | \u2713 | \u2014 | \u2713 | ACCEPT 0; 1.234 | SUCCESS | 2.000 | FAILURE | 3.000 |\n"
            "## Integration\nExisting evidence.\n"
            "<!-- arena-external:start -->\nHistorical checker evidence.\n<!-- arena-external:end -->\n"
        )
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            report = output / "report.md"
            report.write_text(original, encoding="utf-8")
            snapshots = output / "snapshots"
            snapshots.mkdir()
            data = dict(
                timestamp="fresh", native_timestamp="archived", native_revision="native-sha",
                test_z3_sha256="binary-sha", tool={"version": "Lean test"},
                matrix_sha256=arena_lean.external.identity(arena_lean.run.matrix_rows(original)),
                cases=[{"row": 1, "outcome": "SUCCESS", "ms": 4.5}],
            )
            (output / "lean_results.json").write_text(json.dumps(data))
            with patch.object(arena_lean.run, "REPORT", report), \
                 patch.object(arena_lean.run, "HERE", snapshots), \
                 patch.object(arena_lean, "validate_results"):
                arena_lean.report(SimpleNamespace(output=output))
                first = report.read_text(encoding="utf-8")
                arena_lean.report(SimpleNamespace(output=output))
                self.assertEqual(first, report.read_text(encoding="utf-8"))
                identities = lambda text: [{key: value for key, value in row.items() if key != "line"}
                                           for row in arena_lean.run.matrix_rows(text)]
                self.assertEqual(identities(original), identities(first))
            old = next(line for line in original.splitlines() if line.startswith("| rule "))
            new = next(line for line in first.splitlines() if line.startswith("| rule "))
            self.assertEqual(old.strip("|").split("|"), new.strip("|").split("|")[:10])
            self.assertTrue(new.endswith("| SUCCESS | 4.500 |"))
            self.assertIn("Historical checker evidence.", first)
            self.assertIn("native-sha", first)

    def test_changed_lean_proof_is_rejected_before_reporting(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            binary = output / "lean-binary"
            binary.write_text("binary")
            native = {"cases": [{"row": 1, "artifacts_sha256": {}}]}
            (output / "extracted.json").write_text(json.dumps(native))
            directory = output / "lean" / "r0001"
            directory.mkdir(parents=True)
            proof = directory / "proof.lean"
            proof.write_text("original")
            data = dict(
                sources_sha256=arena_lean.source_hashes(),
                extracted_sha256=arena_lean.run.sha256(output / "extracted.json"),
                tool={"path": str(binary), "sha256": arena_lean.run.sha256(binary)},
                cases=[{"row": 1, "id": "r0001", "files_sha256": {"proof.lean": arena_lean.run.sha256(proof)}}],
            )
            arena_lean.validate_results(data, output)
            proof.write_text("mutated")
            with self.assertRaisesRegex(ValueError, "Lean proof artifact changed"):
                arena_lean.validate_results(data, output)


if __name__ == "__main__":
    unittest.main()
