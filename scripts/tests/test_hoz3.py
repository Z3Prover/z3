from contextlib import chdir
import os
from pathlib import Path
import sys
import tempfile
import unittest
from xml.etree import ElementTree

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from hoz3 import FOCUSED_HEADER, HISTORY_HEADER, fast_misses, measure, progress, render, select


class HigherOrderBenchmarks(unittest.TestCase):
    def test_selects_classical_problems_with_caret_and_checks_includes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Problems/TST").mkdir(parents=True)
            (root / "Axioms").mkdir()
            (root / "Axioms/shared.ax").write_text("include('Axioms/modal.ax').\n")
            (root / "Axioms/modal.ax").write_text("thf(semantics,logic,$modal == []).\n")
            contents = {
                "TST001^1.p": "% Reference discusses modal logic\nthf(g,conjecture,$true).\n",
                "TST002^1.p": "include('Axioms/shared.ax').\n",
                "TST003^1.p": "thf(g,conjecture,(mbox_s4 @ p)).\n",
                "TST004^1.p": "% Problem : Modal Collapse\nthf(g,conjecture,$true).\n",
                "TST005+1.p": "fof(g,conjecture,$true).\n",
            }
            for name, text in contents.items():
                (root / "Problems/TST" / name).write_text(text)
            selected, excluded = select(root)
            self.assertEqual([p.name for p in selected], ["TST001^1.p"])
            self.assertEqual([p.name for p in excluded], list(contents)[1:4])

    @unittest.skipUnless(os.name == "posix", "The runner targets Unix/WSL")
    def test_preserves_suspect_verdict_and_kills_a_timed_out_process_group(self):
        env = dict(os.environ)
        path = Path("unused.p")
        command = [sys.executable, "-c"]
        _, verdict = measure(
            command + ["print('% SZS status BUG Theorem (expected Satisfiable)')"], path, env,
        )
        self.assertEqual(verdict, "BUG Theorem (expected Satisfiable)")
        elapsed, verdict = measure(
            command + ["import subprocess; subprocess.Popen(['sleep', '30'])"], path, env,
        )
        self.assertEqual((elapsed, verdict), (5.0, "Timeout"))

    def test_candidates_require_a_proof_and_a_strict_subsecond_time(self):
        vampire = {
            "a": (0.9999, "Theorem"),
            "b": (1.0, "Theorem"),
            "c": (0.1, "CounterSatisfiable"),
            "d": (0.1, "Unsatisfiable"),
        }
        z3 = {name: (5.0, "Timeout") for name in vampire}
        z3["d"] = (0.01, "Unsatisfiable")
        results = {"Vampire": (vampire, ""), "Z3": (z3, "")}
        self.assertEqual(list(fast_misses(map(Path, vampire), results)), [(0.9999, "a")])

    def test_progress_chart_keeps_previous_runs(self):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            report = Path("HOZ3_PROGRESS.md")
            report.write_text(
                f"{HISTORY_HEADER}\n| --- | --- | --- | --- | --- |\n\n"
                f"{FOCUSED_HEADER}\n| --- | --- | --- | --- |\n| Pilot | 5 | 7 | 20 |\n"
            )
            case = Path("Problems/TST/TST001^1.p")
            name = case.as_posix()
            results = {"Vampire": ({name: (0.25, "Theorem")}, "a"), "Z3": ({name: (5, "Timeout")}, "b")}
            commands = {"Vampire": ["vampire"], "Z3": ["z3"]}
            table = render([case], [], results, commands, Path("TPTP"), 12, "revision", 6)
            self.assertIn(f"| `{name}` | 0.250 s / Theorem | 5.000 s / Timeout |", table)
            self.assertIn("SHA-256 `a`; 6 workers.", table)
            self.assertIn("SHA-256 `b`; 12 workers.", table)
            progress("baseline", results, 1, 1)
            results["Z3"][0][name] = (0.1, "Theorem")
            progress("fixed & tested", results, 1, 0)
            self.assertIn("| baseline | 0 | 1 | 1 | 1 |", report.read_text())
            self.assertIn("| fixed & tested | 1 | 1 | 0 | 1 |", report.read_text())
            texts = list(ElementTree.parse("HOZ3_PROGRESS.svg").getroot().itertext())
            self.assertIn("baseline (1)", texts)
            self.assertIn("fixed & tested (1)", texts)
            self.assertIn("7/20", texts)
