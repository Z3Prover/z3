import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class TestOptimizeItos(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        default = Path(__file__).resolve().parents[2] / "build" / (
            "z3.exe" if os.name == "nt" else "z3"
        )
        cls.z3 = Path(os.environ.get("Z3_EXE", default)).resolve()
        if not cls.z3.is_file():
            raise unittest.SkipTest("build the shell or set Z3_EXE to its path")

    def check_itos_contains(self, b_value, negate, expected):
        # Issue 12274: the disjunctions allow only (0,b,0,0) and (1,b,4,1).
        # For b in {0, 22}, both contains predicates agree on either tuple.
        constraint = ("(xor (str.contains (str.++ (str.from_int a) (str.from_int b)) (str.from_int c)) "
                      "(str.contains (str.++ (str.from_int b) (str.from_int c)) (str.from_int d)))")
        if negate:
            constraint = f"(not {constraint})"
        query = "(get-value (a b c d (+ a d)))" if negate else ""
        formula = f"""
        (declare-const a Int)
        (declare-const b Int)
        (declare-const c Int)
        (declare-const d Int)
        (assert (<= b {max(5, b_value)}))
        (assert (and (<= 0 c) (<= c 5)))
        (assert (<= 0 d))
        (assert {constraint})
        (assert (or (and (= a 0) (= b {b_value}) (= c 0))
                    (and (= a 0) (= b 1) (= c 2))
                    (and (= a 0) (= b 4) (= c 1))
                    (and (= a 1) (= b {b_value}) (= c 4))
                    (and (= a 2) (= b 3) (= c 4))
                    (and (= a 4) (= b 4) (= c 4))))
        (assert (or (and (= b {b_value}) (= c 0) (= d 0))
                    (and (= b {b_value}) (= c 4) (= d 1))
                    (and (= b 1) (= c 0) (= d 4))
                    (and (= b 1) (= c 3) (= d 1))
                    (and (= b 4) (= c 0) (= d 3))))
        (minimize (+ a d))
        (check-sat)
        {query}
        """
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "itos.smt2"
            path.write_text(formula)
            result = subprocess.run(
                [str(self.z3), "model_validate=true", str(path)],
                text=True, capture_output=True, timeout=30,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(" ".join(result.stdout.split()), expected)

    def test_optimize_itos_contains(self):
        self.check_itos_contains(0, False, "unsat")

    def test_optimize_itos_contains_multidigit(self):
        self.check_itos_contains(22, False, "unsat")

    def test_optimize_itos_contains_negated(self):
        self.check_itos_contains(0, True, "sat ((a 0) (b 0) (c 0) (d 0) ((+ a d) 0))")

    def test_optimize_itos_contains_multidigit_negated(self):
        self.check_itos_contains(22, True, "sat ((a 0) (b 22) (c 0) (d 0) ((+ a d) 0))")
