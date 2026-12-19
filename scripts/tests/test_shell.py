############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Regression tests for shell argument parsing.
############################################
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class TestShellArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        default = Path(__file__).resolve().parents[2] / "build" / (
            "z3.exe" if os.name == "nt" else "z3"
        )
        cls.z3 = Path(os.environ.get("Z3_EXE", default)).resolve()
        if not cls.z3.is_file():
            raise unittest.SkipTest("build the shell or set Z3_EXE to its path")

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "input.cnf").write_text(
            "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
        )

    def run_z3(self, *arguments):
        return subprocess.run(
            [str(self.z3), *arguments], cwd=self.root,
            text=True, capture_output=True, timeout=30,
        )

    def test_proof_output_assignments(self):
        (self.root / "proofs").mkdir()
        for filename in ("proof.out", "proof.drat", "proofs/proof.drat",
                         str(self.root / "absolute.drat")):
            for binary in ("true", "false"):
                for before_input in (True, False):
                    with self.subTest(filename=filename, binary=binary,
                                      before_input=before_input):
                        proof = self.root / filename
                        proof.unlink(missing_ok=True)
                        assignment = "sat.drat.file=" + filename
                        arguments = ([assignment, "input.cnf"] if before_input
                                     else ["input.cnf", assignment])
                        result = self.run_z3(
                            "-dimacs", *arguments, "sat.drat.binary=" + binary
                        )
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertIn("s UNSATISFIABLE", result.stdout)
                        self.assertTrue(proof.is_file(), result.stderr)
                        if binary == "false":
                            self.assertGreater(proof.stat().st_size, 0)

    def test_filenames_containing_equals(self):
        (self.root / "nested").mkdir()
        for filename in ("formula=value.cnf", "nested/formula=value.cnf",
                         "./timeout=10.cnf", "./sat.drat.file=input.cnf"):
            with self.subTest(filename=filename):
                (self.root / filename).write_text("p cnf 1 1\n1 0\n")
                result = self.run_z3("-dimacs", filename)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("s SATISFIABLE", result.stdout)

    def test_invalid_registered_values_remain_errors(self):
        for assignment in ("sat.drat.binary=bad.drat",
                           "sat.drat.binary=bad/value",
                           "timeout=bad.cnf"):
            for before_input in (True, False):
                with self.subTest(assignment=assignment,
                                  before_input=before_input):
                    arguments = ([assignment, "input.cnf"] if before_input
                                 else ["input.cnf", assignment])
                    result = self.run_z3("-dimacs", *arguments)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("parameter", result.stderr)
                    self.assertNotIn("s UNSATISFIABLE", result.stdout)

    def test_unknown_parameters_remain_errors(self):
        for assignment in ("unknown_parameter=true", "sat.unknown_parameter=true",
                           "unknown_module.parameter=true"):
            with self.subTest(assignment=assignment):
                result = self.run_z3("-dimacs", "input.cnf", assignment)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unknown", result.stderr)

    def test_unknown_parameters_with_filename_values(self):
        (self.root / "input.smt2").write_text("(assert false)\n(check-sat)\n")
        for parameter in ("solver.unknown_parameter", "pp.unknown_parameter",
                          "unknown_module.parameter"):
            for value in ("out.plog.smt2", "out.log", "out.drat", "nested/out.smt2",
                          str(self.root / "out.smt2")):
                for before_input in (True, False):
                    with self.subTest(parameter=parameter, value=value,
                                      before_input=before_input):
                        assignment = parameter + "=" + value
                        arguments = ([assignment, "input.smt2"] if before_input
                                     else ["input.smt2", assignment])
                        result = self.run_z3("-smt2", *arguments)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("unknown", result.stderr)
                        self.assertIn(parameter, result.stderr)
                        self.assertNotIn("failed to open file", result.stdout)
                        self.assertNotIn("unsat", result.stdout)
                        self.assertFalse((self.root / value).exists())

    def test_solver_proof_log_assignments(self):
        (self.root / "input.smt2").write_text(
            "(declare-const x Int)\n(assert (> x 0))\n(check-sat-using smt)\n"
        )
        (self.root / "proofs").mkdir()
        for filename in ("out.plog.smt2", "out.log", "proofs/out.smt2",
                         str(self.root / "absolute.smt2")):
            for before_input in (True, False):
                with self.subTest(filename=filename, before_input=before_input):
                    proof = self.root / filename
                    proof.unlink(missing_ok=True)
                    assignment = "solver.proof.log=" + filename
                    arguments = ([assignment, "input.smt2"] if before_input
                                 else ["input.smt2", assignment])
                    result = self.run_z3("-smt2", *arguments)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), "sat")
                    self.assertTrue(proof.is_file(), result.stderr)
                    self.assertGreater(proof.stat().st_size, 0)

    def test_registered_parameter_before_and_after_input(self):
        (self.root / "input.smt2").write_text("(assert false)\n(check-sat)\n")
        for arguments in (("pp.max_width=50", "input.smt2"),
                          ("input.smt2", "pp.max_width=50")):
            with self.subTest(arguments=arguments):
                result = self.run_z3("-smt2", *arguments)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), "unsat")

    def test_explicit_filenames_containing_equals(self):
        filename = "solver.proof.log=input.smt2"
        (self.root / filename).write_text("(check-sat)\n")
        for arguments in (("--", filename), ("-file:" + filename,),
                          ("./" + filename,)):
            with self.subTest(arguments=arguments):
                result = self.run_z3("-smt2", *arguments)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), "sat")

    def test_log_extension_diagnostic(self):
        (self.root / "input.log").write_text("(check-sat)\n")
        result = self.run_z3("input.log")
        self.assertIn("input.log", result.stderr)
        self.assertIn("API trace", result.stderr)
        self.assertIn(".log extension", result.stderr)
        self.assertIn("-smt2", result.stderr)

        result = self.run_z3("-smt2", "input.log")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "sat")
        self.assertNotIn("API trace", result.stderr)

        result = self.run_z3("-log", "input.log")
        self.assertNotIn(".log extension", result.stderr)

    def test_tptp_connective_application_arguments(self):
        cases = [
            "((^ [F:$o>$o>$o] : (F @ $true @ $true)) @ (&))",
            "~((^ [F:$o>$o,X:$o] : (F @ X)) @ (~) @ $true)",
            "((^ [X:$o] : X) @ (~$true | $true))",
        ]
        for formula in cases:
            with self.subTest(formula=formula):
                (self.root / "connective.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5", "connective.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("% SZS status Theorem\n", result.stdout)
                self.assertNotIn("skipping formula", result.stderr)

    def test_tptp_equational_overlaps(self):
        declarations = """\
thf(unit_type,type,unit: $i).
thf(inv_type,type,inv: $i > $i).
thf(mul_type,type,mul: $i > $i > $i).
"""
        left_inverse = """\
thf(left_inv,axiom,![X:$i]: (mul @ (inv @ X) @ X) = unit).
thf(right_inv,conjecture,![X:$i]: (mul @ X @ (inv @ X)) = unit).
"""
        cases = [
            ("""\
thf(assoc,axiom,![X:$i,Y:$i,Z:$i]:
  (mul @ (mul @ X @ Y) @ Z) = (mul @ X @ (mul @ Y @ Z))).
thf(left_unit,axiom,![X:$i]: (mul @ unit @ X) = X).
""", "Theorem"),
            ("""\
thf(other_type,type,other: $i).
thf(two_elements,axiom,other != unit).
thf(domain,axiom,![X:$i]: (X = unit | X = other)).
thf(left_projection,axiom,![X:$i,Y:$i]: (mul @ X @ Y) = X).
""", "CounterSatisfiable"),
        ]
        for axioms, status in cases:
            with self.subTest(status=status):
                (self.root / "overlaps.p").write_text(declarations + axioms + left_inverse)
                result = self.run_z3("-tptp", "-T:5", "overlaps.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)

    def test_tptp_lambda_witnesses(self):
        cases = [
            ("?[F:$i>$i>$i]: ![X:$i,Y:$i]: (F @ X @ Y) = Y", "Theorem"),
            ("?[F:($i>$i)>$i>$i]: ![X:$i>$i]: X = (F @ X)", "Theorem"),
            ("?[F:$o>$o>$o]: ![X:$o,Y:$o]: (F @ X @ X) = Y", "CounterSatisfiable"),
            ("?[F:$o>$o]: ![X:$o]: (F @ X) = ~(F @ X)", "CounterSatisfiable"),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "witness.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5", "witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)

    def test_tptp_constant_predicate_witnesses(self):
        cases = [
            ("?[P:$i>$o]: ~(P @ c)", "Theorem"),
            ("?[P:$i>$i>$o]: ![X:$i]: (P @ c @ X)", "Theorem"),
            ("?[P:$i>$o]: ![Q:$i>$o]: (Q @ c)", "CounterSatisfiable"),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "predicate.p").write_text(
                    f"thf(c_type,type,c:$i).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "predicate.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)

    def test_tptp_compound_predicate_witnesses(self):
        cases = [
            ("?[R:($i>$o)>($i>$o)>$o]: ![X:$i>$o,Y:$i>$o]: ((R @ X @ Y) & (R @ Y @ X))",
             "Theorem"),
            ("?[P:$i>$o]: ![X:$i,Y:$i]: ~((P @ X) | (P @ Y))", "Theorem"),
            ("?[P:$o>$o]: ![X:$o]: ((P @ $true) <=> X)", "CounterSatisfiable"),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "compound.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=compound.smt2", "compound.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "compound.smt2").read_text()
                self.assertEqual("(assert false)" in dump, status == "Theorem")

    def test_tptp_projection_witnesses(self):
        cases = [
            ("?[F:($i>$i)>$i>$i]: ![H:$i>$i,X:$i]: (F @ H @ (H @ X)) = (H @ X)",
             "Theorem"),
            ("?[F:$i>$i>$i]: ![X:$i,Y:$i]: (F @ (h @ X) @ Y) = (h @ X)",
             "Theorem"),
            ("?[F:($i>$i)>$i>$i]: ![H:$i>$i,X:$i]: "
             "(F @ H @ (H @ X)) = (H @ (H @ (H @ X)))", "Theorem"),
            ("![X:$i]: ?[F:$i>$i]: (F @ (h @ X)) = (h @ X)", "Theorem"),
            ("?[F:($o>$o)>$o>$o]: ![H:$o>$o,X:$o]: (F @ H @ $true) = X",
             "CounterSatisfiable"),
            ("![X:$o]: ?[F:$o>$o]: ![Y:$o]: (F @ X) = Y", "CounterSatisfiable"),
            ("?[F:$o>$o>$o]: ![X:$o]: (F @ $true @ $false) = X",
             "CounterSatisfiable"),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "projection.p").write_text(
                    f"thf(h_type,type,h:$i>$i).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=projection.smt2", "projection.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "projection.smt2").read_text()
                self.assertEqual("(assert false)" in dump, status == "Theorem")

    def test_tptp_constant_predicate_counterexamples(self):
        cases = [
            ("![P:$i>$i>$o,X:$i]: (P @ X @ X)", "Unsatisfiable"),
            ("![X:$i]: ![P:$i>$o]: ~(P @ X)", "Unsatisfiable"),
            ("![X:$i]: ?[P:$i>$o]: (P @ X)", "Satisfiable"),
            ("![P:$i>$o,X:$i]: (fixed @ P @ X)", "Satisfiable"),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "universal.p").write_text(
                    f"thf(fixed_type,type,fixed:($i>$o)>$i>$o).\n"
                    f"thf(ax,axiom,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=universal.smt2", "universal.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "universal.smt2").read_text()
                self.assertEqual("(assert false)" in dump, status == "Unsatisfiable")

    def test_tptp_relational_equality(self):
        cases = [
            ("![X:$i,Y:$i]: ((X = Y) <=> "
             "![P:$i>$i>$o]: ((![Z:$i]: (P @ Z @ Z)) => (P @ X @ Y)))",
             "Theorem", False),
            ("![X:$i,Y:$i]: ((X = Y) <=> "
             "![P:$i>$i>$o]: ((P @ (h @ X) @ (h @ Y)) | ~(![Z:$i]: (P @ Z @ Z))))",
             None, False),
            ("~(![P:$o>$o>$o]: ((![Z:$o]: (P @ Z @ $false)) => (P @ $true @ $false)))",
             "CounterSatisfiable", True),
            ("~(![P:$o>$o>$o]: ((![Z:$o]: (P @ Z @ Z)) => (P @ (P @ $true @ $true) @ $false)))",
             None, True),
        ]
        for formula, status, retains_relation in cases:
            with self.subTest(formula=formula):
                (self.root / "relation.p").write_text(
                    f"thf(h_type,type,h:$i>$i).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=relation.smt2", "relation.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "relation.smt2").read_text()
                relation_sorts = ("(Array U (Array U Bool))", "(Array Bool (Array Bool Bool))")
                self.assertEqual(any(sort in dump for sort in relation_sorts), retains_relation)

    def test_tptp_leibniz_equality(self):
        cases = [
            ("![F:$i>$i,G:$i>$i]: "
             "((![P:($i>$i)>$o]: ((P @ F) => (P @ G))) => "
             "![X:$i]: (F @ X) = (G @ X))", "Theorem", False),
            ("![X:$i,Y:$i]: ((X = Y) <=> "
             "![P:$i>$o]: ((P @ Y) | ~(P @ X)))", "Theorem", False),
            ("![X:$i,Y:$i]: ((X != Y) <=> "
             "?[P:$i>$o]: ((P @ X) & ~(P @ Y)))", "Theorem", False),
            ("((![X:$i,P:$i>$o,Y:$i]: ((P @ X) => (P @ Y))) <=> "
             "![X:$i,Y:$i]: (X = Y))", "Theorem", False),
            ("(?[P:$i>$o,X:$i,Y:$i]: ((P @ X) & ~(P @ Y))) <=> "
             "?[X:$i,Y:$i]: (X != Y)", "Theorem", False),
            ("![X:$i,Y:$i,Z:$i]: ((X != Y & X != Z) <=> "
             "?[P:$i>$o]: ((P @ X) & ~(P @ Y) & ~(P @ Z)))", "Theorem", False),
            ("![X:$i,Z:$i,W:$i]: ((![Y:$i,P:$i>$o]: "
             "(~(P @ X) | ~(P @ Y) | (P @ Z) | (P @ W))) <=> "
             "![Y:$i]: (X = Z | X = W | Y = Z | Y = W))", "Theorem", False),
            ("~(![P:$o>$o,X:$o,Q:$o>$o]: ((P @ X) => (Q @ X)))",
             "Theorem", False),
            ("~(![P:$o>$o]: ((P @ (P @ $true)) => (P @ $true)))",
             "Theorem", True),
            ("~(![P:$o>$o]: (~(P @ (P @ $true)) | (P @ $false) | ~(P @ $true)))",
             "Theorem", True),
        ]
        for formula, status, retains_predicate in cases:
            with self.subTest(formula=formula):
                (self.root / "leibniz.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=leibniz.smt2", "leibniz.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "leibniz.smt2").read_text()
                self.assertEqual("(P (Array " in dump, retains_predicate)

    def test_tptp_image_predicate(self):
        cases = [
            ("![C:$i]: ((![X:$i,Y:$i]: ((f @ X) = (f @ Y) => X = Y)) => "
             "?[P:$i>$o]: ![X:$i]: ((X = C) <=> (P @ (f @ X))))"),
            ("![C:$i,D:$i]: ((C != D) => "
             "~(?[P:$i>$o]: ![X:$i]: ((P @ c) <=> (X = C))))"),
        ]
        for formula in cases:
            with self.subTest(formula=formula):
                (self.root / "image.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(f_type,type,f:$i>$i).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=image.smt2", "image.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("% SZS status Theorem\n", result.stdout)
                self.assertNotIn("(P (Array ", (self.root / "image.smt2").read_text())

    def test_tptp_pointwise_function_choice(self):
        cases = [
            ("(![X:$i]: ?[Y:$i]: (p @ X @ Y)) => ?[F:$i>$i]: ![X:$i]: (p @ X @ (F @ X))", True),
            ("(![X:$i,Y:$i]: ?[Z:$i]: (r @ X @ Y @ Z)) => "
             "?[F:$i>$i>$i]: ![X:$i,Y:$i]: (r @ Y @ X @ (F @ Y @ X))", True),
            ("![C:$i]: ((?[Y:$i]: (p @ C @ Y)) => ?[F:$i>$i]: ![X:$i]: (p @ C @ (F @ X)))", True),
            ("?[F:$i>$i]: ![X:$i,Y:$i]: ((F @ X) = Y)", False),
            ("?[F:$i>$i]: ![X:$i]: ((F @ X) != X)", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "choice.p").write_text(
                    "thf(p_type,type,p:$i>$i>$o).\nthf(r_type,type,r:$i>$i>$i>$o).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "choice.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
                # The Skolem property is not a theorem without choice, so the
                # rewrite must not prove it when choice is not assumed.
                if proves and formula.startswith("(!"):
                    result = self.run_z3("-tptp", "-T:2", "tptp.choice=false", "choice.p")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_pointwise_set_function_choice(self):
        # exists F. forall Xa. ... F Xa ..., with F Xa a set, is the
        # pointwise existential forall Xa. exists Xb. ... under choice: the
        # union-intersection distributivity of SYO244^5.
        (self.root / "distrib.p").write_text(
            "thf(a_type,type,a:$tType).\n"
            "thf(goal,conjecture,![A:((a>$o)>$o)>$o]: ((^[Xx:a]: ![Xa:(a>$o)>$o]: ((A @ Xa) => "
            "?[Xb:a>$o]: ((Xa @ Xb) & (Xb @ Xx)))) = (^[Xx:a]: ?[Xf:((a>$o)>$o)>a>$o]: "
            "![Xa:(a>$o)>$o]: ((A @ Xa) => ((Xa @ (Xf @ Xa)) & (Xf @ Xa @ Xx)))))).\n")
        for params, proves in [([], True), (["tptp.choice=false"], False)]:
            with self.subTest(params=params):
                result = self.run_z3("-tptp", "-T:3", *params, "distrib.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)

    def test_tptp_function_witness_instance(self):
        surjective = "(?[G:a>b]: ![Y:b]: ?[X:a]: ((G @ X) = Y))"
        cases = [
            (f"{surjective} => ?[F:b>a]: ![X:b,Y:b]: (((F @ X) = (F @ Y)) => (X = Y))", True),
            ("(?[G:a>b,F:b>a]: ![Y:b]: ((G @ (F @ Y)) = Y)) => "
             "?[F:b>a]: ![X:b,Y:b]: (((F @ X) = (F @ Y)) => (X = Y))", True),
            (f"{surjective} => ![F:b>a]: ![X:b,Y:b]: (((F @ X) = (F @ Y)) => (X = Y))", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "function_witness.p").write_text(
                    "thf(a_type,type,a:$tType).\nthf(b_type,type,b:$tType).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "function_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
        (self.root / "function_witness.p").write_text(
            "thf(a_type,type,a:$tType).\nthf(b_type,type,b:$tType).\n"
            f"thf(goal,conjecture,({cases[0][0]})).\n"
        )
        result = self.run_z3("-tptp", "-T:2", "tptp.choice=false", "function_witness.p")
        self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_lambda_closure_instance(self):
        declarations = (
            "thf(p_type,type,p:$i>$o).\nthf(some_type,type,some:($i>$o)>$o).\n"
            "thf(le_type,type,le:$i>$i>$o).\nthf(gt_type,type,gt:$i>$i>$o).\n"
        )

        def minimum(predicate, x):
            return f"(({predicate} @ {x}) & ![Z:$i]: (({predicate} @ Z) => (le @ {x} @ Z)))"

        axioms = (
            "thf(eq,axiom,![X:$i,Y:$i]: (((le @ X @ Y) & ~(gt @ Y @ X)) => (X=Y))).\n"
            "thf(order,axiom,![X:$i,Y:$i]: ((le @ X @ Y) => ~(gt @ X @ Y))).\n"
            f"thf(closure,axiom,![P:$i>$o]: ((some @ P) => (some @ ^[X:$i]: {minimum('P', 'X')}))).\n"
        )
        goal = (
            f"((![X:$i,Y:$i]: (({minimum('p', 'X')} & {minimum('p', 'Y')}) => (X=Y))) & "
            f"(some @ ^[X:$i]: {minimum('p', 'X')}))"
        )
        for seed in ("thf(seed,axiom,(some @ p)).\n", ""):
            with self.subTest(seed=bool(seed)):
                (self.root / "lambda_closure.p").write_text(
                    f"{declarations}{seed}{axioms}thf(goal,conjecture,{goal}).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "lambda_closure.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, bool(seed))

    def test_tptp_goal_disequality_extensionality(self):
        declarations = ("thf(in_type,type,in:$i>$i>$o).\nthf(powerset_type,type,powerset:$i>$i).\n"
                        "thf(setext_type,type,setext:$o).\nthf(powersetE_type,type,powersetE:$o).\n")
        setext = ("thf(setext,definition,setext = (![A:$i,B:$i]: ((![Xx:$i]: ((in @ Xx @ A) => (in @ Xx @ B))) => "
                  "((![Xx:$i]: ((in @ Xx @ B) => (in @ Xx @ A))) => (A = B))))).\n"
                  "thf(powersetE,definition,powersetE = (![A:$i,B:$i,Xx:$i]: ((in @ B @ (powerset @ A)) => "
                  "((in @ Xx @ B) => (in @ Xx @ A))))).\n")
        for back, proved in [("(in @ Xx @ A) => ((in @ Xx @ Y) => (in @ Xx @ X))", True),
                             ("(in @ Xx @ A) => ((in @ Xx @ X) => (in @ Xx @ X))", False)]:
            with self.subTest(proved=proved):
                (self.root / "goal_disequality.p").write_text(
                    declarations + setext
                    + "thf(goal,conjecture,setext => (powersetE => (![A:$i,X:$i]: ((in @ X @ (powerset @ A)) => "
                      "(![Y:$i]: ((in @ Y @ (powerset @ A)) => ((![Xx:$i]: ((in @ Xx @ A) => ((in @ Xx @ X) => (in @ Xx @ Y)))) => "
                      f"((![Xx:$i]: ({back})) => (X = Y))))))))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "goal_disequality.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_goal_disequality_boolean_extensionality(self):
        declarations = ("thf(in_type,type,in:!>[A:$tType]: (A > (A > $o) > $o)).\n"
                        "thf(univ_type,type,univ:!>[A:$tType]: (A > $o)).\n"
                        "thf(insert_type,type,insert:!>[A:$tType]: (A > (A > $o) > A > $o)).\n"
                        "thf(in_insert,axiom,![A:$tType,X:A,Y:A,S:A>$o]: "
                        "((in @ A @ X @ (insert @ A @ Y @ S)) = ((X = Y) | (in @ A @ X @ S)))).\n"
                        "thf(extension,axiom,![A:$tType,S:A>$o,T:A>$o]: "
                        "((S = T) = (![X:A]: ((in @ A @ X @ S) = (in @ A @ X @ T))))).\n")
        goal = "thf(goal,conjecture,![A:$tType,X:A]: ((insert @ A @ X @ (univ @ A)) = (univ @ A))).\n"
        # The extensionality equivalence is instantiated at the goal's sides;
        # without the universe axiom the goal does not follow.
        for univ, proved in [("thf(in_univ,axiom,![A:$tType,X:A]: (in @ A @ X @ (univ @ A))).\n", True),
                             ("", False)]:
            with self.subTest(proved=proved):
                (self.root / "goal_disequality_iff.p").write_text(declarations + univ + goal)
                result = self.run_z3("-tptp", "-T:2", "goal_disequality_iff.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_equational_induction_instance(self):
        declarations = ("thf(n_type,type,n:$tType).\nthf(z_type,type,z:n).\nthf(s_type,type,s:n>n).\n"
                        "thf(plus_type,type,plus:n>n>n).\nthf(ind_type,type,ind:$o).\n"
                        "thf(ind_def,definition,ind = (![P:n>n,Q:n>n]: ((((P @ z) = (Q @ z)) & "
                        "(![X:n]: (((P @ X) = (Q @ X)) => ((P @ (s @ X)) = (Q @ (s @ X)))))) => "
                        "(![X:n]: ((P @ X) = (Q @ X)))))).\n")
        axioms = ("(![X:n]: ((plus @ X @ z) = X)) & "
                  "(![X:n,Y:n]: ((plus @ X @ (s @ Y)) = (s @ (plus @ X @ Y)))) & ind")
        # Induction with P := plus x z, Q := plus z x proves 0 + x = x + 0; the
        # same instance cannot prove the false variant with s z.
        for left, proved in [("z", True), ("(s @ z)", False)]:
            with self.subTest(left=left):
                (self.root / "equational_induction.p").write_text(
                    declarations
                    + f"thf(goal,conjecture,({axioms}) => (![X:n]: ((plus @ X @ z) = (plus @ {left} @ X)))).\n")
                result = self.run_z3("-tptp", "-T:2", "equational_induction.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_projection_instance(self):
        declarations = ("thf(a_type,type,a:$tType).\nthf(s_type,type,s:a>$o).\nthf(r_type,type,r:a>$o).\n")
        # The right-to-left direction needs F := identity; the instance is
        # added inside the equivalence. With F (F t) the equivalence fails.
        for image, proved in [("(F @ T)", True), ("(F @ (F @ T))", False)]:
            with self.subTest(image=image):
                (self.root / "projection.p").write_text(
                    declarations
                    + "thf(goal,conjecture,(![X:a]: ((r @ X) => (s @ X))) <=> "
                      "(![F:a>a,X:a]: ((?[T:a]: ((r @ T) & (X = (F @ T)))) => "
                      f"(?[T:a]: ((s @ T) & (X = {image})))))).\n")
                result = self.run_z3("-tptp", "-T:2", "projection.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_empty_family_instance(self):
        # Openness of every union yields openness of the empty set through
        # K := lambda S. false; it says nothing about the full set.
        for goal, proved in [("$false", True), ("$true", False)]:
            with self.subTest(goal=goal):
                (self.root / "family.p").write_text(
                    "thf(a_type,type,a:$tType).\nthf(open_type,type,open:(a>$o)>$o).\n"
                    "thf(goal,conjecture,(![K:(a>$o)>$o]: ((![X:a>$o]: ((K @ X) => (open @ X))) => "
                    "(open @ (^[X:a]: ?[S:a>$o]: ((K @ S) & (S @ X)))))) => "
                    f"(open @ (^[X:a]: {goal}))).\n")
                result = self.run_z3("-tptp", "-T:2", "family.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_pair_instance(self):
        # P : (a > a > a) > a observed through both projections ranges over
        # all pairs, witnessed by P := lambda f. f u v. Observing the first
        # projection twice only covers the diagonal R x x.
        for second, proved in [("Y", True), ("X", False)]:
            with self.subTest(second=second):
                (self.root / "pair.p").write_text(
                    "thf(a_type,type,a:$tType).\n"
                    "thf(goal,conjecture,![R:a>a>$o]: ((![X:a,Y:a]: (R @ X @ Y)) <=> "
                    "(![P:(a>a>a)>a]: (R @ (P @ (^[X:a,Y:a]: X)) @ "
                    f"(P @ (^[X:a,Y:a]: {second})))))).\n")
                result = self.run_z3("-tptp", "-T:2", "pair.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_fact_witness_instance(self):
        # The fact gives F := lambda x. e (p x) with p x (F x) everywhere,
        # which refutes the universal hypothesis at c := e (..). A fact about
        # another predicate q supplies no such F.
        for fact, proved in [("p", True), ("q", False)]:
            with self.subTest(fact=fact):
                (self.root / "lift.p").write_text(
                    "thf(p_type,type,p:$i>$i>$o).\nthf(q_type,type,q:$i>$i>$o).\nthf(e_type,type,e:($i>$o)>$i).\n"
                    f"thf(goal,conjecture,~ ((![X:$i]: ({fact} @ X @ (e @ (^[Y:$i]: (p @ X @ Y))))) & "
                    "(![F:$i>$i]: ~ (p @ (e @ (^[X:$i]: ~ (p @ X @ (F @ X)))) @ "
                    "(F @ (e @ (^[X:$i]: ~ (p @ X @ (F @ X))))))))).\n")
                result = self.run_z3("-tptp", "-T:2", "lift.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_forward_chaining_trigger(self):
        # not p(x, y) or p(f(x), y) must chain forward from the facts p(a, a)
        # although p(x, y) matches its own conclusion. Without p(c, c) there
        # is no p(f(c), _) and the goal is not a theorem.
        for facts, proved in [("(p @ a @ a) & (p @ c @ c)", True), ("(p @ a @ a)", False)]:
            with self.subTest(facts=facts):
                (self.root / "chain.p").write_text(
                    "thf(p_type,type,p:$i>$i>$o).\nthf(q_type,type,q:$i>$i>$o).\nthf(r_type,type,r:$i>$i>$o).\n"
                    "thf(f_type,type,f:$i>$i).\nthf(a_type,type,a:$i).\nthf(c_type,type,c:$i).\n"
                    f"thf(goal,conjecture,~ ((q @ a @ c) & {facts} & "
                    "(![X:$i,Y:$i]: (~ (p @ X @ Y) | (p @ (f @ X) @ Y))) & "
                    "(![X:$i,Y:$i,U:$i,V:$i]: (~ (q @ X @ Y) | ~ (p @ (f @ X) @ U) | ~ (p @ (f @ Y) @ V) | (r @ U @ V))) & "
                    "(![X:$i,Y:$i]: ~ (r @ X @ Y)))).\n")
                result = self.run_z3("-tptp", "-T:2", "chain.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_lambda_argument_model_not_trusted(self):
        # P (lambda u. u) with the step P j => P (lambda x. f (j x)) entails
        # P f via j := identity. Array models fix a lambda only at selected
        # points, so a model in which P is false on f must not be reported.
        (self.root / "lambda_arg.smt2").write_text(
            "(declare-sort a 0)\n(declare-const f (Array a a))\n"
            "(declare-const P (Array (Array a a) Bool))\n"
            "(assert (select P (lambda ((u a)) u)))\n"
            "(assert (forall ((j (Array a a))) (or (not (select P j)) "
            "(select P (lambda ((x a)) (select f (select j x)))))))\n"
            "(assert (not (select P f)))\n(check-sat)\n")
        result = self.run_z3("-T:5", "lambda_arg.smt2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("sat\n", result.stdout.replace("unsat\n", ""))
        (self.root / "lambda_arg.p").write_text(
            "thf(a_type,type,a:$tType).\n"
            "thf(goal,conjecture,![F:a>a,P:(a>a)>$o]: (((P @ (^[U:a]: U)) & "
            "(![J:a>a]: ((P @ J) => (P @ (^[X:a]: (F @ (J @ X))))))) => (P @ (^[X:a]: (F @ (F @ X)))))).\n")
        result = self.run_z3("-tptp", "-T:5", "lambda_arg.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("CounterSatisfiable", result.stdout)

    def test_tptp_lambda_chain_trigger(self):
        # The step P J => P (lambda x. F (J x)) is triggered on P J, so the
        # identity gives P F and then P (F o F). Closure under F says nothing
        # about an unrelated G.
        for goal, proved in [("(F @ (F @ X))", True), ("(G @ X)", False)]:
            with self.subTest(goal=goal):
                (self.root / "lambda_chain.p").write_text(
                    "thf(a_type,type,a:$tType).\n"
                    "thf(goal,conjecture,![F:a>a,G:a>a,P:(a>a)>$o]: (((P @ (^[U:a]: U)) & "
                    "(![J:a>a]: ((P @ J) => (P @ (^[X:a]: (F @ (J @ X))))))) => "
                    f"(P @ (^[X:a]: {goal})))).\n")
                result = self.run_z3("-tptp", "-T:2", "lambda_chain.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)
                self.assertNotIn("CounterSatisfiable", result.stdout)

    def test_tptp_match_witness(self):
        # The goal body forall x. A x <=> ~ A (s x) matches the hypothesis
        # with A := lambda x. ? u. r x (q u). With a hypothesis about s x
        # only on one side, no witness exists and the goal is not proved.
        for hyp, proved in [("(? [U:$i]: (r @ (s @ X) @ (q @ U)))", True), ("(r @ X @ X)", False)]:
            with self.subTest(hyp=hyp):
                (self.root / "match_witness.p").write_text(
                    "thf(s,type,s:$i>$i).\nthf(q,type,q:$i>$i).\nthf(r,type,r:$i>$i>$o).\n"
                    "thf(goal,conjecture,("
                    f"(![X:$i]: ((? [U:$i]: (r @ X @ (q @ U))) <=> ~ {hyp})) => "
                    "(? [A:$i>$o]: ![X:$i]: ((A @ X) <=> ~ (A @ (s @ X)))))).\n")
                result = self.run_z3("-tptp", "-T:2", "match_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_skolem_free_pulled_patterns(self):
        # The hypothesis forall x. exists p. P p & p x & unique is skolemized to
        # a witness p!0(x), whose only pattern p!0(x) never matches. Pulling the
        # uniqueness quantifier gives a skolem-free pattern. Without uniqueness,
        # sharing an element does not make the parts equal (not a theorem).
        unique = " & ![Q:a>$o]: (((P @ Q) & (Q @ X)) => (Q = S))"
        for extra, proved in [(unique, True), ("", False)]:
            with self.subTest(proved=proved):
                (self.root / "skolem_pull.p").write_text(
                    "thf(a_type,type,a:$tType).\n"
                    "thf(goal,conjecture,![P:(a>$o)>$o]: ("
                    f"(![X:a]: ?[S:a>$o]: ((P @ S) & (S @ X){extra})) => "
                    "(![X:a,Y:a,Z:a]: (((?[S:a>$o]: ((P @ S) & (S @ X) & (S @ Y))) & "
                    "(?[S:a>$o]: ((P @ S) & (S @ Y) & (S @ Z)))) => "
                    "(?[S:a>$o]: ((P @ S) & (S @ X) & (S @ Z))))))).\n")
                result = self.run_z3("-tptp", "-T:2", "skolem_pull.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_polarity_equivalence(self):
        # term R says every nonempty A has an R-minimal element; the goal
        # states it in negated form. Pushing the negation through the goal
        # gives the definition, so the equation of lambdas is valid. With the
        # relation's arguments swapped in the goal, the sides differ.
        for rel, proved in [("(R @ X @ Y)", True), ("(R @ Y @ X)", False)]:
            with self.subTest(rel=rel):
                (self.root / "polarity.p").write_text(
                    "thf(term_type,type,term:($i>$i>$o)>$o).\n"
                    "thf(terminating,definition,(term = (^[R:$i>$i>$o]: ![A:$i>$o]: "
                    "((?[X:$i]: (A @ X)) => (?[X:$i]: ((A @ X) & ![Y:$i]: ((A @ Y) => ~ (R @ X @ Y)))))))).\n"
                    "thf(goal,conjecture,(term = (^[R:$i>$i>$o]: ~ ?[A:$i>$o]: "
                    f"((?[X:$i]: (A @ X)) & ![X:$i]: ((A @ X) => ?[Y:$i]: ((A @ Y) & {rel})))))).\n")
                result = self.run_z3("-tptp", "-T:2", "polarity.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)
                self.assertNotIn("CounterSatisfiable", result.stdout)

    def test_tptp_projection_and_equation_witnesses(self):
        # Leibniz equality at a non-Boolean sort: the projection lambda a b. a
        # (or the identity) turns the congruence into x = y. With equal
        # arguments the congruence is trivial and x = y does not follow.
        cases = [
            ("![X:a,Y:a]: ((![G:a>a]: ((G @ X) = (G @ Y))) => (X = Y))", True),
            ("![X:a,Y:a]: ((![G:a>a>a]: ((G @ X @ X) = (G @ Y @ Y))) => (X = Y))", True),
            ("![X:a,Y:a]: ((![G:a>a>a]: ((G @ X @ X) = (G @ X @ X))) => (X = Y))", False),
            # The equation F X = lambda G. G X Y suggests F := lambda X G. G X X,
            # which is injective by the projection a b. a. A constant pair is not.
            ("?[F:a>(a>a>a)>a]: ((![X:a,Y:a]: (((F @ X) = (F @ Y)) => (X = Y))) & "
             "![X:a]: ?[Y:a]: ((F @ X) = (^[G:a>a>a]: (G @ X @ Y))))", True),
            ("?[F:a>(a>a>a)>a]: ((![X:a,Y:a]: (((F @ X) = (F @ Y)) => (X = Y))) & "
             "![X:a]: ((F @ X) = (^[G:a>a>a]: (G @ c @ c))))", False),
        ]
        for goal, proved in cases:
            with self.subTest(goal=goal):
                (self.root / "witness.p").write_text(
                    "thf(a_type,type,a:$tType).\nthf(c_type,type,c:a).\n"
                    f"thf(goal,conjecture,{goal}).\n")
                result = self.run_z3("-tptp", "-T:2", "witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_untriggered_case_split(self):
        # forall X. X = one | exists W. X = one + W has no trigger: X occurs
        # only in equations. Its instance at the witness U of y = x + U
        # splits into y = x + one and, by the shift law, y = (x + one) + W.
        # Without commutativity y = one + x does not follow.
        for concl, proved in [("(pl @ x @ one)", True), ("(pl @ one @ x)", False)]:
            with self.subTest(concl=concl):
                (self.root / "cases.p").write_text(
                    "thf(nat_type,type,nat:$tType).\n"
                    "thf(x_type,type,x:nat).\nthf(y_type,type,y:nat).\nthf(one_type,type,one:nat).\n"
                    "thf(pl_type,type,pl:nat>nat>nat).\n"
                    "thf(m,axiom,?[U:nat]: (y = (pl @ x @ U))).\n"
                    "thf(cases,axiom,![X:nat]: ((X = one) | ?[W:nat]: (X = (pl @ one @ W)))).\n"
                    "thf(shift,axiom,![A:nat,W:nat]: "
                    "((pl @ A @ (pl @ one @ W)) = (pl @ (pl @ A @ one) @ W))).\n"
                    "thf(goal,conjecture,(![W:nat]: (y != (pl @ (pl @ x @ one) @ W))) "
                    f"=> (y = {concl})).\n")
                result = self.run_z3("-tptp", "-T:2", "cases.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_horn_saturation_seeds_from_goal(self):
        declarations = (
            "thf(imp_type,type,imp:$i>$i>$i).\n"
            "thf(t_type,type,t:$i>$o).\n"
        )
        modus_ponens = "![P:$i,Q:$i]: (((t @ (imp @ P @ Q)) & (t @ P)) => (t @ Q))"
        k = "![P:$i,Q:$i]: (t @ (imp @ P @ (imp @ Q @ P)))"
        s = ("![P:$i,Q:$i,R:$i]: (t @ (imp @ (imp @ P @ (imp @ Q @ R))"
             " @ (imp @ (imp @ P @ Q) @ (imp @ P @ R))))")
        counterexample = "?[A:$i]: ~ (t @ (imp @ A @ A))"
        for with_k in (True, False):
            with self.subTest(with_k=with_k):
                clauses = [modus_ponens, s, counterexample]
                if with_k:
                    clauses.insert(1, k)
                (self.root / "hilbert.p").write_text(
                    declarations + "thf(goal,conjecture,~ (" +
                    " & ".join(f"({clause})" for clause in clauses) + ")).\n")
                result = self.run_z3("-tptp", "-T:2", "hilbert.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, with_k, result.stdout)

    def test_tptp_guard_comprehension_witness(self):
        # The closure condition forall G H. M G & M H => .. & (P-preservation
        # of G) suggests M := the P-preserving functions, which contain the
        # identity and are closed under composition. A constant function
        # need not preserve P, so the second goal does not follow.
        closure = ("![G:$i>$i,H:$i>$i]: (((M @ G) & (M @ H)) => ((M @ ^[X:$i]: (G @ (H @ X))) & "
                   "![Y:$i]: ((P @ Y) => (P @ (G @ Y)))))")
        cases = [(f"![P:$i>$o]: ?[M:($i>$i)>$o]: ((M @ ^[X:$i]: X) & {closure})", True),
                 (f"![P:$i>$o]: ?[M:($i>$i)>$o]: ((M @ ^[X:$i]: c) & {closure})", False)]
        for goal, proved in cases:
            with self.subTest(goal=goal):
                (self.root / "guard.p").write_text(
                    f"thf(c_type,type,c:$i).\nthf(goal,conjecture,{goal}).\n")
                result = self.run_z3("-tptp", "-T:2", "guard.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_joint_match_witness(self):
        # Mutual induction over even and odd numbers: instantiating both
        # predicate variables with N at once matches the closure axiom of N.
        # Without that axiom, the goal does not follow.
        def problem(closure):
            lines = ["thf(n_type,type,n:$i>$o).", "thf(e_type,type,e:$i>$o).",
                     "thf(o_type,type,o:$i>$o).", "thf(s_type,type,s:$i>$i).", "thf(z_type,type,z:$i).",
                     "thf(ind,axiom,![P:$i>$o,Q:$i>$o]: (((P @ z) & (![U:$i]: ((P @ U) => (Q @ (s @ U)))) & "
                     "(![V:$i]: ((Q @ V) => (P @ (s @ V))))) => ((![X:$i]: ((e @ X) => (P @ X))) & "
                     "(![X:$i]: ((o @ X) => (Q @ X)))))).",
                     "thf(nz,axiom,n @ z)."]
            if closure:
                lines.append("thf(ns,axiom,![X:$i]: ((n @ X) => (n @ (s @ X)))).")
            lines.append("thf(goal,conjecture,![X:$i]: (((e @ X) | (o @ X)) => (n @ X))).")
            return "\n".join(lines) + "\n"
        for closure in (True, False):
            with self.subTest(closure=closure):
                (self.root / "joint.p").write_text(problem(closure))
                result = self.run_z3("-tptp", "-T:2", "joint.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, closure)

    def test_tptp_singleton_witness(self):
        # The finite set Xe := {t} is built from the empty set by adding t,
        # lies inside Xx since Xx t, and forces t into every superset. Without
        # Xx t no finite subset of Xx need contain t.
        def problem(has_t):
            member = " & (Xx @ t)" if has_t else ""
            return (
                "thf(a_type,type,a:$tType).\nthf(t_type,type,t:a).\nthf(ca_type,type,cA:(a>$o)>$o).\n"
                f"thf(goal,conjecture,![Xx:a>$o]: (((cA @ Xx){member}) => ?[Xe:a>$o]: ("
                "(![X:(a>$o)>$o]: (((X @ ^[Y:a]: $false) & ![X0:a>$o]: ((X @ X0) => ![T0:a]: "
                "((Xe @ T0) => (X @ ^[Z:a]: ((X0 @ Z) | (T0 = Z)))))) => (X @ Xe))) & "
                "(![X0:a]: ((Xe @ X0) => (Xx @ X0))) & "
                "(![Xy:a>$o]: (((cA @ Xy) & ![X0:a]: ((Xe @ X0) => (Xy @ X0))) => (Xy @ t)))))).\n")
        for has_t in (True, False):
            with self.subTest(has_t=has_t):
                (self.root / "singleton.p").write_text(problem(has_t))
                result = self.run_z3("-tptp", "-T:2", "singleton.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, has_t)

    def test_tptp_uncurry_first_order_constants(self):
        # Pelletier's steamroller with curried predicates: some animal eats an
        # animal that eats grain. All predicates are only fully applied, so
        # they become first-order symbols. Without the rule on what animals
        # eat, nothing needs to eat grain.
        def problem(full):
            preds = ["animal", "wolf", "fox", "bird", "caterpillar", "snail", "grain", "plant"]
            lines = [f"thf({p}_type,type,{p}:$i>$o)." for p in preds]
            lines += ["thf(eats_type,type,eats:$i>$i>$o).", "thf(smaller_type,type,smaller:$i>$i>$o).",
                      "thf(cf_type,type,cf:$i>$i).", "thf(sf_type,type,sf:$i>$i)."]
            for p in ["wolf", "fox", "bird", "caterpillar", "snail"]:
                lines.append(f"thf(a_{p}_type,type,a_{p}:$i).")
                lines.append(f"thf(a_{p},axiom,{p} @ a_{p}).")
                lines.append(f"thf({p}_animal,axiom,![X:$i]: (({p} @ X) => (animal @ X))).")
            lines += [
                "thf(a_grain_type,type,a_grain:$i).", "thf(a_grain,axiom,grain @ a_grain).",
                "thf(grain_plant,axiom,![X:$i]: ((grain @ X) => (plant @ X))).",
                "thf(cb,axiom,![C:$i,B:$i]: (((caterpillar @ C) & (bird @ B)) => (smaller @ C @ B))).",
                "thf(sb,axiom,![S:$i,B:$i]: (((snail @ S) & (bird @ B)) => (smaller @ S @ B))).",
                "thf(bf,axiom,![B:$i,F:$i]: (((bird @ B) & (fox @ F)) => (smaller @ B @ F))).",
                "thf(fw,axiom,![F:$i,W:$i]: (((fox @ F) & (wolf @ W)) => (smaller @ F @ W))).",
                "thf(wg,axiom,![W:$i,G:$i]: (((wolf @ W) & (grain @ G)) => ~(eats @ W @ G))).",
                "thf(bc,axiom,![B:$i,C:$i]: (((bird @ B) & (caterpillar @ C)) => (eats @ B @ C))).",
                "thf(bs,axiom,![B:$i,S:$i]: (((bird @ B) & (snail @ S)) => ~(eats @ B @ S))).",
                "thf(cp,axiom,![C:$i]: ((caterpillar @ C) => ((plant @ (cf @ C)) & (eats @ C @ (cf @ C))))).",
                "thf(sp,axiom,![S:$i]: ((snail @ S) => ((plant @ (sf @ S)) & (eats @ S @ (sf @ S))))).",
                "thf(goal,conjecture,?[X:$i,Y:$i]: ((animal @ X) & (animal @ Y) & (eats @ X @ Y) & "
                "![Z:$i]: ((grain @ Z) => (eats @ Y @ Z)))).",
                "thf(wf,axiom,![W:$i,F:$i]: (((wolf @ W) & (fox @ F)) => ~(eats @ W @ F))).",
            ]
            if full:
                lines.append("thf(eats_rule,axiom,![A:$i,P:$i,S:$i,O:$i]: (((animal @ A) & (plant @ P) & "
                             "(animal @ S) & (plant @ O) & (smaller @ S @ A) & (eats @ S @ O)) => "
                             "((eats @ A @ P) | (eats @ A @ S)))).")
            return "\n".join(lines) + "\n"
        for full in (True, False):
            with self.subTest(full=full):
                (self.root / "steamroller.p").write_text(problem(full))
                result = self.run_z3("-tptp", "-T:3", "steamroller.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, full)
        # The constant likes is the witness for P and must stay a term.
        (self.root / "witness.p").write_text(
            "thf(likes_type,type,likes:$i>$i>$o).\nthf(a_type,type,a:$i).\nthf(b_type,type,b:$i).\n"
            "thf(ax,axiom,likes @ a @ b).\n"
            "thf(goal,conjecture,?[P:$i>$i>$o]: ((P @ a @ b) & ~(P @ b @ b) & ~(P @ a @ a))).\n"
            "thf(ax2,axiom,~(likes @ b @ b) & ~(likes @ a @ a)).\n")
        result = self.run_z3("-tptp", "-T:3", "witness.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)
        # d is partially applied, so the problem is not first-order and the
        # sum s stays curried; triggers on s alone would miss the instance.
        (self.root / "mixed.p").write_text(
            "thf(n_type,type,n:$tType).\n"
            + "".join(f"thf({c}_type,type,{c}:n).\n" for c in "abcd")
            + "thf(ex_type,type,ex:(n>$o)>$o).\nthf(r_type,type,r:n>n>n>$o).\nthf(s_type,type,s:n>n>n).\n"
            "thf(h1,axiom,ex @ (r @ a @ b)).\nthf(h2,axiom,ex @ (r @ c @ d)).\n"
            "thf(trans,axiom,![X:n,Y:n,Z:n]: ((ex @ (r @ Y @ X)) => ((ex @ (r @ Z @ Y)) => (ex @ (r @ Z @ X))))).\n"
            "thf(mono,axiom,![X:n,Y:n,Z:n]: ((ex @ (r @ X @ Y)) => (ex @ (r @ (s @ X @ Z) @ (s @ Y @ Z))))).\n"
            "thf(comm,axiom,![X:n,Y:n]: ((s @ X @ Y) = (s @ Y @ X))).\n"
            "thf(goal,conjecture,ex @ (r @ (s @ a @ c) @ (s @ b @ d))).\n")
        result = self.run_z3("-tptp", "-T:3", "mixed.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_uncurry_skolemized_function_variables(self):
        # SEV019^5: if every x lies in a set P that is a Q-class of each of its
        # members, then Q is an equivalence. The existential P is Skolemized
        # as a first-order function sk(x, y), so the problem is uncurried.
        def problem(member):
            return ("thf(a_type,type,a:$tType).\nthf(q_type,type,q:a>a>$o).\n"
                    "thf(goal,conjecture,(![X:a]: ?[P:a>$o]: ((?[Z:a]: (P @ Z)) & "
                    "(![X0:a]: ((P @ X0) => ![Y:a]: ((P @ Y) <=> (q @ X0 @ Y))))"
                    + (" & (P @ X)" if member else "") + ")) => "
                    "((![X:a]: (q @ X @ X)) & (![X:a,Y:a]: ((q @ X @ Y) => (q @ Y @ X))) & "
                    "(![X:a,Y:a,Z:a]: (((q @ X @ Y) & (q @ Y @ Z)) => (q @ X @ Z))))).\n")
        for member, options, proved in ((True, [], True), (False, [], False),
                                        (True, ["tptp.uncurry=false"], False)):
            with self.subTest(member=member, options=options):
                (self.root / "classes.p").write_text(problem(member))
                result = self.run_z3("-tptp", "-T:3", *options, "classes.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_narrowing_witness(self):
        # In a group with left unit and left inverse, W := y * j(x) solves
        # W * x = y. Narrowing the goal with associativity, the inverse and the
        # derived right unit finds the witness. Without inverses W need not exist.
        def problem(inverse):
            lines = ["thf(a_type,type,a:$tType).", "thf(p_type,type,p:a>a>a).",
                     "thf(e_type,type,e:a).", "thf(j_type,type,j:a>a).",
                     "thf(assoc,axiom,![X:a,Y:a,Z:a]: ((p @ (p @ X @ Y) @ Z) = (p @ X @ (p @ Y @ Z)))).",
                     "thf(unit,axiom,![X:a]: ((p @ e @ X) = X))."]
            if inverse:
                lines.append("thf(inverse,axiom,![X:a]: ((p @ (j @ X) @ X) = e)).")
            lines.append("thf(goal,conjecture,![X:a,Y:a]: ?[W:a]: ((p @ W @ X) = Y)).")
            return "\n".join(lines) + "\n"
        for inverse in (True, False):
            with self.subTest(inverse=inverse):
                (self.root / "group.p").write_text(problem(inverse))
                result = self.run_z3("-tptp", "-T:3", "group.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, inverse)

    def test_tptp_skolem_witness_patterns(self):
        # If every x lies in a unique Q-class P, then Q is an equivalence.
        # The Skolem class p!0(x) is no usable trigger for forall x, and
        # projection matching must cope with conjunctions of different
        # arities. Without P x, the empty class makes Q arbitrary.
        def problem(member):
            cls = "(![U:a]: ((P @ U) => ![V:a]: ((P @ V) <=> (q @ U @ V))))"
            ocls = cls.replace("P @", "R @")
            exists = "?[Z:a]: (P @ Z)"
            lines = ["thf(a_type,type,a:$tType).", "thf(q_type,type,q:a>a>$o).",
                     "thf(goal,conjecture,"
                     f"((![P:a>$o]: (({exists} & {cls}) => {exists})"
                     f" & ![X:a]: ?[P:a>$o]: ({exists} & {cls}"
                     + (" & (P @ X)" if member else "") +
                     f" & ![R:a>$o]: ((?[Z:a]: (R @ Z) & {ocls} & (R @ X)) => (R = P))))"
                     " => (![X:a]: (q @ X @ X) & ![X:a,Y:a]: ((q @ X @ Y) => (q @ Y @ X))"
                     " & ![X:a,Y:a,Z:a]: (((q @ X @ Y) & (q @ Y @ Z)) => (q @ X @ Z)))))."]
            return "\n".join(lines) + "\n"
        for member in (True, False):
            with self.subTest(member=member):
                (self.root / "classes.p").write_text(problem(member))
                result = self.run_z3("-tptp", "-T:3", "classes.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, member)

    def test_tptp_injective_inverse(self):
        # An injective f has a left inverse G with G (f x) = x. Z3 adds a fresh
        # inverse as in Vampire's injectivity rule and finds G := inverse by
        # matching the goal against the inverse axiom.
        goal = "thf(goal,conjecture,?[G:$i>$i]: ![X:$i]: ((G @ (f @ X)) = X))."
        inj = "thf(inj,axiom,![X:$i,Y:$i]: (((f @ X) = (f @ Y)) => (X = Y)))."
        inv = "thf(inv,axiom,![X:$i]: ((g @ (f @ X)) = X))."
        decls = "thf(f_type,type,f:$i>$i).\nthf(g_type,type,g:$i>$i).\n"
        cases = [("injective", [inj], [], True),
                 ("not injective", [], [], False),
                 ("ablation", [inj], ["tptp.injectivity=false"], False),
                 ("given inverse", [inv], ["tptp.injectivity=false"], True)]
        for name, axioms, params, theorem in cases:
            with self.subTest(case=name):
                (self.root / "inverse.p").write_text(decls + "\n".join(axioms + [goal]) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "inverse.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, theorem)

    def test_tptp_unification_witnesses(self):
        # F a b c = f b a c and F c a b = f a c b are solved by imitating f and
        # projecting: F := lambda x y z. f y x z. F a b c = f a a a and
        # F a b c = f b a a need f a a a = f b a a, which does not follow.
        decls = ["thf(f_type,type,f:$i>$i>$i>$i).", "thf(a_type,type,a:$i).",
                 "thf(b_type,type,b:$i).", "thf(c_type,type,c:$i)."]
        lhs = ["(F @ a @ b @ c)", "(F @ c @ a @ b)"]
        good = ["(f @ b @ a @ c)", "(f @ a @ c @ b)"]
        def goal(lhs, rhs):
            eqs = " & ".join(f"({l} = {r})" for l, r in zip(lhs, rhs))
            return f"thf(goal,conjecture,?[F:$i>$i>$i>$i]: ({eqs}))."
        axiom = "thf(ax,axiom,![F:$i>$i>$i>$i]: (" + \
            " | ".join(f"({l} != {r})" for l, r in zip(lhs, good)) + "))."
        unsolvable = goal([lhs[0], lhs[0]], ["(f @ a @ a @ a)", "(f @ b @ a @ a)"])
        cases = [("goal", goal(lhs, good), [], "Theorem"),
                 ("axiom", axiom, [], "Unsatisfiable"),
                 ("unsolvable", unsolvable, [], None),
                 ("ablation", goal(lhs, good), ["tptp.unification_witnesses=false"], None)]
        for name, conjecture, params, status in cases:
            with self.subTest(case=name):
                (self.root / "unify.p").write_text("\n".join(decls + [conjecture]) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "unify.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_lift_quantified_lambdas(self):
        # Nested choice: eps picks X with exists Y. R X Y, then epsii picks Y.
        # The set lambda X. exists Y. R X Y must be lifted to a function of R
        # so that its quantifier is Skolemized during preprocessing. Without
        # the premise exists X Y. R X Y, the goal does not follow.
        decls = ["thf(eps_type,type,eps:($i>$o)>$i).",
                 "thf(epsii_type,type,epsii:(($i>$i)>$o)>$i>$i).",
                 "thf(c1,axiom,![P:$i>$o]: ((?[X:$i]: (P @ X)) => (P @ (eps @ P)))).",
                 "thf(c2,axiom,![P:($i>$i)>$o]: ((?[X:$i>$i]: (P @ X)) => (P @ (epsii @ P))))."]
        a = "(eps @ ^[X:$i]: ?[Y:$i>$i]: (R @ X @ Y))"
        concl = f"(R @ {a} @ (epsii @ (R @ {a})))"
        premise = "(?[X:$i,Y:$i>$i]: (R @ X @ Y))"
        def goal(prem):
            body = f"({prem} => {concl})" if prem else concl
            return f"thf(goal,conjecture,![R:$i>($i>$i)>$o]: {body})."
        cases = [("lifted", goal(premise), [], "Theorem"),
                 ("no-premise", goal(None), [], None),
                 ("ablation", goal(premise), ["tptp.lift_lambdas=false"], None)]
        for name, conjecture, params, status in cases:
            with self.subTest(case=name):
                (self.root / "lift.p").write_text("\n".join(decls + [conjecture]) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "lift.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_goal_induction(self):
        # Induction over a set sort with comprehension setof: s c != c needs
        # the induction set setof (lambda y. s y != y) abstracted from the
        # goal. Without injectivity of s the step fails and the goal does
        # not follow.
        decls = ["thf(set_type,type,set:$tType).", "thf(nat_type,type,nat:$tType).",
                 "thf(z_type,type,z:nat).", "thf(c_type,type,c:nat).", "thf(s_type,type,s:nat>nat).",
                 "thf(in_type,type,in:nat>set>$o).", "thf(setof_type,type,setof:(nat>$o)>set).",
                 "thf(in1,axiom,![P:nat>$o,X:nat]: ((in @ X @ (setof @ P)) => (P @ X))).",
                 "thf(in2,axiom,![P:nat>$o,X:nat]: ((P @ X) => (in @ X @ (setof @ P)))).",
                 "thf(ind,axiom,![S:set]: ((in @ z @ S) => ((![X:nat]: ((in @ X @ S) => (in @ (s @ X) @ S))) => (![X:nat]: (in @ X @ S))))).",
                 "thf(zero,axiom,![X:nat]: ((s @ X) != z))."]
        inj = "thf(inj,axiom,![X:nat,Y:nat]: ((X != Y) => ((s @ X) != (s @ Y))))."
        goal = "thf(goal,conjecture,(s @ c) != c)."
        cases = [("induction", [inj], [], "Theorem"),
                 ("no-injectivity", [], [], None),
                 ("ablation", [inj], ["tptp.goal_induction=false"], None)]
        for name, extra, params, status in cases:
            with self.subTest(case=name):
                (self.root / "ind.p").write_text("\n".join(decls + extra + [goal]) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "ind.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_point_induction(self):
        # PUZ108^5: y is reachable from x in an even number of s-steps when
        # every set containing x and closed under s o s contains y. Shifting
        # x and y by s needs the hypothesis at V := lambda z. P (s z), where P
        # is the Skolem set of the goal. Shifting only y is not valid.
        def problem(shift_x):
            x = "(s @ Xx)" if shift_x else "Xx"
            return ("thf(s_type,type,s:$i>$i).\nthf(e2_type,type,e2:$i>$i>$o).\n"
                    "thf(e2_def,definition,e2 = (^[Xx:$i,Xy:$i]: ![Xp:$i>$o]: "
                    "(((Xp @ Xx) & ![Xu:$i]: ((Xp @ Xu) => (Xp @ (s @ (s @ Xu))))) => (Xp @ Xy)))).\n"
                    f"thf(goal,conjecture,![Xx:$i,Xy:$i]: ((e2 @ Xx @ Xy) => (e2 @ {x} @ (s @ Xy)))).\n")
        for shift_x, options, proved in ((True, [], True), (False, [], False),
                                         (True, ["tptp.goal_induction=false"], False)):
            with self.subTest(shift_x=shift_x, options=options):
                (self.root / "even.p").write_text(problem(shift_x))
                result = self.run_z3("-tptp", "-T:3", *options, "even.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_singleton_sorts(self):
        # SEU961-style: when $i has one element, all functions $i > $i are
        # equal, so any property of j holds for k. Without the axiom, or with
        # the pass disabled, this is not proved. With one element, c and d
        # cannot be told apart, so the last conjecture is not a theorem.
        one = "![Xa:$i,Xb:$i]: (Xa = Xb)"
        ext = "![Xf:$i>$i,Xg:$i>$i]: ((![Xx:$i]: ((Xf @ Xx) = (Xg @ Xx))) => (Xf = Xg))"
        goal = ("![Xj:$i>$i,Xk:$i>$i]: ((![Xp:($i>$i)>$o]: (((Xp @ Xj) & ![Xi:$i>$i]: ((Xp @ Xi) => "
                "(Xp @ ^[Xx:$i]: (Xj @ (Xi @ Xx))))) => (Xp @ ^[Xx:$i]: (Xk @ (Xj @ Xx))))) => "
                "![Xp:($i>$i)>$o]: (((Xp @ Xj) & ![Xi:$i>$i]: ((Xp @ Xi) => "
                "(Xp @ ^[Xx:$i]: (Xj @ (Xi @ Xx))))) => (Xp @ Xk)))")
        sep = "?[Xp:$i>$o]: ((Xp @ c) & ~(Xp @ d))"
        cases = [(f"(({one}) & ({ext})) => ({goal})", [], True),
                 (f"({ext}) => ({goal})", [], False),
                 (f"(({one}) & ({ext})) => ({goal})", ["tptp.singleton_sorts=false"], False),
                 (f"({one}) => ({sep})", [], False)]
        for conjecture, options, proved in cases:
            with self.subTest(conjecture=conjecture, options=options):
                (self.root / "one.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(d_type,type,d:$i).\n"
                    f"thf(goal,conjecture,{conjecture}).\n")
                result = self.run_z3("-tptp", "-T:3", *options, "one.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_surjective_endofunction_singletons(self):
        declarations = ("thf(tm_type,type,tm:$i>$i>$i).\n"
                        "thf(th_type,type,th:($i>$i)>$i).\n"
                        "thf(a_type,type,a:$i).\nthf(b_type,type,b:$i).\n")
        onto = "![G:$i>$i]: ((tm @ (th @ G)) = G)"
        fixed = "![F:$i>$i]: ?[N:$i]: ((tm @ (F @ N)) = (tm @ N))"
        cases = [
            (f"({onto}) => ({fixed})", [], True),
            (fixed, [], False),
            (f"({onto}) => ({fixed})", ["tptp.singleton_sorts=false"], False),
            (f"(({onto}) | (a != b)) => (a = b)", [], False),
            (f"~ ({onto})", [], False),
        ]
        for formula, options, proved in cases:
            with self.subTest(formula=formula, options=options):
                (self.root / "surjective.p").write_text(
                    declarations + f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:3", *options, "surjective.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_lambda_instances(self):
        # SET598^5: X is the intersection of Y and Z iff it is the largest
        # common subset. The backward direction needs the comprehension
        # instance V := lambda x. Y x & Z x of the goal's lambda, inside the
        # iff. Without X <= Z, X may be larger than the intersection.
        def problem(sub_z):
            sub = "(![Xx:a]: ((X @ Xx) => (Y @ Xx)))" + (" & (![Xx:a]: ((X @ Xx) => (Z @ Xx)))" if sub_z else "")
            return ("thf(a_type,type,a:$tType).\n"
                    "thf(c,conjecture,![X:a>$o,Y:a>$o,Z:a>$o]: ((X = (^[Xx:a]: ((Y @ Xx) & (Z @ Xx)))) <=> "
                    f"({sub} & ![V:a>$o]: ((![Xx:a]: ((V @ Xx) => (Y @ Xx)) & ![Xx:a]: ((V @ Xx) => (Z @ Xx))) => "
                    "![Xx:a]: ((V @ Xx) => (X @ Xx)))))).\n")
        for sub_z, options, proved in ((True, [], True), (False, [], False),
                                       (True, ["tptp.lambda_instances=false"], False)):
            with self.subTest(sub_z=sub_z, options=options):
                (self.root / "meet.p").write_text(problem(sub_z))
                result = self.run_z3("-tptp", "-T:3", *options, "meet.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_complement_instances(self):
        # SEV382^5: well-founded induction. Every nonempty set has an
        # R-minimal element, so the complement lambda y. ~ P y of the goal
        # predicate, if nonempty, has a minimal element at which the
        # induction step fails. Without the step, P need not hold.
        def problem(step):
            ind = (" & ![Xx:a]: ((![Xy:a]: ((Xr @ Xy @ Xx) => (P @ Xy))) => (P @ Xx))" if step else "")
            return ("thf(a_type,type,a:$tType).\n"
                    "thf(c,conjecture,![Xr:a>a>$o,P:a>$o]: (((![Xs:a>$o]: ((?[Xz:a]: (Xs @ Xz)) => "
                    "?[Xy:a]: ((Xs @ Xy) & ![Xw:a]: ((Xr @ Xw @ Xy) => ~ (Xs @ Xw)))))"
                    f"{ind}) => ![Xx:a]: (P @ Xx))).\n")
        for step, options, proved in ((True, [], True), (False, [], False),
                                      (True, ["tptp.lambda_instances=false"], False)):
            with self.subTest(step=step, options=options):
                (self.root / "wf.p").write_text(problem(step))
                result = self.run_z3("-tptp", "-T:3", *options, "wf.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_endofunction_commutativity(self):
        declarations = "thf(a_type,type,a:$i).\nthf(b_type,type,b:$i).\n"
        commute = ("![F:$i>$i,G:$i>$i,X:$i]: "
                   "((F @ (G @ X)) = (G @ (F @ X)))")
        exists_commuting = ("?[F:$i>$i,G:$i>$i]: ![X:$i]: "
                           "((F @ (G @ X)) = (G @ (F @ X)))")
        cases = [
            (f"(a != b) => ~ ({commute})", True),
            (f"~ ({commute})", False),
            (f"(a != b) => ~ ({exists_commuting})", False),
        ]
        for formula, proved in cases:
            with self.subTest(formula=formula):
                (self.root / "endofunctions.p").write_text(
                    declarations + f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:3", "endofunctions.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_commutativity_projection(self):
        declarations = "thf(c_type,type,c:$i).\nthf(d_type,type,d:$i).\n"
        operation = "($i>$i)>($i>$i)>$i>$i"
        commutes = "![F:$i>$i,H:$i>$i]: ((G @ F @ H) = (G @ H @ F))"
        cases = [
            (f"(c != d) => ?[G:{operation}]: ~ ({commutes})", True),
            (f"?[G:{operation}]: ~ ({commutes})", False),
            (f"![G:{operation}]: ~ ({commutes})", False),
        ]
        for formula, proved in cases:
            with self.subTest(formula=formula):
                (self.root / "noncomm.p").write_text(
                    declarations + f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:3", "noncomm.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_projection_congruence(self):
        declarations = ("thf(a_type,type,a:$tType).\n"
                        "thf(c_type,type,c:a).\nthf(d_type,type,d:a).\n"
                        "thf(b_type,type,b:$tType).\n")
        cases = [
            ("![X:a,Y:a,U:a,V:a]: "
             "(((^[G:a>a>a]: (G @ X @ Y)) = (^[G:a>a>a]: (G @ U @ V))) "
             "<=> ((X = U) & (Y = V)))", True),
            ("(c != d) => ~ (?[F:a>a]: ((F @ c) = (F @ d)))", False),
            ("((c != d) & ![Y:b,Z:b]: (Y = Z)) => "
             "~ (![F:a>b]: ((F @ c) = (F @ d)))", False),
        ]
        for formula, proved in cases:
            with self.subTest(formula=formula):
                (self.root / "projection.p").write_text(
                    declarations + f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:3", "projection.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_witness_set_instances(self):
        # SEV384^5: well-founded induction relativized to s. The negated
        # goal has a counterexample x with s x & ~ P x, so the set
        # lambda x. s x & ~ P x of counterexamples instantiates the
        # minimality hypothesis, which binds Xx together with Xz. Without
        # the step, P need not hold.
        step = ("thf(h2,axiom,![Xx1:$i]: ((![Xy1:$i]: (((s @ Xy1) & (cR @ Xx1 @ Xy1)) => (cP @ Xy1))) "
                "=> (cP @ Xx1))).\n")
        def problem(with_step):
            return ("thf(cP_type,type,cP:$i>$o).\nthf(s_type,type,s:$i>$o).\n"
                    "thf(cR_type,type,cR:$i>$i>$o).\n"
                    "thf(h1,axiom,![Xx:$i>$o,Xz:$i]: ((Xx @ Xz) => ?[Xy:$i]: ((Xx @ Xy) & "
                    "![Xw:$i]: ((cR @ Xy @ Xw) => ~ (Xx @ Xw))))).\n"
                    + (step if with_step else "") +
                    "thf(c,conjecture,![Xx2:$i]: ((s @ Xx2) => (cP @ Xx2))).\n")
        for with_step, options, proved in ((True, [], True), (False, [], False),
                                           (True, ["tptp.lambda_instances=false"], False)):
            with self.subTest(with_step=with_step, options=options):
                (self.root / "rwf.p").write_text(problem(with_step))
                result = self.run_z3("-tptp", "-T:3", *options, "rwf.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_diagonal_witnesses(self):
        # Cantor: no G maps $i onto $i > $o (diagonal lambda x. ~ G x x), and
        # none maps onto $i > $i when s has no fixed point (lambda x. s (G x x)).
        # Without that axiom, a one-element domain has such a G.
        bool_goal = "thf(goal,conjecture,~ ?[G:$i>$i>$o]: ![F:$i>$o]: ?[X:$i]: ((G @ X) = F))."
        fun_goal = "thf(goal,conjecture,~ ?[G:$i>$i>$i]: ![F:$i>$i]: ?[X:$i]: ((G @ X) = F))."
        fixfree = "thf(s_type,type,s:$i>$i).\nthf(fix,axiom,![M:$i]: ((s @ M) != M))."
        cases = [("bool", [bool_goal], [], "Theorem"),
                 ("fixpoint-free", [fixfree, fun_goal], [], "Theorem"),
                 ("no-fixpoint-free", [fun_goal], [], None),
                 ("ablation", [bool_goal], ["tptp.diagonal_witnesses=false"], None)]
        for name, lines, params, status in cases:
            with self.subTest(case=name):
                (self.root / "cantor.p").write_text("\n".join(lines) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "cantor.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_extremal_instances(self):
        # x * 0 = 0 from x = sup {x}, 0 = sup {} and sup X * sup Y = sup (X * Y):
        # the set product with Y = {} must become the constant empty set, and
        # sup {x} = x must be instantiated with the Skolem constant of the goal.
        # Without sup {x} = x, the goal does not follow.
        decls = ["thf(sup_type,type,sup:($i>$o)>$i).", "thf(zero_type,type,zero:$i).",
                 "thf(mult_type,type,mult:$i>$i>$i).",
                 "thf(sup_es,axiom,(sup @ (^[X:$i]: $false)) = zero).",
                 "thf(mult_def,axiom,![X:$i>$o,Y:$i>$o]: ((mult @ (sup @ X) @ (sup @ Y)) = "
                 "(sup @ (^[A:$i]: ?[X1:$i,Y1:$i]: ((X @ X1) & (Y @ Y1) & (A = (mult @ X1 @ Y1))))))).",
                 "thf(goal,conjecture,![X:$i]: ((mult @ X @ zero) = zero))."]
        retract = "thf(sup_singleton,axiom,![X:$i]: ((sup @ (^[U:$i]: (U = X))) = X))."
        cases = [("both", decls[:3] + [retract] + decls[3:], [], "Theorem"),
                 ("no-retraction", decls, [], None),
                 ("ablation", decls[:3] + [retract] + decls[3:], ["tptp.extremal_instances=false"], None)]
        for name, lines, params, status in cases:
            with self.subTest(case=name):
                (self.root / "sup.p").write_text("\n".join(lines) + "\n")
                result = self.run_z3("-tptp", "-T:3", *params, "sup.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_surjection_goal_instances(self):
        # h is bijective when h g f is injective and f h g, g f h are
        # surjective (stated through definitions, as in SET008^1.ax): the
        # surjections are needed at the goal's constants c and at f c, g c.
        # Without g f h surjective, h need not be injective.
        defs = ["thf(comp_type,type,comp:($i>$i)>($i>$i)>$i>$i).",
                "thf(inj_type,type,inj:($i>$i)>$o).",
                "thf(surj_type,type,surj:($i>$i)>$o).",
                "thf(comp_def,definition,comp = (^[F:$i>$i,G:$i>$i,X:$i]: (G @ (F @ X)))).",
                "thf(inj_def,definition,inj = (^[F:$i>$i]: ![X:$i,Y:$i]: (((F @ X) = (F @ Y)) => (X = Y)))).",
                "thf(surj_def,definition,surj = (^[F:$i>$i]: ![Y:$i]: ?[X:$i]: (Y = (F @ X))))."]
        hyps = ["(inj @ (comp @ (comp @ F @ G) @ H))", "(surj @ (comp @ (comp @ G @ H) @ F))",
                "(surj @ (comp @ (comp @ H @ F) @ G))"]

        def problem(hyps):
            return "\n".join(defs) + ("\nthf(goal,conjecture,![F:$i>$i,G:$i>$i,H:$i>$i]: "
                                      f"(({' & '.join(hyps)}) => ((inj @ H) & (surj @ H)))).\n")
        cases = [("bijective", hyps, [], "Theorem"),
                 ("one-surjection", hyps[:2], [], None),
                 ("ablation", hyps, ["tptp.extremal_instances=false"], None)]
        for name, hyps, params, status in cases:
            with self.subTest(case=name):
                (self.root / "bij.p").write_text(problem(hyps))
                result = self.run_z3("-tptp", "-T:3", *params, "bij.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_horn_saturation(self):
        # q_{i+1}(u, v, w) follows from q_i(x, y, z) and p_i(f x, u), .., and
        # p_i(f x, x) follows from p_i(x, x) by the chain rule; four levels
        # outgrow E-matching generations. Without p_3(c, c) the chain breaks.
        def problem(skip):
            lines = ["thf(f_type,type,f:$i>$i).", "thf(d_type,type,d:$i)."]
            lines += [f"thf({c}_type,type,{c}:$i)." for c in "abc"]
            for i in range(1, 5):
                lines.append(f"thf(q{i}_type,type,q{i}:$i>$i>$i>$o).")
            for i in range(1, 4):
                lines.append(f"thf(p{i}_type,type,p{i}:$i>$i>$o).")
            lines.append("thf(q1_ab,axiom,q1 @ a @ b @ c).")
            for i in range(1, 4):
                for c in "abc":
                    if (i, c) != skip:
                        lines.append(f"thf(p{i}_{c},axiom,p{i} @ {c} @ {c}).")
                lines.append(f"thf(p{i}_d,axiom,![X:$i]: (p{i} @ d @ X)).")
                lines.append(f"thf(p{i}_chain,axiom,![X:$i,Y:$i]: ((p{i} @ X @ Y) => (p{i} @ (f @ X) @ Y))).")
                lines.append(f"thf(q{i}_step,axiom,![X:$i,Y:$i,Z:$i,U:$i,V:$i,W:$i]: "
                             f"(((q{i} @ X @ Y @ Z) & (p{i} @ (f @ X) @ U) & (p{i} @ (f @ Y) @ V) & "
                             f"(p{i} @ (f @ Z) @ W)) => (q{i + 1} @ U @ V @ W))).")
            lines.append("thf(goal,conjecture,?[X:$i,Y:$i,Z:$i]: (q4 @ X @ Y @ Z)).")
            return "\n".join(lines) + "\n"
        for skip, proved in [(None, True), ((3, "c"), False)]:
            with self.subTest(skip=skip):
                (self.root / "horn.p").write_text(problem(skip))
                result = self.run_z3("-tptp", "-T:2", "horn.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_existential_witness_instances(self):
        declarations = ("thf(g_type,type,g:$i>$i>$i).\nthf(z_type,type,z:$i).\nthf(h_type,type,h:($i>$i)>$i).\n"
                        "thf(cst_type,type,cst:($i>$i)>$o).\n"
                        "thf(h_ax,axiom,![P:$i>$i]: ((h @ P) = (P @ z))).\n"
                        "thf(cst_def,axiom,![F:$i>$i]: ((cst @ F) = "
                        "(?[A:$i>$i]: ![X:$i]: ((F @ X) = (h @ (^[I:$i]: (g @ (A @ I) @ X))))))).\n")
        for axiom, proved in [("![Y:$i,X:$i]: ((g @ Y @ X) = Y)", True), ("![Y:$i,X:$i]: ((g @ Y @ X) = X)", False)]:
            with self.subTest(proved=proved):
                (self.root / "existential_witness.p").write_text(
                    declarations + f"thf(g_ax,axiom,{axiom}).\n"
                    + "thf(goal,conjecture,![C:$i]: (cst @ (^[X:$i]: C))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "existential_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_skolem_witness_hypothesis(self):
        for hyp, proved in [("(R @ Z @ (U @ S))", True), ("(R @ (U @ S) @ Z)", False)]:
            with self.subTest(proved=proved):
                (self.root / "skolem_witness.p").write_text(
                    "thf(a_type,type,a:$tType).\n"
                    "thf(goal,conjecture,![R:a>a>$o,U:(a>$o)>a]: "
                    "(((![X:a,Y:a,Z:a]: (((R @ X @ Y) & (R @ Y @ Z)) => (R @ X @ Z))) & "
                    f"(![S:a>$o]: ((![Z:a]: ((S @ Z) => {hyp})) & (R @ (U @ S) @ (U @ S))))) "
                    "=> ![S:a>$o]: ?[B:a]: ![Z:a]: ((S @ Z) => (R @ Z @ B)))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "skolem_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_definition_witnesses(self):
        numerals = "".join(
            f"thf({name}_type,type,{name}:($i>$i)>$i>$i).\n"
            f"thf({name}_def,definition,{name} = (^[F:$i>$i,X:$i]: {'(F @ ' * k}X{')' * k})).\n"
            for k, name in enumerate(["zero", "one", "two", "three"]))
        declarations = (numerals
                        + "thf(plus_type,type,plus:(($i>$i)>$i>$i)>(($i>$i)>$i>$i)>($i>$i)>$i>$i).\n"
                        "thf(plus_def,definition,plus = (^[N:($i>$i)>$i>$i,M:($i>$i)>$i>$i,F:$i>$i,X:$i]: "
                        "(N @ F @ (M @ F @ X)))).\n")
        for goal, proved in [("?[N:($i>$i)>$i>$i,M:($i>$i)>$i>$i]: ((plus @ N @ N) = (plus @ one @ M))", True),
                             ("?[N:($i>$i)>$i>$i]: ((plus @ N @ N) = three)", False)]:
            with self.subTest(proved=proved):
                (self.root / "definition_witness.p").write_text(declarations + f"thf(goal,conjecture,{goal}).\n")
                result = self.run_z3("-tptp", "-T:2", "definition_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_definition_witness_unit_facts(self):
        declarations = ("thf(syrup_type,type,syrup:$tType).\nthf(bev_type,type,bev:$tType).\n"
                        "thf(coffee_type,type,coffee:bev).\nthf(heat_type,type,heat:bev>bev).\n"
                        "thf(hot_type,type,hot:bev>$o).\nthf(mix_type,type,mix:bev>syrup>bev).\n"
                        "thf(hm_type,type,hm:bev>syrup>bev).\n"
                        "thf(hm_def,definition,hm = (^[B:bev,S:syrup]: (heat @ (mix @ B @ S)))).\n")
        goal = ("thf(goal,conjecture,?[M:bev>syrup>bev]: ![S:syrup]: ?[B:bev]: "
                "(((M @ coffee @ S) = B) & (hot @ B))).\n")
        # hm is a witness only when the unit axiom makes every heated beverage hot.
        for axiom, proved in [("![B:bev]: (hot @ (heat @ B))", True),
                              ("![B:bev]: (hot @ (heat @ (heat @ B)))", False)]:
            with self.subTest(proved=proved):
                (self.root / "definition_witness_facts.p").write_text(
                    declarations + f"thf(ax,axiom,{axiom}).\n" + goal)
                result = self.run_z3("-tptp", "-T:2", "definition_witness_facts.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_primitive_equality_witness(self):
        # Equality on sets is reflexive and separates two distinct sets; over
        # $i a one-element domain has no such relation.
        for elem, proved in [("($i>$o)", True), ("$i", False)]:
            with self.subTest(elem=elem):
                (self.root / "primitive_witness.p").write_text(
                    f"thf(goal,conjecture,?[R:{elem}>{elem}>$o]: ((![X:{elem}]: (R @ X @ X)) & "
                    f"(?[U:{elem},V:{elem}]: ~ (R @ U @ V)) & "
                    f"(![X:{elem},Y:{elem},Z:{elem}]: (((R @ X @ Y) & (R @ Y @ Z)) => (R @ X @ Z))))).\n")
                result = self.run_z3("-tptp", "-T:2", "primitive_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)
        # Two relations with a trailing world argument, used only as a disjunction.
        for elem, proved in [("($i>$o)", True), ("$i", False)]:
            with self.subTest(elem=elem, disjunctive=True):
                rel = lambda x, y, w: f"((R @ {x} @ {y} @ {w}) | (Q @ {x} @ {y} @ {w}))"
                (self.root / "primitive_witness.p").write_text(
                    f"thf(goal,conjecture,?[R:{elem}>{elem}>$i>$o,Q:{elem}>{elem}>$i>$o]: "
                    f"((![X:{elem},W:$i]: {rel('X', 'X', 'W')}) & "
                    f"(?[U:{elem},V:{elem},W:$i]: ~ {rel('U', 'V', 'W')}))).\n")
                result = self.run_z3("-tptp", "-T:2", "primitive_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)
        # A universal hypothesis over a reflexive relation, instantiated with
        # equality, yields n = m; the variant concluding A n n yields nothing.
        decls = ("thf(m_type,type,m:$i).\nthf(n_type,type,n:$i).\nthf(o_type,type,o:$i).\n"
                 "thf(s_type,type,s:$i>$i).\nthf(p_type,type,p:$i>$o).\n")
        for last, proved in [("m", True), ("n", False)]:
            with self.subTest(hypothesis=last):
                (self.root / "primitive_witness.p").write_text(
                    decls + "thf(goal,conjecture,((![A:$i>$i>$o]: (((A @ o @ o) & "
                    "(![X:$i,Y:$i]: ((A @ X @ Y) => (A @ (s @ X) @ (s @ Y))))) => "
                    f"(A @ n @ {last}))) & (p @ n)) => (p @ m)).\n")
                result = self.run_z3("-tptp", "-T:2", "primitive_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_surjection_instances(self):
        declarations = ("thf(a_type,type,a:$tType).\nthf(b_type,type,b:$tType).\nthf(c_type,type,c:$tType).\n"
                        "thf(f_type,type,f:a>b).\nthf(k_type,type,k:a>b).\nthf(g_type,type,g:a>c).\n"
                        "thf(h_type,type,h:b>c).\nthf(sa_type,type,sa:a>a>a).\nthf(sb_type,type,sb:b>b>b).\n"
                        "thf(sc_type,type,sc:c>c>c).\n"
                        "thf(hf,axiom,![X:a]: ((h @ (f @ X)) = (g @ X))).\n"
                        "thf(fhom,axiom,![X:a,Y:a]: ((f @ (sa @ X @ Y)) = (sb @ (f @ X) @ (f @ Y)))).\n"
                        "thf(ghom,axiom,![X:a,Y:a]: ((g @ (sa @ X @ Y)) = (sc @ (g @ X) @ (g @ Y)))).\n"
                        "thf(goal,conjecture,![X:b,Y:b]: ((h @ (sb @ X @ Y)) = (sc @ (h @ X) @ (h @ Y)))).\n")
        # h is a homomorphism when f is onto; k being onto says nothing about h.
        for onto, proved in [("f", True), ("k", False)]:
            with self.subTest(onto=onto):
                (self.root / "surjection.p").write_text(
                    declarations + f"thf(onto,axiom,![Y:b]: ?[X:a]: (({onto} @ X) = Y)).\n")
                result = self.run_z3("-tptp", "-T:2", "surjection.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_nested_universal_split(self):
        declarations = ("thf(it_type,type,it:($i>$i>$i)>$i>($i>$i)>$i).\nthf(mon_type,type,mon:($i>$i>$i)>$o).\n"
                        "thf(s_type,type,s:$i>$i).\nthf(seg_type,type,seg:$i>$i).\nthf(e_type,type,e:$i).\n"
                        "thf(add_type,type,add:$i>$i>$i).\nthf(mul_type,type,mul:$i>$i>$i).\n")
        # The first conjunct hides F under a universal; the second keeps F and
        # Op visible, but only in a term absent from the goal.
        for first in ("(![N:$i]: ((it @ Op @ (seg @ N) @ F) = (F @ N)))", "((it @ Op @ e @ F) = (F @ e))"):
            for op, proved in [("add", True), ("mul", False)]:
                with self.subTest(first=first, proved=proved):
                    (self.root / "nested_universal.p").write_text(
                        declarations
                        + f"thf(clauses,axiom,![F:$i>$i,Op:$i>$i>$i]: ((mon @ Op) => ({first} & "
                          "(![N:$i]: ((it @ Op @ (s @ N) @ F) = (Op @ (it @ Op @ N @ F) @ (F @ (s @ N)))))))).\n"
                        + f"thf(monoidal,axiom,mon @ {op}).\n"
                        + "thf(goal,conjecture,![F:$i>$i,N:$i]: ((it @ add @ (s @ N) @ F) = "
                          "(add @ (it @ add @ N @ F) @ (F @ (s @ N))))).\n"
                    )
                    result = self.run_z3("-tptp", "-T:5", "nested_universal.p")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_lambda_pattern_instances(self):
        declarations = ("thf(in_type,type,in:$i>$i>$o).\nthf(dsetconstr_type,type,dsetconstr:$i>($i>$o)>$i).\n"
                        "thf(subset_type,type,subset:$i>$i>$o).\n"
                        "thf(inter_type,type,inter:$i>$i>$i).\n"
                        "thf(inter_def,definition,inter = (^[A:$i,B:$i]: (dsetconstr @ A @ (^[X:$i]: (in @ X @ B))))).\n"
                        "thf(setext,axiom,![A:$i,B:$i]: ((subset @ A @ B) => ((subset @ B @ A) => (A = B)))).\n"
                        "thf(subsetI,axiom,![A:$i,B:$i]: ((![X:$i]: ((in @ X @ A) => (in @ X @ B))) => (subset @ A @ B))).\n"
                        "thf(subsetE,axiom,![A:$i,B:$i,X:$i]: ((subset @ A @ B) => ((in @ X @ A) => (in @ X @ B)))).\n"
                        "thf(interI,axiom,![A:$i,B:$i,X:$i]: ((in @ X @ A) => ((in @ X @ B) => (in @ X @ (inter @ A @ B))))).\n")
        for lsub, proved in [("thf(interLsub,axiom,![A:$i,B:$i]: (subset @ (inter @ A @ B) @ A)).\n", True),
                             ("thf(interLsub,axiom,![A:$i,B:$i]: (subset @ (inter @ A @ A) @ A)).\n", False)]:
            with self.subTest(proved=proved):
                (self.root / "lambda_pattern.p").write_text(
                    declarations + lsub
                    + "thf(goal,conjecture,![A:$i,B:$i]: ((subset @ A @ B) => ((inter @ A @ B) = A))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "lambda_pattern.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_leibniz_induction_targets(self):
        declarations = (
            "thf(c0_type,type,c0:$i).\nthf(cS_type,type,cS:$i>$i).\n"
            "thf(cEVEN1_type,type,cEVEN1:$i>$o).\nthf(cODD1_type,type,cODD1:$i>$o).\n"
            "thf(cEVEN1_def,definition,cEVEN1 = (^[Xn:$i]: ![Xp:$i>$o]: "
            "(((Xp @ c0) & (![Xx:$i]: ((Xp @ Xx) => (Xp @ (cS @ (cS @ Xx)))))) "
            "=> (Xp @ Xn)))).\n"
            "thf(cODD1_def,definition,cODD1 = (^[Xn:$i]: ~(cEVEN1 @ Xn))).\n"
            "thf(injective,axiom,![Xv:$i,Xw:$i]: (((cS @ Xv) = (cS @ Xw)) => (Xv = Xw))).\n"
        )
        for goal in ("?[Xn:$i]: (cODD1 @ Xn)", "(cODD1 @ (cS @ c0))"):
            for axiom, proved in [("thf(no_pred,axiom,![Xu:$i]: ((cS @ Xu) != c0)).\n", True), ("", False)]:
                with self.subTest(goal=goal, proved=proved):
                    (self.root / "leibniz_induction.p").write_text(
                        declarations + axiom + f"thf(goal,conjecture,{goal}).\n"
                    )
                    result = self.run_z3("-tptp", "-T:5", "leibniz_induction.p")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_hypothesis_multi_patterns(self):
        declarations = (
            "thf(in_type,type,in:$i>$i>$o).\nthf(subset_type,type,subset:$i>$i>$o).\n"
            "thf(kpair_type,type,kpair:$i>$i>$i).\nthf(cartprod_type,type,cartprod:$i>$i>$i).\n"
            "thf(subsetE_type,type,subsetE:$o).\nthf(cartprodmem_type,type,cartprodmem:$o).\n"
            "thf(breln_type,type,breln:$i>$i>$i>$o).\n"
            "thf(subsetE,definition,subsetE = (![A:$i,B:$i,Xx:$i]: ((subset @ A @ B) => ((in @ Xx @ A) => (in @ Xx @ B))))).\n"
            "thf(cartprodmem,definition,cartprodmem = (![A:$i,B:$i,Xu:$i]: ((in @ Xu @ (cartprod @ A @ B)) => "
            "?[Xx:$i]: ((in @ Xx @ A) & ?[Xy:$i]: ((in @ Xy @ B) & (Xu = (kpair @ Xx @ Xy))))))).\n"
            "thf(breln,definition,breln = (^[A:$i,B:$i,C:$i]: (subset @ C @ (cartprod @ A @ B)))).\n"
        )
        body = ("![A:$i,B:$i,R:$i]: ((breln @ A @ B @ R) => ![Xphi:$i>$o]: "
                "((![Xx:$i]: ((in @ Xx @ A) => ![Xy:$i]: ((in @ Xy @ B) => ((in @ (kpair @ Xx @ Xy) @ R) => "
                "(Xphi @ (kpair @ Xx @ Xy)))))) => ![Xx:$i]: ((in @ Xx @ R) => (Xphi @ Xx))))")
        for goal, proved in [(f"subsetE => (cartprodmem => {body})", True), (f"subsetE => {body}", False)]:
            with self.subTest(proved=proved):
                (self.root / "hypothesis_patterns.p").write_text(declarations + f"thf(goal,conjecture,{goal}).\n")
                result = self.run_z3("-tptp", "-T:5", "hypothesis_patterns.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_diagonal_existential_consequence(self):
        for last, proved in [("W", True), ("Z", False)]:
            with self.subTest(last=last):
                (self.root / "diagonal_consequence.p").write_text(
                    "thf(cP,type,cP:$i>$i>$i>$o).\n"
                    "thf(goal,conjecture,?[W:$i]: "
                    "((![X:$i]: (?[Y:$i]: (cP @ W @ X @ Y))) => "
                    f"(?[Z:$i]: (cP @ Z @ Z @ {last})))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "diagonal_consequence.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_goal_disequality_term_literal(self):
        declarations = ("thf(in_type,type,in:$i>$i>$o).\nthf(empty_type,type,emptyset:$i).\n"
                        "thf(subset_type,type,subset:$i>$i>$o).\nthf(setminus_type,type,setminus:$i>$i>$i).\n"
                        "thf(subsetI2_type,type,subsetI2:$o).\nthf(subsetE_type,type,subsetE:$o).\n"
                        "thf(empty_type2,type,subsetemptysetimpeq:$o).\nthf(el_type,type,setminusEL:$o).\n"
                        "thf(er_type,type,setminusER:$o).\n")
        definitions = (
            "thf(subsetI2,definition,subsetI2 = (![A:$i,B:$i]: ((![Xx:$i]: ((in @ Xx @ A) => (in @ Xx @ B))) => (subset @ A @ B)))).\n"
            "thf(subsetE,definition,subsetE = (![A:$i,B:$i,Xx:$i]: ((subset @ A @ B) => ((in @ Xx @ A) => (in @ Xx @ B))))).\n"
            "thf(subsetemptysetimpeq,definition,subsetemptysetimpeq = (![A:$i]: ((subset @ A @ emptyset) => (A = emptyset)))).\n"
            "thf(setminusEL,definition,setminusEL = (![A:$i,B:$i,Xx:$i]: ((in @ Xx @ (setminus @ A @ B)) => (in @ Xx @ A)))).\n"
        )
        for right, proved in [("~ (in @ Xx @ B)", True), ("(in @ Xx @ B)", False)]:
            with self.subTest(proved=proved):
                (self.root / "goal_term_literal.p").write_text(
                    declarations + definitions
                    + f"thf(setminusER,definition,setminusER = (![A:$i,B:$i,Xx:$i]: ((in @ Xx @ (setminus @ A @ B)) => {right}))).\n"
                    + "thf(goal,conjecture,subsetI2 => (subsetE => (subsetemptysetimpeq => (setminusEL => (setminusER => "
                      "(![A:$i,B:$i]: ((subset @ A @ B) => ((setminus @ A @ B) = emptyset)))))))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "goal_term_literal.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proved)

    def test_tptp_induction_goal_instance(self):
        (self.root / "induction_goal.p").write_text(
            "thf(one_type,type,one:$i).\n"
            "thf(succ_type,type,succ:$i>$i).\n"
            "thf(one_is_first,axiom,![X:$i]: ((succ @ X) != one)).\n"
            "thf(succ_injective,axiom,![X:$i,Y:$i]: (((succ @ X) = (succ @ Y)) => (X = Y))).\n"
            "thf(induction,axiom,![M:$i>$o]: (((M @ one) & "
            "(![X:$i]: ((M @ X) => (M @ (succ @ X))))) => (![Y:$i]: (M @ Y)))).\n"
            "thf(m_type,type,m:$i>$o).\n"
            "thf(m_defn,definition,m = (^[E:$i]: ((succ @ E) != E))).\n"
            "thf(m_is_one,lemma,m @ one).\n"
            "thf(m_is_next,lemma,![X:$i]: ((m @ X) => (m @ (succ @ X)))).\n"
            "thf(m_is_all,conjecture,![X:$i]: (m @ X)).\n"
        )
        result = self.run_z3("-tptp", "-T:5", "induction_goal.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_equational_witness_instance(self):
        declarations = (
            "thf(e_type,type,e:$i).\nthf(add_type,type,add:$i>$i>$i).\n"
            "thf(u_type,type,u:$i>$i).\nthf(p_type,type,p:$i>$i>$o).\n"
            "thf(pair_type,type,is_pair:$i>$o).\n"
            "thf(left_type,type,left:$o).\nthf(right_type,type,right:$o).\n"
        )

        def pair(x, y):
            return f"(add @ (add @ {x} @ e) @ (add @ (add @ {x} @ (add @ {y} @ e)) @ e))"

        constructor = pair("X", "Y")
        for right in ("Y", "X"):
            with self.subTest(right=right):
                (self.root / "equational_witness.p").write_text(
                    declarations
                    + f"thf(def,definition,is_pair = (^[A:$i]: (?[X:$i]: "
                      f"((p @ X @ (u @ A)) & (?[Y:$i]: ((p @ Y @ (u @ A)) & (A = {constructor}))))))).\n"
                    + f"thf(l,definition,left = (![X:$i,Y:$i]: (p @ X @ (u @ {constructor})))).\n"
                    + f"thf(r,definition,right = (![X:$i,Y:$i]: (p @ {right} @ (u @ {constructor})))).\n"
                    + f"thf(goal,conjecture,left => (right => (![X:$i,Y:$i]: (is_pair @ {constructor})))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "equational_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, right == "Y")

    def test_tptp_nonempty_predicate_witness(self):
        declarations = ("thf(f_type,type,f:$i>$i).\nthf(a_type,type,a:$i).\n"
                        "thf(p_type,type,p:$i>$o).\n")
        bound = "![X:$i]: ((A @ (f @ X)) => (p @ X))"
        injective = "![X:$i,Y:$i]: (((f @ X) = (f @ Y)) => (X = Y))"
        nonempty = "?[Y:$i]: (A @ Y)"
        for requirement, status in [
            (f"(((p @ a) & ({injective})) => ({nonempty}))", "Theorem"),
            (nonempty, "CounterSatisfiable"),
        ]:
            with self.subTest(requirement=requirement):
                (self.root / "nonempty_witness.p").write_text(
                    f"{declarations}thf(goal,conjecture,?[A:$i>$o]: (({bound}) & ({requirement}))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "nonempty_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)

    def test_tptp_diagonal_universal_instance(self):
        body = (
            "((r @ A @ B @ R) => ![P:$i>$o]: "
            "((![X:$i]: ((mem @ X @ A) => ((mem2 @ X @ B) => (P @ X)))) "
            "=> ![X:$i]: ((mem @ X @ R) => (P @ X))))"
        )
        axioms = (
            "thf(r_type,type,r:$i>$i>$i>$o).\n"
            "thf(mem_type,type,mem:$i>$i>$o).\n"
            "thf(mem2_type,type,mem2:$i>$i>$o).\n"
            "thf(all_type,type,all:$o).\n"
            f"thf(d,definition,(all = (![A:$i,B:$i,R:$i]: {body}))).\n"
        )
        diagonal = body.replace("@ B", "@ A")
        for guard, goal_body, closes in [
            ("all => ", diagonal, True),
            ("", diagonal, False),
            ("all => ", diagonal.replace("r @ A @ A @ R", "r @ A @ A @ A"), False),
        ]:
            with self.subTest(guard=guard, goal_body=goal_body):
                (self.root / "universal_diagonal.p").write_text(
                    f"{axioms}thf(goal,conjecture,({guard}(![A:$i,R:$i]: {goal_body}))).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "tptp.dump_smt2=universal_diagonal.smt2",
                                     "universal_diagonal.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                dump = (self.root / "universal_diagonal.smt2").read_text()
                self.assertEqual("(assert false)" in dump, closes)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, closes)

    def test_tptp_polymorphic_lambda_definition(self):
        (self.root / "poly_lambda.p").write_text(
            "thf(a_type,type,a:$tType).\n"
            "thf(b_type,type,b:$tType).\n"
            "thf(i_type,type,id: !>[A:$tType]: (A>A)).\n"
            "thf(p_type,type,p:(a>a)>$o).\n"
            "thf(q_type,type,q:(b>b)>$o).\n"
            "thf(id_def,definition,![A:$tType]: ((id @ A) = (^[X:A]: X))).\n"
            "thf(p_id,axiom,p @ (^[X:a]: X)).\n"
            "thf(q_id,axiom,q @ (^[X:b]: X)).\n"
            "thf(goal,conjecture,((p @ (id @ a)) & (q @ (id @ b)))).\n"
        )
        result = self.run_z3("-tptp", "-T:5", "poly_lambda.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_diagonal_function_witness(self):
        prefix = (
            "thf(goal,conjecture,![F:$i>$i]: ?[G:$i>$i]: "
            "(((![P:($i>$i)>$o]: (((P @ F) & ![H:$i>$i]: "
            "((P @ H) => (P @ ^[T:$i]: (F @ (H @ T))))) => (P @ G))) & "
            "(?[X:$i]: (((G @ X) = X) & ![Y:$i]: (((G @ Y) = Y) => (X = Y))))) "
            "=> ?[Y:$i]: "
        )
        for comparison in ("=", "!="):
            with self.subTest(comparison=comparison):
                (self.root / "diagonal.p").write_text(f"{prefix}((F @ Y) {comparison} Y))).\n")
                result = self.run_z3("-tptp", "-T:5", "tptp.dump_smt2=diagonal.smt2", "diagonal.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                dump = (self.root / "diagonal.smt2").read_text()
                self.assertEqual("(assert false)" in dump, comparison == "=")
                self.assertEqual("% SZS status Theorem\n" in result.stdout, comparison == "=")

    def test_tptp_bounded_equational_overlaps(self):
        problem = (
            "thf(n_type,type,n:$tType).\nthf(x_type,type,x:n).\nthf(y_type,type,y:n).\n"
            "thf(z_type,type,z:n).\nthf(pl_type,type,pl:n>n>n).\nthf(ts_type,type,ts:n>n>n).\n"
            "thf(m,axiom,?[U:n]: (x = (pl @ y @ U))).\n"
            "thf(comm,axiom,![X:n,Y:n]: ((ts @ X @ Y) = (ts @ Y @ X))).\n"
            "thf(dist,axiom,![X:n,Y:n,Z:n]: ((ts @ X @ (pl @ Y @ Z)) = (pl @ (ts @ X @ Y) @ (ts @ X @ Z)))).\n"
            "thf(goal,conjecture,?[U:n]: ((ts @ x @ z) = (pl @ (ts @ y @ z) @ U))).\n"
        )
        (self.root / "bounded_overlaps.p").write_text(problem)
        result = self.run_z3("-tptp", "-T:5", "bounded_overlaps.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)
        # Unbounded overlaps used to crowd out E-matching; demodulation of the
        # consequences now keeps them in check.
        result = self.run_z3("-tptp", "-T:5", "tptp.bounded_overlaps=false", "tptp.uncurry=false",
                             "tptp.narrowing=false", "bounded_overlaps.p")
        self.assertIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_leibniz_variable_instance(self):
        axioms = (
            "thf(one_type,type,one:$i).\nthf(succ_type,type,succ:$i>$i).\n"
            "thf(first,axiom,![X:$i]: ((succ @ X) != one)).\n"
            "thf(injective,axiom,![X:$i,Y:$i]: (((succ @ X) = (succ @ Y)) => (X = Y))).\n"
        )
        nested = "![M:$i>$o]: (((M @ one) & ![X:$i]: ((M @ X) => (M @ (succ @ X)))) => ![Y:$i]: (M @ Y))"
        prenex = "![M:$i>$o,Y:$i]: (((M @ one) & ![X:$i]: ((M @ X) => (M @ (succ @ X)))) => (M @ Y))"
        theorem = "![X:$i]: ((X != one) => ?[U:$i]: (X = (succ @ U)))"
        cases = [
            (nested, theorem, True),
            (prenex, theorem, True),
            (nested, "![X:$i]: (X = one)", False),
        ]
        for induction, goal, proves in cases:
            with self.subTest(induction=induction, goal=goal):
                (self.root / "leibniz_variable.p").write_text(
                    f"{axioms}thf(induction,axiom,{induction}).\nthf(goal,conjecture,{goal}).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "leibniz_variable.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
                if proves:
                    result = self.run_z3("-tptp", "-T:2", "tptp.leibniz_variables=false",
                                         "tptp.goal_induction=false", "leibniz_variable.p")
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_equality_relation_instance(self):
        cases = [
            ("?[R:$i>$i>$o]: ![X:$i,Y:$i]: (((R @ X) = (R @ Y)) => (X = Y))", True),
            ("![C:$i,D:$i]: ((C != D) => ?[R:$i>$i>$o]: ((R @ C) != (R @ D)))", True),
            ("?[R:$i>$i>$o]: (((R @ c) = (R @ c)) & (R @ c @ c) & ~(R @ c @ c))", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "relation_instance.p").write_text(
                    f"thf(c_type,type,c:$i).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "relation_instance.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)

    def test_tptp_function_space_equality(self):
        cases = [
            ("(![S:$i>$o,T:$i>$o]: (S = T)) => (p @ c @ c)", True),
            ("(![F:$i>$i>$i,G:$i>$i>$i]: (F = G)) => ![X:$i,Y:$i]: (X = Y)", True),
            ("?[F:$i>$o,G:$i>$o]: (F != G)", True),
            ("(![F:$i>$i,G:$i>$i]: (F = G)) => (p @ c @ c)", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "space.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(p_type,type,p:$i>$i>$o).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "space.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)

    def test_tptp_single_function_observation(self):
        cases = [
            ("?[X:$i]: ![Y:$i]: ((![F:$i>$i,Z:$i]: ((p @ Z @ (F @ X)) & (p @ X @ Y))) "
             "=> (p @ Y @ (g @ Y)))", True),
            ("?[X:$i]: ((![F:$i>$i>$i]: ![Y:$i]: (p @ Y @ (F @ X @ c))) => (p @ c @ (g @ X)))",
             True),
            ("?[F:$i>$i]: ![X:$i]: ((F @ X) = (g @ X))", True),
            ("![F:$i>$i]: ((F @ c) = (F @ (g @ c)))", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "observation.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(g_type,type,g:$i>$i).\n"
                    "thf(p_type,type,p:$i>$i>$o).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5", "observation.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)

    def test_tptp_curried_patterns(self):
        (self.root / "curried.p").write_text(
            "thf(in_type,type,in:$i>$i>$o).\nthf(pow_type,type,pow:$i>$i).\n"
            "thf(i,axiom,![A:$i,B:$i]: ((![X:$i]: ((in @ X @ B) => (in @ X @ A))) "
            "=> (in @ B @ (pow @ A)))).\n"
            "thf(e,axiom,![A:$i,B:$i,X:$i]: ((in @ B @ (pow @ A)) => ((in @ X @ B) => (in @ X @ A)))).\n"
            "thf(goal,conjecture,![A:$i,X:$i]: ((in @ X @ (pow @ A)) "
            "=> (in @ (pow @ X) @ (pow @ (pow @ A))))).\n"
        )
        result = self.run_z3("-tptp", "-T:5", "curried.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("% SZS status Theorem\n", result.stdout)
        # Multi-patterns of partial applications in[X] and pow[A] loop.
        result = self.run_z3("-tptp", "-T:2", "tptp.curried_patterns=false", "tptp.uncurry=false", "curried.p")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("% SZS status Theorem\n", result.stdout)

    def test_tptp_subset_witness(self):
        cases = [
            ("![C:$i,R:$i>$o]: ((R @ C) <=> ?[P:$i>$o]: "
             "((P @ C) & ![X:$i]: (P @ X => R @ X)))", True),
            ("![C:$i]: ((C = c) <=> ?[P:$i>$o]: "
             "((![X:$i]: ((X = c) | ~(P @ X))) & (P @ C)))", True),
            ("(?[P:$i>$o]: ((P @ c) & ![X:$i]: (P @ X => ~(P @ c))))",
             False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "subset.p").write_text(
                    f"thf(c_type,type,c:$i).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=subset.smt2", "subset.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
                dump = (self.root / "subset.smt2").read_text()
                self.assertEqual("(P (Array " not in dump, proves)

    def test_tptp_identity_witness_in_quantified_conditions(self):
        cases = [
            ("?[F:$i>$i]: ![X:$i,Y:$i]: (((F @ X) = (F @ Y)) => (X = Y))", True),
            ("![P:$i>$o]: ?[F:$i>$i]: "
             "((![X:$i]: ((P @ X) => (P @ (F @ X)))) & "
             "![Y:$i]: ((P @ Y) => ?[Z:$i]: ((P @ Z) & ((F @ Z) = Y))))", True),
            ("?[F:$i>$i]: ((![X:$i]: ((F @ X) = X)) & (p @ c))", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "identity.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(p_type,type,p:$i>$o).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=identity.smt2", "identity.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
                self.assertEqual("(assert false)" in (self.root / "identity.smt2").read_text(), proves)

    def test_tptp_function_observations(self):
        cases = [
            "![X:$i,Y:$i]: ((![F:($i>$o)>$i]: "
            "(((F @ (^[Z:$i]: (Z = X))) = X) => "
            "(Y = (F @ (^[Z:$i]: (Z = Y)))))) => (X = Y))",
            "![X:$i]: ((![Y:$i]: (Y = X)) <=> "
            "![F:$o>$i]: (((F @ $true) = X) => ((F @ $false) = X)))",
            "![X:$i,Y:$i]: ((?[F:$o>$i]: (((F @ $true) = X) & ((F @ $false) != Y))) "
            "<=> (?[Z:$i]: (Z != Y)))",
        ]
        for formula in cases:
            with self.subTest(formula=formula):
                (self.root / "observations.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=observations.smt2", "observations.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("% SZS status Theorem\n", result.stdout)
                self.assertNotIn("(Array ", (self.root / "observations.smt2").read_text())

    def test_tptp_constant_function_witnesses(self):
        cases = [
            ("![V:$i,A:$i,B:$i]: (?[F:$i>$i>$i]: "
             "(((F @ A @ B) = V) & (V = (F @ B @ A))))", True),
            ("?[F:$i>$i]: (((F @ c) = c) & (p @ c))", False),
            ("![V:$i]: ?[F:$i>$i,X:$i]: ((F @ X) = V)", True),
            ("?[X:$i,F:$i>$i>$i,Y:$i]: (Y = (F @ X @ Y))", True),
            ("?[F:$i>$i,X:$i]: ((F @ X) = (g @ (F @ X)))", False),
        ]
        for formula, proves in cases:
            with self.subTest(formula=formula):
                (self.root / "constant.p").write_text(
                    "thf(c_type,type,c:$i).\nthf(p_type,type,p:$i>$o).\nthf(g_type,type,g:$i>$i).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=constant.smt2", "constant.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("% SZS status Theorem\n" in result.stdout, proves)
                dump = (self.root / "constant.smt2").read_text()
                self.assertEqual("(assert false)" in dump, proves)

    def test_tptp_pointwise_predicate_elimination(self):
        cases = [
            ("![Y:$i]: (?[P:$i>$o]: ![X:$i]: "
             "(((P @ X) | (X = Y)) & (~(P @ X) | (X != Y))))", True),
            ("(![P:$i>$o]: ?[X:$i]: (((P @ X) & (q @ X)) | "
             "(~(P @ X) & (r @ X)))) <=> ?[X:$i]: ((q @ X) & (r @ X))", True),
            ("~(?[P:$i>$o]: ![X:$i]: ((P @ X) & ~(P @ c)))", False),
        ]
        for formula, eliminates in cases:
            with self.subTest(formula=formula):
                (self.root / "pointwise.p").write_text(
                    "thf(q_type,type,q:$i>$o).\nthf(r_type,type,r:$i>$o).\n"
                    "thf(c_type,type,c:$i).\n"
                    f"thf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=pointwise.smt2", "pointwise.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("% SZS status Theorem\n", result.stdout)
                dump = (self.root / "pointwise.smt2").read_text()
                # A kept P may also be Skolemized into a first-order P!n.
                kept = "(P (Array " in dump or "(declare-fun P!" in dump
                self.assertEqual(not kept, eliminates)

    def test_tptp_boolean_table_witnesses(self):
        cases = [
            ("?[F:$o>$o]: ((F @ $false) & ~(F @ $true))", "Theorem"),
            ("?[F:$o>$o>$o]: ((F @ $false @ $true) & ~(F @ $true @ $false) & "
             "~(F @ $false @ $false) & ~(F @ $true @ $true))", "Theorem"),
            ("?[F:$o>$o>$o]: ((F @ $false @ $true) & ~(F @ $true @ $false) & "
             "![X:$o,Y:$o]: ((F @ X @ Y) => (F @ Y @ X)))",
             None),
        ]
        for formula, status in cases:
            with self.subTest(formula=formula):
                (self.root / "truth_table.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=truth_table.smt2", "truth_table.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                dump = (self.root / "truth_table.smt2").read_text()
                if status:
                    self.assertIn(f"% SZS status {status}\n", result.stdout)
                    self.assertIn("(assert false)", dump)
                else:
                    self.assertNotIn("% SZS status Theorem\n", result.stdout)
                    self.assertIn("(F (Array Bool (Array Bool Bool)))", dump)

    def test_tptp_joint_constant_predicate_witnesses(self):
        cases = [
            ("![X:$i,S:$i>$o]: ?[P:$i>$o,Q:$i>$i>$o]: "
             "(((P @ X) | (S @ X)) & ((P @ X) | ~(S @ X)) & "
             "(~(Q @ X @ X) | (S @ X)) & (~(Q @ X @ X) | ~(S @ X)))", True),
            ("?[P:$o>$o,Q:$o>$o]: "
             "((P @ $true) & (Q @ $true) & ![X:$o]: ((P @ X) => ~(Q @ X)))", False),
        ]
        for formula, valid in cases:
            with self.subTest(formula=formula):
                (self.root / "joint.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5", "tptp.dump_smt2=joint.smt2", "joint.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                dump = (self.root / "joint.smt2").read_text()
                self.assertEqual("% SZS status Theorem\n" in result.stdout, valid)
                self.assertEqual("(assert false)" in dump, valid)

    def test_tptp_equality_relation_witnesses(self):
        cases = [
            ("?[R:($i>$o)>($i>$o)>$o]: "
             "((![X:$i>$o]: (R @ X @ X)) & "
             "(![X:$i>$o,Y:$i>$o,Z:$i>$o]: (((R @ X @ Y) & (R @ Y @ Z)) => (R @ X @ Z))) & "
             "~(R @ (^ [U:$i]: $true) @ (^ [U:$i]: $false)))", True),
            ("?[R:($i>$o)>($i>$o)>$o]: "
             "((![X:$i>$o]: (R @ X @ X)) & "
             "(![X:$i>$o,Y:$i>$o]: ((R @ X @ Y) => ~(R @ Y @ X))))", False),
        ]
        for formula, valid in cases:
            with self.subTest(formula=formula):
                (self.root / "eq_witness.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=eq_witness.smt2", "eq_witness.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                dump = (self.root / "eq_witness.smt2").read_text()
                self.assertEqual("% SZS status Theorem\n" in result.stdout, valid)
                self.assertEqual("(assert false)" in dump, valid)

    def test_tptp_defined_lambda_witnesses(self):
        cases = [
            ("![C:$i]: ?[P:$i>$o]: ((P = (^ [X:$i]: (X = C))) & ?[Y:$i]: (P @ Y))",
             "Theorem", False),
            ("![C:$i]: ?[Q:($i>$o)>$o]: "
             "((Q = (^ [P:$i>$o]: ((P = (^ [X:$i]: (X = C))) & ?[Y:$i]: (P @ Y)))) "
             "& ?[R:$i>$o]: (Q @ R))", "Theorem", False),
            ("?[P:$i>$o]: (((^ [X:$i]: (X != X)) = P) & ?[Y:$i]: (P @ Y))",
             "CounterSatisfiable", False),
            ("?[P:$o>$o]: ((P = (^ [X:$o]: ~(P @ X))) & (P @ $true))",
             "CounterSatisfiable", True),
            ("![C:$i,R:$i>$o]: ?[P:$i>$o,Q:$i>$o]: "
             "((![X:$i]: ((R @ X) <=> ~(P @ X))) & ((P @ C) | (R @ C)) & (Q @ C))",
             "Theorem", False),
            ("?[P:$o>$o]: ((![X:$o]: ((P @ X) <=> ~(P @ (~X)))) & "
             "(P @ $true) & (P @ $false))", "CounterSatisfiable", True),
            ("![C:$i,R:$i>$o]: ((R @ C) <=> "
             "?[P:$i>$o]: ((?[Y:$i]: ((R @ Y) & ((^[Z:$i]: (Z = Y)) = P))) "
             "& (P @ C)))", "Theorem", False),
            ("?[P:$o>$o]: ((?[Y:$o]: ((P = (^[X:$o]: ~(P @ X))) & (P @ Y))) "
             "& (P @ $true))", "CounterSatisfiable", True),
        ]
        for formula, status, retains_array in cases:
            with self.subTest(formula=formula):
                (self.root / "defined.p").write_text(f"thf(goal,conjecture,({formula})).\n")
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=defined.smt2", "defined.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "defined.smt2").read_text()
                self.assertEqual("(Array " in dump, retains_array)

    def test_tptp_guarded_lambda_definitions(self):
        cases = [
            ("![C:$i,P:$i>$o]: ((P = (^ [X:$i]: (X = C))) => (P @ C))",
             "Theorem", False),
            ("![P:$i>$o,C:$i]: (((P = (^ [X:$i]: (X = C))) & (s @ C)) => ~(P @ C))",
             "CounterSatisfiable", False),
            ("![P:$o>$o]: ((P = (^ [X:$o]: X)) | (P @ $true))",
             "CounterSatisfiable", True),
        ]
        for formula, status, retains_array in cases:
            with self.subTest(formula=formula):
                (self.root / "guarded.p").write_text(
                    f"thf(s_type,type,s:$i>$o).\nthf(goal,conjecture,({formula})).\n"
                )
                result = self.run_z3("-tptp", "-T:5",
                                     "tptp.dump_smt2=guarded.smt2", "guarded.p")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f"% SZS status {status}\n", result.stdout)
                dump = (self.root / "guarded.smt2").read_text()
                self.assertEqual("(P (Array " in dump, retains_array)

    def test_api_trace_compatibility(self):
        (self.root / "trace.log").write_text('M "trace replayed"\n')
        for arguments in (("trace.log",), ("-log", "trace.log"),
                          ("warning=false", "trace.log")):
            with self.subTest(arguments=arguments):
                result = self.run_z3(*arguments)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("trace replayed", result.stdout)
                self.assertNotIn("Error", result.stderr)
                if arguments[0] != "trace.log":
                    self.assertNotIn("WARNING", result.stderr)


if __name__ == "__main__":
    unittest.main()
