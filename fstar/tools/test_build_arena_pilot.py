import argparse
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import build_arena_pilot as pilot


class ReachedVerifier(Exception):
    pass


class StagedSourceTests(unittest.TestCase):
    def test_exact_bytes_refresh_and_removed_sources(self):
        with tempfile.TemporaryDirectory() as output:
            directory = Path(output) / "fstar"
            source = directory / "theories" / "finite_set" / "Example.fst"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"module Example\r\n")
            source.with_suffix(".txt").write_text("not a proof source")
            destination = Path(output) / "staged"
            pilot.stage_sources(directory, destination)
            target = destination / source.relative_to(directory)
            self.assertEqual(source.read_bytes(), target.read_bytes())
            self.assertFalse(target.with_suffix(".txt").exists())
            source.write_bytes(b"module Example\nlet changed = true\n")
            pilot.stage_sources(directory, destination)
            self.assertEqual(source.read_bytes(), target.read_bytes())
            source.unlink()
            pilot.stage_sources(directory, destination)
            self.assertFalse(target.exists())


class IncrementalArenaTests(unittest.TestCase):
    def test_generated_outputs_are_replaced_only_when_bytes_change(self):
        with tempfile.TemporaryDirectory(dir=pilot.ROOT) as output:
            directory = Path(output)
            destination = directory / "published"
            destination.mkdir()
            names = [pilot.output_name(pilot.PB, suffix) for suffix in ("c", "h")]
            fixtures = {name: (pilot.DESTINATION / name).read_bytes() for name in names}
            for name in (*names, "Z3_Arena_Protocol.h", "Z3_Arena_Protocol.json"):
                (destination / name).write_bytes((pilot.DESTINATION / name).read_bytes())
            timestamp = 1_000_000_000_000_000_000
            for name in names:
                os.utime(destination / name, ns=(timestamp, timestamp))
            args = argparse.Namespace(
                fstar=directory / "fstar", smt=directory / "z3", build_dir=directory,
                check=False, finite_set_only=False, pb_only=True)

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.4.2" if command[0] == args.smt else "FStar"
                if "--codegen" in command:
                    generated = Path(command[command.index("--odir") + 1])
                    for name, raw in fixtures.items():
                        (generated / name).write_bytes(raw)
                return "Verified"

            with patch.object(pilot, "DESTINATION", destination):
                with patch.object(pilot, "run", side_effect=run):
                    pilot.build(args)
                    for name in names:
                        self.assertEqual((destination / name).stat().st_mtime_ns, timestamp)
                    fixtures[names[0]] += b"\n"
                    pilot.build(args)
            self.assertEqual((destination / names[0]).read_bytes(), fixtures[names[0]])
            self.assertNotEqual((destination / names[0]).stat().st_mtime_ns, timestamp)
            self.assertEqual((destination / names[1]).stat().st_mtime_ns, timestamp)

    def run_with_changed_digest(self, relative, array=False, datatype=False, finite_field=False, pb=False,
                                floating_point=False, basic=False, complex=False):
        target = pilot.ROOT / relative
        digest = pilot.digest
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False,
                finite_set_only=not (array or datatype or finite_field or pb or floating_point or basic or complex),
                array_only=array, datatype_only=datatype, finite_field_only=finite_field, pb_only=pb,
                floating_point_only=floating_point, basic_only=basic, complex_only=complex)
            with patch.object(pilot, "digest", side_effect=lambda path:
                              "0" * 64 if path == target else digest(path)):
                with patch.object(pilot, "run", side_effect=ReachedVerifier) as run:
                    try:
                        pilot.build(args)
                    except RuntimeError:
                        run.assert_not_called()
                        raise

    def test_changed_shared_protocol_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/glue/arena/Z3.Arena.Protocol.fsti")

    def test_complex_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/complex/Z3.Arena.Complex.Rewriter.fsti", complex=True)

    def test_complex_scope_allows_selected_mathematical_proof(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/theories/complex/Z3.Complex.fst", complex=True)

    def test_complex_scope_rejects_retained_arithmetic_checker(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_Arith_Rewriter.c", complex=True)

    def test_complex_scope_stages_complete_mathematical_closure(self):
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=False, complex_only=True, jobs=2)
            closure = {"glue/arena/complex/Z3.Arena.Complex.Rewriter.fsti",
                       "glue/arena/complex/Z3.Arena.Complex.Rewriter.fst",
                       "glue/arena/complex/Z3.Arena.Complex.RewriterTests.fst",
                       "theories/complex/Z3.Complex.fsti", "theories/complex/Z3.Complex.fst"}
            staged = Path(output) / "sources"

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.5.0" if command[0] == args.smt else "FStar"
                self.assertEqual(command[command.index("--jobs") + 1], "2")
                self.assertEqual(Path(command[command.index("--directory") + 1]), staged)
                self.assertTrue(closure.issubset({str(arg) for arg in command}))
                raise ReachedVerifier

            with patch.object(pilot, "stage_sources", return_value=staged) as stage:
                with patch.object(pilot.checker_scope, "verification_closure", return_value=closure):
                    with patch.object(pilot, "run", side_effect=run):
                        with self.assertRaises(ReachedVerifier):
                            pilot.build(args)
                stage.assert_called_once_with(pilot.ROOT / "fstar", staged)

    def test_changed_retained_generated_c_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("src/ast/arena/generated/Z3_Arena_Bv_Rewriter.c")

    def test_selected_source_can_be_regenerated(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/finite_set/Z3.Arena.FiniteSet.Rewriter.fsti")

    def test_selected_finite_set_semantics_can_be_regenerated(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest("fstar/theories/finite_set/Z3.FiniteSet.Semantics.fst")

    def test_array_scope_retains_finite_set_semantics(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/theories/finite_set/Z3.FiniteSet.Semantics.fst", array=True)

    def test_unverified_previous_producers_are_rejected(self):
        with patch.object(pilot.json, "loads", return_value={"verified": False}):
            with self.assertRaisesRegex(RuntimeError, "Cannot retain unverified producers"):
                self.run_with_changed_digest("unused")

    def test_array_scope_rejects_changed_finite_set_producer(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_FiniteSet_Rewriter.c", array=True)

    def test_array_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/array/Z3.Arena.Array.Rewriter.fsti", array=True)

    def test_array_scope_rejects_shared_protocol_change(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/glue/arena/Z3.Arena.Protocol.fsti", array=True)

    def test_array_scope_verifies_complete_closure_from_staged_sources(self):
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=False, array_only=True, jobs=3)
            closure = {"glue/arena/array/Z3.Arena.Array.Rewriter.fsti",
                       "glue/arena/array/Z3.Arena.Array.Rewriter.fst",
                       "glue/arena/array/Z3.Arena.Array.RewriterTests.fst"}
            staged = Path(output) / "sources"

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.4.2" if command[0] == args.smt else "FStar"
                self.assertEqual(command[command.index("--jobs") + 1], "3")
                self.assertEqual(Path(command[command.index("--directory") + 1]), staged)
                self.assertTrue(closure.issubset({str(arg) for arg in command}))
                raise ReachedVerifier

            with patch.object(pilot, "stage_sources", return_value=staged) as stage:
                with patch.object(pilot.checker_scope, "verification_closure", return_value=closure):
                    with patch.object(pilot, "run", side_effect=run):
                        with self.assertRaises(ReachedVerifier):
                            pilot.build(args)
                stage.assert_called_once_with(pilot.ROOT / "fstar", staged)

    def test_datatype_scope_rejects_changed_array_checker(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_Array_Rewriter.c", datatype=True)

    def test_datatype_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/datatype/Z3.Arena.Datatype.Rewriter.fsti", datatype=True)

    def test_datatype_scope_rejects_shared_protocol_change(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/glue/arena/Z3.Arena.Protocol.fsti", datatype=True)

    def test_finite_field_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/finite_field/Z3.Arena.FiniteField.Rewriter.fst", finite_field=True)

    def test_finite_field_scope_rejects_changed_datatype_checker(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_Datatype_Rewriter.c", finite_field=True)

    def test_finite_field_scope_rejects_shared_protocol_change(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "fstar/glue/arena/Z3.Arena.Protocol.fsti", finite_field=True)

    def test_pb_scope_rejects_changed_finite_field_checker(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_FiniteField_Rewriter.c", pb=True)

    def test_pb_scope_rejects_shared_protocol_change(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/glue/arena/Z3.Arena.Protocol.fsti", pb=True)

    def test_fp_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/fp/Z3.Arena.FloatingPoint.Rewriter.fsti", floating_point=True)

    def test_fp_scope_allows_arithmetic_extension(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/fp/Z3.Arena.FloatingPoint.Arithmetic.fsti", floating_point=True)

    def test_fp_scope_rejects_changed_pb_checker(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "src/ast/arena/generated/Z3_Arena_Pb_Rewriter.c", floating_point=True)

    def test_fp_scope_rejects_shared_protocol_change(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("fstar/glue/arena/Z3.Arena.Protocol.fsti", floating_point=True)

    def test_fp_scope_discovers_complete_implementation_closure(self):
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=False, floating_point_only=True)
            closure = {"glue/arena/fp/Z3.Arena.FloatingPoint.Rewriter.fsti",
                       "glue/arena/fp/Z3.Arena.FloatingPoint.Rewriter.fst",
                       "glue/arena/fp/Z3.Arena.FloatingPoint.RewriterTests.fst",
                       "glue/arena/fp/Z3.Arena.FloatingPoint.Arithmetic.fsti",
                       "glue/arena/fp/Z3.Arena.FloatingPoint.Arithmetic.fst",
                       "glue/arena/fp/Z3.Arena.FloatingPoint.ArithmeticTests.fst",
                       "theories/fp/Z3.FloatingPoint.Value.fsti",
                       "theories/fp/Z3.FloatingPoint.Value.fst"}

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.4.2" if command[0] == args.smt else "FStar"
                self.assertIn("--jobs", command)
                self.assertIn("--directory", command)
                self.assertTrue(closure.issubset({str(arg) for arg in command}))
                raise ReachedVerifier

            with patch.object(pilot, "stage_sources", return_value=Path(output)):
                with patch.object(pilot.checker_scope, "verification_closure", return_value=closure) as discover:
                    with patch.object(pilot, "run", side_effect=run):
                        with self.assertRaises(ReachedVerifier):
                            pilot.build(args)
                    roots = {str(arg) for arg in discover.call_args.args[0]}
                    self.assertIn("glue\\arena\\fp\\Z3.Arena.FloatingPoint.Rewriter.fst"
                                  if pilot.ROOT.drive else "glue/arena/fp/Z3.Arena.FloatingPoint.Rewriter.fst",
                                  roots)
                    self.assertIn("glue\\arena\\fp\\Z3.Arena.FloatingPoint.Arithmetic.fst"
                                  if pilot.ROOT.drive else "glue/arena/fp/Z3.Arena.FloatingPoint.Arithmetic.fst",
                                  roots)

    def test_pb_scope_starts_with_its_private_implementation(self):
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=False,
                array_only=False, datatype_only=False, finite_field_only=False, pb_only=True)

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.4.2" if command[0] == args.smt else "FStar"
                self.assertEqual(Path(command[-1]), pilot.PB)
                raise ReachedVerifier

            with patch.object(pilot, "run", side_effect=run):
                with self.assertRaises(ReachedVerifier):
                    pilot.build(args)

    def test_basic_scope_allows_selected_source(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/bool/Z3.Arena.Bool.Choice.fsti", basic=True)

    def test_basic_scope_rejects_changed_pb_dependency(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest(
                "fstar/glue/arena/pb/Z3.Arena.Pb.Rewriter.fst", basic=True)

    def test_basic_scope_discovers_complete_implementation_closure(self):
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=False, basic_only=True)
            closure = {"glue/arena/bool/Z3.Arena.Bool.Choice.fsti",
                       "glue/arena/bool/Z3.Arena.Bool.Choice.fst",
                       "glue/arena/bool/Z3.Arena.Bool.ChoiceTests.fst",
                       "glue/arena/pb/Z3.Arena.Pb.Rewriter.fst"}

            def run(command):
                if command[-1] == "--version":
                    return "Z3 version 5.4.2" if command[0] == args.smt else "FStar"
                self.assertIn("--jobs", command)
                self.assertIn("--directory", command)
                self.assertTrue(closure.issubset({str(arg) for arg in command}))
                raise ReachedVerifier

            with patch.object(pilot, "stage_sources", return_value=Path(output)):
                with patch.object(pilot.checker_scope, "verification_closure", return_value=closure):
                    with patch.object(pilot, "run", side_effect=run):
                        with self.assertRaises(ReachedVerifier):
                            pilot.build(args)


if __name__ == "__main__":
    unittest.main()
