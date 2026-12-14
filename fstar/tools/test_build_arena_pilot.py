import argparse
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import build_arena_pilot as pilot


class ReachedVerifier(Exception):
    pass


class IncrementalArenaTests(unittest.TestCase):
    def run_with_changed_digest(self, relative):
        target = pilot.ROOT / relative
        digest = pilot.digest
        with tempfile.TemporaryDirectory() as output:
            args = argparse.Namespace(
                fstar=Path(output) / "fstar", smt=Path(output) / "z3",
                build_dir=Path(output), check=False, finite_set_only=True)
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

    def test_changed_retained_generated_c_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Unselected producer dependency changed"):
            self.run_with_changed_digest("src/ast/arena/generated/Z3_Arena_Bv_Rewriter.c")

    def test_selected_source_can_be_regenerated(self):
        with self.assertRaises(ReachedVerifier):
            self.run_with_changed_digest(
                "fstar/glue/arena/finite_set/Z3.Arena.FiniteSet.Rewriter.fsti")

    def test_unverified_previous_producers_are_rejected(self):
        with patch.object(pilot.json, "loads", return_value={"verified": False}):
            with self.assertRaisesRegex(RuntimeError, "Cannot retain unverified producers"):
                self.run_with_changed_digest("unused")


if __name__ == "__main__":
    unittest.main()
