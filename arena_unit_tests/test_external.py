"""Adapter regressions; set ARENA_EXTERNAL_OUTPUT to replay a real campaign."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import external
import run


def sample():
    return dict(version=1, source=1, actual=0, root=10,
                nodes=[dict(id=0, op="atom", sort="bv8", args=[], params=[], text="x"),
                       dict(id=1, op="bvnot", sort="bv8", args=[0], params=[])],
                proofs=[dict(id=10, rule="rewrite", a=1, b=0, parents=[])])


class ExternalAdapters(unittest.TestCase):
    def test_bv_terms_and_bound_root(self):
        graph = external.Graph(sample())
        log, before, after = graph.sea()
        commands = [json.loads(line) for line in log.splitlines()]
        self.assertEqual(commands[0], dict(t="arena-elab", version=1))
        claim = commands[-1]
        self.assertNotEqual(claim["in"], claim["out"])
        self.assertTrue(before.endswith(f'assert {claim["in"][0]}\n'))
        self.assertTrue(after.endswith(f'assert {claim["out"][0]}\n'))
        self.assertIn("(declare-const n0 (_ BitVec 8))", graph.smt())
        self.assertIn("(bvnot n0)", graph.smt())

    def test_wrong_root_and_structural_controls(self):
        graph = sample()
        graph["source"] = 0
        with self.assertRaisesRegex(ValueError, "wrong advertised"):
            external.Graph(graph)
        for rule, parents in (("refl", []), ("trans", []), ("symm", [10])):
            graph = sample()
            graph["proofs"][0].update(rule=rule, parents=parents)
            with self.subTest(rule=rule), self.assertRaises((ValueError, KeyError)):
                external.Graph(graph)

    def test_disconnected_transitivity_and_missing_congruence(self):
        data = sample()
        data["nodes"].append(dict(id=2, op="atom", sort="bv8", args=[], params=[], text="y"))
        data["proofs"] += [dict(id=11, rule="rewrite", a=2, b=0, parents=[]),
                           dict(id=12, rule="trans", a=1, b=0, parents=[10, 11])]
        data["root"] = 12
        with self.assertRaisesRegex(ValueError, "disconnected transitivity"):
            external.Graph(data)
        data = sample()
        data["nodes"].append(dict(id=2, op="bvnot", sort="bv8", args=[1], params=[]))
        data.update(source=2, actual=1)
        data["proofs"][0].update(rule="monotonicity", a=2, b=1)
        with self.assertRaisesRegex(ValueError, "missing congruence premise"):
            external.Graph(data)

    def test_foreign_sorts_and_unknown_operators_are_not_abstracted(self):
        for field, value in (("sort", "unsupported"), ("op", "bvudiv_i")):
            data = sample()
            data["nodes"][1][field] = value
            with self.subTest(field=field), self.assertRaises(external.Unsupported):
                external.Graph(data)

    def test_parameterized_definitional_transport(self):
        data = sample()
        data["nodes"][1].update(op="rotate_left", params=[3])
        graph = external.Graph(data)
        result = graph.nodes[graph.root["a"]]
        self.assertEqual(result["op"], "concat")
        self.assertEqual([graph.nodes[i]["params"] for i in result["args"]], [[4, 0], [7, 5]])
        self.assertIn("((_ extract 4 0) n0)", graph.smt())
        data["nodes"][1].update(op="rotate_right", params=[0xffffffff])
        result = external.Graph(data)
        root = result.nodes[result.root["a"]]
        self.assertEqual([result.nodes[i]["sort"] for i in root["args"]], ["bv7", "bv1"])

    def test_nary_distinct_and_ambiguous_xnor(self):
        data = sample()
        data["nodes"] = [dict(id=i, op="atom", sort="bool", args=[], params=[], text=str(i)) for i in range(3)]
        data["nodes"].append(dict(id=3, op="distinct", sort="bool", args=[0, 1, 2], params=[]))
        data.update(source=3, actual=0)
        data["proofs"][0].update(a=3, b=0)
        graph = external.Graph(data)
        node = graph.nodes[graph.root["a"]]
        self.assertEqual(node["op"], "and")
        self.assertEqual(len(node["args"]), 3)
        for node in data["nodes"]:
            node["sort"] = "bv8"
        data["nodes"][-1]["op"] = "bvxnor"
        with self.assertRaisesRegex(external.Unsupported, "divergent legacy/arena semantics"):
            external.Graph(data)

    def test_indexed_operator_metadata_is_not_dropped(self):
        for op, params, message in (("zero_extend", [1], "extension width"),
                                    ("extract", [3, 0], "extract bounds/width")):
            data = sample()
            data["nodes"][1].update(op=op, params=params)
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, message):
                external.Graph(data)

    def test_no_holes_or_unchecked_rare_axioms(self):
        for rule in ("hole", "undefined"):
            with self.subTest(rule=rule), self.assertRaisesRegex(external.Unsupported, "hole"):
                external.repair_rare([["step", "s", ["cl"], ":rule", rule]])
        command = ["step", "s", ["cl", ["=", ["=", "x", "x"], "true"]],
                   ":rule", "rare_rewrite", ":args", ['"eq-refl"', "x"]]
        external.repair_rare([command])
        self.assertEqual(command[-1], "eq_simplify")
        self.assertNotIn(":args", command)
        with self.assertRaisesRegex(external.Unsupported, "no checked Alethe replacement"):
            external.repair_rare([["step", "s", ["cl"], ":rule", "rare_rewrite",
                                   ":args", ['"untrusted-new-axiom"']]])

    def test_proof_names_are_scoped_without_changing_input_symbols(self):
        commands = external.parse("(assume a0 (! (not n2) :named @p_1)) "
                                  "(step t0 (cl @p_1) :rule resolution :premises (a0))")
        renamed = external.prefix_proof(commands, "leaf_")
        text = external.sexpr(renamed)
        self.assertIn("leaf_a0", text)
        self.assertIn("leaf_@p_1", text)
        self.assertIn("leaf_t0", text)
        self.assertIn("not n2", text)

    def test_cvc5_bitblast_rule_names_use_checked_carcara_rules(self):
        commands = [["step", "s", ["cl"], ":rule", "bv_bitblast_step_" + suffix]
                    for suffix in ("var", "bvxor", "bvmul", "bvequal")]
        external.repair_rare(commands)
        self.assertEqual([c[-1] for c in commands],
                         ["bitblast_var", "bitblast_xor", "bitblast_mult", "bitblast_equal"])

    def test_definitions_are_checked_not_assumed(self):
        commands = external.parse("(assume a0 (! (= n1 #b00000000) :named @p_1)) "
                                  "(assume a1 (not (= n2 n0)))")
        self.assertEqual(external.leaf_assumption(commands), "a1")
        self.assertEqual(commands[0][0], "step")
        self.assertEqual(commands[0][-1], "refl")
        self.assertEqual(commands[1][0], "assume")

    def test_nested_assumptions_remain_local_hypotheses(self):
        commands = external.parse("(assume a0 (not (= n0 n1))) (anchor :step nested) "
                                  "(assume local (= n0 n2)) "
                                  "(step nested (cl (not (= n0 n2)) true) :rule subproof :discharge (local))")
        self.assertEqual(external.leaf_assumption(commands), "a0")
        self.assertEqual(commands[2], ["assume", "local", ["=", "n0", "n2"]])

    def test_definition_aliases_precede_the_leaf_subproof(self):
        data = sample()
        data["nodes"][1].update(op="bvadd", args=[0])
        proof = ("unsat\n((assume a0 (! (= n1 n0) :named @p_1)) "
                 "(assume a1 (not @p_1)) "
                 "(step t0 (cl) :rule resolution :premises (a0 a1)))")
        with tempfile.TemporaryDirectory() as temporary, patch.object(external, "invoke",
                return_value=dict(returncode=0, stdout=proof)):
            directory = Path(temporary)
            external.carcara_proof(external.Graph(data), directory, Path("cvc5"), 1)
            text = (directory / "proof.alethe").read_text()
        self.assertLess(text.index("(step leaf0_a0"), text.index("(anchor"))
        self.assertLess(text.index("(anchor"), text.index("(assume leaf0_a1"))

    def test_strict_verdicts(self):
        for checker, marker in (("carcara", "valid"), ("sea", "verdict: checked")):
            self.assertEqual(external.verdict(dict(returncode=0, stdout=marker + "\n"), checker), "SUCCESS")
            for code, output in ((1, marker), (0, "invalid"), (0, "verdict: partial"),
                                 (0, "verdict: unbound"), (0, "checked 17 steps")):
                with self.subTest(checker=checker, output=output):
                    self.assertEqual(external.verdict(dict(returncode=code, stdout=output), checker), "FAILURE")
            self.assertEqual(external.verdict(dict(timeout=True), checker), "TIMEOUT")

    def test_timeout_and_checker_diagnostic_are_saved(self):
        with tempfile.TemporaryDirectory() as temporary:
            log = Path(temporary) / "checker.log"
            with patch.object(external.subprocess, "Popen") as popen, patch.object(external.os, "killpg", create=True):
                process = popen.return_value.__enter__.return_value
                process.communicate.side_effect = [subprocess.TimeoutExpired("checker", 1), ("partial log", None)]
                receipt = external.invoke(["checker"], 1, log)
            self.assertEqual(log.read_text(), "partial log")
            self.assertTrue(receipt["timeout"])
            self.assertGreaterEqual(receipt["ms"], 0)

    def test_changed_certificate_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            (output / "extracted.json").write_text("{}")
            directory = output / "external" / "r0001" / "sea"
            directory.mkdir(parents=True)
            proof = directory / "proof.jsonl"
            proof.write_text("original")
            data = dict(extracted_sha256=run.sha256(output / "extracted.json"), tools={}, cases=[
                dict(id="r0001", carcara={}, sea=dict(files_sha256={"proof.jsonl": run.sha256(proof)}))])
            external.validate_results(data, output)
            proof.write_text("mutated")
            with self.assertRaisesRegex(ValueError, "External proof artifact changed"):
                external.validate_results(data, output)

    def test_extended_matrix_keeps_rule_identity(self):
        original = "| rule | ✓ | ✓ | — | ✓ | ACCEPT 0; 1.0 |"
        extended = original + " SUCCESS | 1.0 | FAILURE | 2.0 |"
        self.assertEqual(run.matrix_rows(original), run.matrix_rows(extended))
        self.assertEqual(run.matrix_rows(original),
                         run.matrix_rows(extended + " SUCCESS | 3.0 |"))

    def test_external_refresh_preserves_in_repository_lean_columns(self):
        original = ("# Report\n| Rule | Legacy | Arena | Certified | Certified unit test | Pulse replay |"
                    " Carcara | Carcara ms | sea-arena-lean | sea-arena-lean ms | Z3 Lean | Z3 Lean ms |\n"
                    "|---|---|---|---|---|---:|---|---:|---|---:|---|---:|\n"
                    "| native rule | ✓ | ✓ | — | ✓ | ACCEPT 0; 1.234 | FAILURE | 9.000 |"
                    " FAILURE | 8.000 | SUCCESS | 4.500 |\n## Integration\nExisting evidence.\n")
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            report = output / "report.md"
            report.write_text(original, encoding="utf-8")
            snapshots = output / "snapshots"
            snapshots.mkdir()
            (output / "extracted.json").write_text("{}")
            data = dict(timestamp="test", matrix_sha256=external.identity(run.matrix_rows(original)),
                        sources_sha256={}, extracted_sha256=run.sha256(output / "extracted.json"),
                        timeout_seconds=1, tools={}, cases=[dict(row=1, id="r0001",
                        carcara=dict(outcome="SUCCESS", ms=2), sea=dict(outcome="FAILURE", ms=3))])
            (output / "external_results.json").write_text(json.dumps(data))
            with patch.object(run, "REPORT", report), patch.object(run, "HERE", snapshots), \
                 patch.object(run, "refresh_dashboard"):
                external.report(SimpleNamespace(output=output))
            text = report.read_text(encoding="utf-8")
            self.assertIn("| SUCCESS | 2.000 | FAILURE | 3.000 | SUCCESS | 4.500 |", text)
            self.assertIn("| Z3 Lean | Z3 Lean ms |", text)

    def test_report_columns_and_idempotence(self):
        original = ("# Report\n| Rule | Legacy | Arena | Certified | Certified unit test | Pulse replay (pending; ms) |\n"
                    "|---|---|---|---|---|---:|\n"
                    "| native rule | ✓ | ✓ | — | ✓ | ACCEPT 0; 1.234 |\n"
                    "## Integration\nExisting integration evidence.\n")
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            report = output / "report.md"
            report.write_text(original, encoding="utf-8")
            (output / "snapshots").mkdir()
            (output / "extracted.json").write_text("{}")
            data = dict(timestamp="test", matrix_sha256=external.identity(run.matrix_rows(original)),
                        sources_sha256={}, extracted_sha256=run.sha256(output / "extracted.json"),
                        timeout_seconds=1, tools={}, cases=[dict(row=1, id="r0001",
                        carcara=dict(outcome="SUCCESS", ms=2), sea=dict(outcome="FAILURE", ms=3))])
            (output / "external_results.json").write_text(json.dumps(data))
            with patch.object(run, "REPORT", report), patch.object(run, "HERE", output / "snapshots"), \
                 patch.object(run, "refresh_dashboard") as refresh:
                external.report(SimpleNamespace(output=output))
                first = report.read_text(encoding="utf-8")
                external.report(SimpleNamespace(output=output))
                self.assertEqual(refresh.call_count, 2)
                self.assertEqual(json.loads((output / "snapshots" / "external_results.json").read_text()), data)
            self.assertEqual(first, report.read_text(encoding="utf-8"))
            self.assertFalse(any(line.endswith(" ") for line in first.splitlines()))
            self.assertEqual(run.matrix_rows(first), run.matrix_rows(original))
            self.assertIn("ACCEPT 0; 1.234 | SUCCESS | 2.000 | FAILURE | 3.000 |", first)
            for line in first.splitlines():
                if line.startswith("|") and "Checker" not in line and "carcara |" not in line and "sea |" not in line:
                    # The first table has ten columns; the summary has seven.
                    self.assertIn(len(line.strip("|").split("|")), (7, 10))


@unittest.skipUnless(os.environ.get("ARENA_EXTERNAL_OUTPUT"), "Set ARENA_EXTERNAL_OUTPUT to replay real checker artifacts")
class ExternalCampaign(unittest.TestCase):
    def test_saved_campaign_and_replay(self):
        output = Path(os.environ["ARENA_EXTERNAL_OUTPUT"]).resolve()
        data = json.loads((output / "external_results.json").read_text(encoding="utf-8"))
        run.validate_sources(data)
        external.validate_results(data, output)
        for row in data["cases"]:
            for checker in external.CHECKERS:
                item = row[checker]
                if "command" not in item:
                    continue
                with self.subTest(row=row["id"], checker=checker):
                    with tempfile.TemporaryDirectory() as temporary:
                        receipt = external.invoke(item["command"], data["timeout_seconds"],
                                                  Path(temporary) / "replay.log")
                    outcome = external.verdict(receipt, checker)
                    if item["outcome"] == "TIMEOUT":
                        self.assertIn(outcome, ("TIMEOUT", "SUCCESS"))
                    else:
                        self.assertEqual(outcome, item["outcome"])

    def test_real_checkers_reject_corrupted_native_certificates(self):
        output = Path(os.environ["ARENA_EXTERNAL_OUTPUT"]).resolve()
        data = json.loads((output / "external_results.json").read_text(encoding="utf-8"))
        for checker in external.CHECKERS:
            positive = next(r for r in data["cases"] if 287 <= r["row"] <= 548 and r[checker]["outcome"] == "SUCCESS")
            command = list(positive[checker]["command"])
            proof_index = 2 if checker == "carcara" else len(command) - 1
            original = Path(command[proof_index]).read_text(encoding="ascii")
            if checker == "carcara":
                lines = original.splitlines()
                lines[-1] = "(step final (cl) :rule resolution :premises (root_negation))"
                changed = "\n".join(lines) + "\n"
            else:
                steps = [json.loads(line) for line in original.splitlines()]
                steps[-1]["by"] = [-1]  # The advertised roots are not reflexively equal.
                changed = "\n".join(json.dumps(s) for s in steps) + "\n"
            with self.subTest(checker=checker), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary) / "corrupt.proof"
                path.write_text(changed, encoding="ascii")
                command[proof_index] = str(path)
                receipt = external.invoke(command, data["timeout_seconds"], Path(temporary) / "checker.log")
                self.assertEqual(external.verdict(receipt, checker), "FAILURE")


if __name__ == "__main__":
    unittest.main()
