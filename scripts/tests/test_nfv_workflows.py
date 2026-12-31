############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Regression tests for NFV budget admission.
############################################
from pathlib import Path
import re
import unittest


_WORKFLOWS = Path(__file__).resolve().parents[2] / ".github" / "workflows"
_BLOCKED = "needs.activation.outputs.daily_ai_credits_exceeded == 'true'"


def _read(name):
    return (_WORKFLOWS / name).read_text(encoding="utf-8")


def _job(workflow, name):
    body = workflow.split(f"\n  {name}:\n", 1)[1]
    return re.split(r"^  [A-Za-z0-9_-]+:\n", body, maxsplit=1, flags=re.MULTILINE)[0]


def _block_step(job):
    return job.split("      - name: Fail if the daily AI-credit guard blocked", 1)[1].split(
        "\n      - ", 1
    )[0]


class TestNFVBudgetAdmission(unittest.TestCase):
    def test_budget_block_fails_before_automatic_attempt_reservation(self):
        for suffix in ("md", "lock.yml"):
            with self.subTest(suffix=suffix):
                admission = _job(_read(f"nfv-pr-review.{suffix}"), "nfv_admission")
                blocked = _block_step(admission)
                self.assertIn(f"if: {_BLOCKED}\n", blocked)
                self.assertIn("NFV review was not performed:", blocked)
                self.assertIn('echo "::error::$message"', blocked)
                self.assertIn('>> "$GITHUB_STEP_SUMMARY"', blocked)
                self.assertRegex(blocked, r"(?m)^          exit 1$")
                self.assertNotIn("continue-on-error:", admission)
                self.assertLess(admission.index(blocked), admission.index("actions/checkout@"))
                self.assertLess(
                    admission.index(blocked), admission.index("nfv_workflow.admission")
                )

    def test_context_budget_gate_does_not_skip_eligible_reviews(self):
        for suffix in ("md", "lock.yml"):
            with self.subTest(suffix=suffix):
                workflow = _read(f"nfv-source-context.{suffix}")
                gate = _job(workflow, "nfv_budget_status")
                self.assertRegex(gate, r"    needs: (?:\[activation\]|activation)\n")
                self.assertIn("    if: vars.NFV_RELEASE_SHA != ''\n", gate)
                self.assertNotIn(_BLOCKED, gate.split("    steps:", 1)[0])
                self.assertIn("permissions: {}", gate)
                self.assertNotIn("continue-on-error:", gate)
                blocked = _block_step(gate)
                self.assertIn(f"if: {_BLOCKED}\n", blocked)
                self.assertIn("NFV review was not performed:", blocked)
                self.assertIn('echo "::error::$message"', blocked)
                self.assertRegex(blocked, r"(?m)^          exit 1$")

        agent = _job(_read("nfv-source-context.lock.yml"), "agent")
        needs = agent.split("    needs:\n", 1)[1].split("    if:", 1)[0]
        self.assertIn("      - nfv_budget_status\n", needs)
        self.assertIn("needs.activation.outputs.daily_ai_credits_exceeded != 'true'", agent)

    def test_context_failure_blocks_main_analysis_and_publication(self):
        workflow = _read("nfv-pr-review.lock.yml")
        agent = _job(workflow, "agent")
        needs = agent.split("    needs:\n", 1)[1].split("    if:", 1)[0]
        self.assertIn("      - repository_context\n", needs)
        self.assertIn("      - nfv_admission\n", needs)
        self.assertNotIn("always()", agent.split("    runs-on:", 1)[0])
        context = _job(workflow, "repository_context")
        self.assertIn("needs: nfv_admission", context)
        self.assertNotIn("continue-on-error:", context)
        self.assertIn(
            "uses: ./.github/workflows/nfv-source-context.lock.yml", context
        )

    def test_regeneration_preserves_the_no_oidc_permission_boundary(self):
        for name in ("nfv-pr-review", "nfv-source-context"):
            with self.subTest(workflow=name):
                workflow = _read(f"{name}.lock.yml")
                self.assertNotRegex(workflow, r"(?m)^\s+id-token:\s+write")
                self.assertNotIn("mint-otlp-oidc-token", workflow)

    def test_upgrade_preserves_organization_billing_and_named_secret_handoff(self):
        reviewer = _read("nfv-pr-review.md")
        context = _read("nfv-source-context.md")
        self.assertIn("\n  copilot-requests: write\n", reviewer)
        self.assertIn("\n  copilot-requests: write\n", context)
        caller = _job(reviewer, "repository_context")
        self.assertIn("\n      copilot-requests: write\n", caller)
        self.assertNotIn("secrets: inherit", caller)
        self.assertIn("COPILOT_GITHUB_TOKEN: ${{ secrets.COPILOT_GITHUB_TOKEN }}", caller)
        for name in ("nfv-pr-review", "nfv-source-context"):
            compiled = _read(f"{name}.lock.yml")
            agent = _job(compiled, "agent")
            self.assertIn("copilot-requests: write", agent)
            self.assertNotIn("pull-requests: write", agent)
            self.assertNotIn("issues: write", agent)


if __name__ == "__main__":
    unittest.main()
