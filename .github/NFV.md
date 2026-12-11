# NFV PR reviewer operations

Z3's reviewer and reusable source-context workflow are installed from
[NFV v0.1.10](https://github.com/microsoft/neuro-formal-verification/releases/tag/v0.1.10),
commit `385dc03400aa8f5ad37f6b4d9ad5c03685432c5c`, using gh-aw **v1.4.5**.
Both workflow package pins and the runtime repository variable
`NFV_RELEASE_SHA` must match this commit before reviews are enabled.
Merging workflow files does **not** update that variable.

NFV is advisory, not a required merge check. Findings concern translated models
under stated assumptions, not confirmed source bugs or source-correctness proofs.
Inference is billable. Preserve the approved model, billing mode, secrets and
credit/repair/time budgets when upgrading; do not reset them to release defaults.
Z3's workflow sources retain `copilot-requests: write` in all three billing
scopes. This update does not switch the inference model or backend.
`NFV_BACKEND` selects `dafny` (default when unset) or `lean`.

The v0.1.10 runtime keeps the report headline and compact
property/outcome/description table visible while collapsing the full supporting
report. Its shorter admission comment still records the duplicate-prevention
reservation and operational details. The workflow also passes through
`NFV_REVIEW_MODE` (`auto` when unset) for the release's patch-aware extraction.
It allows one tool-free presentation correction after invalid JSON or a rejected
source mapping, within the original timeout, without changing witnesses,
source snapshots or proof evidence.
If the normal safe-output publisher definitively skips a completed report after
the PR closes or merges, a separate recovery job publishes the saved report
verbatim. Recovery requires successful analysis, detection and safe outputs,
validates the immutable event identity and exact report body, and checks for
an existing bot report to avoid duplicates. It does not rerun inference.
No model, backend, billing, secret or budget setting is changed by this upgrade.

## Disable new reviews

A maintainer with Actions write access can disable only the entry-point reviewer:

```text
gh workflow disable nfv-pr-review.lock.yml --repo Z3Prover/z3
gh api repos/Z3Prover/z3/actions/workflows/nfv-pr-review.lock.yml --jq .state
```

Require the read-back to be `disabled_manually`. In the web UI, open
**Actions > NFV PR reviewer > ... > Disable workflow**.
Leave unrelated workflows/CI enabled. The context workflow is reusable and has
no independent PR trigger; do not disable it as a substitute for the reviewer.

Disabling does not cancel existing runs. Before upgrading the runtime pin, wait
for queued/in-progress reviews to finish. Inspect them with:

```text
gh run list --repo Z3Prover/z3 --workflow nfv-pr-review.lock.yml --status queued
gh run list --repo Z3Prover/z3 --workflow nfv-pr-review.lock.yml --status in_progress
gh run list --repo Z3Prover/z3 --workflow nfv-pr-review.lock.yml --status waiting
gh run list --repo Z3Prover/z3 --workflow nfv-pr-review.lock.yml --status requested
gh run list --repo Z3Prover/z3 --workflow nfv-pr-review.lock.yml --status pending
```

If an immediate stop is necessary, cancel each explicitly identified run with
`gh run cancel RUN_ID --repo Z3Prover/z3`. Cancellation can leave incomplete
evidence and an already-reserved automatic attempt; it does not undo billing.

## Activate v0.1.10 after the upgrade merges

Keep the reviewer disabled through the upgrade merge. Keep the upgrade PR draft
until disablement is confirmed; marking it ready could otherwise trigger the
old runtime. Do not run NFV on its own upgrade PR.

After merge, inspect both installed sources on **master**, not the PR branch.
These read-only commands print the package pin and source SHA from each file:

```powershell
foreach ($file in @("nfv-pr-review.md", "nfv-source-context.md")) {
    $record = gh api "repos/Z3Prover/z3/contents/.github/workflows/${file}?ref=master" | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0 -or $record.encoding -ne "base64") {
        throw "Cannot read merged NFV workflow; leave the reviewer disabled."
    }
    $source = [Text.Encoding]::UTF8.GetString([Convert]::FromBase64String($record.content))
    $pin = "385dc03400aa8f5ad37f6b4d9ad5c03685432c5c"
    if ($source -notmatch "(?m)^source: microsoft/neuro-formal-verification/workflow@$pin\r?$" -or
        $source -notmatch "(?m)^source-sha: `"$pin`"\r?$") {
        throw "Merged NFV package pin mismatch; leave the reviewer disabled."
    }
    Write-Output "${file}: $pin"
}
```

Require both files to match, the paired generated locks to be merged, and no
unfinished reviews before changing the runtime. Then run:

```text
gh variable set NFV_RELEASE_SHA --repo Z3Prover/z3 --body 385dc03400aa8f5ad37f6b4d9ad5c03685432c5c
gh variable get NFV_RELEASE_SHA --repo Z3Prover/z3
```

Require the read-back to be exactly
`385dc03400aa8f5ad37f6b4d9ad5c03685432c5c`. If either command fails, the value
differs, or repository/organization variables cannot be inspected, stop and
leave the reviewer disabled. Check that `NFV_MODEL` remains the approved model
and preserve any applicable inherited variables and billing policy.

Only after those checks:

```text
gh workflow enable nfv-pr-review.lock.yml --repo Z3Prover/z3
gh api repos/Z3Prover/z3/actions/workflows/nfv-pr-review.lock.yml --jq .state
```

Require `active`. In the web UI, **Enable workflow** is the equivalent final
step, after updating/validating the release variable in
**Settings > Secrets and variables > Actions > Variables**.
For a later pause/resume without an upgrade, use the disable/enable commands
above, first verifying the existing runtime still matches both installed pins.
Do not remove secrets or change budgets merely to pause reviews.

Enabling does not replay missed events. Same-repository supported-source PRs
get one automatic attempt when opened non-draft or marked ready; fork PRs and
drafts are skipped. Pushes and repeated readiness events do not retry a consumed
attempt. A maintainer-approved explicit rerun can retry the original snapshot
and can incur charges. A main daily-credit block fails before reservation;
a later source-context block retains the reservation.
Approve any billable pilot separately, and check the completed report/comment
and `nfv-evidence`, not only the Actions conclusion.

## Daily-budget bypass is not reviewer disablement

Setting `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS` to `-1` disables the daily-credit
scan, including in the previous gh-aw v1.2.2 integration. This is a simple
workaround for daily-accounting blocks, not a correction to accounting or a way
to stop inference. It removes that daily spending guard and can affect other AW
workflows using the same repository default. Per-run and provider limits remain
separate. The v0.1.5 upgrade leaves budget variables unchanged and fixes
reusable-call accounting while retaining a positive daily limit.

Only if a maintainer explicitly approves bypassing the daily guard, first record
the current value and whether it is repository-owned or inherited, then run:

```text
gh variable set GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS --repo Z3Prover/z3 --body=-1
gh variable get GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS --repo Z3Prover/z3
```

Require `-1` on read-back. To restore the guard, restore the previously recorded
positive value, or remove this repository override if it was newly introduced
over an inherited/default value; verify the effective positive limit afterward.
Do not set `GH_AW_DEFAULT_MAX_AI_CREDITS` to `-1` as a substitute: it controls
the separate per-run allowance. None of these commands enables a disabled
reviewer, retries a PR, or makes inference free.

## Regenerate the paired workflows

Use the release-required gh-aw v1.4.5, not a newer arbitrary compiler. Compile
only these two workflows, then run the selected release's checked no-OIDC
hardener:

```text
gh aw compile nfv-source-context nfv-pr-review --approve
python PATH_TO_TRUSTED_V0110_INSTALL_PY --harden-locks
python -m unittest scripts.tests.test_nfv_workflows
```

`PATH_TO_TRUSTED_V0110_INSTALL_PY` means `workflow/install.py` downloaded from
the exact NFV commit above into a trusted tool directory, not a script from
the PR being inspected. Do not run its initial-install or activation mode for
this upgrade. Hardening removes unused generated OIDC grants; do not hand-edit
locks or grant the reusable caller `id-token: write`.
Keep both authored workflows, compiled locks, package record and added action
pins together, preserving unrelated shared AW files and existing pins.

See the pinned release's [onboarding](https://github.com/microsoft/neuro-formal-verification/blob/385dc03400aa8f5ad37f6b4d9ad5c03685432c5c/workflow/ONBOARDING.md)
and [configuration reference](https://github.com/microsoft/neuro-formal-verification/blob/385dc03400aa8f5ad37f6b4d9ad5c03685432c5c/workflow/REFERENCE.md).
