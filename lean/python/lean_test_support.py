"""Kernel checks for the proof_to_lean tests: one Lean run per certificate, batches, and a slow tier.

Most certificates of the tests check in a tenth of a second, while each run of
scripts/check_lean.sh costs about half a second to start Lean and to build the
project. So the tests

- check a certificate once, with its `#print axioms` report in the same run
  (`check`), instead of once in `proof_to_lean.check_and_write` and again for
  the report;
- build the Lean project once per test process and skip `lake build` after
  that (`Z3_LEAN_SKIP_BUILD`);
- check the documented inputs of a test in a few Lean files rather than one
  file each (`prefetch`): the batch's report of each certificate is kept under
  the certificate's exact text, and `check` of that text takes it instead of
  running Lean again. A batch Lean rejects is not kept, so the certificates of
  a failing batch are checked one at a time and fail as they would alone;
- check a certificate above `proof_to_lean._MODULE_CHARS` as `check_and_write`
  does, as a chain of modules with one Lean process each
  (`proof_to_lean.write_modules`, `scripts/check_lean.sh --chain`), and
  require of every text `check` reconstructs, whatever its size, that it can
  be split that way;
- skip the stress tests, whose inputs exercise the reconstruction's limits of
  size and memory rather than a feature, unless `Z3_LEAN_SLOW_TESTS=1`.

Concatenated certificates check as they do alone: every certificate is its own
`namespace ... end` block, which scopes its names and options, and outside the
blocks a file has only its imports and comments (the reconstruction emits no
instance, attribute, notation, or other global command). A text above
`proof_to_lean._SERIAL_ELABORATION_CHARS`, which turns on serial elaboration
for its whole file, is never batched.
"""

import hashlib
import os
import signal
import subprocess
import tempfile
import unittest
from pathlib import Path

import proof_to_lean

SLOW_TESTS = os.environ.get("Z3_LEAN_SLOW_TESTS") == "1"
_BATCH_CHARS = 2000000
_built = False
_checked = {}  # sha256 of a checked file's text -> its report


def slow(reason):
    """Skip a stress test unless Z3_LEAN_SLOW_TESTS=1."""
    return unittest.skipUnless(SLOW_TESTS, "slow Lean test, run with Z3_LEAN_SLOW_TESTS=1: " + reason)


def namespace(source):
    return "Z3Proofs.NativeCertificate.p" + hashlib.sha256(source.encode()).hexdigest()


def run_check_lean(path, timeout=None):
    """Run scripts/check_lean.sh on one file, or on the files of one chain of modules in their order
    (`proof_to_lean.write_modules`); only the first run of the process builds the Lean project.
    The compiled modules of a chain are kept, while it is checked, in the directory of its files
    (a temporary directory of the test), so a run that is killed leaves nothing anywhere else.

    With a timeout (seconds), the script and every process it started (Lean, lake) run in a
    session of their own, which is killed as a whole when the time is up; the run then fails
    with an error line that says so."""
    global _built
    environment = dict(os.environ)
    if _built:
        environment["Z3_LEAN_SKIP_BUILD"] = "1"
    paths = [path] if isinstance(path, (str, Path)) else list(path)
    if len(paths) > 1:
        environment["Z3_LEAN_CHAIN_DIR"] = str(Path(paths[0]).resolve().parent)
    command = proof_to_lean.check_command(paths)
    if timeout is None:
        result = subprocess.run(command, text=True, capture_output=True, env=environment)
    else:
        process = subprocess.Popen(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   env=environment, start_new_session=True)
        try:
            stdout, stderr = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            stdout, stderr = process.communicate()
            stderr += "\nerror: Lean did not finish within %s s; its processes were killed\n" % timeout
        finally:
            try:
                os.killpg(process.pid, signal.SIGKILL)  # anything the script left behind
            except OSError:
                pass
        result = subprocess.CompletedProcess(command, process.returncode, stdout, stderr)
    if "Lean checks passed." in result.stdout:
        _built = True
    return result


def _with_axioms(source, text, theorems):
    ns = namespace(source)
    return text + "".join("\n#print axioms %s.%s\n" % (ns, theorem) for theorem in theorems)


def _key(checked):
    return hashlib.sha256(checked.encode()).hexdigest()


def check(test, source, certificate=None, text=None, theorems=("unsat",), timeout=None):
    """Reconstruct the certificate (unless its text is given), kernel-check it once, and return
    (text, report): the Lean text and the `#print axioms` output of the theorems, on one line.
    With a timeout (seconds), a check that has not finished by then fails (`run_check_lean`)."""
    if text is None:
        text = proof_to_lean.reconstruct(source, certificate)
        # Whatever its size, a reconstructed text is laid out so that `proof_to_lean.modules` can
        # split it: a top-level command the splitter does not know would otherwise be rejected
        # only in certificates above the limit, which the fast tier does not have.
        proof_to_lean.modules(text, 0, proof_to_lean._MODULE_SIZE)
    checked = _with_axioms(source, text, theorems)
    report = _checked.pop(_key(checked), None)
    if report is not None:
        return text, report
    with tempfile.TemporaryDirectory() as directory:
        # One file, or the chain of modules of a text above proof_to_lean._MODULE_CHARS.
        result = run_check_lean(proof_to_lean.write_modules(checked, Path(directory) / "checked.lean"), timeout)
    if result.returncode != 0:
        output = result.stdout + result.stderr
        errors = [line for line in output.splitlines() if "error" in line]
        raise test.failureException("Lean rejected the certificate:\n%s\n...\n%s"
                                    % ("\n".join(errors[:5]), output[-3000:]))
    return text, " ".join(result.stdout.split())


def _report_of(report, source, theorems):
    """The part of a batch's report about the theorems of one certificate."""
    ns = namespace(source)
    parts = []
    for theorem in theorems:
        start = report.find("'%s.%s'" % (ns, theorem))
        if start < 0:
            return None
        ends = [position for position in (report.find(" 'Z3Proofs.NativeCertificate.", start + 1),
                                          report.find(" Lean checks passed.", start)) if position >= 0]
        parts.append(report[start:min(ends or [len(report)])])
    return " ".join(parts)


def prefetch(certificates, theorems=("unsat",)):
    """Kernel-check (source, certificate) pairs in batches, so that `check` of each takes the batch's
    report. Certificates that fail to reconstruct, and batches Lean rejects, are left to `check`."""
    items, seen = [], set()
    for source, certificate in certificates:
        try:
            text = proof_to_lean.reconstruct(source, certificate)
        except Exception:  # noqa: BLE001 -- `check` reports it at the input
            continue
        checked = _with_axioms(source, text, theorems)
        if len(text) > proof_to_lean._SERIAL_ELABORATION_CHARS or _key(checked) in seen:
            continue
        seen.add(_key(checked))
        items.append((source, checked))
    # First fit: a group holds each namespace once (the same input on two cores) and at most
    # _BATCH_CHARS of text.
    groups = []  # [items, namespaces, size]
    for source, checked in items:
        ns = namespace(source)
        for group in groups:
            if ns not in group[1] and group[2] + len(checked) <= _BATCH_CHARS:
                break
        else:
            group = [[], set(), 0]
            groups.append(group)
        group[0].append((source, checked))
        group[1].add(ns)
        group[2] += len(checked)
    for group, _, _ in groups:
        imports, bodies = [], []
        for _, checked in group:
            lines = checked.split("\n")
            imports += [line for line in lines if line.startswith("import ") and line not in imports]
            bodies.append("\n".join(line for line in lines if not line.startswith("import ")))
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "batch.lean"
            output.write_text("\n".join(imports) + "\n" + "\n\n".join(bodies))
            result = run_check_lean(output)
        if result.returncode != 0:
            continue
        report = " ".join(result.stdout.split())
        for source, checked in group:
            part = _report_of(report, source, theorems)
            if part is not None:
                _checked[_key(checked)] = part
