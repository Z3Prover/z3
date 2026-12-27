#!/usr/bin/env python3
"""Copy arena1 sources into src/ast/arena2 under arena2 names (ARENA2_PLAN.md 6.1).

The script computes the include closure of the given roots inside src/ast/arena,
renames files, include paths and the namespace, and writes the targets. Files that
are already ported by hand (the table, rewrite core, bridge and proof helpers) map
to their arena2 counterparts and are not copied. Certified adapters belong to port
step E: their includes are reported, not followed.

Hand edits are expected after a port, so an existing target is only overwritten
with --force. The manifest (src/ast/arena2/PORT_MANIFEST.json) records each copied
source's SHA-256, so a later re-sync can tell which arena1 files changed since.
"""
import argparse
import hashlib
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "ast" / "arena"
DST = ROOT / "src" / "ast" / "arena2"
MANIFEST = DST / "PORT_MANIFEST.json"

# Already ported by hand: arena1 header -> arena2 header.
HAND_PORTED = {
    "arena_table.h": "arena2_table.h",
    "rewrite_arena.h": "rewrite_arena2.h",
    "rewrite_arena_bridge.h": "rewrite_arena2.h",
    "rewrite_arena_proof.h": "arena2_proof.h",
}
SPECIAL = {
    "rewrite_builder": "arena2_builder",
    "rewrite_session": "arena2_session",
    "proof_trace": "arena2_proof_trace",
    "solve_eqs_arena": "arena2_solve_eqs",
}
# Files outside src/ast/arena (simplifiers, tactics, tests), ported with --files.
# Their includes of each other are renamed too.
EXTERNAL = {
    "ast/simplifiers/solve_eqs_arena.h": "ast/simplifiers/solve_eqs_arena2.h",
    "ast/simplifiers/solve_eqs_arena.cpp": "ast/simplifiers/solve_eqs_arena2.cpp",
    "ast/simplifiers/elim_unconstrained_arena.h": "ast/simplifiers/elim_unconstrained_arena2.h",
    "ast/simplifiers/elim_unconstrained_arena.cpp": "ast/simplifiers/elim_unconstrained_arena2.cpp",
    "ast/simplifiers/propagate_values_arena.h": "ast/simplifiers/propagate_values_arena2.h",
    "ast/simplifiers/propagate_values_arena.cpp": "ast/simplifiers/propagate_values_arena2.cpp",
    "ast/simplifiers/solve_context_eqs_arena.h": "ast/simplifiers/solve_context_eqs_arena2.h",
    "ast/simplifiers/solve_context_eqs_arena.cpp": "ast/simplifiers/solve_context_eqs_arena2.cpp",
    "tactic/core/arena_simplify_tactic.h": "tactic/core/arena2_simplify_tactic.h",
    "tactic/core/arena_simplify_tactic.cpp": "tactic/core/arena2_simplify_tactic.cpp",
    "test/arena_rewriter.cpp": "test/arena2_rewriter.cpp",
    "test/arena_bv_sharing.cpp": "test/arena2_bv_sharing.cpp",
    "test/arena_seq_rewriter.cpp": "test/arena2_seq_rewriter.cpp",
    "test/arena_theory_plugins.cpp": "test/arena2_theory_plugins.cpp",
    "test/elim_unconstrained_arena.cpp": "test/elim_unconstrained_arena2.cpp",
    "test/propagate_values_arena.cpp": "test/propagate_values_arena2.cpp",
    "test/solve_context_eqs_arena.cpp": "test/solve_context_eqs_arena2.cpp",
}
INCLUDE = re.compile(r'#include\s+"ast/arena/([^"]+)"')


def target_name(name):
    if name in HAND_PORTED:
        return HAND_PORTED[name]
    stem, dot, ext = name.rpartition(".")
    if stem in SPECIAL:
        return SPECIAL[stem] + dot + ext
    if stem.startswith("arena_"):
        return "arena2_" + stem[len("arena_"):] + dot + ext
    return "arena2_" + name


def deferred(name):
    return name.startswith("certified_") or name.startswith("generated/")


def closure(roots):
    files, todo, deferred_refs = [], list(roots), {}
    seen = set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        path = SRC / f
        if not path.exists():
            sys.exit(f"missing source {path}")
        files.append(f)
        for dep in INCLUDE.findall(path.read_text(encoding="utf-8", errors="strict")):
            if dep in HAND_PORTED:
                continue
            if deferred(dep):
                deferred_refs.setdefault(f, []).append(dep)
                continue
            todo.append(dep)
            if dep.endswith(".h") and (SRC / (dep[:-2] + ".cpp")).exists():
                todo.append(dep[:-2] + ".cpp")
    return sorted(files), deferred_refs


def translate(text):
    text = INCLUDE.sub(lambda m: f'#include "ast/arena2/{target_name(m.group(1))}"', text)
    for src, dst in EXTERNAL.items():
        if src.endswith(".h"):
            text = text.replace(f'#include "{src}"', f'#include "{dst}"')
    text = re.sub(r"\bnamespace arena\b", "namespace arena2", text)
    text = re.sub(r"(?<![\w:])arena::", "arena2::", text)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("roots", nargs="*", default=["arena_rewriter.cpp", "rewrite_builder.cpp"],
                        help="arena1 files (relative to src/ast/arena) whose include closure is ported")
    parser.add_argument("--force", action="store_true", help="overwrite existing targets")
    parser.add_argument("--list", action="store_true", help="only print the closure and mapping")
    parser.add_argument("--files", action="store_true",
                        help="port the listed EXTERNAL files (paths relative to src) instead of a closure")
    args = parser.parse_args()

    if args.files:
        manifest = json.loads(MANIFEST.read_text()) if MANIFEST.exists() else {}
        for f in args.roots:
            if f not in EXTERNAL:
                sys.exit(f"no arena2 name for {f}; add it to EXTERNAL")
            source, target = ROOT / "src" / f, ROOT / "src" / EXTERNAL[f]
            if args.list:
                print(f"src/{f} -> src/{EXTERNAL[f]}")
                continue
            if target.exists() and not args.force:
                print(f"kept existing {target.relative_to(ROOT).as_posix()}")
                continue
            data = source.read_bytes()
            target.write_bytes(translate(data.decode("utf-8")).encode("utf-8"))
            manifest["src/" + EXTERNAL[f]] = {"source": f"src/{f}", "sha256": hashlib.sha256(data).hexdigest()}
            print(f"wrote src/{EXTERNAL[f]}")
        if not args.list:
            MANIFEST.write_text(json.dumps(dict(sorted(manifest.items())), indent=2) + "\n")
        return

    files, deferred_refs = closure(args.roots)
    manifest = json.loads(MANIFEST.read_text()) if MANIFEST.exists() else {}
    written, kept = [], []
    for f in files:
        target = DST / target_name(f)
        if args.list:
            print(f"{f} -> {target.relative_to(ROOT).as_posix()}")
            continue
        data = (SRC / f).read_bytes()
        if target.exists() and not args.force:
            kept.append(target.name)
            continue
        target.write_bytes(translate(data.decode("utf-8")).encode("utf-8"))
        manifest[target.name] = {"source": f"src/ast/arena/{f}", "sha256": hashlib.sha256(data).hexdigest()}
        written.append(target.name)
    if not args.list:
        MANIFEST.write_text(json.dumps(dict(sorted(manifest.items())), indent=2) + "\n")
        print(f"wrote {len(written)} files, kept {len(kept)} existing")
        for name in kept:
            src = manifest.get(name)
            if src and hashlib.sha256((ROOT / src["source"]).read_bytes()).hexdigest() != src["sha256"]:
                print(f"  arena1 source changed since port: {src['source']} (target {name})")
    for f, refs in sorted(deferred_refs.items()):
        print(f"deferred includes in {f}: {', '.join(refs)}")


if __name__ == "__main__":
    main()
