#!/usr/bin/env python3
"""Check the C++ references in the comments of the Lean sources.

The Lean modules under lean/ cite the C++ they model by name and never by line
number, so that an unrelated edit of the C++ does not invalidate their comments:

* a source file by its name, `seq_eq_facet.cpp` or `src/ast/seq/seq_eq_facet.cpp`
  (`seq_eq_facet.*` for the header and the implementation);
* a function, member or enum value by its qualified name, `deq_facet::simplify`,
  `stx::search_tree`, `simplify_result::conflict`;
* a step inside a function by the rule it records, a string literal of the C++
  such as `seq-deq-char`, or else by a call or a branch it takes.

This script checks the references in backticks in the comments of .lean files
(and anywhere in Markdown files): a file name must name a file of the
repository; a qualified name `A::b` must occur in the C++ below src/, or `A`
must be a class, struct, enum or namespace there whose body mentions `b`; and a
rule name (`seq-...`, `power-...`, `lex-...`, `regex-...`, `replace-all-...`)
must be a string literal of the C++. It rejects line-number citations such as
`seq_eq_facet.cpp:1233`, "lines 1209-1345" or a bare "(1209-1345)". With
--names, a snake_case name in backticks must also occur in the C++ or in the
Lean code; this is not checked by default, because notation such as `c_j` and
tactic names look the same (names in capitals, such as macros, are skipped).
The script exits with status 1 if a check fails. Only the Python standard
library is used.
"""

import argparse
import bisect
from collections import namedtuple
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CPP_SUFFIXES = (".h", ".hpp", ".c", ".cpp", ".pyg")
RULE_PREFIXES = ("seq-", "power-", "lex-", "regex-", "replace-all-")
# Modules that still cite their C++ by line number or by an outdated name. They
# are skipped when no paths are given; remove an entry once its module is converted.
NOT_CONVERTED = (
    "lean/Z3SeqProofs/SeqRegular/",
    "lean/Z3SeqProofs/BisimReachable.lean",
    "lean/Z3SeqProofs/RangePredicate.lean",
    "lean/Z3SeqProofs/SeqSubset.lean",
    "lean/Z3SeqProofs/SmartConcat.lean",
    "lean/Z3SeqProofs/SmartStar.lean",
    "lean/Z3SeqProofs/SmartUnion.lean",
    "lean/Z3SeqProofs/SmartXor.lean",
)

Finding = namedtuple("Finding", "path line kind text ok where")
LINE_NUMBER = "line-number citation"

_CPP_TOKENS = re.compile(r'"(?:[^"\\\n]|\\.)*"|\'(?:[^\'\\\n]|\\.)*\'|//[^\n]*|/\*.*?\*/', re.S)
_CPP_LITERALS = re.compile(r'"(?:[^"\\\n]|\\.)*"|\'(?:[^\'\\\n]|\\.)*\'')
_IDENT = re.compile(r"[A-Za-z_]\w*")
_BRACE = re.compile(r"[{}]")
_LEAN_START = re.compile(r"--|/-|\"|'")
_LEAN_NEST = re.compile(r"/-|-/")
_LEAN_STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
_LEAN_CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
_LEAN_IDENT = re.compile(r"[^\W\d][\w'!?]*")
_TICK = re.compile(r"`([^`\n]+)`")
_FILE = re.compile(r"(?<![\w./-])((?:[\w.-]+/)*[\w-]+\.(?:cpp|hpp|h|c|pyg|\*))(?![\w*])")
_QUALIFIED = re.compile(r"~?[A-Za-z_]\w*(?:::~?[A-Za-z_]\w*)+")
_RULE = re.compile(r"(?:" + "|".join(map(re.escape, RULE_PREFIXES)) + r")[\w.:=-]*\*?")
_SNAKE = re.compile(r"[A-Za-z_]\w*_\w*")
_NUMBERS = r"\d{3,}(?:\s*[-\u2013]\s*\d+)?"
_LINE_CITATIONS = (
    re.compile(r"(?:[\w.-]+/)*[\w-]+\.(?:cpp|hpp|h|c|pyg)\s*:\s*\d+"),
    re.compile(r"\b[Ll]ines?\s+" + r"\d+(?:\s*[-\u2013]\s*\d+)?"),
    re.compile(r"\(\s*" + _NUMBERS + r"(?:\s*[,;]\s*" + _NUMBERS + r")*\s*\)"),
)


def _closing_brace(text, start):
    """The index of the brace that closes the one at text[start]."""
    depth = 0
    for m in _BRACE.finditer(text, start):
        depth += 1 if m.group() == "{" else -1
        if depth == 0:
            return m.start()
    return len(text)


class Cpp:
    """The C++ sources below src/: their code without comments, string literals and names."""

    def __init__(self, root):
        self.root = Path(root)
        self.code = {}
        self.literals = set()
        self.files_with = {}
        self._skeletons = {}
        self._resolved = {}

        def drop_comment(m):
            token = m.group()
            if token[0] == '"':
                self.literals.add(token[1:-1])
            if token[0] in "\"'":
                return token
            return "\n" * token.count("\n") or " "

        for path in sorted((self.root / "src").rglob("*")):
            if path.suffix in CPP_SUFFIXES and path.is_file():
                rel = path.relative_to(self.root).as_posix()
                code = _CPP_TOKENS.sub(drop_comment, path.read_text(encoding="utf-8", errors="replace"))
                self.code[rel] = code
                for name in set(_IDENT.findall(code)):
                    self.files_with.setdefault(name, []).append(rel)
        self.paths = sorted(self.code)

    def has_file(self, ref):
        """Whether a file of the repository ends with the path ref (`x.*` matches any suffix)."""
        if ref.endswith(".*"):
            stem = ref[:-2]
            return any(p.rsplit(".", 1)[0] == stem or p.rsplit(".", 1)[0].endswith("/" + stem)
                       for p in self.paths)
        if any(p == ref or p.endswith("/" + ref) for p in self.paths):
            return True
        return "/" in ref and (self.root / ref).is_file()

    def _skeleton(self, rel):
        """The code of a file with its string and character literals emptied."""
        if rel not in self._skeletons:
            self._skeletons[rel] = _CPP_LITERALS.sub('""', self.code[rel])
        return self._skeletons[rel]

    def resolve(self, parts):
        """A file that defines or mentions the qualified name parts, or None."""
        key = tuple(parts)
        if key not in self._resolved:
            self._resolved[key] = None
            self._resolved[key] = self._resolve(key)
        return self._resolved[key]

    def _resolve(self, parts):
        owner, member = parts[-2].lstrip("~"), parts[-1].lstrip("~")
        files = sorted(set(self.files_with.get(owner, ())) & set(self.files_with.get(member, ())))
        # The name as written, allowing template arguments: search_tree<Config>::dfs.
        chain = re.compile(r"(?<!\w)" + r"\s*(?:<[^;{}()]*?>)?\s*::\s*".join(map(re.escape, parts))
                           + r"(?!\w)")
        for rel in files:
            if chain.search(self.code[rel]):
                return rel
        if len(parts) > 2 and not self.resolve(parts[:-1]):
            return None
        # A member declared in the body of its class, struct, enum or namespace.
        head = re.compile(r"\b(?:class|struct|union|namespace|enum(?:\s+class|\s+struct)?)\s+(?:\w+\s+)?"
                          + re.escape(owner) + r"\b[^;{}]*\{")
        word = re.compile(r"(?<!\w)" + re.escape(member) + r"(?!\w)")
        for rel in files:
            skeleton = self._skeleton(rel)
            for m in head.finditer(skeleton):
                start = m.end() - 1
                if word.search(skeleton, start, _closing_brace(skeleton, start)):
                    return rel
        return None


def lean_comments(text):
    """The spans (start, end) of the comments of a Lean source; literals are skipped."""
    spans, i, n = [], 0, len(text)
    while True:
        m = _LEAN_START.search(text, i)
        if not m:
            return spans
        i, token = m.start(), m.group()
        if token == "--":
            end = text.find("\n", i)
            end = n if end < 0 else end
            spans.append((i, end))
            i = end
        elif token == "/-":
            depth, end = 1, i + 2
            while depth:
                nest = _LEAN_NEST.search(text, end)
                if not nest:
                    end = n
                    break
                depth += 1 if nest.group() == "/-" else -1
                end = nest.end()
            spans.append((i, end))
            i = end
        elif token == '"':
            string = _LEAN_STRING.match(text, i)
            i = string.end() if string else n
        else:
            prev = text[i - 1] if i else " "
            char = None if prev.isalnum() or prev in "_'" else _LEAN_CHAR.match(text, i)
            i = char.end() if char else i + 1


def lean_code(text, spans):
    """The text of a Lean source without its comments."""
    parts, last = [], 0
    for start, end in spans:
        parts.append(text[last:start])
        last = end
    parts.append(text[last:])
    return " ".join(parts)


def _relative(path, root):
    try:
        return path.resolve().relative_to(root).as_posix()
    except ValueError:
        return path.as_posix()


def source_files(root, paths=None):
    """The .lean and .md files below paths, outside Lake's directory. Without paths: the
    .lean files below lean/ and lean/README.md, except the modules in NOT_CONVERTED."""
    if not paths:
        root = Path(root).resolve()
        lean = root / "lean"
        found = [p for p in sorted(lean.rglob("*.lean")) if ".lake" not in p.parts]
        found = [p for p in found if not _relative(p, root).startswith(NOT_CONVERTED)]
        return found + [p for p in [lean / "README.md"] if p.is_file()]
    found = []
    for path in map(Path, paths):
        candidates = [path] if path.is_file() else sorted(path.rglob("*"))
        found += [p for p in candidates
                  if p.suffix in (".lean", ".md") and p.is_file() and ".lake" not in p.parts]
    return found


def check(root=ROOT, paths=None, names=False):
    """The C++ references of the files: a Finding for each check, ok or failed."""
    root = Path(root).resolve()
    cpp = Cpp(root)
    lean_idents = set()
    if names:
        for path in (Path(root) / "lean").rglob("*.lean"):
            if ".lake" not in path.parts:
                text = path.read_text(encoding="utf-8")
                lean_idents.update(_LEAN_IDENT.findall(lean_code(text, lean_comments(text))))

    findings = []
    for path in source_files(root, paths):
        text = path.read_text(encoding="utf-8")
        rel = _relative(path, root)
        newlines = [m.start() for m in re.finditer("\n", text)]
        spans = lean_comments(text) if path.suffix == ".lean" else [(0, len(text))]

        def note(offset, kind, token, result):
            line = bisect.bisect_left(newlines, offset) + 1
            where = result if isinstance(result, str) else ""
            findings.append(Finding(rel, line, kind, " ".join(token.split()), bool(result), where))

        for start, end in spans:
            comment = text[start:end]
            for pattern in _LINE_CITATIONS:
                for m in pattern.finditer(comment):
                    note(start + m.start(), LINE_NUMBER, m.group(), False)
            for m in _FILE.finditer(comment):
                ref = m.group(1)
                stem = ref.rsplit("/", 1)[-1].rsplit(".", 1)[0]
                if ref.endswith((".h", ".c", ".*")) and "/" not in ref and "_" not in stem:
                    continue  # a Lean projection such as `p.c`, or an operator such as `re.*`
                note(start + m.start(1), "C++ file", ref, cpp.has_file(ref))
            for m in _TICK.finditer(comment):
                token = m.group(1).strip()
                if len(token) > 1 and token[0] == token[-1] == '"':
                    token = token[1:-1]
                token = token[:-2] if token.endswith("()") else token
                offset = start + m.start(1)
                if _QUALIFIED.fullmatch(token):
                    note(offset, "C++ name", token, cpp.resolve(token.split("::")))
                elif _RULE.fullmatch(token):
                    if token.endswith("*"):
                        found = any(lit.startswith(token[:-1]) for lit in cpp.literals)
                    else:
                        found = token in cpp.literals
                    note(offset, "rule name", token, found)
                elif names and _SNAKE.fullmatch(token) and not token.isupper():
                    note(offset, "name", token, token in cpp.files_with or token in lean_idents)
    return findings


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("paths", nargs="*",
                        help="Lean or Markdown files or directories (default: lean/, see NOT_CONVERTED)")
    parser.add_argument("--root", default=str(ROOT), help="the repository (default: the one of this script)")
    parser.add_argument("--names", action="store_true",
                        help="also check that snake_case names occur in the C++ or in the Lean code")
    parser.add_argument("-v", "--verbose", action="store_true", help="also list the references that resolve")
    args = parser.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    findings = check(args.root, args.paths, args.names)
    failed = [f for f in findings if not f.ok]
    for f in findings:
        if f.ok and args.verbose:
            print(f"{f.path}:{f.line}: ok {f.kind}: {f.text}" + (f" ({f.where})" if f.where else ""))
        elif not f.ok:
            kind = f.kind if f.kind == LINE_NUMBER else "unknown " + f.kind
            print(f"{f.path}:{f.line}: {kind}: {f.text}")
    print(f"{len(failed)} failed, {len(findings) - len(failed)} resolved C++ references")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
