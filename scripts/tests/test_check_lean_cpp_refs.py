############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Dependency-free tests for the checker of the C++ references in the Lean sources.
############################################
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / "scripts"))
import check_lean_cpp_refs  # noqa: E402

_CPP = """\
// A comment does not define bar_facet::ghost.
namespace seq {
    class foo_facet {
    public:
        void apply();
        struct iterator { bool next() { return true; } };
    };
    void foo_facet::apply() { add("seq-foo-rule"); }
    enum class simplify_result { ok, conflict };
    void mem_leaf_split() {}
}
template<typename Config> class search_tree { void dfs() {} };
const char* s = "/*";
struct after { void f(); };
"""

_LEAN = """\
/-! Models `foo_facet::apply` (`seq-foo-rule`) of `foo_facet.cpp`, `seq_facet.*`,
`seq::foo_facet::iterator::next()`, `search_tree::dfs`, `simplify_result::conflict`
and `after::f`. -/
theorem t_ok : True := trivial

-- Stale: `foo_facet::missing`, `bar_facet::ghost`, `seq-bar-rule`, `gone_facet.cpp`.
def s := "`foo_facet::in_string` -- not a comment"

/- Outer /- inner `foo_facet::inner` -/ still a comment: `foo_facet::outer` -/
-- Notation: `re.*`, `p.c`, `c_j`; names: `mem_leaf_split`, `t_ok`.
"""


class CheckLeanCppRefsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for rel, text in (("src/ast/seq/foo_facet.cpp", _CPP), ("src/ast/seq/seq_facet.h", ""),
                          ("lean/Z3SeqProofs/NSeq/T.lean", _LEAN)):
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def results(self, paths=None, names=False):
        findings = check_lean_cpp_refs.check(self.root, paths, names)
        return {(f.kind, f.text): f.ok for f in findings}

    def test_references_that_resolve(self):
        results = self.results()
        for name in ("foo_facet::apply", "seq::foo_facet::iterator::next", "search_tree::dfs",
                     "simplify_result::conflict", "after::f"):
            self.assertTrue(results[("C++ name", name)], name)
        self.assertTrue(results[("rule name", "seq-foo-rule")])
        self.assertTrue(results[("C++ file", "foo_facet.cpp")])
        self.assertTrue(results[("C++ file", "seq_facet.*")])

    def test_stale_references_fail(self):
        results = self.results()
        for name in ("foo_facet::missing", "bar_facet::ghost", "foo_facet::inner", "foo_facet::outer"):
            self.assertFalse(results[("C++ name", name)], name)
        self.assertFalse(results[("rule name", "seq-bar-rule")])
        self.assertFalse(results[("C++ file", "gone_facet.cpp")])

    def test_only_comments_are_read(self):
        results = self.results()
        self.assertNotIn(("C++ name", "foo_facet::in_string"), results)
        self.assertFalse(any(kind == "name" for kind, _ in results))
        self.assertNotIn(("C++ file", "re.*"), results)
        self.assertNotIn(("C++ file", "p.c"), results)

    def test_line_numbers_are_rejected(self):
        path = self.write("lean/Z3SeqProofs/NSeq/U.lean",
                          "-- See `foo_facet.cpp:8`, lines 3-4 and the loop (1209-1345), not (12).\n")
        findings = check_lean_cpp_refs.check(self.root, [path])
        cited = [f.text for f in findings if f.kind == check_lean_cpp_refs.LINE_NUMBER]
        self.assertEqual(cited, ["foo_facet.cpp:8", "lines 3-4", "(1209-1345)"])
        self.assertTrue(all(f.line == 1 and not f.ok for f in findings if f.text in cited))

    def test_unconverted_modules_are_skipped_by_default(self):
        legacy = self.write("lean/Z3SeqProofs/SeqRegular/V.lean", "-- lines 3-4 of `foo_facet::gone`\n")
        self.assertEqual([p.name for p in check_lean_cpp_refs.source_files(self.root)], ["T.lean"])
        self.assertIn(("C++ name", "foo_facet::gone"), self.results([legacy]))

    def test_names(self):
        results = self.results(names=True)
        self.assertTrue(results[("name", "mem_leaf_split")])
        self.assertTrue(results[("name", "t_ok")])
        self.assertFalse(results[("name", "c_j")])

    def test_exit_status(self):
        good = self.write("lean/Z3SeqProofs/NSeq/W.lean", "-- `foo_facet::apply` (`seq-foo-rule`)\n")
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(check_lean_cpp_refs.main(["--root", str(self.root), str(good)]), 0)
            self.assertEqual(check_lean_cpp_refs.main(["--root", str(self.root)]), 1)
        self.assertIn("unknown C++ name: foo_facet::missing", out.getvalue())


if __name__ == "__main__":
    unittest.main()
