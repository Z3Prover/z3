############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Dependency-free tests for the renderer of the nseq progress journal.
############################################
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / "scripts"))
import nseq_progress_page  # noqa: E402

_JOURNAL = """\
# nseq progress

nseq is the string solver & more; see #12199 and `#12087`.

## Where things stand

| Area | Theorems |
|---|---:|
| Lengths, see #12175 | 129 |

## Fixes in review: 2026-12-15

[PR #12163](https://example.org/x) and #12164, but not &#1234; or issues/12080#12080.

## How nseq got here

Three eras.
"""


class RenderTest(unittest.TestCase):
    def setUp(self):
        self.page = nseq_progress_page.render(_JOURNAL)

    def test_dated_and_standing_sections_in_source_order(self):
        toc = self.page[self.page.index('<nav class="toc"'):self.page.index("</nav>", self.page.index('<nav class="toc"'))]
        self.assertEqual(
            [part.split('"', 1)[0] for part in toc.split('<li class="')[1:]],
            ["standing", "entry", "standing"])
        self.assertIn('<h2 id="fixes-in-review-2026-12-15"><time datetime="2026-12-15">2026-12-15</time> '
                      "Fixes in review</h2>", self.page)

    def test_issue_links_skip_code_link_labels_and_entities(self):
        link = '<a href="https://github.com/Z3Prover/z3/issues/{0}">#{0}</a>'
        for number in ("12199", "12175", "12164"):
            self.assertIn(link.format(number), self.page)
        self.assertIn("<code>#12087</code>", self.page)
        self.assertIn('<a href="https://example.org/x">PR #12163</a>', self.page)
        for number in ("12087", "12163", "1234", "12080"):
            self.assertNotIn(link.format(number), self.page)

    def test_description_is_escaped_once(self):
        self.assertIn('content="nseq is the string solver &amp; more; see #12199 and #12087."', self.page)


class CheckTest(unittest.TestCase):
    def run_main(self, *args):
        argv, sys.argv = sys.argv, ["nseq_progress_page.py", *args]
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                return nseq_progress_page.main()
        finally:
            sys.argv = argv

    def test_check_detects_a_stale_page_and_accepts_crlf(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, output = Path(tmp) / "journal.md", Path(tmp) / "index.html"
            source.write_text(_JOURNAL, encoding="utf-8")
            paths = ("--source", str(source), "--output", str(output))
            self.assertEqual(self.run_main(*paths, "--check"), 1)
            self.assertEqual(self.run_main(*paths), 0)
            self.assertEqual(self.run_main(*paths, "--check"), 0)
            output.write_bytes(output.read_bytes().replace(b"\n", b"\r\n"))
            self.assertEqual(self.run_main(*paths, "--check"), 0)
            source.write_text(_JOURNAL + "\nOne more line.\n", encoding="utf-8")
            self.assertEqual(self.run_main(*paths, "--check"), 1)


if __name__ == "__main__":
    unittest.main()
