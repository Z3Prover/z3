#!/usr/bin/env python3
"""Render the nseq progress journal (NSeqProgress.md) as a static CoZ3 page.

  python scripts/nseq_progress_page.py          writes doc/nseq-progress/index.html
  python scripts/nseq_progress_page.py --check  fails if that page is stale

Only the Markdown subset the journal uses is supported: headings, paragraphs,
nested lists, pipe tables, fenced code, block quotes, HTML comments (dropped),
and inline code, emphasis and links. Level-2 headings ending in ": YYYY-MM-DD"
are dated journal entries; the other level-2 headings are standing sections.
A bare #NNNN outside code links to that Z3Prover/z3 issue or pull request.
"""

import argparse
import re
import sys
from html import escape, unescape
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "NSeqProgress.md"
OUTPUT = ROOT / "doc" / "nseq-progress" / "index.html"
SOURCE_URL = "https://github.com/Z3Prover/z3/blob/nseq-progress/NSeqProgress.md"
ISSUE_URL = "https://github.com/Z3Prover/z3/issues/"

HEADING = re.compile(r"^(?P<marks>#{1,4})\s+(?P<text>.+?)\s*$")
DATED = re.compile(r"^(?P<title>.*?\S)\s*:\s*(?P<date>\d{4}-\d{2}-\d{2})$")
LIST_ITEM = re.compile(r"^(?P<indent> *)(?P<marker>[-*]|\d+[.)])\s+(?P<text>.*)$")
TABLE_RULE = re.compile(r"^\s*\|?\s*:?-{3,}:?\s*(\|\s*:?-{3,}:?\s*)*\|?\s*$")
INLINE = re.compile(
    r"`(?P<code>[^`]+)`"
    r"|\[(?P<label>[^\]]+)\]\((?P<href>[^)\s]+)\)"
    r"|<(?P<auto>https?://[^>\s]+)>"
    r"|\*\*(?P<strong>.+?)\*\*"
    r"|(?<![\w*])\*(?P<em>[^*\s][^*]*?)\*(?![\w*])"
    r"|(?<![\w_])_(?P<em2>[^_\s][^_]*?)_(?![\w_])"
    r"|(?<![\w&#/])#(?P<issue>\d{4,6})\b"
)


def inline(text, autolink=True):
    out, pos = [], 0
    for m in INLINE.finditer(text):
        out.append(escape(text[pos:m.start()], quote=False))
        if m["code"] is not None:
            out.append(f"<code>{escape(m['code'], quote=False)}</code>")
        elif m["label"] is not None:
            out.append(f'<a href="{escape(m["href"])}">{inline(m["label"], autolink=False)}</a>')
        elif m["auto"] is not None:
            out.append(f'<a href="{escape(m["auto"])}">{escape(m["auto"], quote=False)}</a>')
        elif m["strong"] is not None:
            out.append(f"<strong>{inline(m['strong'], autolink)}</strong>")
        elif m["issue"] is not None:
            out.append(f'<a href="{ISSUE_URL}{m["issue"]}">#{m["issue"]}</a>' if autolink
                       else f"#{m['issue']}")
        else:
            out.append(f"<em>{inline(m['em'] or m['em2'], autolink)}</em>")
        pos = m.end()
    out.append(escape(text[pos:], quote=False))
    return "".join(out)


def plain(text):
    """Heading text without Markdown syntax, as GitHub uses for anchors."""
    text = re.sub(r"\[([^\]]+)\]\([^)\s]+\)", r"\1", text)
    return re.sub(r"[`*]", "", text)


def slug(text, seen):
    base = re.sub(r"[^\w\- ]", "", plain(text).lower()).strip().replace(" ", "-")
    count = seen.get(base, 0)
    seen[base] = count + 1
    return base if count == 0 else f"{base}-{count}"


def split_row(line):
    cells = line.strip()
    if cells.startswith("|"):
        cells = cells[1:]
    if cells.endswith("|") and not cells.endswith("\\|"):
        cells = cells[:-1]
    return [cell.strip().replace("\\|", "|") for cell in re.split(r"(?<!\\)\|", cells)]


def table(lines):
    head = split_row(lines[0])
    aligns = []
    for spec in split_row(lines[1]):
        if spec.startswith(":") and spec.endswith(":"):
            aligns.append(' class="center"')
        elif spec.endswith(":"):
            aligns.append(' class="num"')
        else:
            aligns.append("")
    aligns += [""] * (len(head) - len(aligns))
    cols = "".join(f'<th scope="col"{a}>{inline(c)}</th>' for c, a in zip(head, aligns))
    rows = []
    for line in lines[2:]:
        cells = split_row(line)
        cells += [""] * (len(head) - len(cells))
        first = f'<th scope="row">{inline(cells[0])}</th>'
        rest = "".join(f"<td{a}>{inline(c)}</td>" for c, a in zip(cells[1:], aligns[1:]))
        rows.append(f"<tr>{first}{rest}</tr>")
    return (f'<div class="table"><table><thead><tr>{cols}</tr></thead>'
            f"<tbody>{''.join(rows)}</tbody></table></div>")


def nested_list(items):
    html, stack = [], []
    for indent, ordered, text in items:
        tag = "ol" if ordered else "ul"
        while len(stack) > 1 and indent < stack[-1][0]:
            html.append(f"</li></{stack.pop()[1]}>")
        if stack and indent <= stack[-1][0] and tag != stack[-1][1]:
            html.append(f"</li></{stack.pop()[1]}>")
        if not stack or indent > stack[-1][0]:
            html.append(f"<{tag}>")
            stack.append((indent, tag))
        else:
            html.append("</li>")
        html.append(f"<li>{inline(text)}")
    while stack:
        html.append(f"</li></{stack.pop()[1]}>")
    return "".join(html)


def starts_block(lines, i):
    line = lines[i]
    return (not line.strip() or line.startswith(("```", ">", "<!--")) or HEADING.match(line)
            or LIST_ITEM.match(line) or is_table(lines, i))


def is_table(lines, i):
    return (lines[i].lstrip().startswith("|") and i + 1 < len(lines)
            and TABLE_RULE.match(lines[i + 1]) is not None)


def blocks(lines):
    """Yield ("heading", level, text) or ("html", markup) for a block sequence."""
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        if not line.strip():
            i += 1
        elif line.startswith("<!--"):
            while i < n and "-->" not in lines[i]:
                i += 1
            i += 1
        elif line.startswith("```"):
            lang = line[3:].strip()
            body, i = [], i + 1
            while i < n and not lines[i].startswith("```"):
                body.append(lines[i])
                i += 1
            i += 1
            cls = f' class="language-{escape(lang)}"' if lang else ""
            yield ("html", f"<pre><code{cls}>{escape(chr(10).join(body), quote=False)}</code></pre>")
        elif HEADING.match(line):
            m = HEADING.match(line)
            yield ("heading", len(m["marks"]), m["text"])
            i += 1
        elif is_table(lines, i):
            rows = []
            while i < n and lines[i].lstrip().startswith("|"):
                rows.append(lines[i])
                i += 1
            yield ("html", table(rows))
        elif line.startswith(">"):
            quoted = []
            while i < n and lines[i].startswith(">"):
                quoted.append(lines[i][1:].removeprefix(" "))
                i += 1
            inner = "".join(b[1] for b in blocks(quoted) if b[0] == "html")
            yield ("html", f"<blockquote>{inner}</blockquote>")
        elif LIST_ITEM.match(line):
            items = []
            while i < n:
                m = LIST_ITEM.match(lines[i])
                if m:
                    items.append((len(m["indent"]), m["marker"][0].isdigit(), m["text"]))
                elif lines[i].startswith("  ") and lines[i].strip():
                    indent, ordered, text = items[-1]
                    items[-1] = (indent, ordered, f"{text} {lines[i].strip()}")
                elif not lines[i].strip() and i + 1 < n and LIST_ITEM.match(lines[i + 1]):
                    pass
                else:
                    break
                i += 1
            yield ("html", nested_list(items))
        else:
            para = [line.strip()]
            i += 1
            while i < n and not starts_block(lines, i):
                para.append(lines[i].strip())
                i += 1
            yield ("html", f"<p>{inline(' '.join(para))}</p>")


def render(markdown):
    title, preamble, sections, seen = "nseq progress", [], [], {}
    for block in blocks(markdown.splitlines()):
        if block[0] == "heading" and block[1] == 1:
            title = plain(block[2])
        elif block[0] == "heading" and block[1] == 2:
            sections.append({"text": block[2], "id": slug(block[2], seen), "body": []})
        elif block[0] == "heading":
            level, text = block[1], block[2]
            markup = f'<h{level} id="{slug(text, seen)}">{inline(text)}</h{level}>'
            (sections[-1]["body"] if sections else preamble).append(markup)
        else:
            (sections[-1]["body"] if sections else preamble).append(block[1])

    toc, main = [], []
    for section in sections:
        dated = DATED.match(section["text"])
        if dated:
            date = escape(dated["date"])
            stamp = f'<time datetime="{date}">{date}</time>'
            heading = f"{stamp} {inline(dated['title'])}"
            label = f"{stamp}{escape(plain(dated['title']), quote=False)}"
            kind = "entry"
        else:
            heading = inline(section["text"])
            label = escape(plain(section["text"]), quote=False)
            kind = "standing"
        toc.append(f'<li class="{kind}"><a href="#{section["id"]}">{label}</a></li>')
        main.append(f'<section class="{kind}" aria-labelledby="{section["id"]}">'
                    f'<h2 id="{section["id"]}">{heading}</h2>{"".join(section["body"])}</section>')

    intro = next((unescape(re.sub(r"<[^>]+>", "", b)) for b in preamble if b.startswith("<p>")), "")
    if len(intro) > 240:
        cut = intro[:241].rfind(". ")
        intro = intro[:cut + 1] if cut > 0 else intro[:240].rsplit(" ", 1)[0].rstrip(",;:") + "\u2026"
    description = escape(intro, quote=True)
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} &middot; CoZ3</title>
<meta name="description" content="{description}">
<meta property="og:title" content="{escape(title)}">
<meta property="og:description" content="{description}">
<meta property="og:type" content="article">
<link rel="icon" href="deck/favicon.svg" type="image/svg+xml">
<style>
  :root {{ --bg: #f6f4ef; --panel: #fffdf8; --panel-2: #f0ebe1; --ink: #1e2128; --muted: #5e6673;
    --accent: #0a7a66; --title: #1c3856; --line: #d8d2c7; --shadow: 0 6px 20px rgba(26, 25, 19, .08); }}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; font: 1rem/1.55 "IBM Plex Sans", "Segoe UI", system-ui, sans-serif; color: var(--ink);
    background: radial-gradient(circle at 5% 5%, #fff, transparent 45%),
      radial-gradient(circle at 85% 15%, #f8efe2, transparent 42%), linear-gradient(160deg, #f3f0e8, #f2f5ef);
    min-height: 100vh; }}
  a {{ color: var(--accent); }}
  a:focus-visible {{ outline: 3px solid #f4b740; outline-offset: 2px; border-radius: 4px; }}
  .page {{ max-width: 1100px; margin: 0 auto; padding: 28px 16px 48px; }}
  .hero {{ background: linear-gradient(135deg, #203349, #1f6156 70%); color: #f8fbff; border-radius: 14px;
    padding: 28px 26px; box-shadow: var(--shadow); }}
  .hero h1 {{ margin: 0; font-size: clamp(1.6rem, 3vw, 2.4rem); }}
  .hero p, .hero li {{ color: #d5e8f1; max-width: 72ch; }}
  .hero a {{ color: #fff; }}
  .hero code {{ background: rgba(255, 255, 255, .14); color: #fff; }}
  .crumbs {{ margin: 0 0 8px; font-size: .82rem; letter-spacing: .05em; text-transform: uppercase; }}
  .actions {{ display: flex; flex-wrap: wrap; gap: 10px; margin-top: 18px; }}
  .button {{ padding: 9px 15px; border-radius: 9px; border: 1px solid rgba(255, 255, 255, .5);
    text-decoration: none; font-weight: 600; }}
  .hero .button.primary {{ background: #f8fbff; border-color: #f8fbff; color: var(--title); }}
  .layout {{ display: grid; grid-template-columns: 230px minmax(0, 1fr); gap: 22px; margin-top: 22px;
    align-items: start; }}
  .toc {{ position: sticky; top: 16px; max-height: calc(100vh - 32px); overflow-y: auto;
    background: var(--panel); border: 1px solid var(--line); border-radius: 12px; padding: 14px 16px;
    font-size: .9rem; }}
  .toc h2 {{ margin: 0 0 8px; font-size: .78rem; letter-spacing: .06em; text-transform: uppercase;
    color: var(--muted); }}
  .toc ol {{ list-style: none; margin: 0; padding: 0; }}
  .toc li {{ margin: 0 0 9px; }}
  .toc a {{ color: var(--title); text-decoration: none; }}
  .toc a:hover {{ text-decoration: underline; }}
  .toc time {{ display: block; color: var(--muted); font-size: .76rem; font-variant-numeric: tabular-nums; }}
  section {{ background: var(--panel); border: 1px solid var(--line); border-radius: 12px; padding: 18px 22px;
    box-shadow: var(--shadow); margin: 0 0 16px; scroll-margin-top: 12px; }}
  section h2 {{ margin: 0 0 10px; font-size: 1.22rem; color: var(--title); }}
  section h2 time {{ display: inline-block; margin-right: 8px; padding: 2px 9px; border-radius: 999px;
    background: #e9f4f1; color: #0f5d50; font-size: .8rem; vertical-align: 2px;
    font-variant-numeric: tabular-nums; }}
  h3, h4 {{ margin: 18px 0 6px; color: var(--title); font-size: 1rem; }}
  li {{ margin: 3px 0; }}
  code {{ font: .88em "IBM Plex Mono", Consolas, monospace; background: var(--panel-2); padding: 1px 4px;
    border-radius: 4px; overflow-wrap: anywhere; }}
  pre {{ background: #1e2128; color: #f3f0e8; padding: 12px 14px; border-radius: 8px; overflow-x: auto; }}
  pre code {{ background: none; padding: 0; color: inherit; }}
  blockquote {{ margin: 12px 0; padding: 4px 14px; border-left: 4px solid var(--accent); background: #eef6f3;
    border-radius: 0 8px 8px 0; }}
  .table {{ overflow-x: auto; }}
  table {{ width: 100%; border-collapse: collapse; font-size: .92rem; }}
  th, td {{ text-align: left; padding: 7px 9px; border-bottom: 1px solid var(--line); vertical-align: top; }}
  thead th {{ color: var(--muted); font-size: .78rem; letter-spacing: .04em; text-transform: uppercase; }}
  tbody th {{ color: var(--title); }}
  .num {{ text-align: right; font-variant-numeric: tabular-nums; }}
  .center {{ text-align: center; }}
  footer {{ margin-top: 24px; color: var(--muted); font-size: .85rem; }}
  @media (max-width: 760px) {{ .layout {{ grid-template-columns: 1fr; }}
    .toc {{ position: static; max-height: none; }} }}
</style>
</head>
<body>
<div class="page">
<header class="hero">
<p class="crumbs"><a href="../">CoZ3</a> / nseq</p>
<h1>{escape(title)}</h1>
{"".join(preamble)}
<nav class="actions" aria-label="Related pages">
<a class="button primary" href="deck/">Start the architecture tour &rarr;</a>
<a class="button" href="{SOURCE_URL}">Journal source on GitHub</a>
</nav>
</header>
<div class="layout">
<nav class="toc" aria-label="Journal contents">
<h2>Contents</h2>
<ol>{"".join(toc)}</ol>
</nav>
<main>
{chr(10).join(main)}
</main>
</div>
<footer>Rendered from <a href="{SOURCE_URL}">NSeqProgress.md</a> on the <code>nseq-progress</code> branch
by <code>scripts/nseq_progress_page.py</code>.</footer>
</div>
</body>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true", help="fail if the page is not up to date")
    args = parser.parse_args()
    page = render(args.source.read_text(encoding="utf-8-sig"))
    if args.check:
        current = args.output.read_text(encoding="utf-8") if args.output.exists() else ""
        if current != page:
            print(f"{args.output} is stale; run python scripts/nseq_progress_page.py", file=sys.stderr)
            return 1
        return 0
    args.output.write_text(page, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
