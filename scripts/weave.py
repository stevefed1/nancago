#!/usr/bin/env python3
"""Weave literate Lean sources into Markdown, in the spirit of Knuth's WEB.

Each `Nancago/**/*.lean` file is the single source of truth: Lean checks the code,
and this script renders it for human readers as `book/**/*.md`.

  * `/-! ... -/` (module/section doc comments) become Markdown prose.
  * `/-- ... -/` (declaration docstrings) become prose placed just above their code.
  * Everything else becomes fenced ```lean blocks.

Write math in comments as `$...$` / `$$...$$`: GitHub renders it in Markdown, and
Lean's doc-gen4 renders it too.

Usage:
  python3 scripts/weave.py          # regenerate book/
  python3 scripts/weave.py --check  # exit 1 if book/ is out of date
"""

import argparse
import os
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Nancago"
OUT = ROOT / "book"

DOC_OPEN = re.compile(r"^[ \t]*/-[!-]", re.M)


def find_comment_end(text: str, i: int) -> int:
    """Index just past the `-/` closing a comment whose body starts at `i`.
    Lean block comments nest, so we track depth."""
    depth = 1
    while depth:
        if i >= len(text):
            raise ValueError("unterminated comment")
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        else:
            i += 1
    return i


def clean_prose(body: str) -> str:
    first, _, rest = body.partition("\n")
    return (first.strip() + "\n" + textwrap.dedent(rest)).strip()


PROSE_TOKEN = re.compile(
    r"(?P<keep>```.*?```|`[^`\n]*`|\$\$.*?\$\$)"  # fences, code spans, display math
    r"|\$(?P<math>[^$\n]+?)\$",                     # inline math
    re.S,
)


def github_math(prose: str) -> str:
    """Rewrite inline `$x$` as GitHub's `$`x`$`, which renders even when adjacent to
    other characters ("$A$", ($B$), …), where plain `$…$` silently fails.
    Sources keep plain `$…$` so doc-gen4 also renders them."""
    return PROSE_TOKEN.sub(
        lambda m: m["keep"] if m["keep"] else f"$`{m['math']}`$", prose
    )


def chunks(text: str):
    """Yield ("prose" | "code", content) in source order."""
    pos = 0
    while (m := DOC_OPEN.search(text, pos)) is not None:
        yield "code", text[pos : m.start()]
        end = find_comment_end(text, m.end())
        yield "prose", github_math(clean_prose(text[m.end() : end - 2]))
        pos = end
    yield "code", text[pos:]


def weave(src: Path) -> str:
    rel_src = src.relative_to(ROOT)
    out_dir = (OUT / src.relative_to(SRC)).parent
    link = os.path.relpath(src, out_dir)
    parts = [
        f"<!-- Generated from {rel_src} by scripts/weave.py. Edit the .lean file, not this one. -->",
    ]
    body = [(k, c.strip("\n")) for k, c in chunks(src.read_text()) if c.strip()]
    # The `import` header precedes the module docstring in Lean, but the chapter
    # title should come first when reading, so swap them.
    if len(body) >= 2 and body[0][0] == "code" and body[1][0] == "prose":
        body[0], body[1] = body[1], body[0]
    for kind, content in body:
        parts.append(content if kind == "prose" else f"```lean\n{content}\n```")
    parts.append(f"---\n*Source: [`{rel_src}`]({link}), checked by Lean.*")
    return "\n\n".join(parts) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="verify book/ is up to date")
    args = ap.parse_args()

    expected = {
        OUT / src.relative_to(SRC).with_suffix(".md"): weave(src)
        for src in sorted(SRC.rglob("*.lean"))
    }
    existing = set(OUT.rglob("*.md")) if OUT.exists() else set()
    stale = [p for p in existing - expected.keys()]
    changed = [p for p, s in expected.items() if not p.exists() or p.read_text() != s]

    if args.check:
        for p in stale + changed:
            print(f"out of date: {p.relative_to(ROOT)}")
        return 1 if stale or changed else 0

    for p in stale:
        p.unlink()
    for p in changed:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(expected[p])
        print(f"wove {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
