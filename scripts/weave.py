#!/usr/bin/env python3
"""Weave literate Lean sources into Markdown, in the spirit of Knuth's WEB.

Each `Nancago/**/*.lean` file is the single source of truth: Lean checks the code,
and this script renders it for human readers as `book/**/*.md`.

  * `/-! ... -/` (module/section doc comments) become Markdown prose.
  * `/-- ... -/` (declaration docstrings) become prose placed just above their code.
  * Everything else becomes fenced ```lean blocks.
  * Under each tactic line, the **goal state** Lean computed there is shown as a
    `--` comment, so readers see what an editor would show beside the proof. These
    come from Lean itself (`scripts/GoalStates.lean`), cached under `.lake/nancago/`.

Write math in comments as `$...$` / `$$...$$`: GitHub renders it in Markdown, and
Lean's doc-gen4 renders it too.

Usage:
  python3 scripts/weave.py          # regenerate book/
  python3 scripts/weave.py --check  # exit 1 if book/ is out of date
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Nancago"
OUT = ROOT / "book"
GOAL_CACHE = ROOT / ".lake" / "nancago" / "goals"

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
    """Yield ("prose" | "code", content, first_line) in source order (lines 1-based)."""
    pos = 0
    line = lambda i: text.count("\n", 0, i) + 1
    while (m := DOC_OPEN.search(text, pos)) is not None:
        yield "code", text[pos : m.start()], line(pos)
        end = find_comment_end(text, m.end())
        yield "prose", github_math(clean_prose(text[m.end() : end - 2])), 0
        pos = end
    yield "code", text[pos:], line(pos)


# ---------------------------------------------------------------- goal states

# Syntax kinds that are plumbing rather than proof steps.
TRANSPARENT = {
    "by", "null", "«]»", "«;»", "Lean.cdot", "Lean.cdotTk",
    "Lean.Parser.Term.byTactic",
    "Lean.Parser.Tactic.tacticSeq",
    "Lean.Parser.Tactic.tacticSeq1Indented",
    "Lean.Parser.Tactic.tacticSeqBracketed",
}


def goal_steps(src: Path) -> list[dict]:
    """Every tactic step in `src` with its goals before/after, from Lean (cached)."""
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    key = hashlib.sha256(src.read_bytes() + manifest).hexdigest()
    cache = GOAL_CACHE / src.relative_to(ROOT).with_suffix(".json")
    if cache.exists():
        cached = json.loads(cache.read_text())
        if cached["key"] == key:
            return cached["steps"]
    print(f"elaborating {src.relative_to(ROOT)} for goal states…", file=sys.stderr)
    out = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/GoalStates.lean", str(src.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    steps = json.loads(out.strip().splitlines()[-1])
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps({"key": key, "steps": steps}))
    return steps


def goal_items(goal: str) -> list[str]:
    """Split a pretty-printed goal into items (`case …`, hypotheses, `⊢ …`); an item's
    continuation lines are indented."""
    items: list[str] = []
    for ln in goal.split("\n"):
        if items and ln[:1].isspace():
            items[-1] += "\n" + ln
        else:
            items.append(ln)
    return items


def render_state(goals: list[str], known: set[str]) -> list[str]:
    """Comment lines for a goal state, omitting hypotheses already in `known`."""
    if not goals:
        return ["✓ goal closed"]
    lines: list[str] = []
    for i, g in enumerate(goals):
        if i:
            lines.append("")
        for item in goal_items(g):
            if item.startswith(("⊢", "case ")) or item not in known:
                lines.extend(item.split("\n"))
    return lines


def annotations(steps: list[dict], src_lines: list[str]) -> dict[int, list[str]]:
    """Map source line -> comment lines to insert after it."""
    def contains(a, b):  # does step a's range contain step b's?
        return (a["startLine"], a["startCol"]) <= (b["startLine"], b["startCol"]) and \
               (b["endLine"], b["endCol"]) <= (a["endLine"], a["endCol"]) and a is not b

    tactics = [s for s in steps if s["kind"] not in TRANSPARENT]
    blocks = [s for s in steps if s["kind"] == "Lean.Parser.Term.byTactic"]
    notes: dict[int, tuple[int, list[str]]] = {}  # line -> (indent, lines)

    def comment(indent: int, body: list[str]) -> list[str]:
        return [(" " * indent + "-- " + b).rstrip() for b in body]

    # Initial state of each top-level, multi-line `by` block.
    for b in blocks:
        if any(contains(t, b) for t in tactics):
            continue
        firsts = [t for t in tactics if contains(b, t)]
        if not firsts or not b["before"]:
            continue
        first = min(firsts, key=lambda t: (t["startLine"], t["startCol"]))
        if first["startLine"] > b["startLine"]:
            body = render_state(b["before"], set())
            notes[b["startLine"]] = (first["startCol"], comment(first["startCol"], body))

    # State after the outermost tactic ending on each line.
    by_line: dict[int, dict] = {}
    for t in tactics:
        cur = by_line.get(t["endLine"])
        if cur is None or (t["startLine"], t["startCol"]) < (cur["startLine"], cur["startCol"]):
            by_line[t["endLine"]] = t
    for line, t in by_line.items():
        if t["after"] == t["before"]:
            continue
        block = next((b for b in blocks if contains(b, t)), None)
        if not t["after"] and block and block["startLine"] == t["endLine"]:
            continue  # a one-line proof finishing is not news
        known = set(goal_items(t["before"][0])) if t["before"] else set()
        rules = [s for s in steps if s["kind"] == "null" and contains(t, s)
                 and t["kind"] == "Lean.Parser.Tactic.rwSeq" and s["after"]]
        if len(rules) > 1 and t["startLine"] == t["endLine"]:
            body = []
            for r in sorted(rules, key=lambda r: r["startCol"]):
                rule = src_lines[r["startLine"] - 1][r["startCol"] : r["endCol"]].rstrip(", ")
                body.append(f"after rewriting with `{rule}`:")
                body += ["  " + x for x in render_state(r["after"], known)]
            if not t["after"]:
                body.append("✓ goal closed (`rw` finishes by trying `rfl`)")
        else:
            body = render_state(t["after"], known)
        notes[line] = (t["startCol"], comment(t["startCol"], body))
    return {line: lines for line, (_, lines) in notes.items()}


# ---------------------------------------------------------------- weaving

def code_block(content: str, first_line: int, notes: dict[int, list[str]]) -> str | None:
    lines = content.split("\n")
    numbered = list(enumerate(lines, start=first_line))
    while numbered and not numbered[0][1].strip():
        numbered.pop(0)
    while numbered and not numbered[-1][1].strip():
        numbered.pop()
    if not numbered:
        return None
    out = []
    for n, ln in numbered:
        out.append(ln)
        out.extend(notes.get(n, []))
    return "```lean\n" + "\n".join(out) + "\n```"


def weave(src: Path) -> str:
    rel_src = src.relative_to(ROOT)
    out_dir = (OUT / src.relative_to(SRC)).parent
    link = os.path.relpath(src, out_dir)
    text = src.read_text()
    notes = annotations(goal_steps(src), text.split("\n"))
    parts = [
        f"<!-- Generated from {rel_src} by scripts/weave.py. Edit the .lean file, not this one. -->",
    ]
    body = []
    for kind, content, first_line in chunks(text):
        rendered = content.strip("\n") if kind == "prose" else code_block(content, first_line, notes)
        if rendered and rendered.strip():
            body.append((kind, rendered))
    # The `import` header precedes the module docstring in Lean, but the chapter
    # title should come first when reading, so swap them.
    if len(body) >= 2 and body[0][0] == "code" and body[1][0] == "prose":
        body[0], body[1] = body[1], body[0]
    parts += [content for _, content in body]
    parts.append(
        f"---\n*Source: [`{rel_src}`]({link}), checked by Lean. "
        "Comments under tactic lines show the goal state Lean computed there.*"
    )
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
