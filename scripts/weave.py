#!/usr/bin/env python3
"""Weave literate Lean sources into Markdown, in the spirit of Knuth's WEB.

Each `Nancago/**/*.lean` file is the single source of truth: Lean checks the code,
and this script renders it for human readers as `book/**/*.md`.

  * `/-! ... -/` (module/section doc comments) become Markdown prose.
  * `/-- ... -/` (declaration docstrings) become prose placed just above their code.
  * Everything else becomes fenced ```lean blocks.
  * Under each declaration, **Uses / Used by** links to the other declarations of the
    book that it refers to and that refer to it, from Lean (`scripts/Deps.lean`).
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
DEPS_CACHE = ROOT / ".lake" / "nancago" / "deps.json"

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
    """Rewrite math for GitHub. Inline `$x$` becomes `$`x`$`, which renders even when
    adjacent to other characters ("$A$", ($B$), …), where plain `$…$` silently fails.
    Display `$$x$$` becomes a ```math block, so that Markdown never parses its inside
    (a continuation line starting with `+ ` would otherwise become a bullet point).
    Sources keep plain `$…$`/`$$…$$` so doc-gen4 also renders them."""
    def rewrite(m: re.Match) -> str:
        if m["math"] is not None:
            return f"$`{m['math']}`$"
        keep = m["keep"]
        if not keep.startswith("$$"):
            return keep
        before = "" if m.start() == 0 or m.string[m.start() - 1] == "\n" else "\n"
        after = "" if m.end() == len(m.string) or m.string[m.end()] == "\n" else "\n"
        return f"{before}```math\n{keep[2:-2].strip()}\n```{after}"
    return PROSE_TOKEN.sub(rewrite, prose)


def chunks(text: str):
    """Yield ("prose" | "doc" | "code", content, first_line) in source order.
    "prose" is a `/-! -/` comment, "doc" a `/-- -/` docstring; lines are 1-based."""
    pos = 0
    line = lambda i: text.count("\n", 0, i) + 1
    while (m := DOC_OPEN.search(text, pos)) is not None:
        yield "code", text[pos : m.start()], line(pos)
        end = find_comment_end(text, m.end())
        kind = "doc" if m.group().endswith("-") else "prose"
        yield kind, github_math(clean_prose(text[m.end() : end - 2])), 0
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
            if item.startswith("inst✝"):
                continue  # anonymous instance hypotheses: the reader cannot refer to them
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
        enclosing = [b for b in blocks if contains(b, t)]
        block = max(enclosing, key=lambda b: (b["startLine"], b["startCol"]), default=None)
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


# ---------------------------------------------------------------- dependencies

def dependencies() -> list[dict]:
    """Every named declaration of the book, with its module, line, and the other
    declarations of ours it refers to, from Lean (`scripts/Deps.lean`, cached)."""
    h = hashlib.sha256((ROOT / "lake-manifest.json").read_bytes())
    for f in [ROOT / "scripts" / "Deps.lean", *sorted(SRC.rglob("*.lean"))]:
        h.update(str(f.relative_to(ROOT)).encode() + f.read_bytes())
    key = h.hexdigest()
    if DEPS_CACHE.exists():
        cached = json.loads(DEPS_CACHE.read_text())
        if cached["key"] == key:
            return cached["decls"]
    print("building the book, then extracting dependencies…", file=sys.stderr)
    subprocess.run(["lake", "build"], cwd=ROOT, capture_output=True, check=True)
    out = subprocess.run(
        ["lake", "env", "lean", "scripts/Deps.lean"],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    decls = json.loads(out.strip().splitlines()[-1])
    DEPS_CACHE.parent.mkdir(parents=True, exist_ok=True)
    DEPS_CACHE.write_text(json.dumps({"key": key, "decls": decls}))
    return decls


def code_anchors(text: str) -> list[tuple[int, int, str | None]]:
    """(first line, last line, anchor) for each code chunk of a source file; the anchor
    is that of the chunk's first declaration, the one linked from the contents."""
    out = []
    for kind, content, first in chunks(text):
        if kind == "code":
            decl = DECL.search(content)
            last = first + content.count("\n")
            out.append((first, last, "decl-" + slug(decl[1]) if decl else None))
    return out


class Graph:
    """Who uses whom, with a link to where each declaration is explained."""

    def __init__(self, decls: list[dict]):
        self.where: dict[str, tuple[Path, int, str | None]] = {}
        chunk_cache: dict[Path, list] = {}
        for d in decls:
            src = ROOT / (d["module"].replace(".", "/") + ".lean")
            if src not in chunk_cache:
                chunk_cache[src] = code_anchors(src.read_text())
            anchor = next((a for lo, hi, a in chunk_cache[src] if lo <= d["line"] <= hi), None)
            self.where[d["name"]] = (src, d["line"], anchor)
        self.uses = {d["name"]: [u for u in d["uses"] if u in self.where] for d in decls}
        self.used_by: dict[str, list[str]] = {n: [] for n in self.uses}
        for n, us in self.uses.items():
            for u in us:
                self.used_by[u].append(n)

    def order(self, names) -> list[str]:
        return sorted(names, key=lambda n: (str(self.where[n][0]), self.where[n][1]))

    def in_lines(self, src: Path, lo: int, hi: int) -> list[str]:
        return self.order(n for n, (f, line, _) in self.where.items()
                          if f == src and lo <= line <= hi)

    def link(self, name: str, from_src: Path) -> str:
        src, _, anchor = self.where[name]
        label = f"`{name.rsplit('.', 1)[-1]}`"
        if anchor is None:
            return label
        page = "" if src == from_src else os.path.relpath(
            OUT / src.relative_to(SRC).with_suffix(".md"), (OUT / from_src.relative_to(SRC)).parent)
        return f"[{label}]({page}#{anchor})"

    def footer(self, src: Path, lo: int, hi: int) -> str | None:
        """'Uses / Used by' lines for the declarations made in lines lo..hi of src."""
        names = self.in_lines(src, lo, hi)
        lines = []
        for n in names:
            parts = []
            for title, rel in (("Uses", self.uses[n]), ("Used by", self.used_by[n])):
                if rel:
                    parts.append(f"**{title}:** " + ", ".join(self.link(r, src) for r in self.order(rel)))
            if parts:
                who = f"`{n.rsplit('.', 1)[-1]}` " if len(names) > 1 else ""
                lines.append(who + " · ".join(parts))
        return "<sub>" + "<br>".join(lines) + "</sub>" if lines else None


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


DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([^\s:(\[{]+)",
    re.M,
)
BACK_TO_TOP = "<sub>[↑ contents](#contents)</sub>"


def slug(text: str) -> str:
    text = re.sub(r"\$`.*?`\$|`", "", text).lower()
    return re.sub(r"[^a-z0-9]+", "-", text).strip("-") or "section"


def first_sentence(doc: str) -> str:
    """The first sentence of a docstring, on one line, for the contents list."""
    para = " ".join(doc.split("\n\n")[0].split("```math")[0].split())
    for m in re.finditer(r"\.(\s|$)", para):
        if para[: m.start()].count("$`") == para[: m.start()].count("`$"):  # not inside math
            return para[: m.start() + 1]
    return para


def with_headings(text: str, toc: list, after_contents: bool) -> str:
    """Give each `##`/`###` heading an anchor (and, after the contents, a back-link),
    and record it in `toc`. Headings inside fenced code are left alone."""
    out, fenced = [], False
    for ln in text.split("\n"):
        if ln.startswith("```"):
            fenced = not fenced
        m = None if fenced else re.match(r"^(##|###) (.*)", ln)
        if m:
            anchor = slug(m[2])
            if m[1] == "##" and after_contents:
                out += [BACK_TO_TOP, ""]
            out += [f'<a id="{anchor}"></a>', ""]
            toc.append((len(m[1]) - 2, m[2], anchor))
        out.append(ln)
    return "\n".join(out)


def contents(toc: list) -> str:
    lines = ['<a id="contents"></a>', "", "## Contents", ""]
    level = 0
    for depth, label, anchor in toc:
        if depth is None:  # a declaration: nest under the current heading
            name, label = label
            sep = f": {label}" if label else ""
            lines.append("  " * (level + 1) + f"- [`{name}`](#{anchor}){sep}")
        else:
            level = depth
            lines.append("  " * depth + f"- [{label}](#{anchor})")
    return "\n".join(lines)


def check_rendering(md: str, src: Path) -> None:
    """Fail on math GitHub cannot render: `\\operatorname`, and inline `$…$` left
    unconverted (usually because it wraps onto a second line)."""
    problems = []
    if "\\operatorname" in md:
        problems.append("uses \\operatorname (GitHub's MathJax rejects it; use \\mathrm)")
    stripped = re.sub(r"```.*?```|\$\$.*?\$\$|\$`.*?`\$|`[^`\n]*`", "", md, flags=re.S)
    for ln in stripped.split("\n"):
        if "$" in ln:
            problems.append(f"unconverted inline math (does it wrap lines?): {ln.strip()[:80]}")
    if problems:
        raise SystemExit(f"{src.relative_to(ROOT)}:\n  " + "\n  ".join(problems))


def weave(src: Path, graph: Graph) -> str:
    rel_src = src.relative_to(ROOT)
    out_dir = (OUT / src.relative_to(SRC)).parent
    link = os.path.relpath(src, out_dir)
    text = src.read_text()
    notes = annotations(goal_steps(src), text.split("\n"))
    body = []  # [kind, rendered, declared name or None]
    for kind, content, first_line in chunks(text):
        if kind == "code":
            rendered = code_block(content, first_line, notes)
            decl = DECL.search(content)
            deps = graph.footer(src, first_line, first_line + content.count("\n"))
            if rendered and deps:
                rendered += "\n\n" + deps
            body.append(["code", rendered, decl[1] if decl else None])
        else:
            body.append([kind, content.strip("\n"), None])
    body = [b for b in body if b[1] and b[1].strip()]
    # The `import` header precedes the module docstring in Lean, but the chapter
    # title should come first when reading, so swap them.
    if len(body) >= 2 and body[0][0] == "code" and body[1][0] == "prose":
        body[0], body[1] = body[1], body[0]

    # Anchors for headings and named declarations, collected into a contents list
    # that goes before the first `##` heading of the opening prose.
    intro, _, rest = body[0][1].partition("\n## ")
    body[0][1] = intro if not rest else intro
    head_rest = ("## " + rest) if rest else ""
    toc: list = []
    rendered = []
    if head_rest:
        rendered.append(with_headings(head_rest, toc, after_contents=False))
    for i, (kind, content, decl) in enumerate(body[1:], start=1):
        if kind in ("prose", "doc"):
            rendered.append(with_headings(content, toc, after_contents=True))
        else:
            if decl:
                anchor = "decl-" + slug(decl)
                prev = body[i - 1]
                label = first_sentence(prev[1]) if prev[0] == "doc" else ""
                toc.append((None, (decl, label), anchor))
                # anchor the docstring, if any, so the link lands on the explanation
                if prev[0] == "doc" and rendered:
                    rendered[-1] = f'<a id="{anchor}"></a>\n\n' + rendered[-1]
                else:
                    content = f'<a id="{anchor}"></a>\n\n' + content
            rendered.append(content)
    parts = [
        f"<!-- Generated from {rel_src} by scripts/weave.py. Edit the .lean file, not this one. -->",
        body[0][1],
        contents(toc),
        *rendered,
        BACK_TO_TOP,
        f"---\n*Source: [`{rel_src}`]({link}), checked by Lean. "
        "Comments under tactic lines show the goal state Lean computed there.*",
    ]
    md = "\n\n".join(parts) + "\n"
    check_rendering(md, src)
    return md


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="verify book/ is up to date")
    args = ap.parse_args()

    graph = Graph(dependencies())
    expected = {
        OUT / src.relative_to(SRC).with_suffix(".md"): weave(src, graph)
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
