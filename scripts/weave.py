#!/usr/bin/env python3
"""Weave literate Lean sources into a static web site, in the spirit of Knuth's WEB.

Each `Nancago/**/*.lean` file is the single source of truth: Lean checks the code,
and this script renders it for human readers as `site/**/*.html` (plus `site/index.html`
from the README).

  * `/-! ... -/` (module/section doc comments) become prose, written in Markdown.
  * `/-- ... -/` (declaration docstrings) become prose placed just above their code.
  * Everything else becomes Lean code in which every name links to its definition and
    shows its type on hover.
  * Under each declaration, links to the declarations it is about, unfolds and uses,
    and to those that use it, from Lean (`scripts/Deps.lean`, `scripts/GoalStates.lean`).
  * Under each tactic line, the **goal state** Lean computed there, as an editor would
    show it beside the proof (readers can hide them). These come from Lean itself
    (`scripts/GoalStates.lean`), cached under `.lake/nancago/`.

Math is written `$...$` / `$$...$$` (doc-gen4's syntax) and typeset in the browser by
KaTeX. Markdown and a check of every formula run at build time in Node
(`scripts/render.mjs`); its packages are pinned with integrity hashes in
`scripts/package-lock.json`. The site loads nothing from other servers: KaTeX is copied
into `site/assets/`, and each page's Content-Security-Policy allows only its own files.

Usage:
  python3 scripts/weave.py          # regenerate site/
  python3 scripts/weave.py --check  # exit 1 if site/ is out of date
"""

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Nancago"
OUT = ROOT / "site"
ASSETS = ROOT / "scripts" / "assets"
NODE = ROOT / "scripts"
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


def chunks(text: str):
    """Yield ("prose" | "doc" | "code", content, first_line) in source order.
    "prose" is a `/-! -/` comment, "doc" a `/-- -/` docstring; lines are 1-based."""
    pos = 0
    line = lambda i: text.count("\n", 0, i) + 1
    while (m := DOC_OPEN.search(text, pos)) is not None:
        yield "code", text[pos : m.start()], line(pos)
        end = find_comment_end(text, m.end())
        kind = "doc" if m.group().endswith("-") else "prose"
        yield kind, clean_prose(text[m.end() : end - 2]), 0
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


def elab_info(src: Path) -> dict:
    """What an editor would know about `src`, from Lean (`scripts/GoalStates.lean`,
    cached): `steps`, every tactic step with its goals before/after, and `refs`, every
    name written in the source with what it refers to."""
    h = hashlib.sha256(src.read_bytes())
    for f in (ROOT / "lake-manifest.json", ROOT / "scripts" / "GoalStates.lean"):
        h.update(f.read_bytes())
    key = h.hexdigest()
    cache = GOAL_CACHE / src.relative_to(ROOT).with_suffix(".json")
    if cache.exists():
        cached = json.loads(cache.read_text())
        if cached["key"] == key:
            return cached["info"]
    print(f"elaborating {src.relative_to(ROOT)} for goal states and links…", file=sys.stderr)
    out = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/GoalStates.lean", str(src.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    info = json.loads(out.strip().splitlines()[-1])
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps({"key": key, "info": info}))
    return info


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


# Tactics that may unfold a definition silently (by computation), leaving no trace in
# the proof term; a book definition that vanishes from the goal across one was unfolded.
UNFOLDING_TACTICS = {
    "Lean.Parser.Tactic.change", "Lean.Parser.Tactic.changeAt", "Lean.Parser.Tactic.show",
    "Lean.Parser.Tactic.dsimp", "Lean.Parser.Tactic.unfold", "Lean.Parser.Tactic.delta",
}
SHORT_LIST = 6  # reverse lists longer than this are folded into <details>


def toolchain_tag() -> str:
    return (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]


def source_url(module: str, line: int) -> str | None:
    """A link to the exact line defining something outside the book: Lean's core
    library at our toolchain's version, or a package at the revision we use."""
    path = module.replace(".", "/") + ".lean"
    anchor = f"#L{line}" if line else ""
    if module.split(".")[0] in ("Init", "Std", "Lean", "Lake"):
        return f"https://github.com/leanprover/lean4/blob/{toolchain_tag()}/src/{path}{anchor}"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if (ROOT / ".lake" / "packages" / pkg["name"] / path).exists():
            url = pkg["url"].removesuffix(".git")
            return f"{url}/blob/{pkg['rev']}/{path}{anchor}"
    return None


def library_class(module: str) -> str:
    """The link class for something outside the book: `x` for Mathlib (and other
    packages), `c` for Lean's own core library."""
    return "c" if module.split(".")[0] in ("Init", "Std", "Lean", "Lake") else "x"


def tidy_hover(text: str) -> str:
    """Hover text: drop the book's long namespace prefixes and universe levels."""
    text = re.sub(r"Nancago\.Lang\.ComplexAnalysis\.(Ch\d+\.)?", "", text)
    text = re.sub(r"Nancago\.", "", text)
    text = re.sub(r"\.\{[^}]*\}", "", text)
    text = " ".join(text.split())
    return text if len(text) <= 300 else text[:297] + "…"


def roman(n: int) -> str:
    out = ""
    for v, r in [(10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]:
        while n >= v:
            out, n = out + r, n - v
    return out


def short(name: str) -> str:
    return name.rsplit(".", 1)[-1] if name.startswith("Nancago.") else name


class Graph:
    """How the book's declarations depend on each other, and where each is explained."""

    FORWARD = {  # relation -> label, for theorems / for definitions
        "about": "About", "builtFrom": "Built from", "unfolds": "Unfolds", "uses": "Uses",
    }
    REVERSE = {
        "uses": "Used by", "builtFrom": "Used to build", "unfolds": "Unfolded by",
        "about": "Results about it",
    }

    def __init__(self, decls: list[dict], infos: dict[Path, dict]):
        self.infos = infos
        self.where: dict[str, tuple[Path, int, str | None]] = {}
        self.hover: dict[str, str] = {}
        chunk_cache: dict[Path, list] = {}
        for d in decls:
            src = ROOT / (d["module"].replace(".", "/") + ".lean")
            if src not in chunk_cache:
                chunk_cache[src] = code_anchors(src.read_text())
            anchor = next((a for lo, hi, a in chunk_cache[src] if lo <= d["line"] <= hi), None)
            self.where[d["name"]] = (src, d["line"], anchor)
        self.decl = {d["name"]: d for d in decls}
        # each declaration's docstring, if it has one
        self.doc: dict[str, str] = {}
        for src in chunk_cache:
            prev = None
            for kind, content, first in chunks(src.read_text()):
                if kind == "code" and prev is not None:
                    names = self.in_lines(src, first, first + content.count("\n"))
                    # the structure, not the lemmas Lean generates for it (`FPS.ext`)
                    names = [n for n in names if not any(n.startswith(m + ".") for m in names)]
                    if names:
                        self.doc[names[0]] = prev
                prev = content if kind == "doc" else None
        self.rel = {r: {d["name"]: [u for u in d[r] if u in self.where] for d in decls}
                    for r in self.FORWARD}
        # definitions unfolded silently, seen in the goal states
        for info in infos.values():
            for s in info["steps"]:
                if s["kind"] in UNFOLDING_TACTICS and s["decl"] in self.where:
                    gone = set(s["beforeConsts"]) - set(s["afterConsts"])
                    for c in sorted(gone):
                        if c in self.where and c != s["decl"] and \
                                c not in self.rel["unfolds"][s["decl"]] and not self.is_fact(decls, c):
                            self.rel["unfolds"][s["decl"]].append(c)
        # facts from outside the book that a proof names explicitly
        self.external: dict[str, list[dict]] = {n: [] for n in self.where}
        for info in infos.values():
            for r in info["refs"]:
                if r["hover"]:
                    self.hover.setdefault(r["name"], r["hover"])
                if r["decl"] in self.external and r["isTheorem"] and r["name"] \
                        and not r["name"].startswith("Nancago.") \
                        and all(x["name"] != r["name"] for x in self.external[r["decl"]]):
                    self.external[r["decl"]].append(r)
        self.reverse = {r: {n: [] for n in self.where} for r in self.REVERSE}
        for r in self.REVERSE:
            for n, targets in self.rel[r].items():
                for u in targets:
                    self.reverse[r][u].append(n)

    _facts: set[str] | None = None

    def is_fact(self, decls: list[dict], name: str) -> bool:
        if self._facts is None:
            self._facts = {d["name"] for d in decls if d["fact"]}
        return name in self._facts

    def order(self, names) -> list[str]:
        return sorted(set(names), key=lambda n: (str(self.where[n][0]), self.where[n][1], n))

    def in_lines(self, src: Path, lo: int, hi: int) -> list[str]:
        return self.order(n for n, (f, line, _) in self.where.items()
                          if f == src and lo <= line <= hi)

    def href(self, name: str, from_src: Path) -> str | None:
        src, _, anchor = self.where[name]
        if anchor is None:
            return None
        page = "" if src == from_src else os.path.relpath(page_path(src), page_path(from_src).parent)
        return f"{page}#{anchor}"

    def link(self, name: str, page: "Page") -> str:
        label = f"<code>{esc(short(name))}</code>"
        target = self.href(name, page.src)
        hover = self.hover.get(name)
        h = f' data-h="{page.hid(tidy_hover(hover))}"' if hover else ""
        if target is None:
            return f"<span{h}>{label}</span>"
        where = self.section_of(name, page.src)
        badge = f' <small class="sec">{esc(where)}</small>' if where else ""
        return f'<a class="r" href="{esc(target)}"{h}>{label}{badge}</a>'

    def section_of(self, name: str, from_src: Path) -> str | None:
        """Where a declaration lives, as a short label (`§4`, or `II §4` from another
        chapter, or the page's name), if that is not the page being read."""
        src = self.where[name][0]
        if src == from_src:
            return None
        sec = re.match(r"S(\d+)_", src.name)
        if not sec:
            return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", src.stem)
        ch = re.fullmatch(r"Ch(\d+)", src.parent.name)
        same = src.parent == from_src.parent
        return f"§{int(sec[1])}" if same or not ch else f"{roman(int(ch[1]))} §{int(sec[1])}"

    def external_link(self, ref: dict, page: "Page") -> str:
        url = source_url(ref["module"], ref["defLine"])
        label = f"<code>{esc(ref['name'])}</code>"
        h = f' data-h="{page.hid(tidy_hover(ref["hover"]))}"'
        cls = library_class(ref["module"])
        return f'<a class="{cls}" href="{esc(url)}"{h}>{label}</a>' if url else label

    def footer(self, page: "Page", lo: int, hi: int) -> str | None:
        """The links under a code block, for the declarations made in lines lo..hi."""
        names = self.in_lines(page.src, lo, hi)
        out = []
        for n in names:
            who = f"<code>{esc(short(n))}</code> " if len(names) > 1 else ""
            links = lambda ns: ", ".join(self.link(x, page) for x in self.order(ns))
            fwd = [f"<b>{label}:</b> {links(self.rel[r][n])}"
                   for r, label in self.FORWARD.items() if self.rel[r][n]]
            if self.external[n]:
                fwd.append("<b>Uses from Mathlib:</b> "
                           + ", ".join(self.external_link(x, page) for x in self.external[n]))
            rev_short, rev_long = [], []
            for r, label in self.REVERSE.items():
                ns = self.reverse[r][n]
                if 0 < len(ns) <= SHORT_LIST:
                    rev_short.append(f"<b>{label}:</b> {links(ns)}")
                elif ns:
                    rev_long.append((label, ns))
            lines = [" · ".join(fwd)] if fwd else []
            if rev_short:
                lines.append(" · ".join(rev_short))
            if lines:
                out.append(f'<div class="deps">{who}' + "<br>".join(lines) + "</div>")
            for label, ns in rev_long:
                out.append(f'<details class="deps"><summary>{who}<b>{label}</b> ({len(ns)})'
                           f"</summary>{links(ns)}</details>")
        return "\n".join(out) if out else None


# ---------------------------------------------------------------- pages

def page_path(src: Path) -> Path:
    return OUT / src.relative_to(SRC).with_suffix(".html")


def esc(text: str) -> str:
    return (text.replace("&", "&amp;").replace('"', "&quot;")
            .replace("<", "&lt;").replace(">", "&gt;"))


class Page:
    """One output page: its source, and its table of hover texts. Each distinct hover
    text is stored once per page and referred to by number (`data-h`)."""

    def __init__(self, src: Path | None, out: Path):
        self.src, self.out = src, out
        self.hovers: list[str] = []
        self._ids: dict[str, int] = {}
        # the page as plain Markdown, for copying: prose as written, and `None` for
        # each code block (the browser takes its text from the page)
        self.plain: list[str | None] = []
        self.headings: list[tuple[int, str, str]] = []  # (depth, label, anchor)

    def hid(self, text: str) -> int:
        if text not in self._ids:
            self._ids[text] = len(self.hovers)
            self.hovers.append(text)
        return self._ids[text]

    def rel(self, target: Path) -> str:
        return os.path.relpath(target, self.out.parent)


# ---------------------------------------------------------------- code

KEYWORDS = re.compile(
    r"(?<![\w.'’])(theorem|lemma|def|abbrev|example|instance|class|structure|inductive|"
    r"where|by|fun|have|let|show|from|calc|match|with|if|then|else|do|return|at|in|"
    r"namespace|section|end|variable|open|scoped|import|public|module|noncomputable|omit|"
    r"private|protected|deriving|extends|mutual|termination_by|decreasing_by)(?![\w.'’])"
)


def code_text(text: str) -> str:
    """Escape plain code text, marking keywords."""
    return KEYWORDS.sub(r"<b>\1</b>", esc(text))


def code_line(line: str, refs: list[dict], graph: "Graph", page: Page) -> str:
    """One source line as HTML: each name links to its definition (in the book, or in
    Lean's or Mathlib's source) with its signature on hover; local variables show their
    type on hover; `--` comments are marked as comments."""
    comment = line.find("--")
    code, rest = (line, "") if comment < 0 else (line[:comment], line[comment:])
    out, col = [], 0
    # An anonymous constructor `⟨a, b⟩` elaborates to e.g. `Exists.intro a b`, and Lean
    # records that constructor as spanning the whole bracket. Link just the two brackets,
    # so the names inside keep their own links.
    split = []
    for r in refs:
        if code[r["col"]:r["col"] + 1] == "⟨" and code[r["endCol"] - 1:r["endCol"]] == "⟩":
            split += [{**r, "endCol": r["col"] + 1}, {**r, "col": r["endCol"] - 1}]
        else:
            split.append(r)
    for r in sorted(split, key=lambda r: (r["col"], -r["endCol"])):
        if r["col"] < col or r["endCol"] > len(code):
            continue  # overlapping, or inside a comment
        out.append(code_text(code[col:r["col"]]))
        word = esc(code[r["col"]:r["endCol"]])
        h = page.hid(tidy_hover(r["hover"])) if r["hover"] else None
        data = f' data-h="{h}"' if h is not None else ""
        href, cls = None, None
        if r["name"].startswith("Nancago.") and r["name"] in graph.where:
            href, cls = graph.href(r["name"], page.src), "r"
        elif r["name"] and not r["name"].startswith("Nancago."):
            href, cls = source_url(r["module"], r["defLine"]), library_class(r["module"])
        if href:
            kind = f' class="{cls}"' if cls != "r" else ""
            out.append(f'<a{kind} href="{esc(href)}"{data}>{word}</a>')
        else:
            out.append(f"<var{data}>{word}</var>")
        col = r["endCol"]
    out.append(code_text(code[col:]))
    if rest:
        out.append(f"<i>{esc(rest)}</i>")
    return "".join(out)


def code_block(numbered: list[tuple[int, str]], notes: dict[int, list[str]],
               refs: dict[int, list[dict]], graph: "Graph", page: Page) -> str | None:
    """Lines of Lean as a <pre> block, each tactic line followed by its goal state."""
    numbered = list(numbered)
    while numbered and not numbered[0][1].strip():
        numbered.pop(0)
    while numbered and not numbered[-1][1].strip():
        numbered.pop()
    if not numbered:
        return None
    out = []
    for n, ln in numbered:
        out.append(code_line(ln, refs.get(n, []), graph, page) + "\n")
        if n in notes:
            out.append('<span class="gs">' + "\n".join(esc(x) for x in notes[n]) + "\n</span>")
    return '<pre class="lean">' + "".join(out).rstrip("\n") + "</pre>"


# ---------------------------------------------------------------- prose

MODIFIER = re.compile(r"^(omit|include|set_option)\b.*\bin\s*$")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([^\s:(\[{]+)",
    re.M,
)

# Math in prose: `$…$`, `$$…$$`, and (in hand-written Markdown) GitHub's $`…`$ and
# ```math fences. Code spans and other fences are left alone.
MATH_TOKEN = re.compile(
    r"(?P<gh>\$`(?P<ghm>[^`\n]+)`\$)"
    r"|(?P<fence>```math\n(?P<fm>.*?)\n```)"
    r"|(?P<keep>```.*?```|`[^`\n]*`)"
    r"|\$\$(?P<disp>.*?)\$\$"
    r"|\$(?P<inl>[^$\n]+?)\$",
    re.S,
)
PLACEHOLDER = re.compile(r"MATHX([ID])(\d+)X")


def protect_math(text: str, math: list[tuple[str, bool]]) -> str:
    """Replace each formula by a placeholder that Markdown leaves alone, recording it in
    `math`; `restore_math` puts it back after Markdown has run."""
    def sub(m: re.Match) -> str:
        if m["keep"] is not None:
            return m["keep"]
        if m["inl"] is not None or m["gh"] is not None:
            tex, display = m["inl"] if m["inl"] is not None else m["ghm"], False
        else:
            tex, display = m["disp"] if m["disp"] is not None else m["fm"], True
        math.append((" ".join(tex.split()), display))
        return f"MATHX{'D' if display else 'I'}{len(math) - 1}X"
    return MATH_TOKEN.sub(sub, text)


def restore_math(html: str, math: list[tuple[str, bool]]) -> str:
    def sub(m: re.Match) -> str:
        tex, display = math[int(m[2])]
        return f'<span class="math{" display" if display else ""}">{esc(tex)}</span>'
    return PLACEHOLDER.sub(sub, html)


def slug(text: str) -> str:
    text = re.sub(r"\$`.*?`\$|\$[^$]*\$|`", "", text).lower()
    return re.sub(r"[^a-z0-9]+", "-", text).strip("-") or "section"


def first_sentence(doc: str) -> str:
    """The first sentence of a docstring, on one line, for the contents list."""
    para = " ".join(doc.split("\n\n")[0].split("$$")[0].split())
    for m in re.finditer(r"\.(\s|$)", para):
        # not inside math, and not an abbreviation such as "(p. 6)" or "e.g."
        if para[: m.start()].count("$") % 2 == 0 and \
                not re.search(r"\b(pp?|e\.g|i\.e|cf|ed|Ch)$", para[: m.start()]):
            return para[: m.start() + 1]
    return para


def with_headings(text: str, toc: list) -> str:
    """Give each `##`/`###` heading an anchor, and record it in `toc`. Headings inside
    fenced code are left alone."""
    out, fenced = [], False
    for ln in text.split("\n"):
        if ln.startswith("```"):
            fenced = not fenced
        m = None if fenced else re.match(r"^(##|###) (.*)", ln)
        if m:
            anchor = slug(m[2])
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


# ---------------------------------------------------------------- weaving

def weave(src: Path, graph: Graph) -> tuple[Page, list[tuple[str, str]]]:
    """A source file as a list of parts: ("md", Markdown prose) or ("html", code)."""
    page = Page(src, page_path(src))
    text = src.read_text()
    info = graph.infos[src]
    notes = annotations(info["steps"], text.split("\n"))
    refs: dict[int, list[dict]] = {}
    for r in info["refs"]:
        refs.setdefault(r["line"], []).append(r)
    body = []  # [kind, rendered, declared name or None]
    carry: list[tuple[int, str]] = []  # an `omit … in` line waiting for its declaration
    for kind, content, first_line in chunks(text):
        if kind == "code":
            numbered = carry + list(enumerate(content.split("\n"), start=first_line))
            carry = []
            # `omit [h] in` must precede a declaration's docstring in Lean, but belongs
            # with the declaration's code when reading
            while numbered and not numbered[-1][1].strip():
                numbered.pop()
            if numbered and MODIFIER.match(numbered[-1][1]):
                carry = [numbered.pop()]
            rendered = code_block(numbered, notes, refs, graph, page)
            decl = DECL.search(content)
            deps = graph.footer(page, first_line, first_line + content.count("\n"))
            if rendered and deps:
                rendered += "\n" + deps
            body.append(["code", rendered, decl[1] if decl else None])
        else:
            body.append([kind, content.strip("\n"), None])
    body = [b for b in body if b[1] and b[1].strip()]
    # The `import` header precedes the module docstring in Lean, but the chapter
    # title should come first when reading, so swap them.
    if len(body) >= 2 and body[0][0] == "code" and body[1][0] == "prose":
        body[0], body[1] = body[1], body[0]
    # A `## Appendix: …` section (the lemmas Lang uses without comment) must come
    # before its uses in Lean, but reads better after the section, so move each such
    # section (up to the next `##` heading) to the end of the page.
    main_body, appendix, moving = body[:1], [], False
    for b in body[1:]:
        if b[0] == "prose" and re.search(r"^## ", b[1], re.M):
            moving = b[1].lstrip().startswith("## Appendix")
        (appendix if moving else main_body).append(b)
    body = main_body + appendix

    # Anchors for headings and named declarations, collected into a contents list
    # that goes before the first `##` heading of the opening prose.
    intro, _, rest = body[0][1].partition("\n## ")
    head_rest = ("## " + rest) if rest else ""
    page.plain = [PLAIN_PREFACE.format(src=src.relative_to(ROOT), tag=toolchain_tag())]
    page.plain += [content if kind != "code" else None for kind, content, _ in body]
    toc: list = []
    parts: list[tuple[str, str]] = []
    if head_rest:
        parts.append(("md", with_headings(head_rest, toc)))
    for i, (kind, content, decl) in enumerate(body[1:], start=1):
        if kind in ("prose", "doc"):
            parts.append(("md", with_headings(content, toc)))
        else:
            if decl:
                anchor = "decl-" + slug(decl)
                prev = body[i - 1]
                label = first_sentence(prev[1]) if prev[0] == "doc" else ""
                toc.append((None, (decl, label), anchor))
                # anchor the docstring, if any, so the link lands on the explanation
                tag = ("html", f'<a id="{anchor}"></a>')
                if prev[0] == "doc" and parts:
                    parts.insert(len(parts) - 1, tag)
                else:
                    parts.append(tag)
            parts.append(("html", content))
    page.headings = [t for t in toc if t[0] is not None]
    rel_src = src.relative_to(ROOT)
    footer = (f'<hr><p class="source">Source: <a href="{esc(page.rel(src))}"><code>{rel_src}'
              "</code></a>, checked by Lean. Under each tactic line, in grey, is the goal "
              "state Lean computed there.</p>")
    return page, [("md", intro), ("md", contents(toc)), *parts, ("html", footer)]


PLAIN_PREFACE = (
    "> From Nancago (`{src}`), a literate formalization of textbook mathematics, "
    "checked by Lean 4 and Mathlib (`{tag}`). Prose is Markdown with `$…$` math; code is "
    "Lean 4. Where present, the `--` comment lines under a tactic show the goal state Lean "
    "computed at that point."
)


def readme_page() -> tuple[Page, list[tuple[str, str]]]:
    """The README, as the site's front page."""
    page = Page(None, OUT / "index.html")
    return page, [("md", (ROOT / "README.md").read_text())]


# ---------------------------------------------------------------- chapter maps

TEX_PLAIN = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "Delta": "Δ", "varepsilon": "ε",
    "epsilon": "ε", "zeta": "ζ", "eta": "η", "theta": "θ", "lambda": "λ", "pi": "π",
    "varphi": "φ", "phi": "φ", "lvert": "|", "rvert": "|", "neq": "≠", "ne": "≠",
    "le": "≤", "ge": "≥", "leq": "≤", "geq": "≥", "to": "→", "mapsto": "↦", "infty": "∞",
    "cdot": "·", "cdots": "⋯", "ldots": "…", "in": "∈", "supset": "⊃", "subset": "⊂",
    "partial": "∂", "langle": "⟨", "rangle": "⟩", "sqrt": "√", "circ": "∘",
    "cos": "cos ", "sin": "sin ", "exp": "exp ", "log": "log ", "operatorname": "",
    "equiv": "≡", "dots": "…",
}


def plain_math(text: str) -> str:
    r"""Prose with its `$…$` math turned into plain text, roughly, for labels and hover
    text, which KaTeX does not typeset: `$\lvert z\rvert \le 1$` → `|z| ≤ 1`."""
    def tex(m: re.Match) -> str:
        s = re.sub(r"\\[,;! ]", " ", m[1])
        s = re.sub(r"\\[td]?frac\{([^{}]*)\}\{([^{}]*)\}", r"\1/\2", s)
        s = re.sub(r"\\pmod\{([^{}]*)\}", r"(mod \1)", s)
        s = re.sub(r"\\([A-Za-z]+)", lambda c: TEX_PLAIN.get(c[1], ""), s)
        s = re.sub(r"\\(.)", r"\1", s)
        return s.replace("{", "").replace("}", "").replace("  ", " ")
    return re.sub(r"\$\$?([^$]*)\$\$?", tex, text).replace("**", "").replace("*", "")


MAP_INTRO = """# Chapter {ch}: map of the chapter

Each box is a definition (in `code` type) or a named result of this chapter: one whose
explanation opens with its name in bold, such as **Theorem 4.1** or **Chain rule**.
Lang's numbered theorems are shaded. An arrow from one box to another means the second
**calls the first directly**: its proof cites it or unfolds it, or the definition is
built from it. Lemmas without a name are folded into the results that call them. Lang's
axioms for the complex numbers, and the calculus he assumes, are left out, since
nearly everything rests on them.

Point at a box to see what it calls (in blue, above it) and what calls it (in purple,
below it); click it to read it. A call is a *shortcut* when a longer chain of calls already leads to the same
place; the checkbox hides those.

{counts}
"""


def map_label(name: str, doc: str) -> tuple[str, str]:
    """A box's label, and its kind: `thm` (a numbered theorem), `fact`, or `def`."""
    if doc.startswith("**"):
        # the bold name, and a qualifier like ", cosine" or ", first part" after it
        m = re.match(r"\*\*(.+?)\*\*(,[^:.$*]{1,20}(?=:))?", doc, re.S)
        label = plain_math(m[1] + (m[2] or ""))
        label = re.sub(r"\s+", " ", label).strip().rstrip(".:")
        return label, "thm" if re.match(r"Theorem \d", label) else "fact"
    return map_name(name), "def"


def map_name(name: str) -> str:
    """A name without the book's namespaces: `…Ch01.LangComplex.HasDeriv.add` →
    `HasDeriv.add`."""
    return re.sub(r"^Nancago\.(Lang\.ComplexAnalysis\.)?(Ch\d+\.)?(LangComplex\.)?", "", name)


def wrap_label(label: str, width: int = 26) -> str:
    """Graphviz label text, broken into lines of about `width` characters."""
    lines, line = [], ""
    for word in label.split():
        if line and len(line) + 1 + len(word) > width:
            lines.append(line)
            line = word
        else:
            line = f"{line} {word}".strip()
    return "\\n".join(lines + [line]).replace('"', '\\"')


MAP_ROW = 5  # boxes in a row of a chapter map, at most, before it wraps


def map_layout(bands, pages, boxes, ids, edges, band) -> list[dict]:
    """Graphviz's layout of each band of a chapter map: its boxes, and the calls among
    them. Calls between bands are drawn afterwards: Graphviz would route each one
    around the bands in between, which makes the map very wide."""
    graphs = []
    for k, f in enumerate(bands):
        dot = ['digraph band {', 'rankdir=TB; nodesep=0.18; ranksep=0.3;',
               'node [shape=box, fontname="Helvetica", fontsize=10, height=0.28, '
               'margin="0.08,0.04"];']
        for n in pages[f]:
            label, kind, _, _ = boxes[n]
            font = ', fontname="Courier"' if kind == "def" else ""
            dot.append(f'{ids[n]} [label="{label}"{font}];')
        # boxes that would share a row (by their longest chain of calls within the
        # band) wrap after MAP_ROW of them, as Graphviz's `unflatten` does
        depth: dict[str, int] = {}
        for n in pages[f]:  # in source order, so callers come after what they call
            depth[n] = 1 + max((depth[a] for a, b in edges if b == n and a in depth),
                               default=-1)
        rows: dict[int, list[str]] = {}
        for n in pages[f]:
            rows.setdefault(depth[n], []).append(n)
        for row in rows.values():
            dot += [f"{ids[a]} -> {ids[b]} [style=invis];" for a, b in zip(row, row[MAP_ROW:])]
        dot += [f"{ids[a]} -> {ids[b]};" for a, b in sorted(edges) if band[a] == band[b] == k]
        graphs.append("\n".join(dot + ["}"]))
    out = subprocess.run(["node", "graph.mjs"], cwd=NODE, check=True, capture_output=True,
                         input=json.dumps(graphs), text=True).stdout
    return json.loads(out)


MAP_PAD, MAP_TITLE, MAP_GAP = 10.0, 22.0, 26.0  # band padding, title height, gap between


def map_svg(layouts, titles, boxes, ids, edges, shortcuts, band) -> str:
    """The map as SVG: the bands stacked in reading order and centred, from Graphviz's
    layouts. Colours are left to the stylesheet."""
    sizes = [tuple(float(v) for v in g["bb"].split(",")[2:]) for g in layouts]
    width = max(w for w, _ in sizes) + 2 * MAP_PAD
    fmt = lambda p: f"{p[0]:.1f},{p[1]:.1f}"
    box = {}  # id -> (x, y, w, h): centre and size
    routes = {}  # (tail id, head id) -> (spline points, arrow tip), within a band
    bands_svg, top = [], 0.0
    for k, (g, (w, h)) in enumerate(zip(layouts, sizes)):
        ox, oy = (width - w) / 2, top + MAP_TITLE  # where the band's layout goes
        pt = lambda x, y: (ox + float(x), oy + h - float(y))  # Graphviz's y axis points up
        bands_svg.append(
            f'<g class="band"><rect x="{ox - MAP_PAD:.1f}" y="{top:.1f}" '
            f'width="{w + 2 * MAP_PAD:.1f}" height="{h + MAP_TITLE + MAP_PAD:.1f}" rx="6"/>'
            f'<text x="{ox - MAP_PAD + 8:.1f}" y="{top + 15:.1f}">{esc(titles[k])}</text></g>')
        names = [o["name"] for o in g["objects"]]
        for o in g["objects"]:
            x, y = pt(*o["pos"].split(","))
            box[o["name"]] = (x, y, float(o["width"]) * 72, float(o["height"]) * 72)
        for e in g.get("edges", []):
            if "pos" not in e or e.get("style") == "invis":
                continue
            spec = e["pos"].split()
            tip = pt(*spec[0][2:].split(",")) if spec[0].startswith("e,") else None
            ps = [pt(*s.split(",")) for s in spec if not s[:2] in ("e,", "s,")]
            routes[names[e["tail"]], names[e["head"]]] = (ps, tip)
        top += h + MAP_TITLE + MAP_PAD + MAP_GAP
    height = top - MAP_GAP

    def arrow(tip, frm) -> str:
        """An arrowhead at `tip`, pointing away from `frm`."""
        dx, dy = tip[0] - frm[0], tip[1] - frm[1]
        r = math.hypot(dx, dy) or 1
        ux, uy, s = dx / r, dy / r, 5.5
        bx, by = tip[0] - ux * s, tip[1] - uy * s
        return (f'<polygon points="{fmt(tip)} {fmt((bx - uy * s / 2, by + ux * s / 2))} '
                f'{fmt((bx + uy * s / 2, by - ux * s / 2))}"/>')

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width:.0f} {height:.0f}" '
           f'width="{width:.0f}" height="{height:.0f}" role="img" '
           f'aria-label="Map of the chapter">', *bands_svg, '<g class="calls">']
    for a, b in sorted(edges, key=lambda e: (int(ids[e[0]][1:]), int(ids[e[1]][1:]))):
        cls = f"edge f{ids[a][1:]} t{ids[b][1:]}" + (" short" if (a, b) in shortcuts else "")
        if (ids[a], ids[b]) in routes:
            ps, tip = routes[ids[a], ids[b]]
            d = f"M{fmt(ps[0])}C" + " ".join(fmt(p) for p in ps[1:])
            head = arrow(tip, ps[-1]) if tip else ""
        else:  # between bands: from the bottom of one box to the top of the other
            xa, ya, _, ha = box[ids[a]]
            xb, yb, _, hb = box[ids[b]]
            p0, p3 = (xa, ya + ha / 2), (xb, yb - hb / 2 - 5.5)
            bend = max(24.0, (p3[1] - p0[1]) * 0.4)
            d = (f"M{fmt(p0)}C{fmt((p0[0], p0[1] + bend))} {fmt((p3[0], p3[1] - bend))} "
                 f"{fmt(p3)}")
            head = arrow((xb, yb - hb / 2), p3)
            cls += " far"
        out.append(f'<g class="{cls}"><path d="{d}"/>{head}</g>')
    out.append("</g>")
    for n, (label, kind, href, hover) in boxes.items():
        x, y, w, h = box[ids[n]]
        lines = label.replace('\\"', '"').split("\\n")
        text = "".join(f'<tspan x="{x:.1f}" y="{y + 3.5 + 12 * (i - (len(lines) - 1) / 2):.1f}">'
                       f"{esc(line)}</tspan>" for i, line in enumerate(lines))
        shape = (f'<rect x="{x - w / 2:.1f}" y="{y - h / 2:.1f}" width="{w:.1f}" '
                 f'height="{h:.1f}" rx="{0 if kind == "def" else 6}"/><text>{text}</text>')
        if href:
            shape = f'<a href="{esc(href)}">{shape}</a>'
        out.append(f'<g id="{ids[n]}" class="node {kind}" data-h="{hover}">{shape}</g>')
    out.append("</svg>")
    return "\n".join(out)


def chapter_map(chapter: Path, graph: Graph) -> tuple[Page, list[tuple[str, str]]]:
    """A page showing which definitions and named results of a chapter call which."""
    ch = roman(int(re.fullmatch(r"Ch(\d+)", chapter.name)[1]))
    src = chapter / "Map.lean"  # no such file: the page sits beside the chapter's
    page = Page(src, page_path(src))
    interfaces = {d["fieldOf"] for d in graph.decl.values()
                  if d["fieldOf"] and graph.decl[d["fieldOf"]]["class"]}

    def canon(n: str) -> str | None:
        """A field stands for its structure; an interface (a class with fields), an
        instance or a notation, for nothing."""
        n = graph.decl[n]["fieldOf"] or n
        d = graph.decl[n]
        return None if n in interfaces or d["instance"] or d["syntax"] else n

    def named(n: str) -> bool:
        return not graph.decl[n]["fact"] or graph.doc.get(n, "").startswith("**")

    calls = lambda n: {c for r in ("uses", "unfolds", "builtFrom") for u in graph.rel[r][n]
                       if (c := canon(u)) and c != n}
    home = [n for n, (f, _, _) in graph.where.items()
            if f.parent == chapter and re.match(r"S\d+_", f.name) and canon(n) == n and named(n)]
    nodes, edges = list(graph.order(home)), set()
    for a in nodes[: len(home)]:  # foreign boxes are appended as found, not expanded
        seen, todo = set(), sorted(calls(a))
        while todo:
            c = todo.pop()
            if c in seen:
                continue
            seen.add(c)
            if named(c):
                edges.add((c, a))
                if c not in nodes:
                    nodes.append(c)
            else:
                todo.extend(sorted(calls(c)))
    # shortcuts: calls that a longer chain of calls also makes
    out = {n: {b for a, b in edges if a == n} for n in nodes}
    def reaches(a: str, b: str) -> bool:
        todo, seen = sorted(x for x in out[a] if x != b), set()
        while todo:
            x = todo.pop()
            if x == b:
                return True
            if x not in seen:
                seen.add(x)
                todo.extend(out[x])
        return False
    shortcuts = {(a, b) for a, b in edges if reaches(a, b)}

    # one band per page, in reading order: what the chapter builds on first
    pages: dict[Path, list[str]] = {}
    for n in nodes:
        pages.setdefault(graph.where[n][0], []).append(n)
    bands = sorted(pages, key=lambda f: (f.parent == chapter, page_order(f)))
    ids = {n: f"n{k}" for k, n in enumerate(nodes)}
    band = {n: k for k, f in enumerate(bands) for n in pages[f]}
    titles, boxes = [], {}
    for f in bands:
        title = re.search(r"^# (.*)$", f.read_text(), re.M)[1]
        titles.append(plain_math(nav_title(title) if f.parent == chapter else title))
        for n in pages[f]:
            label, kind = map_label(n, graph.doc.get(n, ""))
            first = first_sentence(graph.doc[n]) if graph.doc.get(n) else ""
            hover = f"{map_name(n)} ({graph.section_of(n, src)})"
            boxes[n] = (wrap_label(label), kind, graph.href(n, src),
                        page.hid(hover + (" · " + plain_math(first) if first else "")))
    layouts = map_layout(bands, pages, boxes, ids, edges, band)
    svg = map_svg(layouts, titles, boxes, ids, edges, shortcuts, band)

    facts = sum(1 for n in nodes if graph.decl[n]["fact"])
    counts = (f"{len(nodes) - facts} definitions and {facts} named results; "
              f"{len(edges)} direct calls, of which {len(shortcuts)} are shortcuts.")
    intro = MAP_INTRO.format(ch=ch, counts=counts)
    toggle = ('<p class="map-tools"><label class="toggle"><input type="checkbox" '
              'id="hide-shortcuts"> hide shortcuts</label></p>')
    page.plain = [
        f"> From Nancago, a literate formalization of textbook mathematics, checked by Lean 4 "
        f"and Mathlib (`{toolchain_tag()}`). A map of Lang's *Complex Analysis*, Chapter "
        f"{ch}, generated from Lean's record of which declaration calls which.",
        intro,
        "## Calls\n\n" + "\n".join(
            f"- `{map_name(b)}` ({graph.section_of(b, src) or ''}) calls: " + ", ".join(
                f"`{map_name(a)}`" + ("" if (a, b) not in shortcuts else " (shortcut)")
                for a in graph.order(a for a, x in edges if x == b))
            for b in nodes if any(x == b for _, x in edges)),
    ]
    return page, [("md", intro), ("html", toggle), ("html", f'<div class="map">{svg}</div>')]


def title_of(parts: list[tuple[str, str]]) -> str:
    m = re.search(r"^# (.*)$", parts[0][1], re.M)
    return re.sub(r"[*`]", "", m[1]).strip() if m else "Nancago"


def run_node(markdown: list[str], math: list[tuple[str, bool]]) -> list[str]:
    """Markdown to HTML, and a check of every formula, in Node (`scripts/render.mjs`)."""
    if not (NODE / "node_modules").exists():
        print("installing the pinned Node packages (npm ci)…", file=sys.stderr)
        subprocess.run(["npm", "ci", "--ignore-scripts", "--no-audit", "--no-fund"],
                       cwd=NODE, check=True, capture_output=True)
    out = subprocess.run(
        ["node", "render.mjs"], cwd=NODE, check=True, capture_output=True, text=True,
        input=json.dumps({"markdown": markdown, "math": [list(m) for m in math]}),
    ).stdout
    result = json.loads(out)
    if result["mathErrors"]:
        raise SystemExit("KaTeX cannot typeset:\n  " + "\n  ".join(
            f"{math[i][0][:80]}  ({msg})" for i, msg in result["mathErrors"]))
    return result["html"]


def local_links(html: str, page: Page) -> str:
    """Links between pages are written to the `.md` or `.html` of the target; the README
    writes them relative to the repository root, as `site/…`."""
    def sub(m: re.Match) -> str:
        url = m[1]
        if re.match(r"^[a-z]+:|^#", url):
            return m[0]
        url = re.sub(r"\.md(?=$|#)", ".html", url)
        if page.src is None:  # the README
            url = url[len("site/"):] if url.startswith("site/") else "../" + url
        return f'href="{url}"'
    return re.sub(r'href="([^"]*)"', sub, html)


def dir_label(d: str) -> str:
    """`Ch01` → `Chapter 1`, `ComplexAnalysis` → `Complex Analysis`."""
    if m := re.fullmatch(r"Ch(\d+)", d):
        return f"Chapter {int(m[1])}"
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", d)


def inline_label(text: str) -> str:
    """A heading as HTML, for the sidebar: code spans and math kept, other Markdown
    marks dropped."""
    out = []
    for m in re.finditer(r"`([^`]*)`|\$([^$]*)\$|([^`$]+)", text):
        if m[1] is not None:
            out.append(f"<code>{esc(m[1])}</code>")
        elif m[2] is not None:
            out.append(f'<span class="math">{esc(m[2])}</span>')
        else:
            out.append(esc(m[3].replace("*", "")))
    return "".join(out)


def nav_title(title: str) -> str:
    """A page's title for the sidebar, where it sits under its chapter:
    `Chapter I, §6. The Cauchy–Riemann Equations` → `§6 The Cauchy–Riemann Equations`."""
    m = re.match(r"Chapter [IVXLC]+, (§\d+)\. (.*)", title)
    if m:
        return f"{m[1]} {m[2]}"
    m = re.match(r"Chapter [IVXLC]+: (.*)", title)
    return m[1][0].upper() + m[1][1:] if m else title


def nav(pages: list[tuple[Page, str]], current: Page) -> str:
    """The contents of the whole site, as a nested list."""
    out, open_dirs = ['<ul>'], []
    for p, title in pages:
        if p.src is None:
            continue
        title = nav_title(title)
        dirs = list(p.src.relative_to(SRC).parent.parts)
        while open_dirs and open_dirs != dirs[: len(open_dirs)]:
            out.append("</ul></li>")
            open_dirs.pop()
        while len(open_dirs) < len(dirs):
            d = dirs[len(open_dirs)]
            out.append(f'<li class="dir"><span>{esc(dir_label(d))}</span><ul>')
            open_dirs.append(d)
        if p is not current:
            out.append(f'<li><a href="{esc(current.rel(p.out))}">{esc(title)}</a></li>')
            continue
        # the page being read: its headings too, to move around within it
        out.append(f'<li class="here"><a href="#">{esc(title)}</a>')
        if p.headings:
            out.append('<ul class="sub">')
            for depth, label, anchor in p.headings:
                out.append(f'<li class="h{depth + 2}"><a href="#{esc(anchor)}">'
                           f"{inline_label(label)}</a></li>")
            out.append("</ul>")
        out.append("</li>")
    out += ["</ul></li>"] * len(open_dirs) + ["</ul>"]
    return "".join(out)


CSP = ("default-src 'none'; script-src 'self'; style-src 'self'; "
       "style-src-attr 'unsafe-inline'; font-src 'self'; img-src 'self' data:; "
       "base-uri 'none'; form-action 'none'")


def html_page(page: Page, title: str, body: str, navigation: str) -> str:
    a = lambda f: esc(page.rel(OUT / "assets" / f))
    hovers = json.dumps(page.hovers, ensure_ascii=False).replace("</", "<\\/")
    up = '<a class="up" href="#contents">↑ contents</a>' if 'id="contents"' in body else ""
    goals = ('<label class="toggle"><input type="checkbox" id="show-goals" checked> goal states'
             '</label>') if 'class="lean' in body else ""
    plain = ""
    if page.plain:
        data = json.dumps(page.plain, ensure_ascii=False).replace("</", "<\\/")
        plain = f'\n<script type="application/json" id="plain">{data}</script>'
    return f"""<!doctype html>
<!-- Generated by scripts/weave.py. Edit the source, not this file. -->
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="{CSP}">
<title>{esc(re.sub(r"[$`*]", "", title))}</title>
<link rel="stylesheet" href="{a("katex/katex.min.css")}">
<link rel="stylesheet" href="{a("nancago.css")}">
<script defer src="{a("katex/katex.min.js")}"></script>
<script defer src="{a("nancago.js")}"></script>
</head>
<body>
<header class="bar">
<a class="home" href="{esc(page.rel(OUT / "index.html"))}">Nancago</a>
<span class="tools">{up}{goals}</span>
</header>
<div class="layout">
<nav class="side" aria-label="Contents of the site">{navigation}</nav>
<main>
{body}
</main>
</div>
<script type="application/json" id="hovers">{hovers}</script>{plain}
</body>
</html>
"""


def static_assets() -> dict[Path, bytes]:
    """Our stylesheet and script, and KaTeX (its stylesheet, script, fonts and license),
    copied from the npm package that the lockfile pins."""
    files = {OUT / "assets" / f.name: f.read_bytes() for f in ASSETS.iterdir()}
    katex = NODE / "node_modules" / "katex"
    for f in ["dist/katex.min.css", "dist/katex.min.js", "LICENSE"]:
        files[OUT / "assets" / "katex" / Path(f).name] = (katex / f).read_bytes()
    for f in (katex / "dist" / "fonts").glob("*.woff2"):
        files[OUT / "assets" / "katex" / "fonts" / f.name] = f.read_bytes()
    return files


def page_order(src: Path) -> tuple:
    """Reading order: at each level, files before directories; the Primer first."""
    parts = src.relative_to(SRC).parts
    key = []
    for i, part in enumerate(parts):
        is_file = i == len(parts) - 1
        key.append((0 if is_file else 1, 0 if part == "Primer.lean" else 1, part))
    return tuple(key)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="verify site/ is up to date")
    args = ap.parse_args()

    decls = dependencies()  # builds the book first, which elaboration needs
    sources = sorted(SRC.rglob("*.lean"), key=page_order)
    graph = Graph(decls, {src: elab_info(src) for src in sources})
    chapters = sorted({s.parent for s in sources if re.fullmatch(r"Ch\d+", s.parent.name)})
    woven = [readme_page()] + sorted(
        [weave(src, graph) for src in sources] + [chapter_map(ch, graph) for ch in chapters],
        key=lambda w: page_order(w[0].src))

    # one Node run renders the Markdown of every page and checks every formula
    math: list[tuple[str, bool]] = []
    markdown = [protect_math(t, math) for _, parts in woven for kind, t in parts if kind == "md"]
    html = iter(run_node(markdown, math))
    pages = [(page, title_of(parts)) for page, parts in woven]
    expected: dict[Path, bytes] = static_assets()
    for (page, parts), (_, title) in zip(woven, pages):
        body = "\n".join(next(html) if kind == "md" else t for kind, t in parts)
        body = local_links(restore_math(body, math), page)
        expected[page.out] = html_page(page, title, body, nav(pages, page)).encode()

    existing = {p for p in OUT.rglob("*") if p.is_file()} if OUT.exists() else set()
    stale = sorted(existing - expected.keys())
    changed = sorted(p for p, b in expected.items() if not p.exists() or p.read_bytes() != b)

    if args.check:
        for p in stale + changed:
            print(f"out of date: {p.relative_to(ROOT)}")
        return 1 if stale or changed else 0

    for p in stale:
        p.unlink()
    for p in changed:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(expected[p])
        print(f"wove {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())


