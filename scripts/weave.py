#!/usr/bin/env python3
"""Weave literate Lean sources into Markdown, in the spirit of Knuth's WEB.

Each `Nancago/**/*.lean` file is the single source of truth: Lean checks the code,
and this script renders it for human readers as `book/**/*.md`.

  * `/-! ... -/` (module/section doc comments) become Markdown prose.
  * `/-- ... -/` (declaration docstrings) become prose placed just above their code.
  * Everything else becomes Lean code, as <pre> HTML in which every name links to its
    definition and shows its type on hover (GitHub allows no links in ```lean blocks).
  * Under each declaration, links to the declarations it is about, unfolds and uses,
    and to those that use it, from Lean (`scripts/Deps.lean`, `scripts/GoalStates.lean`).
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


def tidy_hover(text: str) -> str:
    """Hover text: drop the book's long namespace prefixes and universe levels."""
    text = re.sub(r"Nancago\.Lang\.ComplexAnalysis\.(Ch\d+\.)?", "", text)
    text = re.sub(r"Nancago\.", "", text)
    text = re.sub(r"\.\{[^}]*\}", "", text)
    text = " ".join(text.split())
    return text if len(text) <= 300 else text[:297] + "…"


def attr(text: str) -> str:
    return (text.replace("&", "&amp;").replace('"', "&quot;")
            .replace("<", "&lt;").replace(">", "&gt;"))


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
        return sorted(set(names), key=lambda n: (str(self.where[n][0]), self.where[n][1]))

    def in_lines(self, src: Path, lo: int, hi: int) -> list[str]:
        return self.order(n for n, (f, line, _) in self.where.items()
                          if f == src and lo <= line <= hi)

    def href(self, name: str, from_src: Path) -> str | None:
        src, _, anchor = self.where[name]
        if anchor is None:
            return None
        page = "" if src == from_src else os.path.relpath(
            OUT / src.relative_to(SRC).with_suffix(".md"), (OUT / from_src.relative_to(SRC)).parent)
        return f"{page}#{anchor}"

    def link(self, name: str, from_src: Path) -> str:
        label = f"`{short(name)}`"
        target = self.href(name, from_src)
        if target is None:
            return label
        hover = self.hover.get(name)
        title = f' "{tidy_hover(hover).replace(chr(34), chr(39))}"' if hover else ""
        return f"[{label}]({target}{title})"

    def external_link(self, ref: dict) -> str:
        url = source_url(ref["module"], ref["defLine"])
        label = f"`{ref['name']}`"
        title = tidy_hover(ref["hover"]).replace('"', "'")
        return f'[{label}]({url} "{title}")' if url else label

    def footer(self, src: Path, lo: int, hi: int) -> str | None:
        """The links under a code block, for the declarations made in lines lo..hi."""
        names = self.in_lines(src, lo, hi)
        out = []
        for n in names:
            who = f"`{short(n)}` " if len(names) > 1 else ""
            links = lambda ns: ", ".join(self.link(x, src) for x in self.order(ns))
            fwd = [f"**{label}:** {links(self.rel[r][n])}"
                   for r, label in self.FORWARD.items() if self.rel[r][n]]
            if self.external[n]:
                fwd.append("**Uses from Mathlib:** "
                           + ", ".join(self.external_link(x) for x in self.external[n]))
            rev_short, rev_long = [], []
            for r, label in self.REVERSE.items():
                ns = self.reverse[r][n]
                if 0 < len(ns) <= SHORT_LIST:
                    rev_short.append(f"**{label}:** {links(ns)}")
                elif ns:
                    rev_long.append((label, ns))
            lines = [" · ".join(fwd)] if fwd else []
            if rev_short:
                lines.append(" · ".join(rev_short))
            if lines:
                out.append("<sub>" + who + "<br>".join(lines) + "</sub>")
            for label, ns in rev_long:
                tag = f"<code>{short(n)}</code> " if who else ""  # no Markdown in HTML blocks
                out.append(f"<details><summary><sub>{tag}<b>{label}</b> ({len(ns)})"
                           f"</sub></summary>\n\n<sub>{links(ns)}</sub>\n\n</details>")
        return "\n\n".join(out) if out else None


# ---------------------------------------------------------------- weaving

KEYWORDS = re.compile(
    r"(?<![\w.'’])(theorem|lemma|def|abbrev|example|instance|class|structure|inductive|"
    r"where|by|fun|have|let|show|from|calc|match|with|if|then|else|do|return|at|in|"
    r"namespace|section|end|variable|open|scoped|import|public|module|noncomputable|omit|"
    r"private|protected|deriving|extends|mutual|termination_by|decreasing_by)(?![\w.'’])"
)


def html_text(text: str) -> str:
    """Escape plain code text for <pre>, with keywords in bold."""
    text = text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    return KEYWORDS.sub(r"<b>\1</b>", text)


def code_line(line: str, refs: list[dict], graph: "Graph", src: Path) -> str:
    """One source line as HTML: each name links to its definition (in the book, or in
    Lean's or Mathlib's source) with its signature as hover text; local variables show
    their type on hover; `--` comments are in italics."""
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
    refs = split
    for r in sorted(refs, key=lambda r: (r["col"], -r["endCol"])):
        if r["col"] < col or r["endCol"] > len(code):
            continue  # overlapping, or inside a comment
        out.append(html_text(code[col:r["col"]]))
        word = html_text(code[r["col"]:r["endCol"]]).replace("<b>", "").replace("</b>", "")
        title = attr(tidy_hover(r["hover"]))
        href = None
        if r["name"].startswith("Nancago.") and r["name"] in graph.where:
            href = graph.href(r["name"], src)
        elif r["name"] and not r["name"].startswith("Nancago."):
            href = source_url(r["module"], r["defLine"])
        if href:
            out.append(f'<a href="{attr(href)}" title="{title}">{word}</a>')
        else:
            out.append(f'<span title="{title}">{word}</span>')
        col = r["endCol"]
    out.append(html_text(code[col:]))
    if rest:
        out.append("<i>" + rest.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;") + "</i>")
    return "".join(out)


def code_block(numbered: list[tuple[int, str]], notes: dict[int, list[str]],
               refs: dict[int, list[dict]], graph: "Graph", src: Path) -> str | None:
    """Numbered lines of Lean as a <pre> block: GitHub cannot put links inside ```lean
    blocks, but keeps <a>, <span title>, <b> and <i> inside <pre>."""
    numbered = list(numbered)
    while numbered and not numbered[0][1].strip():
        numbered.pop(0)
    while numbered and not numbered[-1][1].strip():
        numbered.pop()
    if not numbered:
        return None
    out = []
    for n, ln in numbered:
        out.append(code_line(ln, refs.get(n, []), graph, src))
        out.extend(code_line(note, [], graph, src) for note in notes.get(n, []))
    return "<pre>\n" + "\n".join(out) + "\n</pre>"


MODIFIER = re.compile(r"^(omit|include|set_option)\b.*\bin\s*$")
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
    stripped = re.sub(r"```.*?```|<pre>.*?</pre>|\$\$.*?\$\$|\$`.*?`\$|`[^`\n]*`", "", md,
                      flags=re.S)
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
            rendered = code_block(numbered, notes, refs, graph, src)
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

    decls = dependencies()  # builds the book first, which elaboration needs
    sources = sorted(SRC.rglob("*.lean"))
    graph = Graph(decls, {src: elab_info(src) for src in sources})
    expected = {
        OUT / src.relative_to(SRC).with_suffix(".md"): weave(src, graph)
        for src in sources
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
