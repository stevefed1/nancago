"""Reading Lean source as text, without Lean: comments, imports and declarations.

Shared by the scripts in this folder, which study the RH proofs (docs/plans/RH-Audit.md)
without building them. Everything here is an approximation of what Lean's parser does,
good enough for maps and searches; where it matters, check against Lean.
"""

import pathlib
import re

ROOT = pathlib.Path('/home/ubuntu/rh')
TREES = {
    'terse': ROOT / 'grh-lean/grh-compact',
    'readable': ROOT / 'grh-lean/grh',
    'community': ROOT / 'community',
    'tauceti': ROOT / 'deps/TauCeti',
}


def tree(arg):
    """A tree given by its short name (see TREES) or by a path."""
    return TREES.get(arg, pathlib.Path(arg))


IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)


def modules(src):
    """Module name -> path, for every `.lean` file under `src`."""
    src = pathlib.Path(src)
    return {'.'.join(f.relative_to(src).with_suffix('').parts): f for f in sorted(src.rglob('*.lean'))}


def imports(text):
    return IMPORT.findall(text)


def blank_comments(text, keep_docs=False):
    """`text` with comments and string literals replaced by spaces (newlines kept, so line
    numbers and columns survive). Block comments nest, as in Lean. With `keep_docs`, doc
    comments (`/-- -/`, `/-! -/`) are kept."""
    out, i, n = list(text), 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out[i:j] = ' ' * (j - i)
            i = j
        elif text.startswith('/-', i):
            doc = text.startswith('/--', i) or text.startswith('/-!', i)
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if not (doc and keep_docs):
                out[i:j] = [ch if ch == '\n' else ' ' for ch in text[i:j]]
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out[i + 1:j] = [ch if ch == '\n' else ' ' for ch in text[i + 1:j]]
            i = j + 1
        elif c == "'" and i + 2 < n and text[i + 2] == "'" and not (i and _ident_char(text[i - 1])):
            i += 3  # a character literal such as 'a'
        else:
            i += 1
    return ''.join(out)


def _ident_char(ch):
    return ch.isalnum() or ch in "_'!?." or '₀' <= ch <= 'ₜ'


# An identifier: Lean allows letters (any script), digits, `_`, `'`, `!`, `?`, subscripts, and
# dots between components. «guillemets» are rare enough here to ignore.
IDENT = re.compile(r"(?<![\w'.])([^\W\d][\w'!?₀-ₜ]*(?:\.[^\W\d][\w'!?₀-ₜ]*)*)")

KINDS = ('theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive',
         'opaque', 'axiom', 'example')
MODIFIERS = ('private', 'protected', 'noncomputable', 'partial', 'nonrec', 'unsafe', 'public',
             'scoped', 'local')
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:(?:' + '|'.join(MODIFIERS) + r')\s+)*'
    r'(class\s+(?:abbrev|inductive)|' + '|'.join(KINDS) + r')\b\s*(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]*)', re.M)
# Commands that end a declaration (at the start of a line).
COMMAND = re.compile(
    r'^(?:namespace|section|end|open|variable|universe|set_option|attribute|@\[|/--|/-!|'
    r'omit|include|noncomputable section|mutual|#|' + '|'.join(KINDS) + r'|'
    r'(?:(?:' + '|'.join(MODIFIERS) + r')\s+)+)', re.M)
SCOPE = re.compile(r'^(namespace|section|end|open)\b[ \t]*([^\n]*)', re.M)


def declarations(text):
    """The declarations of one file, in order, as dicts with keys `kind`, `name` (full, with
    the enclosing namespaces; '' for `example` and unnamed instances), `line`, `doc`, `sig`
    (from the name to `:=`/`where`/`|`), `body` and `opens` (namespaces in scope)."""
    code = blank_comments(text)
    with_docs = blank_comments(text, keep_docs=True)
    starts = [m.start() for m in COMMAND.finditer(code)] + [len(code)]
    decls, ns, scopes, opens = [], [], [], []
    events = sorted([(m.start(), 's', m) for m in SCOPE.finditer(code)] +
                    [(m.start(), 'd', m) for m in DECL.finditer(code)], key=lambda e: e[0])
    for pos, what, m in events:
        if what == 's':
            word, arg = m.group(1), m.group(2).split()
            if word == 'namespace' and arg:
                parts = arg[0].split('.')
                ns += parts
                scopes.append(('namespace', len(parts), len(opens)))
            elif word == 'section':
                scopes.append(('section', 0, len(opens)))
            elif word == 'end' and scopes:
                kind, k, nopen = scopes.pop()
                if kind == 'namespace':
                    del ns[len(ns) - k:]
                del opens[nopen:]
            elif word == 'open':
                opens += [a for a in arg if not a.startswith('(') and a not in ('in', 'scoped')]
            continue
        kind, name = ' '.join(m.group(1).split()), m.group(2)
        end = next(s for s in starts if s > pos)
        chunk = code[pos:end]
        cut = re.search(r':=|\bwhere\b|^\s*\|', chunk, re.M)
        sig, body = (chunk[:cut.start()], chunk[cut.start():]) if cut else (chunk, '')
        if name.startswith('_root_.'):
            full = name[len('_root_.'):]
        elif name:
            full = '.'.join(ns + [name])
        else:
            full = ''
        d0 = with_docs.rfind('/--', 0, pos)
        d1 = with_docs.find('-/', d0) if d0 >= 0 else -1
        doc = with_docs[d0 + 3:d1] if d1 >= 0 and not with_docs[d1 + 2:pos].strip() else ''
        decls.append(dict(kind=kind, name=full, line=code.count('\n', 0, pos) + 1,
                          doc=' '.join(doc.split()),
                          sig=' '.join(sig.split()), body=body, opens=list(opens),
                          ns='.'.join(ns)))
    return decls
