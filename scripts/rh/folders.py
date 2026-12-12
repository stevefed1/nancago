"""Folders of a tree (to a given depth): files, lines, declarations, and which other folders
they import from.

Usage: python3 scripts/rh/folders.py <tree> [depth=2]
"""
from leantext import tree
import re, sys, pathlib, collections
src = tree(sys.argv[1]) / 'src'; depth = int(sys.argv[2]) if len(sys.argv) > 2 else 2
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
mods = {'.'.join(f.relative_to(src).with_suffix('').parts): f for f in src.rglob('*.lean')}
grp = lambda m: '.'.join(m.split('.')[:depth])
size = collections.Counter(); edges = collections.Counter(); decl = collections.Counter()
dre = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*(theorem|lemma|def|abbrev|structure|class|instance|inductive)\b', re.M)
for m, f in mods.items():
    t = f.read_text(errors='ignore'); g = grp(m)
    size[g] += t.count('\n'); decl[g] += len(dre.findall(t))
    for i in imp.findall(t):
        if i in mods and grp(i) != g: edges[(g, grp(i))] += 1
nf = collections.Counter(grp(m) for m in mods)
print(f'{"group":34} files  lines  decls  imports-from (other groups)')
for g in sorted(size, key=lambda g: (g.split('.')[0], -size[g])):
    outs = sorted({b for (a, b) in edges if a == g})
    print(f'{g:34} {nf[g]:5} {size[g]:6} {decl[g]:6}  {", ".join(o.replace("New.","") for o in outs if o.startswith("New"))}')
