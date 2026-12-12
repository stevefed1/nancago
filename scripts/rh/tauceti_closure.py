"""The Tau Ceti files that a tree reaches through imports, one path per line.

Usage: python3 scripts/rh/tauceti_closure.py [<tree>=community] > closure.txt
"""
from leantext import tree
import re, sys, pathlib
proj = tree(sys.argv[1] if len(sys.argv) > 1 else 'community'); tc = tree('tauceti')
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(TauCeti[\w.]*)', re.M)
todo = set()
for f in list(proj.glob('src/**/*.lean')) + [proj/'Challenge.lean']:
    todo |= set(imp.findall(f.read_text(errors='ignore')))
seen = set()
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    p = tc / (m.replace('.', '/') + '.lean')
    if p.exists(): todo |= set(imp.findall(p.read_text(errors='ignore')))
    else: print('missing', m, file=sys.stderr)
for m in sorted(seen): print(tc / (m.replace('.', '/') + '.lean'))
