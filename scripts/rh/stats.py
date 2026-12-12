"""Text statistics of a tree: file sizes, the longest import chain, heartbeat overrides, and
how often each tactic occurs (per 1000 lines). A rough guide to where elaboration time goes.

Usage: python3 scripts/rh/stats.py <tree>   (terse, readable, community, or a path)
"""
from leantext import tree
import re, sys, pathlib, collections, statistics
root = tree(sys.argv[1]); src = root / 'src'
files = sorted(src.rglob('*.lean'))
mod = lambda p: '.'.join(p.relative_to(src).with_suffix('').parts)
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
text = {mod(f): f.read_text(errors='ignore') for f in files}
deps = {m: [i for i in imp.findall(t) if i in text] for m, t in text.items()}
lines = {m: t.count('\n') for m, t in text.items()}
# critical path: longest chain of imports, weighted by lines
memo = {}
def cp(m):
    if m not in memo:
        memo[m] = (0, [])
        best = max((cp(d) for d in deps[m]), default=(0, []))
        memo[m] = (best[0] + lines[m], best[1] + [m])
    return memo[m]
tot = sum(lines.values())
L = sorted(lines.values())
print(f'files {len(files)}  lines {tot}  median/file {statistics.median(L):.0f}  p90 {L[int(.9*len(L))]}  max {L[-1]}')
c = max((cp(m) for m in text), key=lambda x: x[0])
print(f'critical path: {len(c[1])} files, {c[0]} lines ({100*c[0]/tot:.0f}% of all lines must compile in sequence)')
hb = re.compile(r'maxHeartbeats\s+(\d+)')
vals = [int(v) for t in text.values() for v in hb.findall(t)]
print(f'set_option maxHeartbeats overrides: {len(vals)}  (>=1M: {sum(v>=10**6 for v in vals)}, max {max(vals, default=0)})')
tac = ['simp', 'simp_all', 'simpa', 'grind', 'omega', 'linarith', 'nlinarith', 'positivity', 'norm_num',
       'ring', 'ring_nf', 'field_simp', 'aesop', 'decide', 'fun_prop', 'gcongr', 'exact?', 'polyrith', 'rfl',
       'exact', 'rw', 'calc', 'have', 'obtain', 'refine', 'intro']
code = '\n'.join(re.sub(r'/-.*?-/', '', t, flags=re.S) for t in text.values())
code = re.sub(r'--[^\n]*', '', code)
cnt = {k: len(re.findall(r'(?<![\w.?])' + re.escape(k) + r'(?![\w?!])', code)) for k in tac}
print('per 1000 lines of code:', '  '.join(f'{k} {1000*v/tot:.1f}' for k, v in cnt.items()))
print('chars per non-blank code line:', round(len(code) / max(1, sum(1 for l in code.splitlines() if l.strip()))))
