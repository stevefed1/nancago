"""Draw the folder map of an edition: one box per top folder of `New` and `Lib`, and an arrow
from a folder to each folder whose declarations it references, as thick as the number of
references.

Usage: python3 scripts/rh/foldermap.py [<tree>] [<min references>]   (default: community 100)
Reads /home/ubuntu/rh/out/<tree>.decls.json (made by decls.py); writes <tree>.folders.dot and
.svg there. The SVG is laid out by Graphviz through the weaver's npm packages
(scripts/node_modules; run the weaver once if they are missing).

Arrows point from the supplier to the user, upward, so the picture reads like a tech tree.
Where two folders reference each other, the weaker direction is drawn dashed.
`Lib/General` (background used everywhere) sits at the bottom, and its arrows (both ways) are left out. References
are those of decls.py, read from the text (see its caveats); Mathlib and Tau Ceti are left
out, since decls.py does not resolve their names.
"""

import collections
import json
import math
import pathlib
import subprocess
import sys

from leantext import modules, tree

OUT = pathlib.Path('/home/ubuntu/rh/out')
NODE = pathlib.Path(__file__).resolve().parents[1]

# Titles from the community edition's GUIDE.md (New) and its file heads (Lib).
TITLES = {
    'New.Reduction': 'the theorem and its reduction', 'New.Derivatives': 'derivatives of theta functions',
    'New.UpperBound': 'upper bound: a composite lift', 'New.Spanning': 'spanning: a second moment',
    'New.Determinant': 'lower bound: the determinant', 'New.OneLift': 'lower bound: one lift',
    'New.Congruences': 'lower bound: congruences', 'New.Appendix': 'discrete series, large gap',
    'Lib.Adelic': 'adelic automorphic forms', 'Lib.Weil': 'Weil representation, theta lifts',
    'Lib.SiegelWeil': 'Siegel–Weil formula', 'Lib.DiscreteSeries': 'discrete series of real groups',
    'Lib.LocalGL': 'GL_n over local and finite fields', 'Lib.GLn': 'representations of GL_n',
    'Lib.ClassField': 'class field theory', 'Lib.GaloisRep': 'Galois representations',
    'Lib.PadicHodge': 'p-adic Hodge theory', 'Lib.PadicComparison': 'p-adic comparison',
    'Lib.Cohomology': 'étale and Hodge cohomology', 'Lib.Shimura': 'Shimura varieties',
    'Lib.CM': 'complex multiplication', 'Lib.Cyclotomic': 'cyclotomic fields',
    'Lib.Analytic': 'analytic number theory', 'Lib.General': 'general background',
}


def folder(module):
    parts = module.split('.')
    return '.'.join(parts[:2]) if parts[0] in ('New', 'Lib') and len(parts) > 2 else None


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else 'community'
    least = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    decls = {d['name']: d for d in json.load(open(OUT / f'{name}.decls.json')) if d['name']}
    lines = collections.Counter()
    for mod, path in modules(tree(name) / 'src').items():
        if folder(mod):
            lines[folder(mod)] += path.read_text(errors='ignore').count('\n')
    refs = collections.Counter()
    for d in decls.values():
        a = folder(d['module'])
        for r in d['refs']:
            b = folder(decls[r]['module'])
            if a and b and a != b:
                refs[a, b] += 1

    dot = ['digraph folders {', 'rankdir=BT; nodesep=0.25; ranksep=0.6; newrank=true;',
           'node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=11];',
           'edge [arrowsize=0.6];']
    for f, n in sorted(lines.items()):
        new = f.startswith('New')
        dot.append(f'"{f}" [label=<<b>{f}</b><br/>{TITLES.get(f, "")}<br/>'
                   f'<font point-size="9">{n // 1000}k lines</font>>, '
                   f'fillcolor="{"#dbe8fb" if new else "#fde9d4"}", '
                   f'color="{"#3b6fb6" if new else "#c0762a"}"];')
    dot.append('{rank=min; "Lib.General";}')
    dot.append('{rank=max; ' + ' '.join(f'"{f}";' for f in lines if f.startswith('New.')
                                         and f not in ('New.Derivatives', 'New.Appendix')) + '}')
    for (a, b), n in sorted(refs.items()):
        if n < least or 'Lib.General' in (a, b):
            continue
        back = refs.get((b, a), 0)
        weak = back > n or (back == n and a > b)
        width = 0.5 + 1.2 * math.log10(n / least + 1) * 2
        dot.append(f'"{b}" -> "{a}" [penwidth={width:.2f}, tooltip="{a} uses {b}: {n}", '
                   f'color="{"#9a9a9a" if weak else "#555555"}"'
                   f'{", style=dashed, constraint=false" if weak else ""}];')
    dot.append('}')
    (OUT / f'{name}.folders.dot').write_text('\n'.join(dot) + '\n')
    js = ('import {instance} from "@viz-js/viz"; let s=""; for await (const c of process.stdin) '
          's+=c; process.stdout.write((await instance()).renderString(s, {format: "svg"}));')
    svg = subprocess.run(['node', '--input-type=module', '-e', js], cwd=NODE, check=True,
                         input='\n'.join(dot), capture_output=True, text=True).stdout
    (OUT / f'{name}.folders.svg').write_text(svg)
    shown = sum(1 for (a, b), n in refs.items() if n >= least and 'Lib.General' not in (a, b))
    print(f'{len(lines)} folders, {shown} of {len(refs)} arrows (≥ {least} references) '
          f'-> {OUT}/{name}.folders.svg')


if __name__ == '__main__':
    main()
