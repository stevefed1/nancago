"""Which part of the argument each background theory serves.

Usage: python3 scripts/rh/exclusive.py [<tree>]   (default: community)
For each declaration of `Lib`, the top folders of `New` that reach it through references
(directly, or through other `Lib` declarations). Prints, for each top folder of `Lib`, how many
of its lines are reached, and the share reached by one `New` folder alone ("exclusive") or by
several ("shared"). References are those of decls.py, read from the text.
"""

import collections
import json
import sys

name = sys.argv[1] if len(sys.argv) > 1 else 'community'
D = {d['name']: d for d in json.load(open(f'/home/ubuntu/rh/out/{name}.decls.json')) if d['name']}


def top(m):
    return '.'.join(m.split('.')[:2])


reach = collections.defaultdict(set)
for d in D.values():
    if not d['module'].startswith('New.'):
        continue
    seen, todo = set(), [r for r in d['refs'] if D[r]['module'].startswith('Lib')]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo += [r for r in D[x]['refs'] if D[r]['module'].startswith('Lib')]
    for x in seen:
        reach[x].add(top(d['module']))
table = collections.defaultdict(collections.Counter)
for x, users in reach.items():
    table[top(D[x]['module'])][next(iter(users))[4:] if len(users) == 1 else 'shared'] += D[x]['lines']
for lib in sorted(table):
    got = sum(table[lib].values())
    size = sum(d['lines'] for d in D.values() if top(d['module']) == lib)
    print(f'{lib:20} reached {got:6} of {size:6} lines: '
          + ', '.join(f'{k} {100 * v // got}%' for k, v in table[lib].most_common() if v * 20 >= got))
