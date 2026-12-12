"""Match the declarations of two editions of the RH proof, starting from landmarks.

Usage: python3 scripts/rh/match.py [<a> <b>]    (default: terse community)
Reads /home/ubuntu/rh/out/<a>.decls.json and <b>.decls.json (made by decls.py) and writes
/home/ubuntu/rh/out/<a>-<b>.match.json and .md.

Method. The landmarks below are paired by hand. From each matched pair, the declarations
that the two proofs reference (in `New`, the argument proper) are paired in turn: first by
equal last name component, then by similarity of signature and docstring (words, with the
renames found so far and the vocabulary VOCAB applied) or of the names, greedily, above a threshold. Before spreading, every last
two name components, then last one (translated by VOCAB), that occur exactly once in each proof's dependency cone pairs its two
declarations. This spreads outward until
nothing new pairs. Pairs found this way are *candidates*: the editions prove some steps by
different arguments, so a pair means "plays the same role", to be read and confirmed.
"""

import collections
import json
import pathlib
import re
import sys

OUT = pathlib.Path('/home/ubuntu/rh/out')

# (role, name in the terse edition, name in the community edition)
LANDMARKS = [
    ('RH, as in Mathlib', 'riemannHypothesis', 'riemannHypothesis'),
    ('GRH, half-plane form', 'New.grh', 'New.grh'),
    ('GRH from the half-plane form', 'New.zeros_on_line', 'New.zeros_on_line'),
    ('RH from the half-plane form', 'New.zeta_zeros_on_line', 'New.zeta_zeros_on_line'),
    ('Main inequality (⋆)', 'star_inequality', 'New.star_inequality'),
    ('Theorem A (a), short forms', 'Data.short_forms', 'New.Data.span_short_integralRamified_eq_top'),
    ('Theorem B, enough forms', 'Data.enough_forms', 'New.Data.enough_forms'),
    ('Theorem C, integral forms are long', 'Data.integral_forms_long',
     'New.Data.integral_forms_long'),
    # Theorem C, followed by hand (the two proofs have the same skeleton; see the plan)
    ('Theorem C: the volume Z(ϑ) = det(u*u) of the chain', 'Data.𝔷', 'New.Data.chainDeterminant'),
    ('Theorem C: the volume of the j-th single lift', 'Data.liftVolume', 'New.Data.liftDeterminant'),
    ('Theorem C: twists with few congruences', 'Data.IsFitFamily', 'New.Data.IsRegularFamily'),
    ('Theorem C: such twists exist', 'exists_isFitFamily', 'New.exists_isRegularFamily'),
    ('Theorem C: Z factors into single lifts', 'Data.volume_iota_eq_prod_liftVolume',
     'New.Data.exists_chainDeterminant_one_div_eq'),
    ('Theorem C: auxiliary forms complete a basis', 'Data.crude_rows',
     'New.Data.exists_span_isAuxiliaryForm_eq_top'),
    ('Theorem C: the lattice lemma', 'one_determinant',
     'New.TwistedLattice.covolume_add_index_nonneg'),
    ('Theorem C: the cost of one lift', 'Data.heightLe_liftVolume_ratio',
     'New.Data.heightLe_liftDeterminant_ratio'),
    ('Theorem C: height of Z(1)/Z(ϑ)', 'Data.heightLe_volume_ratio_sq',
     'New.Data.heightLe_chainDeterminant_one_div'),
    ('Theorem C: height of Z(ϑ)/Z(1), from the family', 'Data.heightLe_volume_rows',
     'New.Data.integral_forms_long_with_completion_cost'),
]

# Words the community edition renamed (its GUIDE.md: "volume for determinant, … fit for
# regular, and auxiliary pair for descent pair"; "column for source form", "row for target
# form"), and a few found by hand. Applied to whole camel-case or `_` segments of a name.
VOCAB = [('𝔷', 'chainDeterminant'), ('mainHeight', 'mainAmount'), ('dirCost', 'directionAmount'),
         ('iotaAtLevel', 'lowerChainAtLevel'), ('budget', 'errorUnit'),
         ('auxPair', 'descentPair'), ('AuxPair', 'DescentPair'),
         ('Volume', 'Determinant'), ('volume', 'determinant'), ('Fit', 'Regular'), ('fit', 'regular'),
         ('Rows', 'TargetForms'), ('rows', 'targetForms'), ('Row', 'Target'), ('row', 'target'),
         ('Columns', 'SourceForms'), ('columns', 'sourceForms'), ('Column', 'SourceForm'),
         ('column', 'sourceForm')]
_VOCAB = [(re.compile(('(?:(?<=^)|(?<=_)|(?<=[a-z0-9]))' if w[0].isupper() else '(?:(?<=^)|(?<=_))')
                      + re.escape(w) + r'(?=$|_|[A-Z0-9])'), v) for w, v in VOCAB]


def translate(name):
    for rx, v in _VOCAB:
        name = rx.sub(v, name)
    return name


WORD = re.compile(r"[^\W\d][\w'₀-₉]*|\d+|[^\s\w]")


def load(t):
    ds = json.load(open(OUT / f'{t}.decls.json'))
    return {d['name']: d for d in ds if d['name']}


def cone(decls, roots):
    seen, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n in seen or n not in decls:
            continue
        seen.add(n)
        todo += decls[n]['refs']
    return seen


def words(d, renames=None):
    text = d['sig'].split(':', 1)[-1] + ' ' + d['doc']
    ws = WORD.findall(text)
    if renames:
        ws = [renames.get(w, translate(w)) for w in ws]
    return collections.Counter(w for w in ws if len(w) > 1 or not w.isascii())


def sim(a, b):
    inter = sum((a & b).values())
    return 2 * inter / max(1, sum(a.values()) + sum(b.values()))


SEGMENT = re.compile(r'[A-Z]?[a-z0-9₀-₉\']+|[A-Z]+(?![a-z])|[^\W_]')


def name_sim(a, b):
    """Similarity of two names, segment by segment (camel case and `_`), after VOCAB."""
    sa = collections.Counter(x.lower() for x in SEGMENT.findall(translate(short(a))))
    sb = collections.Counter(x.lower() for x in SEGMENT.findall(short(b)))
    return sim(sa, sb)


def short(n):
    return n.split('.')[-1]


def in_new(d):
    return d['module'].startswith('New') or d['module'] == 'Main'


def match(A, B, threshold=0.45):
    pairs = {}  # name in A -> (name in B, how, score)
    for role, a, b in LANDMARKS:
        assert a in A and b in B, (a, b)
        pairs[a] = (b, 'landmark: ' + role, 1.0)
    renames = {}

    def learn(a, b):
        sa, sb = short(a), short(b)
        if sa != sb:
            renames[sa] = sb

    for a, (b, _, _) in pairs.items():
        learn(a, b)
    taken = {b for b, _, _ in pairs.values()}
    # Seeds: a last name component that occurs exactly once in each proof's cone (within
    # `New`, or within `Lib`). The namespaces of the two editions differ, so full names rarely
    # agree, but distinctive lemma names were mostly kept.
    ca, cb = cone(A, ['riemannHypothesis']), cone(B, ['riemannHypothesis'])
    for part in (in_new, lambda d: not in_new(d)):
        for k in (2, 1):
            key = lambda n: translate('.'.join(n.split('.')[-k:]))
            ua = collections.defaultdict(list)
            ub = collections.defaultdict(list)
            for n in ca:
                if part(A[n]) and n not in pairs and len(n.split('.')) >= k:
                    ua[key(n)].append(n)
            for n in cb:
                if part(B[n]) and n not in taken and len(n.split('.')) >= k:
                    ub[key(n)].append(n)
            for kk, xs in ua.items():
                ys = ub.get(kk, [])
                if len(xs) == 1 and len(ys) == 1:
                    same = '.'.join(xs[0].split('.')[-k:]) == '.'.join(ys[0].split('.')[-k:])
                    how = 'same name' if same else 'renamed (vocabulary)'
                    pairs[xs[0]] = (ys[0], how + ', unique in both', 1.0)
                    taken.add(ys[0])
    frontier = list(pairs)
    while frontier:
        nxt = []
        for a in frontier:
            b = pairs[a][0]
            ra = [r for r in A[a]['refs'] if r not in pairs and in_new(A[r])]
            rb = [r for r in B[b]['refs'] if r not in taken and in_new(B[r])]
            # 1. same last component
            by_short = collections.defaultdict(list)
            for r in rb:
                by_short[short(r)].append(r)
            rest_a = []
            for r in ra:
                cands = by_short.get(renames.get(short(r), translate(short(r))), [])
                if len(cands) == 1 and cands[0] not in taken:
                    pairs[r] = (cands[0], f'same name, via {short(a)}', 1.0)
                    taken.add(cands[0])
                    learn(r, cands[0])
                    nxt.append(r)
                else:
                    rest_a.append(r)
            # 2. similar signature and docstring
            rest_b = [r for r in rb if r not in taken]
            scored = sorted(((max(sim(words(A[x], renames), words(B[y])), name_sim(x, y)), x, y)
                             for x in rest_a for y in rest_b), reverse=True)
            for s, x, y in scored:
                if s < threshold:
                    break
                if x in pairs or y in taken:
                    continue
                pairs[x] = (y, f'similar ({s:.2f}), via {short(a)}', s)
                taken.add(y)
                learn(x, y)
                nxt.append(x)
        frontier = nxt
    return pairs, renames


def main():
    ta, tb = (sys.argv[1:3] if len(sys.argv) > 2 else ('terse', 'community'))
    A, B = load(ta), load(tb)
    pairs, renames = match(A, B)
    ca, cb = cone(A, ['riemannHypothesis']), cone(B, ['riemannHypothesis'])

    def stats(D, c):
        new = [n for n in c if in_new(D[n])]
        return (len(c), sum(D[n]['lines'] for n in c), len(new), sum(D[n]['lines'] for n in new))

    sa, sb = stats(A, ca), stats(B, cb)
    pa = {a: p for a, p in pairs.items() if a in ca}
    md = [f'# Matching {ta} with {tb}', '',
          'Made by `scripts/rh/match.py` from the text alone; see its docstring for the method.',
          '', '| | ' + ta + ' | ' + tb + ' |', '|---|---|---|',
          f'| declarations (all) | {len(A)} | {len(B)} |',
          f'| reached from `riemannHypothesis` (text references) | {sa[0]} ({sa[1]} lines) | '
          f'{sb[0]} ({sb[1]} lines) |',
          f'| … of which in `New` and `Main` | {sa[2]} ({sa[3]} lines) | {sb[2]} ({sb[3]} lines) |',
          f'| paired | {len(pa)} | {len(pa)} |', '',
          '## Landmarks', '', '| role | ' + ta + ' | ' + tb + ' |', '|---|---|---|']
    for role, a, b in LANDMARKS:
        md.append(f'| {role} | `{a}` ({A[a]["file"]}:{A[a]["line"]}) | '
                  f'`{b}` ({B[b]["file"]}:{B[b]["line"]}) |')
    md += ['', '## Renames learned', '', '| ' + ta + ' | ' + tb + ' |', '|---|---|']
    md += [f'| `{x}` | `{y}` |' for x, y in sorted(renames.items())]
    md += ['', '## All pairs', '', '| ' + ta + ' | ' + tb + ' | how |', '|---|---|---|']
    for a, (b, how, s) in sorted(pairs.items(), key=lambda kv: (A[kv[0]]['file'], A[kv[0]]['line'])):
        md.append(f'| `{a}` {A[a]["file"]}:{A[a]["line"]} | `{b}` {B[b]["file"]}:{B[b]["line"]} '
                  f'| {how} |')
    (OUT / f'{ta}-{tb}.match.md').write_text('\n'.join(md) + '\n')
    (OUT / f'{ta}-{tb}.match.json').write_text(json.dumps(
        {'pairs': {a: {'name': b, 'how': h, 'score': s} for a, (b, h, s) in pairs.items()},
         'renames': renames}, ensure_ascii=False, indent=1))
    print('\n'.join(md[:12]))
    print(f'{len(pairs)} pairs, {len(renames)} renames -> {OUT}/{ta}-{tb}.match.md')


if __name__ == '__main__':
    main()
