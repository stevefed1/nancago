"""Near-miss factory: many generators, one score.

Every hit is "x ~ y" with
  S  = digits of agreement beyond what the size of y affords (for an integer y: digits
       after the decimal point; for p/q: digits beyond 1/q^2; for a pair of searched
       expressions: digits beyond the birthday bound),
  C  = log10 of how many candidates the generator tried (the look-elsewhere cost),
  score = S - C: digits a fair-minded skeptic cannot explain by the size of the search.
"""

import math
import sys
from fractions import Fraction as Fr
from itertools import combinations

import cypari2
import numpy as np

P = cypari2.Pari()
P.allocatemem(4 * 10**9, silent=True)
P.set_real_precision(1200)


def g(expr):
    return P(expr)


def lg(v):
    v = abs(v)
    return -math.inf if v == 0 else float(P.log(v) / P.log(10))


HITS = []


def hit(kind, claim, S, C, why):
    HITS.append(dict(kind=kind, claim=claim, S=round(S, 2), C=round(C, 2),
                     score=round(S - C, 2), why=why))


# ------------------------------------------------------------------ 1. Pisot powers
PISOT = {  # minimal polynomial -> name
    "x^3-x-1": "plastic number 1.3247",
    "x^4-x^3-1": "1.3803",
    "x^5-x^4-x^3+x^2-1": "1.4433",
    "x^3-x^2-1": "supergolden 1.4656",
    "x^2-x-1": "golden ratio",
    "x^3-x^2-x-1": "tribonacci",
    "x^2-2*x-1": "silver 1+sqrt2",
    "x^2-4*x+1": "2+sqrt3",
    "x^2-3*x+1": "phi^2",
}


def gen_pisot(nmax=400):
    C = math.log10(len(PISOT) * nmax)
    for pol, name in PISOT.items():
        a = max(g(f"polrootsreal({pol})"))
        best = None
        for n in (10, 25, 50, 100, 200, nmax):
            x = a**n
            S = -lg(x - P.round(x))
            best = (n, S)
            if n in (25, nmax):
                hit("Pisot power", f"({name})^{n} ~ {str(P.round(x))[:20]}...", S, C,
                    "conjugates have |.|<1, so a^n + conjugates^n is an integer")
    return best


# ------------------------------------------------------------------ 2. CM / modular
def gen_modular(nmax=1000):
    rs = [(1, 1), (1, 2), (1, 3), (1, 4), (1, 6), (1, 8), (1, 12), (1, 24), (2, 1)]
    C = math.log10(nmax * len(rs))
    done = set()
    for n in range(2, nmax + 1):
        if math.isqrt(n) ** 2 == n:
            continue
        for a, b in rs:
            m2 = Fr(n * a * a, b * b)
            if m2 in done:
                continue
            done.add(m2)
            x = g(f"exp({a}*Pi*sqrt({n})/{b})")
            if x > 10**60:
                continue
            S = -lg(x - P.round(x))
            if S - C > -1:
                r = "" if (a, b) == (1, 1) else f"{a}/{b}*"
                hD = int(P.qfbclassno(-4 * n))
                hit("CM point (modular)", f"e^({r}pi*sqrt({n})) ~ {P.round(x)}", S, C,
                    f"q-expansion of a modular function at a CM point; h(-4*{n})={hD}")


def gen_log_inversion():
    """pi ~ log(N)/sqrt(n): the same near misses, read backwards."""
    C = math.log10(1000)
    for n, N in [(163, "640320^3+744"), (67, "5280^3+744"), (43, "960^3+744"),
                 (58, "396^4-104")]:
        approx = g(f"log({N})/sqrt({n})")
        S = -lg(approx - g("Pi")) - 2 * lg(g(N)) / 2  # pi agreement beyond N's own size
        hit("log inversion", f"pi ~ log({N})/sqrt({n})  ({-lg(approx - g('Pi')):.1f} digits)",
            S, C, "inverts the CM near-integer e^(pi sqrt n)")


# ------------------------------------------------------------------ 3. floor series
def gen_floor_series():
    """sum floor(k x)/10^k = 1/81 while k(1-x) < 1: x = tanh(pi s) is 1 - 2e^(-2 pi s)."""
    cands = ["1", "sqrt(2)", "sqrt(3)", "2", "sqrt(163)/4"]
    C = math.log10(len(cands) * 3)
    for s in cands:
        eps = g(f"1-tanh(Pi*{s})")
        nstar = P.floor(1 / eps) + 1  # first k where floor(k x) != k-1
        digits = float(nstar)
        hit("floor/Beatty series", f"sum floor(k*tanh(pi*{s}))/10^k ~ 1/81 "
            f"(first {digits:.4g} digits)", digits, C,
            "floor(k x) = k-1 until k > 1/(1-x); tanh(pi s) is exponentially close to 1")


# ------------------------------------------------------------------ 4. Borwein integrals
def sinc_deficit(a):
    """1/2 - (1/pi) * integral_0^oo sinc(x) prod sinc(a_k x) dx, exactly."""
    m, d = len(a), sum(a) - 1
    if d <= 0:
        return Fr(0)
    tot, stack = Fr(0), [(0, 0, d)]  # DFS over flipped subsets whose excess stays > 0
    while stack:
        i, r, x = stack.pop()
        tot += (-1) ** r * x**m
        for j in range(i, m):
            y = x - 2 * a[j]
            if y > 0:
                stack.append((j + 1, r + 1, y))
    return tot / (math.factorial(m) * 2**m * math.prod(a))


def gen_borwein(kmax=40):
    fams = {
        "1/(2k+1)": lambda k: Fr(1, 2 * k + 1),
        "1/(3k+1)": lambda k: Fr(1, 3 * k + 1),
        "1/(4k+1)": lambda k: Fr(1, 4 * k + 1),
        "1/p (odd primes)": lambda k: Fr(1, int(P.prime(k + 1))),
        "2/(k+1)^2": lambda k: Fr(1, (k + 1) ** 2) * 2,
    }
    C = math.log10(len(fams) * kmax)
    for name, f in fams.items():
        a = []
        for k in range(1, kmax + 1):
            a.append(f(k))
            d = sinc_deficit(a)
            if d != 0:
                S = -math.log10(float(d)) if d > Fr(1, 10**300) else 300
                hit("Borwein integral", f"int_0^oo prod_(k=0..{k}) sinc(a_k x) dx ~ pi/2, "
                    f"a_k={name}", S, C,
                    "equals pi/2 exactly while sum_(k>=1) a_k <= 1; the deficit is "
                    "the volume of a tiny corner of a box")
                break


# ------------------------------------------------------------------ 5. expression miner
UN = [("sqrt", np.sqrt), ("exp", np.exp), ("log", np.log)]
BI = [("+", np.add), ("-", np.subtract), ("*", np.multiply), ("/", np.divide),
      ("^", np.power)]


def gen_grammar(max_cost=6, show=12):
    """Enumerate expressions over {1..9, pi, e} with sqrt, exp, log, + - * / ^,
    then report pairs of different expressions whose values nearly agree."""
    atoms = [str(i) for i in range(1, 10)] + ["Pi", "exp(1)"]
    aval = np.array([float(i) for i in range(1, 10)] + [math.pi, math.e])
    # provenance rows: (op, level_a, index_a, level_b, index_b); op < 0 marks an atom
    levels = {}
    seen = np.array([], dtype=np.int64)

    def key(v):
        return (np.round(np.log(np.abs(v)) * 1e11) * np.sign(v)).astype(np.int64)

    def keep(vals, prov):
        nonlocal seen
        ok = np.isfinite(vals) & (np.abs(vals) > 1e-8) & (np.abs(vals) < 1e15)
        vals, prov = vals[ok], prov[ok]
        k = key(vals)
        _, first = np.unique(k, return_index=True)
        first = first[~np.isin(k[first], seen)]  # cheapest expression for each value
        seen = np.concatenate([seen, k[first]])
        return vals[first], prov[first]

    levels[1] = keep(aval, np.array([(-1, 0, i, 0, 0) for i in range(len(atoms))]))
    with np.errstate(all="ignore"):
        for c in range(2, max_cost + 1):
            vs, ps = [], []
            v0 = levels[c - 1][0]
            for o, (_, f) in enumerate(UN):
                vs.append(f(v0))
                n = len(v0)
                ps.append(np.column_stack([np.full(n, o), np.full(n, c - 1), np.arange(n),
                                           np.zeros(n, int), np.zeros(n, int)]))
            for a in range(1, c - 1):
                b = c - 1 - a
                va, vb = levels[a][0], levels[b][0]
                if len(va) * len(vb) > 2e7:
                    continue
                ii = np.repeat(np.arange(len(va)), len(vb))
                jj = np.tile(np.arange(len(vb)), len(va))
                ratio = np.abs(va[ii]) / np.abs(vb[jj])
                absorbed = (ratio > 1e4) | (ratio < 1e-4)
                for o, (_, f) in enumerate(BI):
                    v = f(va[ii], vb[jj])
                    if o < 2:  # + and -
                        v = np.where(absorbed, np.nan, v)
                    vs.append(v)
                    n = len(ii)
                    ps.append(np.column_stack([np.full(n, 10 + o), np.full(n, a), ii,
                                               np.full(n, b), jj]))
            levels[c] = keep(np.concatenate(vs), np.concatenate(ps))
            print(f"  cost {c}: {len(levels[c][0]):,} new values", file=sys.stderr)

    def expr(c, i):
        o, a, ia, b, ib = levels[c][1][i]
        if o < 0:
            return atoms[ia]
        if o < 10:
            return f"{UN[o][0]}({expr(a, ia)})"
        return f"({expr(a, ia)}){BI[o - 10][0]}({expr(b, ib)})"

    allv = np.concatenate([levels[c][0] for c in levels])
    idx = [(c, i) for c in levels for i in range(len(levels[c][0]))]
    N = len(allv)
    order = np.argsort(allv)
    sv = allv[order]
    rel = np.diff(sv) / np.abs(sv[1:])
    W = 2 * math.log(1e15 / 1e-8)  # log-range of values, both signs
    C = math.log10(N * N / W)  # expected best relative gap ~ W / N^2
    out = []
    for k in np.argsort(rel)[:600]:
        e1, e2 = expr(*idx[order[k]]), expr(*idx[order[k + 1]])
        try:
            x1, x2 = g(e1), g(e2)
        except Exception:
            continue
        d = abs(x1 - x2)
        if d == 0 or lg(d) - lg(x1) < -200:
            continue  # an exact identity, not a near miss
        out.append((-(lg(d) - lg(x1)), e1, e2))
    out.sort(reverse=True)
    pretty = lambda e: e.replace("exp(1)", "e").replace("Pi", "pi")
    for S, e1, e2 in out[:show]:
        hit("expression miner", f"{pretty(e1)}  ~  {pretty(e2)}", S, C,
            f"best of {N:,} expressions; birthday bound subtracted")
    return N


if __name__ == "__main__":
    gen_pisot()
    gen_modular()
    gen_log_inversion()
    gen_floor_series()
    gen_borwein()
    N = gen_grammar(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
    HITS.sort(key=lambda h: -h["score"])
    import json
    json.dump(dict(expressions=N, hits=HITS), sys.stdout, indent=1)
