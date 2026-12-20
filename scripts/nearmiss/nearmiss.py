"""Near-miss production line.

A "near miss" is an integer relation  c0*v0 + ... + c(m-1)*v(m-1) ~ 0  that is smaller
than pigeonhole (Dirichlet) guarantees for coefficients of that size.  Dirichlet: with
|c_i| <= H there is always a relation with |L| <~ S * H^-(m-1), S = sum |v_i|.  So

    surprise (digits) = log10(S) - (m-1)*log10(H) - log10|L|

is ~0 for a "random" relation and large for a remarkable one (e^(pi sqrt 163): ~12).

Stations
  A  partial-quotient statistics: are large terms special to transcendentals?
  B  rational near misses (continued fractions) over a family of targets, ranked
  C  modular explanation of the e^(pi sqrt n) hits (class numbers, j's q-expansion)
  D  polynomial "curves" through (e, pi), compared with a random and an algebraic point
"""

import json
import math
import random
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9, silent=True)
DIGITS = 3000
pari.set_real_precision(DIGITS)
P = pari


def log10(x):
    x = abs(x)
    return -float("inf") if x == 0 else float(P.log(x) / P.log(10))


def cf_terms(x, n):
    return [int(a) for a in P.contfrac(x)[:n]]


# ---------------------------------------------------------------- station A
def station_a(n_terms=2000):
    rng = random.Random(1)
    rand = P(f"{rng.getrandbits(14000)}/{rng.getrandbits(14000) | 1 << 13999}")
    cases = [
        ("sqrt(2)", "quadratic", P("sqrt(2)")),
        ("golden ratio", "quadratic", P("(1+sqrt(5))/2")),
        ("sqrt(7)", "quadratic", P("sqrt(7)")),
        ("2^(1/3)", "cubic", P("2^(1/3)")),
        ("root of x^3-x-1", "cubic", P("polroots(x^3-x-1)[1]").real()),
        ("2^(1/5)", "quintic", P("2^(1/5)")),
        ("e", "transcendental", P("exp(1)")),
        ("pi", "transcendental", P("Pi")),
        ("log 2", "transcendental", P("log(2)")),
        ("zeta(3)", "irrational, transc.?", P("zeta(3)")),
        ("Euler gamma", "unknown", P("Euler")),
        ("random real", "almost surely transc.", rand),
    ]
    rows = []
    for name, kind, x in cases:
        a = cf_terms(x, n_terms + 1)[1:]
        gm = math.exp(sum(math.log(t) for t in a) / len(a))
        rows.append(dict(name=name, kind=kind, n=len(a), max=max(a),
                         big=sum(t >= 100 for t in a), geo_mean=round(gm, 3),
                         first=a[:12]))
    return rows


# ---------------------------------------------------------------- station B
def convergent_hits(name, x, max_terms=60):
    """Each convergent p/q of x as the relation q*x - p, with its surprise."""
    hits = []
    p0, q0, p1, q1 = 1, 0, None, 1
    for k, a in enumerate(cf_terms(x, max_terms)):
        if p1 is None:
            p1 = a
        else:
            p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        L = q1 * x - p1
        if L == 0:
            break
        H = max(abs(p1), q1)
        s = log10(abs(x) + 1) - log10(H) - log10(L)
        hits.append(dict(target=name, relation=f"{name} ~ {p1}/{q1}" if q1 > 1
                         else f"{name} ~ {p1}", surprise=round(s, 2),
                         error=f"{float(L / q1):.3e}", height_digits=round(log10(H), 1)))
    return hits


def lindep_hits(name, vals, labels, precisions=range(8, 61, 2)):
    """Integer relations among vals, found at several working precisions."""
    S = sum(abs(v) for v in vals)
    best = {}
    for d in precisions:
        c = P.lindep(vals, d)
        if all(ci == 0 for ci in c):
            continue
        c = [int(ci) for ci in c]
        if c[0] < 0:
            c = [-ci for ci in c]
        L = sum(ci * v for ci, v in zip(c, vals))
        H = max(abs(ci) for ci in c)
        s = log10(S) - (len(vals) - 1) * log10(H) - (log10(L) if L != 0 else -DIGITS)
        key = tuple(c)
        if key not in best:
            terms = " ".join(f"{ci:+d}*{lab}" for ci, lab in zip(c, labels) if ci)
            best[key] = dict(target=name, relation=f"{terms} ~ 0", surprise=round(s, 2),
                             error=f"{float(L):.3e}", height_digits=round(log10(H), 1))
    return list(best.values())


def station_b():
    hits = []
    targets = {}
    for n in range(1, 401):
        if math.isqrt(n) ** 2 != n:
            targets[f"e^(pi*sqrt({n}))"] = P(f"exp(Pi*sqrt({n}))")
    for expr in ["exp(Pi)", "Pi^exp(1)", "exp(1)^exp(1)", "Pi^Pi", "exp(Pi)-Pi",
                 "Pi^4+Pi^5", "Pi^2", "Pi^3", "exp(6)", "exp(Pi/4)", "log(Pi)",
                 "gamma(1/4)", "zeta(3)", "Euler", "Catalan", "163^(1/3)",
                 "Pi^2/6", "exp(Pi*sqrt(2))", "sin(exp(1))", "exp(Pi)/Pi"]:
        targets[expr] = P(expr)
    for name, t in targets.items():
        hits += convergent_hits(name, t)
    small = ["exp(Pi)", "Pi^exp(1)", "Pi^Pi", "Pi^2", "Pi^3", "gamma(1/4)", "zeta(3)",
             "Euler", "Catalan", "exp(1)^exp(1)", "log(Pi)", "Pi^4+Pi^5"]
    for name in small:
        t = targets[name]
        for lab, v in [("1", None), ("pi", P("Pi")), ("e", P("exp(1)")),
                       ("sqrt2", P("sqrt(2)")), ("log2", P("log(2)"))]:
            if lab == "1":
                continue
            hits += lindep_hits(name, [t, P(1), v], [f"({name})", "1", lab])
    hits.sort(key=lambda h: -h["surprise"])
    return hits


# ---------------------------------------------------------------- station C
def station_c(ns):
    """Why e^(pi sqrt n) is nearly an integer: j's q-expansion at a CM point."""
    rows = []
    for n in ns:
        x = P(f"exp(Pi*sqrt({n}))")
        hD = {}
        for D in ([-n] if n % 4 == 3 else []) + [-4 * n]:
            hD[D] = int(P.qfbclassno(D))
        row = dict(n=n, frac=f"{float(x - P.round(x)):+.3e}", class_numbers=hD)
        if n % 4 == 3 and hD[-n] == 1:
            j = int(P.polclass(-n).polcoef(0))  # H_D(t) = t - j, so j = -const
            j = -j
            pred = 744 - j  # e^(pi sqrt n) = -j + 744 - 196884 e^(-pi sqrt n) + ...
            row["j"] = j
            row["explained_by"] = f"e^(pi*sqrt({n})) = {pred} - 196884*e^(-pi*sqrt({n})) + ..."
            row["actual_minus_744-j"] = f"{float(x - pred):.6e}"
            row["predicted_first_term"] = f"{float(-196884 / x):.6e}"
        rows.append(row)
    return rows


# ---------------------------------------------------------------- station D
def monomials(d):
    return [(i, k - i) for k in range(d + 1) for i in range(k, -1, -1)]


def station_d(max_deg=5):
    rng = random.Random(2)
    pts = {
        "(e, pi)": (P("exp(1)"), P("Pi")),
        "random point": (P(f"{rng.getrandbits(9000)}/2^9000"),
                         P(f"{rng.getrandbits(9000)}/2^9000")),
        "(2^(1/3), sqrt(3))": (P("2^(1/3)"), P("sqrt(3)")),
    }
    out = {}
    for label, (x, y) in pts.items():
        rows = []
        for d in range(1, max_deg + 1):
            mons = monomials(d)
            vals = [x**i * y**j for i, j in mons]
            labs = [("x" if i == 1 else f"x^{i}" if i else "") +
                    ("*" if i and j else "") +
                    ("y" if j == 1 else f"y^{j}" if j else "") or "1" for i, j in mons]
            m = len(vals)
            hs = lindep_hits(label, vals, labs,
                             precisions=[int(e * (m - 1)) for e in (2, 4, 8)])
            hs.sort(key=lambda h: -h["surprise"])
            rows.append(dict(degree=d, monomials=m, best=hs[:2]))
        out[label] = rows
    return out


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D"]
    res = {}
    if "A" in which:
        res["A"] = station_a()
    if "B" in which:
        res["B"] = station_b()[:60]
    if "C" in which:
        top = [int(h["target"][11:-2]) for h in (res.get("B") or station_b()[:60])
               if h["target"].startswith("e^(pi*sqrt(")]
        res["C"] = station_c(sorted(set(top))[:25])
    if "D" in which:
        res["D"] = station_d()
    json.dump(res, sys.stdout, indent=1)
