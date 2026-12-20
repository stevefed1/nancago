"""Apery-like searches for zeta(3) and zeta(5).

A. Recurrences  (n+1)^d u_{n+1} = (2n+1)^e Q(n^2+n) u_n - c n^d u_{n-1}   (u_0 = 1)
   with integer parameters, kept when u_n stays integral (Zagier's and Almkvist-Zudilin's
   searches, extended to d = 5).  For each survivor the second solution v (v_0 = 0,
   v_1 = 1) gives a limit L = lim v_n/u_n, identified by LLL.  The near miss is
   u_n L - v_n; with v_n lcm(1..n)^k integral, an Apery-style irrationality proof works
   when  log|u_n L - v_n|/n + k < 0: we report  margin = -(that).

B. Sums: zeta(s) as an integer combination of  sum eps^n w(n) n^j / (n^s B(n)).
"""

import math
import sys
from fractions import Fraction as Fr
from math import lcm

import cypari2

P = cypari2.Pari()
P.allocatemem(2 * 10**9, silent=True)
P.set_real_precision(320)
g = P


# ------------------------------------------------------------------ A. recurrences
def coeffs(d, params):
    """Return (A(n), C(n)) for (n+1)^d u_{n+1} = A(n) u_n - C(n) u_{n-1}."""
    if d == 2:
        a, b, c = params
        return (lambda n: a * (n * n + n) + b), (lambda n: c * n**2)
    if d == 3:
        a, b, c = params
        return (lambda n: (2 * n + 1) * (a * (n * n + n) + b)), (lambda n: c * n**3)
    a, b, cc, c = params
    return (lambda n: (2 * n + 1) * (a * (n * n + n) ** 2 + b * (n * n + n) + cc)), \
        (lambda n: c * n**5)


def integral_terms(d, params, N):
    A, C = coeffs(d, params)
    u = [1, A(0)]
    for n in range(1, N):
        num = A(n) * u[n] - C(n) * u[n - 1]
        den = (n + 1) ** d
        if num % den:
            return None
        u.append(num // den)
    return u


def search_recurrences(d, N=40):
    out = []
    if d == 2:
        for a in range(-40, 41):
            for b in range(1, 41):
                for c in range(-300, 301):
                    if c and integral_terms(d, (a, b, c), 6):
                        u = integral_terms(d, (a, b, c), N)
                        if u:
                            out.append(((a, b, c), u))
    elif d == 3:
        for a in range(-60, 61):
            for b in range(1, 61):
                r = (3 * b * (2 * a + b)) % 8  # u_2 integral  <=>  c = r mod 8
                for c in range(-600 + (r + 600) % 8, 601, 8):
                    if c and integral_terms(d, (a, b, c), 6):
                        u = integral_terms(d, (a, b, c), N)
                        if u:
                            out.append(((a, b, c), u))
    else:
        for a in range(1, 61):
            for b in range(-80, 81):
                for cc in range(1, 21):
                    r = (3 * cc * (4 * a + 2 * b + cc)) % 32  # u_2 integral
                    for c in range(-640 + (r + 640) % 32, 641, 32):
                        if c and integral_terms(d, (a, b, cc, c), 6):
                            u = integral_terms(d, (a, b, cc, c), N)
                            if u:
                                out.append(((a, b, cc, c), u))
    return out


BASIS = {  # name -> GP expression
    "zeta(2)": "zeta(2)", "zeta(3)": "zeta(3)", "zeta(5)": "zeta(5)", "Catalan": "Catalan",
    "L(-3,2)": "lfun(-3,2)", "log2": "log(2)", "pi": "Pi", "pi*sqrt3": "Pi*sqrt(3)",
    "zeta(4)": "zeta(4)", "L(-3,3)": "lfun(-3,3)", "L(-4,3)": "lfun(-4,3)",
    "L(-3,4)": "lfun(-3,4)", "L(-4,2)": "lfun(-4,2)", "L(-8,2)": "lfun(-8,2)",
    "L(-7,2)": "lfun(-7,2)", "L(5,2)": "lfun(5,2)", "pi^2*log2": "Pi^2*log(2)",
}


def identify(L, extra=()):
    best = None
    for name, expr in list(BASIS.items()) + list(extra):
        X = g(expr)
        c = [int(t) for t in P.lindep([L, g(1), X])]
        if c[0] == 0 or c[2] == 0:
            continue
        res = abs(c[0] * L + c[1] + c[2] * X)
        H = max(map(abs, c))
        if res < g(10) ** -200 and H < 10**40 and (best is None or H < best[1]):
            best = (f"{c[0]}*L + {c[1]} + {c[2]}*{name} = 0", H)
    c = [int(t) for t in P.lindep([L, g(1), g("zeta(3)"), g("zeta(5)")])]
    if best is None and c[0] and max(map(abs, c)) < 10**40 and \
            abs(c[0] * L + c[1] + c[2] * g("zeta(3)") + c[3] * g("zeta(5)")) < g(10) ** -200:
        best = (f"{c[0]}*L + {c[1]} + {c[2]}*zeta(3) + {c[3]}*zeta(5) = 0", 0)
    return best[0] if best else None


def analyze(d, params, n_exact=40):
    A, C = coeffs(d, params)
    # exact second solution for denominators
    u, v = [Fr(1), Fr(A(0))], [Fr(0), Fr(1)]
    for n in range(1, n_exact):
        u.append((A(n) * u[n] - C(n) * u[n - 1]) / (n + 1) ** d)
        v.append((A(n) * v[n] - C(n) * v[n - 1]) / (n + 1) ** d)
    k_den = None
    for k in range(1, 7):
        if all((v[n] * lcm(*range(1, n + 1)) ** k).denominator == 1
               for n in range(1, n_exact)):
            k_den = k
            break
    # numerical limit with many terms
    uu, vv = [g(1), g(A(0))], [g(0), g(1)]
    n, prev = 1, None
    while n < 4000:
        uu.append((A(n) * uu[n] - C(n) * uu[n - 1]) / (n + 1) ** d)
        vv.append((A(n) * vv[n] - C(n) * vv[n - 1]) / (n + 1) ** d)
        n += 1
        if n % 50 == 0:
            r = vv[n] / uu[n]
            if prev is not None and abs(r - prev) < g(10) ** -300:
                break
            prev = r
    if abs(uu[n]) < 1e-30:
        return None
    L = vv[n] / uu[n]
    alpha = float(P.log(abs(uu[n]))) / n                      # growth of u_n
    m1, m2 = max(10, n // 4), max(20, n // 2)
    e1, e2 = abs(uu[m1] * L - vv[m1]), abs(uu[m2] * L - vv[m2])
    if e1 == 0 or e2 == 0:
        return None
    beta = float(P.log(e2 / e1)) / (m2 - m1)                   # decay of u_n L - v_n
    margin = -(beta + k_den) if k_den else None
    return dict(d=d, params=params, L=str(P.precision(L, 25)), identified=identify(L),
                growth=round(alpha, 4), decay=round(beta, 4), denominators=k_den,
                margin=None if margin is None else round(margin, 4),
                first=[int(x) for x in u[:7]])


# ------------------------------------------------------------------ B. sums
def build_sums():
    P("binom2(n)=binomial(2*n,n)")
    fams = {  # name: GP expression for the weight w(n), n >= 1
        "1/C(2n,n)": "1/binomial(2*n,n)",
        "1/C(2n,n)^2": "1/binomial(2*n,n)^2",
        "1/C(3n,n)": "1/binomial(3*n,n)",
        "1/C(4n,2n)": "1/binomial(4*n,2*n)",
        "1/(C(2n,n)C(3n,n))": "1/(binomial(2*n,n)*binomial(3*n,n))",
        "H2(n-1)/C(2n,n)": "sum(j=1,n-1,1./j^2)/binomial(2*n,n)",
        "H4(n-1)/C(2n,n)": "sum(j=1,n-1,1./j^4)/binomial(2*n,n)",
        "(n!)^6/((2n)!)^3": "(n!)^6/((2*n)!)^3",
        "(n!)^10/((2n)!)^5": "(n!)^10/((2*n)!)^5",
    }
    return fams


def sum_values(w, eps, ks, N=1400):
    """sum_{n>=1} eps^n w(n) / n^k for each k, to full precision."""
    P(f"t_=vector({N},n,({eps})^n*({w})*1.)")
    return {k: P(f"sum(n=1,{N},t_[n]/n^{k})") for k in ks}


def search_sums(target, extras, kmax):
    T = g(target)
    found = []
    phi = "((1+sqrt(5))/2)"
    for name, w in build_sums().items():
        for eps in (1, -1):
            ks = list(range(max(1, kmax - 3), kmax + 1))
            vals = sum_values(w, eps, ks)
            for basis_name, extra in [("pure", [])] + extras:
                vec = [T] + [vals[k] for k in ks] + [g(e.replace("phi", phi)) for e in extra]
                c = [int(t) for t in P.lindep(vec)]
                if c[0] == 0 or all(t == 0 for t in c[1:1 + len(ks)]):
                    continue
                res = abs(sum(ci * vi for ci, vi in zip(c, vec)))
                H = max(map(abs, c))
                if res < g(10) ** -250 and H < 10**25:
                    terms = " + ".join(f"{ci}*S_{k}" for ci, k in zip(c[1:], ks) if ci)
                    tail = " + ".join(f"{ci}*{e}" for ci, e in zip(c[1 + len(ks):], extra)
                                      if ci)
                    found.append(dict(target=target, family=name, sign=eps,
                                      relation=f"{c[0]}*{target} + {terms}"
                                      + (f" + {tail}" if tail else "") + " = 0",
                                      height=H, basis=basis_name))
                    break
    return found


if __name__ == "__main__":
    which = sys.argv[1:] or ["A2", "A3", "A5", "B"]
    import json
    out = {}
    for d in (2, 3, 5):
        if f"A{d}" in which:
            hits = search_recurrences(d)
            print(f"d={d}: {len(hits)} integral recurrences", file=sys.stderr)
            params = {p for p, _ in hits}

            def scaled_down(p):  # u_n -> l^n u_n maps (a,b,..,c) to (l a, l b, .., l^2 c)
                for l in range(2, 61):
                    q = tuple(x // l for x in p[:-1]) + (p[-1] // (l * l),)
                    if all(x % l == 0 for x in p[:-1]) and p[-1] % (l * l) == 0 \
                            and q in params:
                        return True
                return False

            keep = [p for p, u in hits if not scaled_down(p) and abs(u[-1]) > 10**12]
            print(f"  {len(keep)} after removing rescalings and polynomial growth",
                  file=sys.stderr)
            out[f"A{d}"] = [r for r in (analyze(d, p) for p in keep) if r]
    if "B" in which:
        z5x = [("zeta(2)zeta(3)", ["zeta(2)*zeta(3)"]),
               ("golden", ["zeta(2)*zeta(3)", "zeta(3)*log(phi)^2", "zeta(2)*log(phi)^3",
                           "log(phi)^5", "polylog(5,phi^-2)", "polylog(4,phi^-2)*log(phi)"])]
        out["B3"] = search_sums("zeta(3)", [("golden", ["zeta(2)*log(phi)",
                                                        "log(phi)^3", "polylog(3,phi^-2)"])], 3)
        out["B5"] = search_sums("zeta(5)", z5x, 5)
    json.dump(out, sys.stdout, indent=1)
