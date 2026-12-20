"""More near-miss generators: Weber class invariants, Hauptmoduln of Gamma_0(N),
and Ramanujan-Sato series.  Shares scoring with factory.py.

Common mechanism.  A modular function F with q-expansion  F = q^-r + c0 + O(q)  takes an
algebraic value v at a CM point tau.  Let p be v's minimal polynomial.  If p is monic and
every root other than v is small, the trace of v^k (a power sum of the roots, an
integer) is very close to v^k, hence to the leading term of the q-expansion:
the near miss.  Its depth is set by the largest other root and by the O(q) tail.
"""

import math
import sys

import factory as base
from factory import P, hit, lg

P.set_real_precision(1500)


def minpoly(v, dmax):
    """Minimal polynomial of the real algebraic number v, if degree <= dmax."""
    prec = 1500
    for d in sorted({1, 2, 3, 4, 6, 8, 12, 16, 24, 32}):
        if d > dmax:
            break
        p = P.algdep(v, d)
        if p.poldegree() < 1:
            continue
        H = max(abs(int(c)) for c in p.Vec())
        if (d + 1) * math.log10(H + 1) > 0.6 * prec:
            continue  # coefficients too big to be trusted at this precision
        for f in P.factor(p)[0]:
            if abs(P.subst(f, "x", v)) < P(10) ** (-prec // 2):
                return f
    return None


def roots_info(f, v):
    rs = P(f"polroots({f})")  # string eval: full precision
    others = [r for r in rs if abs(r - v) > P(10) ** -100]
    big = max((float(abs(r)) for r in others), default=0.0)
    return others, big


def power_sum(f, k):
    return P(f"polsym({f},{k})[{k}+1]")


def minpoly_of_power(f, v, k):
    """Minimal polynomial of v^k, from the characteristic polynomial of x^k mod f."""
    vk = v**k
    for g in P(f"factor(charpoly(Mod(x^{k},{f})))[,1]"):
        if abs(P.subst(g, "x", vk)) < P(10) ** -500 * (1 + abs(vk)) ** P.poldegree(g):
            return g
    return None


# ------------------------------------------------------------------ Weber invariants
def gen_weber(nmax=400, hmax=8):
    """f(sqrt(-n))^k ~ e^(pi sqrt(n) k/24) (flag 0) and f1 likewise (flag 1)."""
    ks = [1, 2, 3, 4, 6, 8, 12, 24]
    tried = 0
    rows = []
    for n in range(2, nmax + 1):
        if math.isqrt(n) ** 2 == n:
            continue
        h = int(P.qfbclassno(-4 * n))
        if h > hmax:
            continue
        for flag, name in ((0, "f"), (1, "f1")):
            v = P(f"real(weber(I*sqrt({n}),{flag}))")
            f = minpoly(v, min(4 * h, 32))
            tried += len(ks)
            if f is None or abs(P.pollead(f)) != 1:
                continue
            for k in ks:
                fk = minpoly_of_power(f, v, k)
                if fk is None:
                    continue
                others, big = roots_info(fk, v**k)
                x = P(f"exp(Pi*sqrt({n})*{k}/24)")
                shift = 0 if k < 24 else (-24 if flag == 0 else 24)  # f^24 = x +- 24 + ...
                N = -P.polcoef(fk, P.poldegree(fk) - 1) + shift
                err = x - N
                if abs(err) >= P(1) / 2:
                    continue
                rows.append((n, name, k, fk, big, N, err, h))
    C = math.log10(tried)
    for n, name, k, f, big, N, err, h in rows:
        S = -lg(err)
        if S - C > -0.5:
            hit("Weber class invariant",
                f"e^(pi*sqrt({n})*{k}/24) ~ {N}", S, C,
                f"{name}(sqrt(-{n}))^{k} has degree {P.poldegree(f)} (h={h}); other roots "
                f"<= {big:.3g}{' (Pisot unit)' if big < 1 else ''}; minpoly {str(f)[:60]}")
    return rows


# ------------------------------------------------------------------ Hauptmoduln
LEVELS = {2: 24, 3: 12, 4: 8, 5: 6, 7: 4, 9: 3, 13: 2, 25: 1}  # N: 24/(N-1)


def gen_hauptmoduln(dmax=60000, hmax=4):
    """t_N = (eta(tau)/eta(N tau))^e = 1/q - e + O(q), e = 24/(N-1), at Heegner points
    tau = (-b + sqrt(D))/(2N) of discriminant D (b = 0 or N, so that q is real).
    There t_N(tau) has degree about h(D), and 1/q = +-e^(pi sqrt|D|/N)."""
    tried, rows = 0, []
    for N, e in LEVELS.items():
        for absD in range(3, dmax + 1):
            for b in (0, N):
                if (b * b + absD) % (4 * N) or absD % 4 in (1, 2):
                    continue
                if math.pi * math.sqrt(absD) / N > 92:
                    continue
                h = int(P.qfbclassno(-absD))
                if h > hmax:
                    continue
                tried += 1
                tau = f"({-b}+I*sqrt({absD}))/(2*{N})"
                v = P(f"real((eta({tau},1)/eta({N}*{tau},1))^{e})")
                f = minpoly(v, 4 * h)
                if f is None or abs(P.pollead(f)) != 1:
                    continue
                others, big = roots_info(f, v)
                x = P(f"exp(Pi*sqrt({absD})/{N})")
                tr = -P.polcoef(f, P.poldegree(f) - 1)
                M = tr + e if b == 0 else -(tr + e)  # 1/q = x (b = 0) or -x (b = N)
                err = x - M
                if abs(err) < P(1) / 2:
                    rows.append((N, absD, b, h, f, big, M, err))
    C = math.log10(tried)
    for N, absD, b, h, f, big, M, err in rows:
        S = -lg(err)
        if S - C > -0.5:
            hit(f"Hauptmodul Gamma0({N})", f"e^(pi*sqrt({absD})/{N}) ~ {M}", S, C,
                f"t_{N} at the Heegner point of D=-{absD} (h={h}, b={b}): degree "
                f"{P.poldegree(f)}, other roots <= {big:.3g}; minpoly {str(f)[:60]}")
    print(f"  hauptmoduln: {tried} Heegner points, {len(rows)} near-integers", file=sys.stderr)
    return rows


# ------------------------------------------------------------------ Ramanujan-Sato
FAMILIES = {  # name: (term ratio s(k+1)/s(k) as a GP expression in k, radius)
    "(6k)!/((3k)!k!^3)": ("(6*k+1)*(6*k+2)*(6*k+3)*(6*k+4)*(6*k+5)*(6*k+6)/"
                          "((3*k+1)*(3*k+2)*(3*k+3)*(k+1)^3)", 1 / 1728),
    "(4k)!/k!^4": ("(4*k+1)*(4*k+2)*(4*k+3)*(4*k+4)/(k+1)^4", 1 / 256),
    "(3k)!(2k)!/k!^5": ("(3*k+1)*(3*k+2)*(3*k+3)*(2*k+1)*(2*k+2)/(k+1)^5", 1 / 108),
    "C(2k,k)^3": ("((2*k+1)*(2*k+2))^3/(k+1)^6", 1 / 64),
}


def gen_ramanujan_sato(feed, mmax=600, prec=160):
    """Search z = +-1/m^p for identities  (A + B k) series = sqrt(K)/pi,
    detected as an integer relation among 1/pi^2, S0^2, S0 S1, S1^2."""
    P.set_real_precision(prec)
    for name, (ratio, _) in FAMILIES.items():
        P(f"rs_{len(name)}(z,K)=my(t=1.,s0=0.,s1=0.);for(k=0,K,s0+=t;s1+=k*t;"
          f"t*=({ratio})*z);[s0,s1]")
    found, tried = [], 0
    cands = [(m, p) for m in range(2, mmax + 1) for p in (1, 2, 3, 4)]
    cands += [(int(m), p) for m in feed for p in (1, 2, 3, 4)]
    for name, (ratio, rad) in FAMILIES.items():
        fn = f"rs_{len(name)}"
        for m, p in cands:
            mz = m**p
            if mz * rad < 8 or mz > 10**30:
                continue  # need |z| < radius/8 for fast convergence
            for sgn in (1, -1):
                tried += 1
                K = int(prec / math.log10(mz * rad)) + 5
                s0, s1 = P(f"{fn}({sgn}/{mz},{K})")
                c = P.lindep([1 / P("Pi") ** 2, s0 * s0, s0 * s1, s1 * s1])
                c = [int(t) for t in c]
                if c[0] == 0 or max(map(abs, c)) > 10**30:
                    continue
                val = c[0] / P("Pi") ** 2 + c[1] * s0 * s0 + c[2] * s0 * s1 + c[3] * s1 * s1
                if abs(val) > P(10) ** (-prec + 20):
                    continue
                found.append((name, sgn, m, p, c))
    P.set_real_precision(1500)
    seen = set()
    for name, sgn, m, p, (a, b, cc, d) in found:
        key = (name, sgn * m**p)
        if key in seen:
            continue
        seen.add(key)
        # b X^2 + cc X Y + d Y^2 is (sqrt(b) X + ...)^2 when cc^2 = 4 b d: then
        # sum s(k) (1 + B k) z^k = sqrt(K)/pi with B = cc/(2b), K = -a/b
        if cc * cc == 4 * b * d and b != 0:
            B = base.Fr(cc, 2 * b)
            Kq = base.Fr(-a, b)
            claim = (f"sum {name} (1 + {B}*k) ({'-' if sgn < 0 else ''}1/{m}^{p})^k "
                     f"= sqrt({Kq})/pi")
        else:
            claim = f"{name}, z={'-' if sgn < 0 else ''}1/{m}^{p}: relation {[a, b, cc, d]}"
        digits_per_term = math.log10(m**p * FAMILIES[name][1])
        hit("Ramanujan-Sato series", claim, prec - 20, math.log10(tried),
            f"exact to {prec - 20} digits (tested); {digits_per_term:.1f} digits of pi per term")
    return found


if __name__ == "__main__":
    which = sys.argv[1:] or ["W", "H", "R"]
    if "W" in which:
        gen_weber()
        print("weber done", file=sys.stderr)
    if "H" in which:
        gen_hauptmoduln()
        print("hauptmoduln done", file=sys.stderr)
    if "R" in which:
        feed = [640320, 5280, 960, 396, 882, 1123610, 70880, 27000042, 4186713, 13663,
                3181, 156816, 99, 18, 1584, 4900, 352, 255, 1024, 9801]
        gen_ramanujan_sato(feed)
        print("ramanujan-sato done", file=sys.stderr)
    base.HITS.sort(key=lambda h: -h["score"])
    import json
    json.dump(base.HITS, sys.stdout, indent=1)
