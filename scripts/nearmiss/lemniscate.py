"""Higher-order lemniscate constants, and monomial near misses for them.

    varpi_n = 2 * integral_0^1 dt / sqrt(1 - t^n) = (2/n) B(1/n, 1/2).

varpi_2 = pi, and varpi_4 = 2.62205... is the lemniscate constant.  For even n = 2m,
varpi_n is the length of one petal of the sinusoidal spiral r^m = cos(m theta): the
circle r = cos(theta) for m = 1, Bernoulli's lemniscate r^2 = cos(2 theta) for m = 2.
Every varpi_n with n >= 3 is transcendental (Schneider 1941: B(a, b) for rational a, b,
with a, b and a + b not integers).

Two generators:
  relations: integer relations between log varpi_n, the earlier ones, and logs of 2, 3, 5,
    phi, 1+sqrt2, 2+sqrt3, pi (Gamma's reflection and multiplication formulas make some
    exact, e.g. varpi_6 = (sqrt3/2) varpi_3).  These are identities, not near misses.
  monomials: varpi_n ~ 2^a 3^b 5^c phi^d pi^e with quarter exponents in [-3, 3]; for
    n = 4 this family contains Gamma(1/4) ~ sqrt(12 sqrt(pi)/phi), i.e. varpi ~ 3 sqrt2/phi.
    Expected best |log gap| is 1/(2 rho T), for rho candidates per unit of log near the
    target and T targets, so C = log10(2 rho T).
"""

import json
import math
import sys
from itertools import product

import numpy as np

import factory as base
from factory import P, hit, lg

UNITS = [("2", "2"), ("3", "3"), ("5", "5"), ("phi", "(1+sqrt(5))/2"),
         ("1+sqrt2", "1+sqrt(2)"), ("2+sqrt3", "2+sqrt(3)"), ("pi", "Pi")]
MONO = [("2", "2"), ("3", "3"), ("5", "5"), ("phi", "(1+sqrt(5))/2"), ("pi", "Pi")]
RELATIONS = []


def varpi(n):
    return P(f"2/{n}*gamma(1/{n})*gamma(1/2)/gamma(1/{n}+1/2)")


def gen_relations(nmax=12, hmax=1000):
    """Each varpi_n either satisfies a small multiplicative relation with the earlier
    ones (and the units above), or joins the basis as a new constant."""
    names, logs = [], []
    ulogs = [P(f"log({e})") for _, e in UNITS]
    for n in range(3, nmax + 1):
        v = P.log(varpi(n))
        vec = [v] + logs + ulogs
        c = [int(x) for x in P.lindep(vec)]
        resid = sum(a * x for a, x in zip(c, vec))
        if c[0] and max(map(abs, c)) < hmax and lg(resid) < -400:
            rhs = {nm: f"{-a}/{c[0]}" for a, nm in zip(c[1:], names + [u for u, _ in UNITS])
                   if a}
            rhs = {nm: str(P(q)) for nm, q in rhs.items()}  # reduce the fractions
            RELATIONS.append(dict(n=n, claim=f"varpi_{n} = " + " * ".join(
                f"({nm})^({q})" for nm, q in rhs.items()), checked_to="1e-400"))
        else:
            names.append(f"varpi_{n}")
            logs.append(v)
    return names


def gen_monomials(targets, show=3):
    """targets: the independent varpi_n (a relation would only repeat another's hits)."""
    ex = np.arange(-12, 13) / 4
    L = np.array([float(P(f"log({e})")) for _, e in MONO])
    grid = np.array(list(product(range(len(ex)), repeat=len(MONO))), dtype=np.int8)
    vals = ex[grid] @ L
    for n in targets:
        x = varpi(n)
        t = float(P.log(x))
        rho = np.count_nonzero(np.abs(vals - t) < 0.5)
        C = math.log10(2 * rho * len(targets))
        for k in np.argsort(np.abs(vals - t))[:show]:
            es = [str(P(f"{int(round(4 * ex[j]))}/4")) for j in grid[k]]
            y = P(" * ".join(f"({e})^({q})" for (_, e), q in zip(MONO, es)))
            S = -(lg(y - x) - lg(x))
            if S > 200:
                continue  # an exact identity, not a near miss
            mono = " ".join(f"{nm}^{q}" for (nm, _), q in zip(MONO, es) if q != "0")
            hit("lemniscate monomial", f"varpi_{n} ~ {mono}", S, C,
                f"best of {len(vals):,} monomials over {len(targets)} targets; "
                "varpi_n = (2/n)B(1/n,1/2) is transcendental (Schneider)")


if __name__ == "__main__":
    new = gen_relations()
    gen_monomials([int(nm.split("_")[1]) for nm in new])
    base.HITS.sort(key=lambda h: -h["score"])
    json.dump(dict(constants={f"varpi_{n}": str(varpi(n))[:40] for n in range(2, 13)},
                   independent=new, relations=RELATIONS, hits=base.HITS),
              sys.stdout, indent=1)
