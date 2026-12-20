"""Unexpectedly round numbers in transcendental bases.

Write a target x greedily in base b (digits 0..floor(b)); stop after digit position m and
call the rest the remainder r.  The digits above m form a sparse string with k nonzero
digits spread over L positions.
  S = log10(x / r)                       digits of agreement
  C = log10(#such strings) + log10(#(base, target) pairs) + log10(#cutoffs)
score = S - C, the factory's rule.

Also reported: the run of zeros after digit m, counted straight through the point (the
point only marks b^0; in base b, "1100.00" and "11.0000" are equally round).  A run of z
zeros is worth about z*log10(b) decimal digits, which is most of S.

Run:  python3 bases.py   (needs mpmath)
"""
import math, itertools, mpmath as mp
mp.mp.dps = 60

K = {  # name: (value, status)
 "pi": (mp.pi, "T Lindemann 1882"), "e": (mp.e, "T Hermite 1873"),
 "e^pi": (mp.exp(mp.pi), "T Gelfond 1929"), "2^sqrt2": (2**mp.sqrt(2), "T Gelfond-Schneider"),
 "ln2": (mp.log(2), "T Lindemann"), "ln10": (mp.log(10), "T"),
 "lemn": (mp.gamma(0.25)**2/(2*mp.sqrt(2*mp.pi)), "T Schneider 1937 (lemniscate, lesson 3)"),
 "Gauss": (1/mp.agm(1, mp.sqrt(2)), "T (Gauss's constant, AGM)"),
 "Gamma(1/4)": (mp.gamma(0.25), "T Chudnovsky 1976"), "Gamma(1/3)": (mp.gamma(mp.mpf(1)/3), "T Chudnovsky"),
 "Dottie": (mp.findroot(lambda x: mp.cos(x)-x, 0.7), "T (cos x = x; Lindemann-Weierstrass)"),
 "Omega": (mp.lambertw(1).real, "T (x e^x = 1)"), "sin1": (mp.sin(1), "T"),
 "gamma": (mp.euler, "? not even known irrational"), "Catalan": (mp.catalan, "? irrationality open"),
 "zeta3": (mp.zeta(3), "irrational (Apery 1978), transcendence open"), "zeta5": (mp.zeta(5), "?"),
 "Khinchin": (mp.khinchin, "?"), "Glaisher": (mp.glaisher, "?"),
 "Feigenbaum": (mp.mpf("4.669201609102990671853203820466201617258185577475768632745651343"), "?"),
 "e+pi": (mp.e+mp.pi, "T per the OpenAI result we read"), "pi^e": (mp.pi**mp.e, "?"),
 "Champernowne": (mp.mpf("0." + "".join(map(str, range(1, 60)))), "T Mahler 1937"),
 "Liouville": (mp.fsum(mp.mpf(10)**(-math.factorial(n)) for n in range(1, 8)), "T Liouville 1844"),
}
bases = {k: v for k, (v, _) in K.items() if v > 1.5}
targets = {}
for k, (v, _) in K.items():
    for n in range(1, 7):
        targets[f"{k}^{n}" if n > 1 else k] = v**n
for n in range(2, 101):
    targets[str(n)] = mp.mpf(n)

def digits(x, b, lo=-14):
    top = int(mp.floor(mp.log(x)/mp.log(b)))
    out, r = [], x
    for m in range(top, lo-1, -1):
        d = int(mp.floor(r / b**m)); out.append((m, d)); r -= d * b**m
        yield m, d, r, top

pairs = sum(1 for b in bases for t in targets)
hits = []
for bn, b in bases.items():
    for tn, x in targets.items():
        if tn.split("^")[0] == bn: continue
        D = int(mp.floor(b)) + 1                       # digit alphabet size
        k = 0; cut = 0
        for m, d, r, top in digits(x, b):
            k += d != 0; cut += 1
            if r <= 0 or k == 0: continue
            L = top - m + 1
            S = float(mp.log10(x / r))
            Cs = math.log10(math.comb(L, k) * (D-1)**k)
            sc = S - Cs - math.log10(pairs) - math.log10(20)
            hits.append((sc, S, bn, tn, m, k))
best = {}
for h in sorted(hits, reverse=True):
    key = (h[2], h[3])
    if key not in best: best[key] = h
def expand(x, b, mstop):
    sep = ":" if b >= 10 else ""          # base e^pi has digits up to 23
    s = ""
    for m, d, r, top in digits(x, b, lo=mstop - 3):
        if m == -1: s += "."
        elif s: s += sep
        s += str(d)
    return s


def zero_run(x, b, m):
    """Zeros after digit position m, before the next nonzero digit."""
    z = 0
    for mm, d, r, top in digits(x, b, lo=m - 40):
        if mm >= m: continue
        if d: break
        z += 1
    return z
print(f"{len(bases)} bases x {len(targets)} targets = {pairs} pairs\n")
print(" score  digits  nonzero  zeros  target in base")
for sc, S, bn, tn, m, k in sorted(best.values(), reverse=True)[:14]:
    z = zero_run(targets[tn], bases[bn], m)
    print(f"{sc:6.2f}  {S:6.2f}  {k:7}  {z:5}  {tn:>12} = ({expand(targets[tn], bases[bn], m)})_{bn}")
print("\ne^6 in base pi:", expand(mp.e**6, mp.pi, -12))
print("\nconstants and their status:")
for k, (v, s) in K.items(): print(f"  {k:13} {mp.nstr(v, 12):>16}   {s}")
