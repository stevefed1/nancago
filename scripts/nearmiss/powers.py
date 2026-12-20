import math, mpmath as mp
mp.mp.dps = 40
lg = lambda v: math.log10(abs(v))

print("== continued fractions of log ratios: the 'coincidences' are convergents ==")
def cf(x, n):
    out = []
    for _ in range(n):
        a = int(mp.floor(x)); out.append(a); x = 1/(x-a)
    return out
def convergents(a):
    h0, h1, k0, k1 = 0, 1, 1, 0
    for ai in a:
        h0, h1 = h1, ai*h1 + h0; k0, k1 = k1, ai*k1 + k0
        yield h1, k1
for name, b, c in [("2 vs 10", 2, 10), ("2 vs 3", 2, 3), ("2 vs pi", 2, mp.pi), ("10 vs pi", 10, mp.pi)]:
    x = mp.log(c)/mp.log(b)
    a = cf(x, 9)
    print(f"log_{name.split()[0]}({name.split()[2]}) = {mp.nstr(x,10)}  cf {a}")
    for p, q in list(convergents(a))[1:7]:
        err = float(abs(q*mp.log(c) - p*mp.log(b)))   # |log(c^q / b^p)|
        print(f"   {name.split()[0]}^{p} ~ {name.split()[2]}^{q}: off by {100*err:.4f}%")

print("\n== how surprising is pi^3 ~ 31?  (factory score: digits minus look-elsewhere) ==")
hits = []
for a in range(1, 9):
    for base, bn in [(mp.pi, "pi"), (mp.e, "e")]:
        v = base**a
        n = int(mp.nint(v)); d = float(abs(v - n))
        S = -lg(d)            # digits after the decimal point that agree
        hits.append((S, f"{bn}^{a} = {mp.nstr(v,12)} ~ {n}"))
C = lg(len(hits))
for S, s in sorted(hits, reverse=True)[:5]:
    print(f"  S={S:5.2f}  score={S-C:5.2f}   {s}")
print(f"  (tried {len(hits)} powers, look-elsewhere C={C:.2f})")

print("\n== exact cousins: 2^3 = 3^2 - 1, and abc quality ==")
def rad(n):
    r, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0: n //= p
        p += 1
    return r*(n if n > 1 else 1)
for a, b, c in [(1, 8, 9), (1, 80, 81), (1, 48, 49), (1, 2400, 2401), (1, 4374, 4375), (2, 3**10*109, 23**5)]:
    q = math.log(c)/math.log(rad(a*b*c))
    print(f"  {a} + {b} = {c}:  rad = {rad(a*b*c)},  quality {q:.4f}")

print("\n== integer relations among log 2, log 3, log 5, log 7, log pi (PSLQ) ==")
for tol in [1e-3, 1e-5]:
    r = mp.pslq([mp.log(2), mp.log(3), mp.log(5), mp.log(7), mp.log(mp.pi)], tol=tol, maxcoeff=60, maxsteps=10**5)
    if r:
        v = sum(k*mp.log(x) for k, x in zip(r, [2, 3, 5, 7, mp.pi]))
        print(f"  tol {tol}: exponents of (2,3,5,7,pi) = {r}, residual {mp.nstr(v,3)}")

print("\n== a mental-math table from three commas ==")
l2 = 0.3                        # 2^10 ~ 10^3
l3 = (3*l2 + 1)/4               # 3^4 = 81 ~ 80 = 2^3 * 10
l7 = (2 - l2)/2                 # 7^2 = 49 ~ 50 = 100/2
lpi = (1 - 0) / 2               # pi^2 ~ 10
for n, est in [(2, l2), (3, l3), (7, l7), ("pi", lpi), ("pi (from pi^3~31~2^5)", (5*l2)/3)]:
    true = math.log10(math.pi if str(n).startswith("pi") else n)
    print(f"  log10 {n}: {est:.4f}  (true {true:.4f}, value off by {100*(10**(est-true)-1):+.1f}%)")
print(f"\n  pi^3 - 31 = {mp.nstr(mp.pi**3-31, 6)};  pi*1e7 vs seconds per year: {math.pi*1e7/(365.25*86400):.4f}")
