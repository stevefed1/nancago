"""Two ways to approximate a real by quadratic surds, measured against height."""
import sys
import cypari2
P = cypari2.Pari(); P.set_real_precision(400)
lg = lambda v: float(P.log(abs(v)) / P.log(10))

def height(pol):
    return max(abs(int(c)) for c in pol.Vec())

def best_root(pol, x):
    a, b, c = (pol.polcoef(k) for k in (2, 1, 0))
    s = P(f"sqrt({b * b - 4 * a * c})")  # string eval uses realprecision
    return min(((-b + s) / (2 * a), (-b - s) / (2 * a)), key=lambda r: abs(r - x))

def periodic_completion(x, n):
    """[a0; a1..an, a1..an, ...]: the quadratic surd sharing x's first n terms."""
    a = [int(t) for t in P.contfrac(x)[: n + 1]]
    period = "[" + ",".join(map(str, a[1:])) + "]"
    # y = [a1; ..., an, y] is a quadratic surd; solve with PARI's convergent matrix
    M = P(f"contfracpnqn({period})")
    p, pp, q, qp = M[0, 0], M[0, 1], M[1, 0], M[1, 1]
    pol = P(f"({q})*t^2 + ({qp}-({p}))*t - ({pp})")   # y = (p y + pp)/(q y + qp)
    y = max(P(f"polrootsreal({pol})"))
    alpha = a[0] + 1 / y
    m = P.algdep(alpha, 2)
    return alpha, m

for name, x in [("2^(1/3)", P("2^(1/3)")), ("pi", P("Pi")), ("e", P("exp(1)"))]:
    print(f"\n{name}:  exponent = -log|x - alpha| / log H(alpha)")
    print("  Davenport-Schmidt style (best quadratic polynomials, via lindep):")
    seen = set()
    for d in range(10, 121, 10):
        c = P.lindep([P(1), x, x**2], d)
        pol = P(f"{c[2]}*t^2+{c[1]}*t+{c[0]}")
        if pol in seen or pol.poldegree() < 2: continue
        seen.add(pol)
        H, r = height(pol), best_root(pol, x)
        print(f"    H=10^{lg(H):5.1f}  |x-alpha|=10^{lg(r - x):7.1f}  exponent {-lg(r - x)/lg(H):.2f}")
    print("  periodic completions of the continued fraction:")
    for n in (4, 8, 16, 32):
        alpha, m = periodic_completion(x, n)
        H = height(m)
        print(f"    n={n:2}  H=10^{lg(H):5.1f}  |x-alpha|=10^{lg(alpha - x):7.1f}  exponent {-lg(alpha - x)/lg(H):.2f}")
