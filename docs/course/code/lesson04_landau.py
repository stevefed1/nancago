"""Lesson 4: Landau.  A one-sided bound on primes is enough to rule out zeros.

Run:  python3 lesson04_landau.py        (needs mpmath; writes out/explicit.png)

Plan.  The prime sum psi(x) = sum_{n <= x} Lambda(n) is x plus waves x^rho/rho, one for each
zero rho of zeta (lesson 2's explicit formula, now computed).  A wave swings up as far as it
swings down.  So if psi(x) - x never goes far *above* x^theta, no zero can have real part
above theta.  Landau's lemma (1905) makes this rigorous: a Laplace transform of something
positive (a moment generating function) first breaks down on the real axis.  The RH proof's
first step is exactly this, with a weight chosen so that every zero of every L(s, chi) mod q
pushes the same way.
"""

import math
import os
import struct
import zlib

import mpmath as mp

mp.mp.dps = 30


def mangoldt(N):
    """Lambda(n) for n <= N: log p at prime powers p^k, else 0."""
    lam = [0.0] * (N + 1)
    sieve = bytearray([1]) * (N + 1)
    for p in range(2, N + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(range(p * p, N + 1, p)))
            q = p
            while q <= N:
                lam[q] = math.log(p)
                q *= p
    return lam


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


# ------------------------------------------------- 1. Landau's lemma is Pringsheim's
def part1():
    print("1. Positive coefficients cannot hide a singularity off the real axis.")
    print("   For a_n >= 0:  |sum a_n n^-(sigma+it)| <= sum a_n n^-sigma.  Expand at a real point")
    print("   sigma0 in powers of t = sigma0 - s:  f(sigma0 - t) = sum_k c_k t^k, with")
    print("   c_k = sum a_n (log n)^k n^-sigma0 / k!  >= 0.  A power series with coefficients >= 0")
    print("   is singular at the positive end of its disc (Pringsheim 1894), so the disc around")
    print("   sigma0 reaches exactly to the nearest *real* singularity: Landau's lemma.\n")
    s0 = 2
    zc = [mp.zeta(s0, 1, k) * (-1) ** k / mp.factorial(k) for k in range(41)]
    eta = lambda s: (1 - mp.mpf(2) ** (1 - s)) * mp.zeta(s)
    ec = [c * (-1) ** k for k, c in enumerate(mp.taylor(eta, s0, 40))]
    print("   k    zeta: c_k        c_k^(-1/k)   |   eta (signs alternate): c_k       |c_k|^(-1/k)")
    for k in (1, 2, 5, 10, 20, 40):
        print(f"  {k:3}  {mp.nstr(zc[k], 8):>14}  {mp.nstr(zc[k] ** (-1 / mp.mpf(k)), 6):>10}"
              f"   |  {mp.nstr(ec[k], 8):>16}  {mp.nstr(abs(ec[k]) ** (-1 / mp.mpf(k)), 6):>12}")
    print("   zeta: every c_k > 0 and the radius -> 1, the distance from 2 to the pole at s = 1.")
    print("   eta = sum (-1)^(n+1) n^-s also converges only for Re s > 0, but its coefficients")
    print("   change sign and its radius keeps growing: eta is entire.  Signs can hide a wall;")
    print("   positive coefficients cannot.  (Probabilists know this as: the moment generating")
    print("   function E[e^{tX}] of a positive measure is singular where it stops converging.)")
    t = 14.134725
    print(f"\n   The inequality itself: |zeta(2+{t}i)| = {mp.nstr(abs(mp.zeta(2 + t * 1j)), 6)}"
          f" <= zeta(2) = {mp.nstr(mp.zeta(2), 6)}\n")


# ------------------------------------------------- 2. psi(x) from the zeros
def psi_explicit(x, zeros):
    """x - sum_rho x^rho/rho - log 2pi - log(1 - x^-2)/2, zeros in conjugate pairs."""
    lx = math.log(x)
    s = x - math.log(2 * math.pi) - 0.5 * math.log(1 - x ** -2)
    for g in zeros:
        rho = complex(0.5, g)
        s -= 2 * (complex(math.cos(g * lx), math.sin(g * lx)) * math.sqrt(x) / rho).real
    return s


def part2(lam, zeros):
    print("2. The explicit formula, computed.  psi(x) = x - sum over zeros x^rho/rho - log 2pi - ...")
    psi, out = 0.0, {}
    marks = {100, 1000, 10007, 30000, 100000}
    for n in range(1, len(lam)):
        psi += lam[n]
        if n in marks:
            out[n] = psi
    print(f"   {'x':>7} {'psi(x)':>12} {'x':>8} {'from 100 zeros':>15} {'(psi-x)/sqrt x':>15}")
    for x, p in sorted(out.items()):
        xm = x + 0.5   # between integers, away from the jumps
        print(f"   {x:7} {p:12.3f} {x:8} {psi_explicit(xm, zeros):15.3f} {(p - x) / math.sqrt(x):15.4f}")
    worst_hi = worst_lo = 0.0
    psi = 0.0
    for n in range(1, len(lam)):
        psi += lam[n]
        if n > 100:
            r = (psi - n) / math.sqrt(n)
            worst_hi, worst_lo = max(worst_hi, r), min(worst_lo, r)
    print(f"   For 100 < x <= {len(lam) - 1}: (psi(x) - x)/sqrt(x) stays in [{worst_lo:.3f}, {worst_hi:.3f}].")
    print("   Each zeta zero at 1/2 + i*gamma contributes a wave sqrt(x) cos(gamma log x - phase):")
    print("   all of the same size x^(1/2), which is what RH says.\n")


# ------------------------------------------------- 3. a fake zero
def part3():
    beta, gamma = 0.8, 30.0
    rho = complex(beta, gamma)
    theta = 0.7
    print(f"3. Plant a fake zero at {beta} + {gamma}i (and its conjugate).  It adds the wave")
    print(f"   -2 Re(x^rho/rho) = -(2/|rho|) x^{beta} cos({gamma} log x - arg rho).  Suppose someone")
    print(f"   proved psi(x) - x <= C x^{theta}.  Compare the wave with x^{theta}, decade by decade:")
    print(f"   {'decade':>12} {'max wave/x^0.7':>16} {'min wave/x^0.7':>16}")
    for e in range(4, 25, 4):
        hi = lo = 0.0
        for i in range(4000):
            lx = (e + i / 4000) * math.log(10)
            w = -2 * (complex(math.cos(gamma * lx), math.sin(gamma * lx)) * math.exp(beta * lx) / rho).real
            r = w / math.exp(theta * lx)
            hi, lo = max(hi, r), min(lo, r)
        print(f"   {'10^' + str(e) + '..10^' + str(e + 1):>12} {hi:16.3f} {lo:16.3f}")
    print("   The wave goes up exactly as far as it goes down, and grows like x^(beta - theta).")
    print("   So an upper bound alone already forbids it: no C works.  With infinitely many waves")
    print("   one might hope they conspire to cancel the upswings forever; Landau's lemma says")
    print("   they cannot, because the transform of C x^theta - (psi - x), a positive function,")
    print("   would have to be singular first on the real axis, and the zeros are not there.\n")


# ------------------------------------------------- 4. the criterion, written out
def part4():
    print("4. The criterion.  If psi(x) - x <= C x^theta for large x, then")
    print("      G(s) = int_1^oo (C x^theta + x - psi(x)) x^(-s-1) dx")
    print("   has an integrand >= 0 (for large x), and equals")
    print("      C/(s - theta) + 1/(s - 1) - (1/s)(-zeta'/zeta)(s) + (entire near Re s > theta).")
    print("   -zeta'/zeta has a pole at every zero rho, residue -(order of rho).  By Landau, G is")
    print("   analytic up to a real singularity <= theta (s = 1 cancels: 1/(s-1) against zeta's")
    print("   pole; zeta has no real zeros in (0, 1)).  So no zero has Re rho > theta.")
    print("   One-sided bound in, zero-free half-plane out.  Theta = 1/2 + eps for all eps is RH.\n")
    # numeric check of the Mellin identity at s = 2 with C = 0, theta unused:
    s = 2
    N = 200000
    lam = mangoldt(N)
    # int_1^N (x - psi(x)) x^-3 dx, psi piecewise constant: exact pieces.
    pieces, psi = [], 0.0
    for n in range(1, N):
        psi += lam[n]
        pieces.append((n ** (1 - s) - (n + 1) ** (1 - s)) / (s - 1))   # int x^-s
        pieces.append(-psi * (n ** -s - (n + 1) ** -s) / s)             # int psi x^(-s-1)
    acc = math.fsum(pieces)    # the tail past N is O(N^-1.5)
    pred = 1 / mp.mpf(s - 1) - mp.zeta(s, 1, 1) / mp.zeta(s) / s * (-1)
    print(f"   Check at s = 2 (C = 0):  int_1^{N} (x - psi(x)) x^-3 dx = {f'{acc:.8f}'}")
    print(f"   1/(s-1) - (1/s)(-zeta'/zeta)(s) at s = 2         = {mp.nstr(pred, 8)}\n")


# ------------------------------------------------- 5. the RH proof's weight
def chars_mod8():
    """The four characters mod 8, as value lists on 0..7 (all real)."""
    t = [0, 1, 0, 1, 0, 1, 0, 1]
    c4 = [0, 1, 0, -1, 0, 1, 0, -1]
    c8 = [0, 1, 0, -1, 0, -1, 0, 1]
    c8b = [0, 1, 0, 1, 0, -1, 0, -1]
    return {"trivial": t, "chi_-4": c4, "chi_8": c8, "chi_-8": c8b}


def first_zeros(vals, tmax=12.0, step=0.04):
    """Zeros 1/2 + it of L(s, chi), 0 < t < tmax: local minima of |L| refined by findroot."""
    f = lambda t: mp.dirichlet(mp.mpc(0.5, t), vals)
    ts = [step * i for i in range(1, int(tmax / step))]
    ab = [abs(f(t)) for t in ts]
    out = []
    for i in range(1, len(ts) - 1):
        if ab[i] < ab[i - 1] and ab[i] < ab[i + 1] and ab[i] < 0.2:
            try:
                z = mp.findroot(lambda s: mp.dirichlet(s, vals), mp.mpc(0.5, ts[i]))
                if abs(z.real - 0.5) < 1e-6:
                    out.append(float(z.imag))
            except (ValueError, ZeroDivisionError):
                pass
    return out


def part5():
    q, d = 8, 7
    print(f"5. The RH proof's version (Criterion.lean).  Fix q = {q} and a prime d = {d} (d = 7 mod 8),")
    print(f"   K = Q(sqrt(-{d})).  Weight  lambda(n) = Lambda(n) (1 - (n/{d}))  on n = 1 mod {q}, else 0.")
    print("   (n/d) = +1: p splits in K, weight 0.  (n/d) = -1: p is inert, weight 2 log p.")
    print("   So lambda(n) >= 0, and it counts inert primes: what the Diophantine machine bounds.")
    print("   Primes p = 1 mod 8 below 200 and their weight / log p:")
    row = [(p, 1 - legendre(p, d)) for p in range(3, 200, 2)
           if all(p % r for r in range(2, int(p ** 0.5) + 1)) and p % q == 1]
    print("   " + "  ".join(f"{p}:{w}" for p, w in row))
    print()
    print("   Why restrict to n = 1 mod q?  Orthogonality (lesson 1):")
    print("      [n = 1 mod q] = (1/phi(q)) sum_chi chi(n), so")
    print("      sum_{n = 1 mod q} Lambda(n) n^-s = (1/phi(q)) sum_chi (-L'/L)(s, chi).")
    print("   Every zero of every L(s, chi) mod q is a pole here with the SAME sign of residue.")
    print("   A bare twist like -zeta'/zeta + L'/L(s, chi_K) would let a zero of zeta cancel a")
    print("   zero of L(s, chi_K) at the same point; summing over all chi, nothing can cancel.")
    print("   The (1 - (n/d)) factor brings in the twisted family L(s, chi (./d)) with the opposite")
    print("   sign; the proof picks d so those have no zeros near the zero rho it is excluding")
    print("   (exists_entireL_quadTwist_ne_zero).  Lowest zeros, 0 < t < 12:")
    ch = chars_mod8()
    for name, v in ch.items():
        tw = [v[n % 8] * legendre(n, d) for n in range(56)]
        z1 = first_zeros(v)
        z2 = first_zeros(tw)
        print(f"   {name:8}  L(s,chi): {', '.join(f'{z:.4f}' for z in z1) or '-':30}"
              f"  twisted by (./7): {', '.join(f'{z:.4f}' for z in z2) or '-'}")
    print("   (The trivial character mod 8 has zeta's zeros: 14.1347 is past 12.)")
    print("   No coincidences: the twisted zeros sit elsewhere, so they cannot cancel the others.\n")

    N = 10 ** 6
    lam = mangoldt(N)
    marks = [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]
    S1 = S0 = 0.0
    vals = {}
    for n in range(2, N + 1):
        if n % q == 1 and lam[n]:
            w = lam[n] * (1 - legendre(n, d))
            S1 += w / n
            S0 += w
        if n in marks:
            vals[n] = (S1, S0)
    print("   Mertens in progressions: sum_{n<=x} lambda(n)(1/n - 1/x) - log(x)/phi(q) -> c_q:")
    for x in marks:
        s1, s0 = vals[x]
        print(f"     x = 10^{round(math.log10(x))}:  {s1 - s0 / x - math.log(x) / 4:.5f}")
    print("   The theorem the RH proof needs: this remainder R_q(x) is at most x^(beta - 1) for")
    print("   large x, for every prime d in a class mod q.  An upper bound only.  Theorems A, B, C")
    print("   are how they get it; Landau turns it into: no zero of any L(s, chi) mod q with")
    print("   Re s > beta.  Every chi has some modulus q dividing a q0, so this is GRH.\n")


# ------------------------------------------------- picture
def write_png(path, w, h, px):
    raw = b"".join(b"\x00" + bytes(px[y * w * 3:(y + 1) * w * 3]) for y in range(h))
    chunk = lambda t, d: struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))
    with open(path, "wb") as f:
        f.write(png)


def picture(lam, zeros):
    """(psi(x) - x)/sqrt(x) for 10 < x < 10^5 on a log scale (black), the same from 100 zeros
    (red), and the y = 0 axis."""
    W, H = 1000, 400
    px = [255] * (W * H * 3)

    def dot(x, y, c):
        if 0 <= x < W and 0 <= y < H:
            i = (y * W + x) * 3
            px[i:i + 3] = c

    ymax = 1.0
    Y = lambda v: int(H / 2 - v / ymax * (H / 2 - 10))
    for x in range(W):
        dot(x, Y(0), [150, 150, 150])
    N = len(lam) - 1
    lo, hi = math.log(10), math.log(N)
    psi, col = 0.0, {}
    for n in range(1, N + 1):
        psi += lam[n]
        if n > 10:
            X = int((math.log(n) - lo) / (hi - lo) * (W - 1))
            v = (psi - n) / math.sqrt(n)
            a, b = col.get(X, (v, v))
            col[X] = (min(a, v), max(b, v))
    for X, (a, b) in col.items():          # the range of the true values in each column
        for y in range(Y(b), Y(a) + 1):
            dot(X, y, [60, 60, 60])
    prev = None
    for X in range(W):                     # the 100-zero curve, joined up, 2 px thick
        x = math.exp(lo + X / (W - 1) * (hi - lo))
        y = Y((psi_explicit(x, zeros) - x) / math.sqrt(x))
        y0 = y if prev is None else prev
        for yy in range(min(y, y0), max(y, y0) + 1):
            dot(X, yy, [220, 30, 30])
            dot(X, yy + 1, [220, 30, 30])
        prev = y
    os.makedirs("out", exist_ok=True)
    write_png("out/explicit.png", W, H, px)
    print("Wrote out/explicit.png: (psi(x) - x)/sqrt(x), 10 < x < 10^5, log scale; black = primes,")
    print("red = 100 zeros of zeta.  Grey line = 0.")


if __name__ == "__main__":
    part1()
    lam = mangoldt(100000)
    zeros = [float(mp.zetazero(k).imag) for k in range(1, 101)]
    part2(lam, zeros)
    part3()
    part4()
    part5()
    picture(lam, zeros)
