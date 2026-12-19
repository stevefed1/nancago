"""Lesson 3: trig functions with a second period, and the group that permutes periods.

Run:  python3 lesson03_elliptic_trig.py        (needs mpmath; writes out/sl2z.png)

Plan.  sin is the inverse of arcsin x = int dt/sqrt(1-t^2).  Put a second factor under the
root, (1 - m t^2) with m = k^2, and invert again: Jacobi's sn(u, k).  It keeps sin's
identities, gains an addition formula that is a group law on a curve, and acquires a
second, imaginary period.  Two periods make a lattice; a lattice has many bases; the
group that changes bases is SL2(Z), and its fundamental domain is Gauss's reduction.
"""

import math
import os
import struct
import zlib

import mpmath as mp

mp.mp.dps = 25
pi = mp.pi


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


# ---------------------------------------------------------------- 1. the circle first
def part1():
    print("1. The circle.  arcsin x = int_0^x dt/sqrt(1-t^2); sin inverts it.")
    quarter = mp.quad(lambda t: 1 / mp.sqrt(1 - t * t), [0, 1])
    print(f"    quarter period int_0^1 = {mp.nstr(quarter, 20)} = pi/2;  period 2 pi")
    print("    Addition: (cos a, sin a) * (cos b, sin b) = rotation; as a rule on points,")
    print("      (x1, y1) * (x2, y2) = (x1 x2 - y1 y2, x1 y2 + x2 y1)  -- algebraic, so it")
    print("    makes sense mod p.  Points on x^2 + y^2 = 1 mod p form a group:")
    for p in (7, 11, 13, 17, 19, 23, 29):
        pts = [(x, y) for x in range(p) for y in range(p) if (x * x + y * y - 1) % p == 0]
        mul = lambda P, Q: ((P[0] * Q[0] - P[1] * Q[1]) % p, (P[0] * Q[1] + P[1] * Q[0]) % p)

        def order(P):
            Q, n = P, 1
            while Q != (1, 0):
                Q, n = mul(Q, P), n + 1
            return n
        cyclic = max(order(P) for P in pts) == len(pts)
        chi = legendre(-1, p)
        print(f"      p = {p:2}: {len(pts):2} points = p - ({chi:+d}),  cyclic: {cyclic}")
    print("    The error term is chi_4(p): whether i = sqrt(-1) exists mod p, i.e. whether")
    print("    the two points at infinity (y = +-ix) are there.  The circle's 'L-function'")
    print("    is L(s, chi_4), and L(1, chi_4) = pi/4 is a rational multiple of its period.\n")


# ---------------------------------------------------------------- 2. sn by inversion
def F(x, m):
    """The incomplete elliptic integral int_0^x dt / sqrt((1-t^2)(1-m t^2))."""
    return mp.quad(lambda t: 1 / mp.sqrt((1 - t * t) * (1 - m * t * t)), [0, x])


def K_of(m):
    """Complete integral F(1, m), by the AGM (project 6): K = pi / (2 AGM(1, k'))."""
    return pi / (2 * mp.agm(1, mp.sqrt(1 - m)))


def sn_real(u, m):
    """Invert u = F(x) by Newton on [0, K], then extend by sn's symmetries."""
    K = K_of(m)
    u = mp.fmod(u, 4 * K)
    if u < 0:
        u += 4 * K
    sign = 1
    if u > 2 * K:                       # sn(u + 2K) = -sn(u)
        u, sign = u - 2 * K, -1
    if u > K:                           # sn(K + v) = sn(K - v)
        u = 2 * K - u
    x = mp.sin(u * pi / (2 * K))        # starting guess: a sine with the same period
    for _ in range(60):
        dx = (F(x, m) - u) * mp.sqrt((1 - x * x) * (1 - m * x * x))
        x = min(max(x - dx, mp.mpf(0)), mp.mpf(1))
        if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 3):
            break
    return sign * x


def part2():
    m = mp.mpf("0.64")
    print(f"2. sn(u, k) inverts F(x) = int_0^x dt/sqrt((1-t^2)(1-k^2 t^2)).   k^2 = {m}")
    print(f"    quarter period K = {mp.nstr(K_of(m), 20)}  (by the AGM;  the integral gives "
          f"{mp.nstr(F(mp.mpf(1), m), 20)})")
    for u in (mp.mpf("0.4"), mp.mpf("1.3"), mp.mpf("3.0")):
        s = sn_real(u, m)
        c, d = mp.ellipfun("cn", u, m=m), mp.ellipfun("dn", u, m=m)
        print(f"    u = {mp.nstr(u, 3)}: ours {mp.nstr(s, 18)}  mpmath {mp.nstr(mp.ellipfun('sn', u, m=m), 18)}"
              f"   sn^2+cn^2 = {mp.nstr(s * s + c * c, 6)}   dn^2+k^2 sn^2 = "
              f"{mp.nstr(d * d + m * s * s, 6)}")
    u = mp.mpf("0.7")
    print(f"    k^2 -> 0: sn(0.7) = {mp.nstr(sn_real(u, mp.mpf('1e-12')), 12)}   sin(0.7) = "
          f"{mp.nstr(mp.sin(u), 12)}")
    print(f"    k^2 -> 1: sn(0.7) = {mp.nstr(sn_real(u, 1 - mp.mpf('1e-12')), 12)}   tanh(0.7) = "
          f"{mp.nstr(mp.tanh(u), 12)}\n")


# ---------------------------------------------------------------- 3. the addition formula
def part3():
    m = mp.mpf("0.64")
    sn, cn, dn = (lambda f: (lambda u: mp.ellipfun(f, u, m=m)))("sn"), \
        (lambda u: mp.ellipfun("cn", u, m=m)), (lambda u: mp.ellipfun("dn", u, m=m))
    a, b = mp.mpf("0.3"), mp.mpf("0.9")
    rhs = (sn(a) * cn(b) * dn(b) + sn(b) * cn(a) * dn(a)) / (1 - m * sn(a) ** 2 * sn(b) ** 2)
    print("3. Euler's addition formula (Fagnano 1718 for the lemniscate, Euler 1751):")
    print("    sn(a+b) = (sn a cn b dn b + sn b cn a dn a) / (1 - k^2 sn^2 a sn^2 b)")
    print(f"    a = 0.3, b = 0.9:  {mp.nstr(sn(a + b), 20)}  vs  {mp.nstr(rhs, 20)}")
    print("    Since d(sn)/du = cn dn, the point (x, y) = (sn u, sn' u) lies on the curve")
    print("    y^2 = (1 - x^2)(1 - k^2 x^2), and adding arguments is a group law on its")
    print("    points -- an elliptic curve.  It is algebraic, so we can count points mod p.")
    print("    a_p = p + 1 - #E, where #E = affine points + (1 + (k^2/p)) points at infinity:")
    print("      p    circle k=0      lemniscate k^2=-1   k=2      2 sqrt p")
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 37, 41):
        naff = lambda m_: sum(1 + legendre((1 - x * x) * (1 - m_ * x * x), p) for x in range(p))
        circle = p - naff(0)                                   # affine circle: p - chi_4(p)
        lem = p + 1 - naff(-1) - (1 + legendre(-1, p))
        k2 = p + 1 - naff(4) - (1 + legendre(4, p))
        print(f"     {p:2}   p - N = {circle:+d}        a_p = {lem:+3d}"
              f"            a_p = {k2:+3d}    {2 * math.sqrt(p):5.2f}")
    print("    The circle's error is +-1 (it has no 'H^1'); an elliptic curve's is up to 2 sqrt p.")
    print("    Lemniscate: a_p = 0 when p = 3 mod 4, and a_p = +-2a when p = a^2 + b^2, a odd")
    print("    (13 = 3^2 + 2^2: +-6;  29 = 5^2 + 2^2: +-10) -- Gauss's last diary entry, 1814.\n")


# ---------------------------------------------------------------- 4. the second period
def part4():
    m = mp.mpf("0.64")
    K, Kp = K_of(m), K_of(1 - m)
    sn = lambda u: mp.ellipfun("sn", u, m=m)
    u = mp.mpc("0.37", "0.21")
    print("4. The second period.  sin(u + 2 pi i) != sin(u), but sn has two periods:")
    print(f"    K = {mp.nstr(K, 15)},  K' = K(k') = {mp.nstr(Kp, 15)}  (k'^2 = 1 - k^2)")
    print(f"    sn(u)          = {mp.nstr(sn(u), 15)}")
    print(f"    sn(u + 4K)     = {mp.nstr(sn(u + 4 * K), 15)}")
    print(f"    sn(u + 2iK')   = {mp.nstr(sn(u + 2j * Kp), 15)}")
    print(f"    sn(u + 2K)     = {mp.nstr(sn(u + 2 * K), 15)}   (minus: half a real period)")
    print(f"    |sn(iK' + 1e-8)| = {mp.nstr(abs(sn(1j * Kp + mp.mpf('1e-8'))), 5)}   (a pole)")
    print("    So sn lives on the lattice  Z 4K + Z 2iK'  -- a function on a torus.\n")
    return K, Kp


# ---------------------------------------------------------------- 5. nome and theta
def thetas(z, q, N=40):
    """Jacobi's four theta functions as q-series (project 5)."""
    t1 = 2 * mp.fsum((-1) ** n * q ** ((n + mp.mpf(1) / 2) ** 2) * mp.sin((2 * n + 1) * z)
                     for n in range(N))
    t2 = 2 * mp.fsum(q ** ((n + mp.mpf(1) / 2) ** 2) * mp.cos((2 * n + 1) * z) for n in range(N))
    t3 = 1 + 2 * mp.fsum(q ** (n * n) * mp.cos(2 * n * z) for n in range(1, N))
    t4 = 1 + 2 * mp.fsum((-1) ** n * q ** (n * n) * mp.cos(2 * n * z) for n in range(1, N))
    return t1, t2, t3, t4


def part5(K, Kp):
    m = mp.mpf("0.64")
    tau = 1j * Kp / K
    q = mp.exp(1j * pi * tau).real
    _, t2, t3, _ = thetas(0, q)
    print("5. The ratio of periods tau = iK'/K, and Jacobi's nome q = e^(i pi tau):")
    print(f"    tau = {mp.nstr(tau, 15)},  q = {mp.nstr(q, 15)}")
    print(f"    k^2 = theta_2^4/theta_3^4 = {mp.nstr(t2**4 / t3**4, 20)}   (it was {m})")
    print(f"    2K/pi = theta_3^2:  {mp.nstr(2 * K / pi, 20)}  vs  {mp.nstr(t3**2, 20)}")
    u = mp.mpf("1.3")
    z = u / t3**2
    t1z, _, _, t4z = thetas(z, q)
    print(f"    sn(1.3) = (theta_3/theta_2) theta_1(z)/theta_4(z), z = u/theta_3^2:  "
          f"{mp.nstr(t3 / t2 * t1z / t4z, 18)}")
    print(f"                                       mpmath: {mp.nstr(mp.ellipfun('sn', u, m=m), 18)}")
    print("    q is tiny (0.06), so a few terms give 25 digits: this is where q-series and")
    print("    theta functions come from (Jacobi, Fundamenta Nova, 1829).\n")


# ---------------------------------------------------------------- 6. SL2(Z)
def reduce_tau(tau):
    """Move tau into |Re| <= 1/2, |tau| >= 1 with T: tau+1 and S: -1/tau.  Returns
    (reduced tau, number of S steps)."""
    steps = 0
    while True:
        tau -= mp.nint(tau.real)
        if abs(tau) < 1 - mp.mpf(10) ** -20:
            tau, steps = -1 / tau, steps + 1
        else:
            return tau, steps


def j_lambda(l):
    return 256 * (1 - l + l * l) ** 3 / (l * l * (1 - l) ** 2)


def j_tau(tau, N=60):
    """1728 E4^3/(E4^3 - E6^2), from q-series with q = e^(2 pi i tau)."""
    q = mp.exp(2j * pi * tau)
    s3 = lambda n: sum(d**3 for d in range(1, n + 1) if n % d == 0)
    s5 = lambda n: sum(d**5 for d in range(1, n + 1) if n % d == 0)
    E4 = 1 + 240 * mp.fsum(s3(n) * q**n for n in range(1, N))
    E6 = 1 - 504 * mp.fsum(s5(n) * q**n for n in range(1, N))
    return 1728 * E4**3 / (E4**3 - E6**2)


def part6():
    print("6. A lattice has many bases.  (w1, w2) -> (a w1 + b w2, c w1 + d w2) gives the same")
    print("   lattice iff the matrix is invertible over Z (det +-1); keeping orientation, det = 1:")
    print("   SL2(Z).  On tau = w2/w1 it acts by tau -> (a tau + b)/(c tau + d).")
    m = mp.mpf("0.64")
    lams = {"l": m, "1-l": 1 - m, "1/l": 1 / m, "1/(1-l)": 1 / (1 - m),
            "l/(l-1)": m / (m - 1), "(l-1)/l": (m - 1) / m}
    print("    k^2 = lambda depends on the basis; the six values a change of basis can")
    print("    produce all give the same j = 256 (1 - l + l^2)^3 / (l^2 (1 - l)^2):")
    for name, l in lams.items():
        print(f"      {name:8} = {mp.nstr(l, 10):>14}   j = {mp.nstr(j_lambda(l), 15)}")
    K, Kp = K_of(m), K_of(1 - m)
    tau = 1j * Kp / K
    print(f"    and from the q-series of E4, E6 at tau = iK'/K:   j = {mp.nstr(j_tau(tau), 15)}")
    print("    Swapping K and K' (k <-> k') is S: tau -> -1/tau.")
    print("    Reduction: T to bring |Re tau| <= 1/2, S when |tau| < 1, repeat.")
    for t in (mp.mpc("0.31", "0.05"), mp.mpc("-2.7", "0.013"), mp.mpc("0.5", "0.2")):
        r, s = reduce_tau(t)
        print(f"      {mp.nstr(t, 6):>22}  ->  {mp.nstr(r, 10):>28}   ({s} S-steps)")
    print("    Gauss's reduction of forms is the same algorithm: the form a x^2 + b xy + c y^2")
    print("    has root tau = (-b + sqrt(D))/(2a).  The three reduced forms of D = -23:")
    js = []
    for a, b, c in ((1, 1, 6), (2, 1, 3), (2, -1, 3)):
        t = (-b + mp.sqrt(23) * 1j) / (2 * a)
        js.append(j_tau(t))
        print(f"      ({a},{b:+d},{c}):  tau = {mp.nstr(t, 10):>26}   j(tau) = "
              f"{mp.nstr(js[-1], 12)}")
    print(f"    Their sum is {mp.nstr(mp.fsum(js).real, 12)}: an integer.  The three j's are the")
    print("    roots of one cubic with integer coefficients (lesson 7).\n")


# ---------------------------------------------------------------- 7. the picture
def write_png(path, w, h, rows):
    raw = b"".join(b"\x00" + bytes(r) for r in rows)
    chunk = lambda t, d: struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)) \
        + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b"")
    with open(path, "wb") as f:
        f.write(png)


def part7(w=900, h=450):
    """Colour each tau by how many S-steps reduce it, and by which half of the fundamental
    domain it lands in: the tiles of the tessellation appear."""
    rows = []
    for py in range(h):
        y = 1.5 * (1 - py / h) + 1e-4
        row = []
        for px in range(w):
            z = complex(-1.5 + 3 * px / w, y)
            steps = 0
            while steps < 60:
                z -= round(z.real)
                if abs(z) < 1:
                    z, steps = -1 / z, steps + 1
                else:
                    break
            parity = (steps + (z.real > 0)) % 2
            shade = max(0, 200 - 30 * steps)
            row += ([shade, shade, 255] if parity else [255, shade // 2, shade // 2])
        rows.append(row)
    os.makedirs("out", exist_ok=True)
    write_png("out/sl2z.png", w, h, rows)
    print("7. Wrote out/sl2z.png: the upper half-plane, -1.5 <= Re <= 1.5, 0 < Im <= 1.5,")
    print("   each point coloured by its reduction (steps darken, halves alternate colour).")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    K, Kp = part4()
    part5(K, Kp)
    part6()
    part7()
