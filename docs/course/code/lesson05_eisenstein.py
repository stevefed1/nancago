"""Lesson 5: Eisenstein series, and why small spaces force identities.

Run:  python3 lesson05_eisenstein.py        (needs mpmath)

Plan.  Lesson 3 ended with lattices and the group SL2(Z) that changes their bases.  The
simplest functions of a lattice are its power sums  G_k = sum' 1/w^k  over the nonzero
lattice points w.  As functions of tau (lattice Z + Z tau) they are Eisenstein series: they
are modular of weight k, have q-expansions whose coefficients are divisor sums, and give
the elliptic curve of the lattice.  The space M_k of such forms is tiny (dimension about
k/12), so whenever two constructions land in the same space they must agree, which is the
same reason that any two alternating n-forms on an n-dimensional space are proportional.
Every identity in this lesson is "dimension 1 (or 2)" plus "check a few coefficients".
"""

import cmath
import math
from fractions import Fraction as Fr

import mpmath as mp

mp.mp.dps = 30


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def bernoulli(n):
    """B_n with B_1 = -1/2, from sum_{j<m} C(m+1, j) B_j = -(m+1) B_m."""
    B = [Fr(1)]
    for m in range(1, n + 1):
        B.append(-sum(math.comb(m + 1, j) * B[j] for j in range(m)) / (m + 1))
    return B[n]


def E(k, N):
    """q-expansion of E_k = 1 - (2k/B_k) sum sigma_{k-1}(n) q^n, exact, to q^(N-1)."""
    c = -Fr(2 * k) / bernoulli(k)
    return [Fr(1)] + [c * sigma(k - 1, n) for n in range(1, N)]


def mul(a, b):
    N = min(len(a), len(b))
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(N)]


def lin(*terms):
    """sum of coefficient * series."""
    N = min(len(s) for _, s in terms)
    return [sum(c * s[n] for c, s in terms) for n in range(N)]


def evalq(series, tau):
    q = mp.exp(2j * mp.pi * tau)
    return mp.fsum(mp.mpf(c.numerator) / c.denominator * q ** n for n, c in enumerate(series))


def Ek_num(k, tau, N=120):
    """E_k(tau) in floating point, for large k where exact fractions are slow."""
    q = mp.exp(2j * mp.pi * tau)
    c = -mp.mpf(2 * k) / mp.bernoulli(k)
    return 1 + c * mp.fsum(sigma(k - 1, n) * q ** n for n in range(1, N))


# ------------------------------------------------- 1. lattice sums are q-series
def part1():
    print("1. Power sums of a lattice.  G_k(tau) = sum over (m,n) != 0 of 1/(m + n tau)^k.")
    print("   Odd k: w and -w cancel, G_k = 0.  Even k >= 4: converges absolutely.  Claim:")
    print("   G_k(tau) = 2 zeta(k) E_k(tau),  E_k = 1 - (2k/B_k) sum sigma_{k-1}(n) q^n,  q = e^{2 pi i tau}.")
    tau = complex(0.1, 1.1)
    for k, M in ((4, 300), (6, 150)):
        s = 0j
        for m in range(-M, M + 1):
            for n in range(-M, M + 1):
                if m or n:
                    s += (m + n * tau) ** -k
        rhs = 2 * mp.zeta(k) * evalq(E(k, 40), tau)
        print(f"   k={k}: direct sum over |m|,|n| <= {M}: {s.real:.6f}{s.imag:+.6f}i"
              f"   2 zeta(k) E_k: {mp.nstr(rhs.real, 7)}{float(rhs.imag):+.6f}i")
    print("   Why divisor sums?  Sum over m first: sum_m 1/(m+z)^k is a derivative of pi cot(pi z),")
    print("   and pi cot(pi z) = -pi i (1 + 2 sum_r q^r) for Im z > 0 (a geometric series).  Each row")
    print("   n gives sum_r r^{k-1} q^{nr}; collecting q^N over n*r = N gives sigma_{k-1}(N).")
    print("   And 2k/B_k is where lesson 2's zeta(k) = (Bernoulli) * pi^k went.")
    for k in (4, 6, 8, 10, 12):
        c = -Fr(2 * k) / bernoulli(k)
        print(f"     E_{k:<2} = 1 {'+' if c > 0 else '-'} {abs(c)} * sum sigma_{k - 1}(n) q^n")
    print()


# ------------------------------------------------- 2. weight k
def part2():
    print("2. Weight.  Scaling the lattice by c scales G_k by c^-k (each 1/w^k does).  The lattice")
    print("   Z + Z(-1/tau) is (1/tau)(Z tau + Z), the same lattice as Z + Z tau scaled by 1/tau, so")
    print("      E_k(-1/tau) = tau^k E_k(tau),     and E_k(tau + 1) = E_k(tau) since q is unchanged.")
    tau = mp.mpc(0.23, 0.81)
    for k in (4, 6, 8):
        a = evalq(E(k, 60), -1 / tau)
        b = tau ** k * evalq(E(k, 60), tau)
        print(f"   k={k}: E_k(-1/tau) = {mp.nstr(a, 10)}   tau^k E_k(tau) = {mp.nstr(b, 10)}")
    print("   Weight k = 'transforms like dz^(-k)': a form of weight k is f(tau) d tau^(k/2), a")
    print("   section of a power of the line of differentials.  Weight 2 would be the most natural,")
    print("   and it is exactly the case where the lattice sum fails to converge absolutely:")
    tau = mp.mpc(0.23, 0.81)
    e2 = lambda t: 1 - 24 * mp.fsum(sigma(1, n) * mp.exp(2j * mp.pi * t * n) for n in range(1, 200))
    a, b = e2(-1 / tau), tau ** 2 * e2(tau)
    print(f"   E_2 = 1 - 24 sum sigma_1(n) q^n:  E_2(-1/tau) - tau^2 E_2(tau) = {mp.nstr(a - b, 10)}")
    print(f"                                     12 tau/(2 pi i)              = {mp.nstr(12 * tau / (2j * mp.pi), 10)}")
    print("   E_2 is only 'quasi-modular'.  (It matters later: sphere packing and e + pi use it.)\n")


# ------------------------------------------------- 3. the curve of the lattice
def part3():
    print("3. The curve.  With g2 = 60 G_4 and g3 = 140 G_6, Weierstrass' p-function of the lattice")
    print("   satisfies p'^2 = 4 p^3 - g2 p - g3: the lattice IS an elliptic curve (lesson 3, run")
    print("   backwards: there sn inverted an integral; here the lattice comes first).")
    G = lambda k, t: 2 * mp.zeta(k) * evalq(E(k, 40), t)
    i, rho = mp.mpc(0, 1), mp.exp(2j * mp.pi / 3)
    lem = mp.gamma(0.25) ** 2 / (2 * mp.sqrt(2 * mp.pi))
    print(f"   tau = i (square lattice):   G_6 = {mp.nstr(abs(G(6, i)), 3)}   (a rotation by i fixes")
    print(f"     the lattice and multiplies G_6 by i^-6 = -1, so G_6 = 0).  g2 = {mp.nstr(60 * G(4, i).real, 12)}")
    print(f"     = 4 varpi^4 = {mp.nstr(4 * lem ** 4, 12)}, varpi the lemniscate constant of lesson 3:")
    print("     scaled by varpi the curve is y^2 = 4x^3 - 4x, the lemniscate's.")
    print(f"   tau = rho (hexagonal):      G_4 = {mp.nstr(abs(G(4, rho)), 3)}   (rotation by rho: rho^-4 != 1)")
    g2, g3 = 60 * G(4, mp.mpc(0.3, 1.2)), 140 * G(6, mp.mpc(0.3, 1.2))
    D = g2 ** 3 - 27 * g3 ** 2
    print(f"   Discriminant g2^3 - 27 g3^2 at tau = 0.3 + 1.2i: {mp.nstr(D, 8)} (never 0: the cubic has")
    print(f"   distinct roots), and j = 1728 g2^3 / (g2^3 - 27 g3^2) = {mp.nstr(1728 * g2 ** 3 / D, 10)}\n")


# ------------------------------------------------- 4. dimension counting
def part4():
    print("4. How big is M_k?  Products of forms are forms (weights add), so E_4^a E_6^b has weight")
    print("   4a + 6b.  Theorem: these monomials are a basis of M_k.  Hence dim M_k = number of")
    print("   (a, b) with 4a + 6b = k, which is floor(k/12) + 1, except floor(k/12) when k = 2 mod 12.")
    print("   Check: rank of the monomials' q-expansions (Gaussian elimination, project 2).")
    print("    k   monomials  rank  formula")
    for k in range(4, 42, 2):
        mons = [(a, (k - 4 * a) // 6) for a in range(k // 4 + 1) if (k - 4 * a) % 6 == 0]
        N = k // 12 + 4
        e4, e6 = E(4, N), E(6, N)
        rows = []
        for a, b in mons:
            s = [Fr(1)] + [Fr(0)] * (N - 1)
            for _ in range(a):
                s = mul(s, e4)
            for _ in range(b):
                s = mul(s, e6)
            rows.append(s)
        r = rank(rows)
        f = k // 12 + (0 if k % 12 == 2 else 1)
        if k <= 16 or k % 12 == 2 or k >= 36:
            print(f"   {k:3}   {len(mons):6}    {r:4}    {f:4}")
    print("   The proof that nothing else exists is the valence formula (part 6): a nonzero form")
    print("   of weight k has exactly k/12 zeros in the fundamental domain, counted with weights.")
    print("   So two forms of weight k agreeing in their first floor(k/12)+1 coefficients are equal")
    print("   (Sturm's bound): their difference would have too many zeros at q = 0.\n")


def rank(rows):
    m = [list(r) for r in rows]
    r = 0
    for c in range(len(m[0])):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


# ------------------------------------------------- 5. identities for free
def part5():
    N = 13
    e4, e6, e8, e10, e12 = (E(k, N) for k in (4, 6, 8, 10, 12))
    print("5. Identities for free.  M_8 has dimension 1, so E_4^2 = E_8 (both start with 1).")
    sq = mul(e4, e4)
    print(f"   E_4^2: {[int(x) for x in sq[:6]]}")
    print(f"   E_8  : {[int(x) for x in e8[:6]]}")
    print("   Read off q^n:  sigma_7(n) = sigma_3(n) + 120 sum_{m=1}^{n-1} sigma_3(m) sigma_3(n-m).")
    for n in (1, 2, 5, 10):
        rhs = sigma(3, n) + 120 * sum(sigma(3, m) * sigma(3, n - m) for m in range(1, n))
        print(f"     n={n:2}: sigma_7 = {sigma(7, n):>10}   right side = {rhs:>10}")
    print("   Nobody knows an elementary proof of that divisor identity; it is a dimension count.")
    print(f"   Likewise E_4 E_6 = E_10: {mul(e4, e6)[:12] == e10[:12]};  E_4 E_10 = E_6 E_8 (= E_14).\n")

    print("   M_12 has dimension 2: E_4^3 and E_6^2 are independent, and E_12 is a combination.")
    e43, e62 = mul(mul(e4, e4), e4), mul(e6, e6)
    a = (e12[1] - e62[1]) / (e43[1] - e62[1])
    comb = lin((a, e43), (1 - a, e62))
    print(f"   E_12 = {a} E_4^3 + {1 - a} E_6^2:  check all {N} coefficients: {comb == e12}")
    print("   i.e. 691 E_12 = 441 E_4^3 + 250 E_6^2.  The 691 is the numerator of B_12.")
    delta = [x / 1728 for x in lin((1, e43), (-1, e62))]
    eta24 = [0] * N
    eta24[1] = 1                       # q * prod (1 - q^n)^24
    for n in range(1, N):
        for _ in range(24):
            eta24 = [eta24[i] - (eta24[i - n] if i >= n else 0) for i in range(N)]
    print(f"   Delta = (E_4^3 - E_6^2)/1728 vanishes at q = 0 (a cusp form): {[int(x) for x in delta]}")
    print(f"   q prod (1 - q^n)^24 (project 5's eta^24):                        {eta24}")
    print("   Same space, same first coefficient, so equal: Jacobi's product formula, for free.")
    print("   Ramanujan's tau(n) are these coefficients, and tau(n) = sigma_11(n) mod 691:")
    for n in range(1, 8):
        print(f"     n={n}: tau(n) = {int(delta[n]):>9}   sigma_11(n) = {sigma(11, n):>13}"
              f"   difference mod 691 = {(int(delta[n]) - sigma(11, n)) % 691}")
    print("   (Write Delta and E_12 in the basis E_4^3, E_6^2; the 691 in E_12's coefficient")
    print("   65520/691 makes the two proportional modulo 691.  Exercise 4.)\n")


# ------------------------------------------------- 6. where the zeros are
def part6():
    print("6. The valence formula.  For nonzero f in M_k, counting zeros in the fundamental domain:")
    print("      ord_inf f + (1/2) ord_i f + (1/3) ord_rho f + (other zeros) = k/12.")
    print("   i and rho count partly because SL2(Z) fixes them (lesson 3's corners).  So E_4 vanishes")
    print("   only at rho (1/3 = 4/12), E_6 only at i (1/2 = 6/12), and in general k = 12m + s,")
    print("   s in {0, 4, 6, 8, 10, 14}, leaves m zeros elsewhere.  Where?  Rankin and Swinnerton-Dyer")
    print("   (1970): all of them on the arc |tau| = 1 between i and rho, a 'Riemann hypothesis' for")
    print("   E_k.  On the arc tau = e^{i theta}, F(theta) = e^{i k theta/2} E_k(e^{i theta}) is real,")
    print("   so zeros show up as sign changes, like Hardy's Z function for zeta.")
    print("    k    s   predicted m   sign changes on the open arc   max |Im F|")
    for k in list(range(4, 40, 2)) + [60, 100]:
        s = k % 12
        s = 14 if s == 2 else s
        m = (k - s) // 12
        th = [math.pi / 2 + (math.pi / 6) * (j + 0.5) / 600 for j in range(600)]
        vals = [mp.exp(1j * k * t / 2) * Ek_num(k, mp.exp(1j * t)) for t in th]
        ch = sum(1 for a, b in zip(vals, vals[1:]) if (a.real > 0) != (b.real > 0))
        im = max(abs(v.imag) / max(1, abs(v)) for v in vals)
        if k <= 28 or k >= 60:
            print(f"   {k:3}  {s:3}  {m:8}       {ch:12}                    {float(im):.1e}")
    print("   Every zero the valence formula allows is on the arc.  (Exercise 5 asks why the")
    print("   cusp form Delta, the other basis vector of M_12, has no zeros in the upper half")
    print("   plane at all.)\n")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
