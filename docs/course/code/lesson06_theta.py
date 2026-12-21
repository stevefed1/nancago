"""Lesson 6: theta series of quadratic forms, and the first case of Siegel-Weil.

Run:  python3 lesson06_theta.py        (needs mpmath)

Plan.  A positive definite quadratic form Q on Z^n has a theta series
    theta_Q(tau) = sum over v in Z^n of q^Q(v) = sum r_Q(m) q^m,
whose coefficients r_Q(m) count the representations of m by Q.  Poisson summation (lesson
2) makes it modular: tau -> -1/tau swaps the lattice with its dual.  So theta_Q lives in a
small space of modular forms (lesson 5), and identities follow from dimension counting:
Jacobi's four squares, theta_E8 = E_4, and two different lattices with the same theta
series.  In a space with more than one dimension theta_Q is an Eisenstein series plus a
cusp form; averaging over all forms of the same genus kills the cusp form (Siegel-Weil).
We see that for the three forms of discriminant -23, and for x^2 + xy + 41y^2, whose genus
has only one class.
"""

import itertools
import math

import mpmath as mp

mp.mp.dps = 25
N = 60  # q-expansions to q^(N-1)


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def mul(a, b):
    M = min(len(a), len(b))
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(M)]


def power(a, e):
    r = [1] + [0] * (len(a) - 1)
    for _ in range(e):
        r = mul(r, a)
    return r


def theta_form(a, b, c, M=N):
    """coefficients of sum q^(a x^2 + b xy + c y^2), to q^(M-1)."""
    r = [0] * M
    R = int(2 * math.sqrt(M * max(a, c) / (4 * a * c - b * b) * 4)) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            m = a * x * x + b * x * y + c * y * y
            if m < M:
                r[m] += 1
    return r


def kronecker(D, n):
    """the character chi_D(n) = (D/n) of the quadratic field of discriminant D < 0."""
    if math.gcd(D, n) > 1:
        return 0
    s = 1
    while n % 2 == 0:
        n //= 2
        s *= 1 if D % 8 in (1, 7) else -1
    for p in factor(n):  # odd primes, with multiplicity
        s *= 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1
    return s


def factor(n):
    f, p = [], 3
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 2
    return f + ([n] if n > 1 else [])


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))


def E2_at(Nlev):
    """q-expansion of E_2(N tau) = 1 - 24 sum sigma(m) q^(N m)."""
    return [1] + [-24 * sigma(1, n // Nlev) if n % Nlev == 0 else 0 for n in range(1, N)]


def E4():
    return [1] + [240 * sigma(3, n) for n in range(1, N)]


# ------------------------------------------------- 1. counting by a generating function
def part1():
    print("1. Theta series count.  theta(tau) = sum_n q^(n^2) = 1 + 2q + 2q^4 + 2q^9 + ..., so")
    print("   theta^k = sum r_k(m) q^m, r_k(m) = number of ways to write m as a sum of k squares")
    print("   (order and signs count).  For any form Q: theta_Q = sum_v q^Q(v) = sum r_Q(m) q^m.")
    th = theta_form(1, 0, 1)
    r2 = [4 * sum(kronecker(-4, d) for d in range(1, m + 1) if m % d == 0) for m in range(1, N)]
    print(f"   x^2 + y^2:     r_2(m), m = 0..20: {th[:21]}")
    print("   Fermat/Jacobi: r_2(m) = 4 * sum_{d | m} chi_4(d), with chi_4 lesson 1's character mod 4.")
    print(f"   Agrees for m < {N}: {r2 == th[1:]}.  In Dirichlet series: sum r_2(m) m^-s = 4 zeta(s) L(s, chi_4),")
    print("   lesson 1's factorization of the Dedekind zeta function of Q(i).  The theta series of a")
    print("   form is the q-expansion side of an L-function.\n")


# ------------------------------------------------- 2. Poisson makes theta modular
def part2():
    print("2. Modularity is Poisson summation.  For a lattice L in R^n with covolume V and dual L*,")
    print("      sum_{v in L} exp(-pi t |v|^2) = (1/(V t^{n/2})) sum_{w in L*} exp(-pi |w|^2 / t),")
    print("   lesson 2's theta(1/t) = sqrt(t) theta(t) with Z replaced by a lattice.  With t = -i tau")
    print("   this is tau -> -1/tau, at the price of trading L for L*.  Test: the hexagonal lattice")
    print("   (basis (1,0), (1/2, sqrt3/2)), whose dual is the hexagonal lattice scaled by 2/sqrt3.")
    s3 = mp.sqrt(3)
    b1, b2 = (mp.mpf(1), mp.mpf(0)), (mp.mpf(1) / 2, s3 / 2)
    d1, d2 = (mp.mpf(1), -1 / s3), (mp.mpf(0), 2 / s3)  # dual basis: <bi, dj> = delta_ij
    lat = lambda u, v, x, y: (x * u[0] + y * v[0], x * u[1] + y * v[1])
    for t in (mp.mpf("0.7"), mp.mpf("1.9")):
        L = mp.fsum(mp.exp(-mp.pi * t * (p[0] ** 2 + p[1] ** 2))
                    for x in range(-20, 21) for y in range(-20, 21) for p in [lat(b1, b2, x, y)])
        D = mp.fsum(mp.exp(-mp.pi / t * (p[0] ** 2 + p[1] ** 2))
                    for x in range(-20, 21) for y in range(-20, 21) for p in [lat(d1, d2, x, y)])
        print(f"   t = {t}:  sum over L = {mp.nstr(L, 15)}   (1/(V t)) sum over L* = {mp.nstr(D / (s3 / 2 * t), 15)}")
    print("   A form Q(v) = (1/2) v^T A v with A even (even diagonal) has a LEVEL: the least N with")
    print("   N A^-1 even.  Then theta_Q is modular for Gamma_0(N) = {(a b; c d) : N | c}, of weight")
    print("   n/2, with the character chi_D, D = (-1)^(n/2) det A.  The dual lattice is the price of")
    print("   S: tau -> -1/tau, and it comes back after a further tau -> tau/(N tau + 1).")
    print("   x^2 = (1/2) * 2x^2 has A = (2), N = 4: theta(-1/(4 tau)) = sqrt(-2 i tau) theta(tau).")
    th = lambda t: mp.jtheta(3, 0, mp.exp(2j * mp.pi * t))  # sum q^(n^2), q = e^{2 pi i t}
    tau = mp.mpc(0.17, 0.43)
    print(f"   tau = {mp.nstr(tau, 3)}:  theta(-1/(4 tau)) = {mp.nstr(th(-1 / (4 * tau)), 12)}")
    print(f"                 sqrt(-2i tau) theta(tau) = {mp.nstr(mp.sqrt(-2j * tau) * th(tau), 12)}")
    print("   Even unimodular lattices (A even, det A = 1, so L = L*) have level 1: their theta")
    print("   series are in lesson 5's M_{n/2}.  That forces 8 | n.\n")


# ------------------------------------------------- 3. Jacobi's four squares
def part3():
    print("3. Jacobi's four squares.  theta^4 has weight 2 for Gamma_0(4).  Lesson 5's E_2 failed")
    print("   to be modular by 12 tau/(2 pi i), but that defect cancels in N E_2(N tau) - E_2(tau),")
    print("   a true weight-2 form for Gamma_0(N).  For Gamma_0(4) the valence budget is k * (index")
    print("   of Gamma_0(4) in SL2(Z)) / 12 = 2 * 6 / 12 = 1, and the space M_2(Gamma_0(4)) is")
    print("   spanned by 2E_2(2tau) - E_2(tau) and 4E_2(4tau) - E_2(tau): dimension 2.  Matching the")
    print("   constant term 1 and the coefficient 8 of q (r_4(1) = 8) forces")
    print("      theta^4 = (4 E_2(4 tau) - E_2(tau)) / 3,   i.e.   r_4(m) = 8 sum_{d | m, 4 does not divide d} d.")
    th = [1] + [2 if math.isqrt(m) ** 2 == m else 0 for m in range(1, N)]
    th4 = power(th, 4)
    E1, E4_ = E2_at(1), E2_at(4)
    rhs = [(4 * E4_[m] - E1[m]) // 3 for m in range(N)]
    jac = [1] + [8 * sum(d for d in range(1, m + 1) if m % d == 0 and d % 4) for m in range(1, N)]
    print(f"   r_4(m), m = 0..15:        {th4[:16]}")
    print(f"   (4E_2(4tau) - E_2(tau))/3: {rhs[:16]}")
    print(f"   Agree for m < {N}: {th4 == rhs == jac}.  So r_4(m) > 0 for every m: Lagrange's four-square")
    print("   theorem, as a corollary of a dimension count.  (Sturm: two forms of weight 2 on")
    print("   Gamma_0(4) agreeing to q^1 are equal; the rest of the 60 coefficients are a free check.)")
    th8 = power(th4, 2)
    r8 = [1] + [16 * sum((-1) ** (m + d) * d ** 3 for d in range(1, m + 1) if m % d == 0)
                for m in range(1, N)]
    print(f"   Eight squares, the same way (M_4(Gamma_0(4)) has dimension 3): r_8(m) = 16 sum (-1)^(m+d) d^3:")
    print(f"   {th8[:10]} ... agree for m < {N}: {th8 == r8}")
    print("   Exact formulas stop being pure divisor sums at 10 squares: from there on the space")
    print("   contains cusp forms, and theta^k = Eisenstein + cusp form.  Hold that thought for part 5.\n")


# ------------------------------------------------- 4. E8, and two lattices with one theta
def part4():
    print("4. E_8.  E_8 = {x in Z^8 or (Z + 1/2)^8 : sum x_i even}: even (|x|^2 in 2Z) and unimodular.")
    print("   Its theta series in Q = q^2 = e^{2 pi i tau} lies in M_4, dimension 1, so theta_E8 = E_4:")
    print("   the number of vectors with |x|^2 = 2m is 240 sigma_3(m).  Count them directly:")
    cnt = {}
    ints = [-2, -1, 0, 1, 2]
    for x in itertools.product(ints, repeat=8):
        if sum(x) % 2 == 0:
            n = sum(t * t for t in x)
            if n <= 4:
                cnt[n] = cnt.get(n, 0) + 1
    for x in itertools.product([-3, -1, 1, 3], repeat=8):  # 2 * half-integers
        if (sum(x) // 2) % 2 == 0:
            n = sum(t * t for t in x) // 4
            if n <= 4:
                cnt[n] = cnt.get(n, 0) + 1
    e4 = E4()
    print(f"   |x|^2 = 2: {cnt.get(2)} (E_4: {e4[1]}),   |x|^2 = 4: {cnt.get(4)} (E_4: {e4[2]})")
    print("   The 240 roots: 112 of type (+-1, +-1, 0^6) and 128 of type (+-1/2)^8 with an even number")
    print("   of minus signs.  Through Jacobi's theta functions (r = q^(1/4)): theta_E8 = (th2^8 +")
    print("   th3^8 + th4^8)/2, the three cosets of 2Z^8 in a single formula.  Compare:")
    M = 8 * 12 + 1
    t3 = [0] * M; t4 = [0] * M; t2 = [0] * M
    for n in range(-12, 13):
        if 4 * n * n < M:
            t3[4 * n * n] += 1
            t4[4 * n * n] += 1 if n % 2 == 0 else -1
        if (2 * n + 1) ** 2 < M:
            t2[(2 * n + 1) ** 2] += 1
    jac = [(a + b + c) // 2 for a, b, c in zip(power(t2, 8), power(t3, 8), power(t4, 8))]
    print(f"   coefficients of r^(8m): {[jac[8 * m] for m in range(8)]}")
    print(f"   240 sigma_3(m):        {e4[:8]}")
    print("   Milnor (1964).  In dimension 16 there are two even unimodular lattices: E_8 + E_8 and")
    print("   D_16+ (D_16 = {x in Z^16 : sum x_i even}, glued with (1/2)^16).  Both theta series lie")
    print("   in M_8, dimension 1, so both equal E_8 = E_4^2.  They are not isometric (E_8 + E_8 splits")
    print("   as a sum, D_16+ does not), yet every distance shell has the same size.  The tori R^16/L")
    print("   have the same Laplace spectrum: you cannot hear the shape of a 16-dimensional drum.")
    d16 = [(a + b + c) // 2 for a, b, c in zip(power(t2, 16), power(t3, 16), power(t4, 16))]
    e8e8 = mul(e4[:13], e4[:13])
    print(f"   D_16+ : {[d16[8 * m] for m in range(6)]}")
    print(f"   E_4^2 : {e8e8[:6]}\n")


# ------------------------------------------------- 5. discriminant -23 and Siegel-Weil
def part5():
    print("5. Discriminant -23.  Binary forms ax^2 + bxy + cy^2 with b^2 - 4ac = -23, up to SL2(Z):")
    print("   three classes (lesson 3's reduction), Q1 = x^2 + xy + 6y^2 and Q2, Q2' = 2x^2 +- xy + 3y^2.")
    print("   All three lie in one genus: they are equivalent over Z/N for every N.  Each theta")
    print("   series has weight 1 for Gamma_0(23) with character chi_-23.  Their coefficients:")
    t1, t2 = theta_form(1, 1, 6), theta_form(2, 1, 3)
    print(f"   Q1: {t1[:24]}")
    print(f"   Q2: {t2[:24]}")
    print("   Siegel-Weil, first case: the AVERAGE over the genus (each class weighted by 1/#Aut,")
    print("   here #Aut = 2 for all three) is an Eisenstein series:")
    print("      r_Q1(m) + r_Q2(m) + r_Q2'(m) = 2 sum_{d | m} chi_-23(d)   (m >= 1),")
    print("   the divisor sum of lesson 1's zeta(s) L(s, chi_-23).  (Q2 and Q2' have the same theta.)")
    avg = [t1[m] + 2 * t2[m] for m in range(N)]
    eis = [3] + [2 * sum(kronecker(-23, d) for d in range(1, m + 1) if m % d == 0) for m in range(1, N)]
    print(f"   r_Q1 + 2 r_Q2:            {avg[:24]}")
    print(f"   2 sum chi_-23(d), m >= 1: {eis[:24]}")
    print(f"   Agree for m < {N}: {avg == eis}.")
    print("   The difference is not Eisenstein; it is the cusp form 2 eta(tau) eta(23 tau), where")
    print("   eta(tau) eta(23 tau) = q prod (1 - q^n)(1 - q^(23n)):")
    eta = [0] * N
    eta[1] = 1
    for n in range(1, N):
        for step in (n, 23 * n):
            if step < N:
                eta = [eta[m] - (eta[m - step] if m >= step else 0) for m in range(N)]
    diff = [t1[m] - t2[m] for m in range(N)]
    print(f"   (r_Q1 - r_Q2)/2:        {[d // 2 for d in diff[:24]]}")
    print(f"   eta(tau) eta(23 tau):   {eta[:24]}")
    print(f"   Agree for m < {N}: {[d // 2 for d in diff] == eta}.")
    print("   At primes this is lesson 1's splitting, refined by the class group (order 3):")
    print("     p      chi(p)   p = Q1?   p = Q2?   a_p of eta eta(23)   x^3 - x - 1 roots mod p")
    for p in [2, 3, 5, 7, 11, 13, 23, 29, 47, 59]:
        if p >= N:
            continue
        roots = sum(1 for x in range(p) if (x ** 3 - x - 1) % p == 0)
        print(f"     {p:3}   {kronecker(-23, p):4}     {'yes' if t1[p] else 'no ':3}       "
              f"{'yes' if t2[p] else 'no ':3}       {eta[p]:4}                 {roots}")
    print("   a_p = 2 when p = x^2 + xy + 6y^2 (p splits into principal ideals), -1 when p splits")
    print("   non-principally, 0 when p is inert: and a_p = (number of roots of x^3 - x - 1 mod p) - 1.")
    print("   The cusp form knows the Hilbert class field of Q(sqrt -23), the splitting field of")
    print("   x^3 - x - 1.  That is the weight-1 node of the research tree, and Theorem C's world.\n")


# ------------------------------------------------- 6. one class: x^2 + xy + 41 y^2
def part6():
    print("6. Class number one.  For D = -163 there is a single reduced form, x^2 + xy + 41y^2, so the")
    print("   genus is one class and Siegel-Weil says theta_Q IS the Eisenstein series:")
    t = theta_form(1, 1, 41, 200)
    eis = [1] + [2 * sum(kronecker(-163, d) for d in range(1, m + 1) if m % d == 0) for m in range(1, 200)]
    print(f"   r_Q(m) = 2 sum_{{d|m}} chi_-163(d) for all m < 200: {t == eis}")
    small = [p for p in range(2, 41) if is_prime(p)]
    print(f"   chi_-163(p) for the primes p < 41: {[kronecker(-163, p) for p in small]}")
    print("   Every prime below 41 is inert in Q(sqrt -163), so none divides a value Q(n, 1) = n^2 + n + 41")
    print("   with n < 40 (it would split; Q(n,1) < 41^2 would need a prime factor < 41).  Hence")
    vals = [n * n + n + 41 for n in range(40)]
    print(f"   n^2 + n + 41 is prime for n = 0..39: {all(is_prime(v) for v in vals)}  (n = 40: 41^2)")
    print("   Euler's polynomial, e^{pi sqrt 163} near an integer, and h(-163) = 1 are one fact seen")
    print("   three ways (Rabinowitsch 1913; lesson 3's j; Heegner-Stark).  Theorem A of the RH proof")
    print("   works with theta series of such CM forms and their derivatives in tau.")
    print("   The 'genus' count of part 5 has a closed form, Siegel's mass formula; for binary forms")
    print("   it is Dirichlet's class number formula:  sum over classes 1/#Aut = h/2 = sqrt|D| L(1, chi_D) / (2 pi).")
    for D, h in ((-23, 3), (-163, 1)):
        L1 = math.fsum(kronecker(D, n) / n for n in range(1, 200000))
        print(f"   D = {D}: h = {h},  sqrt|D| L(1, chi) / pi = {mp.nstr(mp.sqrt(-D) * L1 / mp.pi, 6)}")
    print()


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
