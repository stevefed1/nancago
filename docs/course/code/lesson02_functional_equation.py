"""Lesson 2: the functional equation, from Poisson summation.

Run:  python3 lesson02_functional_equation.py      (needs mpmath)

Plan.  theta(t) = sum_n e^(-pi n^2 t) converges fast for large t and slowly for small t.
Poisson summation swaps the two: theta(1/t) = sqrt(t) theta(t).  The Mellin transform
turns theta into Gamma * zeta, and the swap t -> 1/t into s -> 1 - s.  Splitting the
Mellin integral at t = 1 gives a formula for zeta(s) that converges for EVERY s.
"""

import cmath
import math

import mpmath as mp

mp.mp.dps = 30
pi = mp.pi


# ---------------------------------------------------------------- 1. Poisson summation
def theta_direct(t, terms=None):
    """sum over all integers n of e^(-pi n^2 t), summed until terms are negligible."""
    n, s = 1, mp.mpf(1)
    while True:
        term = mp.exp(-pi * n * n * t)
        s += 2 * term
        if term < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s, n
        n += 1


def part1():
    print("1. Poisson summation: theta(1/t) = sqrt(t) theta(t)")
    for t in (mp.mpf("0.001"), mp.mpf("0.1"), mp.mpf(1)):
        small, n_small = theta_direct(t)
        big, n_big = theta_direct(1 / t)
        print(f"    t = {mp.nstr(t, 3):5}  theta(t) = {mp.nstr(small, 20)} ({n_small} terms)"
              f"   theta(1/t)/sqrt(t) = {mp.nstr(big / mp.sqrt(t), 20)} ({n_big} terms)")
    # Why: periodize f(x) = e^(-pi x^2 t) to F(x) = sum_n f(x+n).  F has period 1, so it is
    # a Fourier series; its k-th coefficient is the Fourier transform of f at k,
    # t^(-1/2) e^(-pi k^2/t).  F(0) = theta(t) is the sum of those coefficients.
    t, N = 0.3, 64
    F = [sum(math.exp(-math.pi * (j / N + n) ** 2 * t) for n in range(-20, 21))
         for j in range(N)]
    print("    Fourier coefficients of the periodized Gaussian (a 64-point DFT, project 4):")
    for k in range(4):
        c = sum(F[j] * cmath.exp(-2j * math.pi * j * k / N) for j in range(N)) / N
        print(f"      k = {k}:  DFT {c.real:.12f}   t^(-1/2) e^(-pi k^2/t) = "
              f"{math.exp(-math.pi * k * k / t) / math.sqrt(t):.12f}")
    print("    The 427-digit coincidence: sum e^(-n^2/100) = 10 sqrt(pi) (1 + 2e^(-100 pi^2)"
          " + ...).\n")


def theta(t):
    """Fast theta: use the identity to move t into [1, oo), where 2-3 terms suffice."""
    if t < 1:
        return theta(1 / t) / mp.sqrt(t)
    return theta_direct(t)[0]


def psi(t):
    """(theta(t) - 1)/2 = sum_{n >= 1} e^(-pi n^2 t)."""
    return (theta(t) - 1) / 2


# ---------------------------------------------------------------- 2. Mellin transform
def part2():
    print("2. Mellin: integral_0^oo psi(t) t^(s/2) dt/t = pi^(-s/2) Gamma(s/2) zeta(s)")
    print("   (expand psi = sum e^(-pi n^2 t) and substitute u = pi n^2 t in each term)")
    for s in (2, 3, 4):
        lhs = mp.quad(lambda t: psi(t) * t ** (mp.mpf(s) / 2 - 1),
                      [0, 0.001, 0.01, 0.1, 1, mp.inf])
        rhs = pi ** (-mp.mpf(s) / 2) * mp.gamma(mp.mpf(s) / 2) * mp.zeta(s)
        print(f"    s = {s}:  integral = {mp.nstr(lhs, 22)}   Gamma*zeta = {mp.nstr(rhs, 22)}")
    print("    zeta(2) = pi^2/6 is recovered as  pi * integral, since Gamma(1) = 1.\n")


# ---------------------------------------------------------------- 3. continuation
def Lambda(s):
    """Completed zeta, pi^(-s/2) Gamma(s/2) zeta(s), for ANY s != 0, 1:

        Lambda(s) = -1/s - 1/(1-s) + I(s) + I(1-s),  I(s) = int_1^oo psi(t) t^(s/2) dt/t.

    Derivation: split the Mellin integral at t = 1; in the piece over (0, 1) substitute
    t -> 1/t and use psi(1/t) = sqrt(t) psi(t) + (sqrt(t) - 1)/2.  The integrals over
    [1, oo) converge for every s because psi decays like e^(-pi t).  The formula is
    visibly unchanged by s -> 1 - s: that is the functional equation."""
    I = lambda z: mp.quad(lambda t: psi(t) * t ** (z / 2 - 1), [1, 4, mp.inf])
    return -1 / s - 1 / (1 - s) + I(s) + I(1 - s)


def zeta_ours(s):
    s = mp.mpmathify(s)
    return Lambda(s) * pi ** (s / 2) / mp.gamma(s / 2)


def part3():
    print("3. zeta everywhere, from theta alone (compared with mpmath's zeta):")
    for s, known in [(-1, "-1/12"), (-3, "1/120"), (mp.mpf(1) / 2, ""), (-mp.mpf(1) / 2, ""),
                     (mp.mpc(2, 3), "")]:
        z = zeta_ours(s)
        print(f"    zeta({mp.nstr(s, 4):>9}) = {mp.nstr(z, 18):>40}   "
              f"mpmath: {mp.nstr(mp.zeta(s), 18)}  {known}")
    print("    zeta(-1) = -1/12: the series 1 + 2 + 3 + ... diverges; the function does not.\n")


def part4():
    print("4. On Re s = 1/2, Lambda(1/2 + it) is REAL (the symmetry s <-> 1-s = conj(s)),")
    print("   so its zeros are sign changes.  Scanning t = 10..40 in steps of 0.5:")
    prev, zeros = None, []
    t = mp.mpf(10)
    while t <= 40:
        v = Lambda(mp.mpc(0.5, t)).real
        if prev is not None and prev * v < 0:
            zeros.append(mp.findroot(lambda u: Lambda(mp.mpc(0.5, u)).real, (t - 0.5, t),
                                     solver="anderson"))
        prev, t = v, t + 0.5
    print("    zeros at t =", ", ".join(mp.nstr(z, 10) for z in zeros), "\n")


# ---------------------------------------------------------------- 5. Gauss sums
def chars(q):
    """Characters mod an odd prime q, chi_j(g^k) = e^(2 pi i j k/(q-1))."""
    g = next(g for g in range(2, q) if len({pow(g, k, q) for k in range(q - 1)}) == q - 1)
    log = {pow(g, k, q): k for k in range(q - 1)}
    return [lambda n, j=j: 0 if n % q == 0 else
            mp.expjpi(mp.mpf(2) * j * log[n % q] / (q - 1)) for j in range(q - 1)]


def gauss_sum(chi, q):
    return mp.fsum(chi(n) * mp.expjpi(mp.mpf(2) * n / q) for n in range(1, q))


def part5():
    print("5. Gauss sums tau(chi) = sum chi(n) e^(2 pi i n/q): the Fourier transform of chi")
    for q in (5, 7):
        for j, chi in enumerate(chars(q)[1:], 1):
            tau = gauss_sum(chi, q)
            print(f"    q = {q}, chi_{j}:  tau = {mp.nstr(tau, 10):>28}   |tau|^2 = "
                  f"{mp.nstr(abs(tau) ** 2, 10)}")
    print("    |tau|^2 = q always.  For the quadratic character, tau^2 = chi(-1) q:")
    print("    tau = sqrt(5) for q = 5, i sqrt(7) for q = 7.  Gauss needed four years")
    print("    (1801-1805) to prove the sign is always +.\n")


# ---------------------------------------------------------------- 6. L(s, chi)
def make_L(chi, q):
    """Completed L-function of a primitive character mod q, valid for every s:

        Lambda(s, chi) = (q/pi)^((s+a)/2) Gamma((s+a)/2) L(s, chi)
                       = I(s, chi) + eps * I(1 - s, conj chi),
        theta_chi(t) = sum_{n>=1} chi(n) n^a e^(-pi n^2 t/q),   a = 0 (even) or 1 (odd),
        eps = tau(chi)/(i^a sqrt q).

    Twisted Poisson summation gives theta_chi(1/t) = eps t^(a+1/2) theta_conj(t); no
    constant term, so no poles."""
    a = 0 if abs(chi(q - 1) - 1) < 1e-20 else 1
    eps = gauss_sum(chi, q) / (mp.j ** a * mp.sqrt(q))
    cchi = lambda n: mp.conj(chi(n))

    def th(c, t):
        out, n = mp.mpf(0), 1
        while True:
            term = mp.exp(-pi * n * n * t / q)
            out += c(n) * n**a * term
            if term < mp.mpf(10) ** (-mp.mp.dps - 5):
                return out
            n += 1

    def I(c, z):
        return mp.quad(lambda t: th(c, t) * t ** ((z + a) / 2 - 1), [1, 4, mp.inf])

    def L(s):
        s = mp.mpmathify(s)
        lam = I(chi, s) + eps * I(cchi, 1 - s)
        return lam / ((q / pi) ** ((s + a) / 2) * mp.gamma((s + a) / 2))

    return L, a, eps


def part6():
    chi4 = lambda n: (0, 1, 0, -1)[n % 4]
    L, a, eps = make_L(chi4, 4)
    print(f"6. L(s, chi_4): odd (a = {a}), root number eps = {mp.nstr(eps, 5)}")
    for s, known in [(3, "pi^3/32 = " + mp.nstr(pi**3 / 32, 15)), (1, "pi/4"),
                     (0, "1/2 = E_0/2"), (-2, "-1/2 = E_2/2"), (-4, "5/2 = E_4/2")]:
        print(f"    L({s:2}) = {mp.nstr(L(s).real, 15):>20}   {known}")
    print("    (Euler numbers 1, -1, 5 from the side project; L(3) and L(-2) are")
    print("    the same value seen from the two sides of the functional equation.)")
    q = 5
    chi1 = chars(q)[1]
    L5, a5, eps5 = make_L(chi1, q)
    direct = mp.fsum(chi1(n) / mp.mpf(n) ** 2 for n in range(1, 100001))
    print(f"    complex chi_1 mod 5: odd (a = {a5}), eps = {mp.nstr(eps5, 10)}, |eps| = "
          f"{mp.nstr(abs(eps5), 5)}")
    print(f"      L(2) from the formula: {mp.nstr(L5(2), 15)}")
    print(f"      L(2) from the series:  {mp.nstr(direct, 15)}"
          "  (10^5 terms; error ~ 1/10^10)")
    print(f"      L(0) = {mp.nstr(L5(0), 12)},  L(-2) = {mp.nstr(L5(-2), 12)}")
    print("      (generalized Bernoulli numbers: algebraic, in Q(i).  L(-1) = 0 is a")
    print("      'trivial zero', where Gamma((s+a)/2) has a pole.)")


if __name__ == "__main__":
    for part in (part1, part2, part3, part4, part5, part6):
        part()
