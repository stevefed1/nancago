"""Lesson 7: the finite Weil representation, and a finite theta correspondence.

Run:  python3 lesson07_weil.py        (needs numpy)

Plan.  Lesson 6's theta series are modular because of two facts about the Gaussian
exp(pi i tau x^2): multiplying by exp(pi i x^2) moves tau to tau + 1, and the Fourier
transform moves tau to -1/tau.  Replace the real line by the finite field F_p, the
Gaussian by psi(a x^2) with psi(t) = exp(2 pi i t / p), and the integral by a sum.  The
two operators (multiply by a quadratic phase; a discrete Fourier transform) generate an
honest representation of SL2(F_p) on functions on F_p, once the Fourier transform is
normalized by a Gauss sum: the Weil representation.  Everything is a finite matrix, so
every claim is checked exactly (up to rounding) by multiplying matrices.

Then the theta correspondence in miniature: on functions on a quadratic space V, the
orthogonal group O(V) acts too, commuting with SL2.  Split the functions by characters of
O(V) and each piece is an SL2 representation; which one depends on the character, and the
matching is one-to-one (Howe duality).  The anisotropic plane (the norm form of F_{p^2})
produces exactly the cuspidal representations, the finite analogue of cusp forms and of
the discrete series; the split plane produces principal series, the analogue of
Eisenstein series.  That is lesson 6's "Eisenstein + cusp" dichotomy again.
"""

import cmath
import itertools
import random

import numpy as np


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def psi(t, p):
    return cmath.exp(2j * cmath.pi * (t % p) / p)


def gauss(a, p):
    """G(a) = sum_x psi(a x^2)."""
    return sum(psi(a * x * x, p) for x in range(p))


def group(p):
    """SL2(F_p) as tuples (a, b, c, d), the identity first."""
    G = [g for g in itertools.product(range(p), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % p == 1]
    G.remove((1, 0, 0, 1))
    return [(1, 0, 0, 1)] + G


def gmul(g, h, p):
    a, b, c, d = g
    e, f, k, l = h
    return ((a * e + b * k) % p, (a * f + b * l) % p, (c * e + d * k) % p, (c * f + d * l) % p)


class Weil1:
    """The Weil representation of SL2(F_p) on functions on F_p, for Q(x) = a x^2.

    u(b) = (1 b; 0 1):     f(x) -> psi(a b x^2) f(x)
    m(t) = (t 0; 0 1/t):   f(x) -> (t/p) f(t x)
    w = (0 -1; 1 0):       f -> gamma * Fourier transform, kernel psi(-2a x y)/sqrt(p),
                           gamma = sqrt(p)/G(a)   (the Weil index)
    and g = u(a/c) w m(c) u(d/c) when c != 0 (Bruhat), g = m(a) u(b d) when c = 0.
    """

    def __init__(self, p, a=1, gamma=None):
        self.p, self.a = p, a
        self.gamma = np.sqrt(p) / gauss(a, p) if gamma is None else gamma
        self.F = np.array([[psi(-2 * a * x * y, p) for y in range(p)] for x in range(p)]) / np.sqrt(p)

    def U(self, b):
        return np.diag([psi(self.a * b * x * x, self.p) for x in range(self.p)])

    def M(self, t):
        p = self.p
        A = np.zeros((p, p), complex)
        for x in range(p):
            A[x, (t * x) % p] = legendre(t, p)
        return A

    def W(self):
        return self.gamma * self.F

    def __call__(self, g):
        a, b, c, d = g
        p = self.p
        if c == 0:
            return self.M(a) @ self.U(b * d)
        ic = pow(c, p - 2, p)
        return self.U(a * ic) @ self.W() @ self.M(c) @ self.U(d * ic)


class WeilV:
    """Weil representation for a diagonal form a1 x1^2 + ... : the tensor product."""

    def __init__(self, p, coeffs):
        self.p, self.parts = p, [Weil1(p, a) for a in coeffs]

    def __call__(self, g):
        R = np.ones((1, 1))
        for w in self.parts:
            R = np.kron(R, w(g))
        return R


def err(A, B):
    return float(np.abs(A - B).max())


# ------------------------------------------------- 1. the finite Gaussian
def part1():
    print("1. The finite Gaussian.  On the line, the Fourier transform of exp(pi i tau x^2) is")
    print("   (tau/i)^(-1/2) exp(pi i (-1/tau) x^2): the transform does tau -> -1/tau, and that is why")
    print("   theta is modular (lessons 2 and 6).  On F_p, with psi(t) = e^{2 pi i t/p}, complete the")
    print("   square:  sum_y psi(a y^2 - 2xy) = psi(-x^2/a) G(a),   G(a) = sum_y psi(a y^2),")
    print("   so the unitary DFT with kernel psi(-2xy)/sqrt p sends psi(a x^2) to (G(a)/sqrt p) psi(-x^2/a):")
    print("   a -> -1/a, with a Gauss sum where (tau/i)^(-1/2) was.  Check, p = 7, a = 3:")
    p, a = 7, 3
    w = Weil1(p)
    f = np.array([psi(a * x * x, p) for x in range(p)])
    ia = pow(a, p - 2, p)
    g = gauss(a, p) / np.sqrt(p) * np.array([psi(-ia * x * x, p) for x in range(p)])
    print(f"   |F[psi(3x^2)] - (G(3)/sqrt7) psi(-x^2/3)| = {err(w.F @ f, g):.1e}")
    print("   Lesson 2's Gauss sum: G(1) = sqrt p if p = 1 mod 4, i sqrt p if p = 3 mod 4, and")
    print("   G(a) = (a/p) G(1).")
    for p in (5, 7, 11, 13):
        G = gauss(1, p)
        print(f"     p = {p:2}:  G(1)/sqrt p = {G.real / np.sqrt(p):+.6f}{G.imag / np.sqrt(p):+.6f}i")
    w = Weil1(7)
    print(f"   And F^2 f(x) = f(-x), F^4 = 1:  |F^4 - I| = {err(np.linalg.matrix_power(w.F, 4), np.eye(7)):.1e}\n")


# ------------------------------------------------- 2. relations, and the Weil index
def part2():
    print("2. Two operators.  T = multiply by psi(x^2) (tau -> tau + 1) and F (tau -> -1/tau).")
    print("   SL2 is generated by u = (1 1; 0 1) and w = (0 -1; 1 0) with w^2 = (wu)^3 = -1, and -1")
    print("   should act by f(x) -> (-1/p) f(-x).  Do T and F satisfy these relations?")
    for p in (7, 11, 13):
        w = Weil1(p, gamma=1)  # F itself, not yet normalized
        T, F = w.U(1), w.F
        minus = w.M(p - 1)
        c3 = np.linalg.matrix_power(F @ T, 3)
        lam = np.trace(c3 @ np.linalg.inv(minus)) / p  # c3 = lam * rho(-1) if a scalar
        print(f"   p = {p:2}:  |F^2 - (-1/p) rho(-1)| = {err(F @ F, legendre(-1, p) * minus):.0e}"
              f"   (F T)^3 = lambda * rho(-1) with lambda = {lam.real:+.4f}{lam.imag:+.4f}i"
              f"   |error| {err(c3, lam * minus):.0e}")
    print("   The relations hold only up to scalars: F and T give a projective representation.")
    print("   Rescale the Fourier transform: rho(w) = gamma F.  The relations then ask for")
    print("   gamma^2 = (-1/p) (from w^2) and gamma^3 lambda = 1 (from (wu)^3), and both are solved")
    print("   by gamma = sqrt p / G(1), the inverse normalized Gauss sum.  This is the Weil index,")
    print("   the finite version of the eighth root of unity e^{-pi i/4} in theta's (tau/i)^(1/2).")
    for p in (7, 11, 13):
        w = Weil1(p)
        W, T, minus = w.W(), w.U(1), w.M(p - 1)
        print(f"   p = {p:2}: |rho(w)^2 - rho(-1)| = {err(W @ W, minus):.0e}   "
              f"|(rho(w) T)^3 - rho(-1)| = {err(np.linalg.matrix_power(W @ T, 3), minus):.0e}   "
              f"|T^p - 1| = {err(np.linalg.matrix_power(T, p), np.eye(p)):.0e}")
    print()


# ------------------------------------------------- 3. a representation of the whole group
def part3():
    print("3. The whole group.  Define rho(g) for every g in SL2(F_p) by the Bruhat decomposition")
    print("   g = u(a/c) w m(c) u(d/c) (c != 0), and check rho(g) rho(h) = rho(gh):")
    for p, a, trials in ((5, 1, None), (5, 2, None), (7, 1, 3000), (7, 3, 3000), (11, 1, 1000)):
        G = group(p)
        w = Weil1(p, a)
        R = {g: w(g) for g in G}
        pairs = itertools.product(G, G) if trials is None else \
            ((random.choice(G), random.choice(G)) for _ in range(trials))
        e, n = 0.0, 0
        for g, h in pairs:
            e = max(e, err(R[g] @ R[h], R[gmul(g, h, p)]))
            n += 1
        print(f"   p = {p:2}, Q = {a}x^2:  |SL2| = {len(G):5},  {n:6} products checked, max error {e:.1e}")
    print("   (For Q = a x^2 the Weil index is sqrt p / G(a) = (a/p) sqrt p / G(1).)  So for odd p")
    print("   the Weil representation is a genuine representation of SL2(F_p); over R it is only a")
    print("   representation of a double cover (the metaplectic group), which is why theta has")
    print("   half-integral weight 1/2 and sqrt(-2 i tau) in lesson 6.\n")


def characters(rho, G, proj=None):
    return np.array([np.trace(rho(g) if proj is None else proj @ rho(g)) for g in G])


def inner(c1, c2):
    return (c1 @ np.conj(c2)).real / len(c1)


# ------------------------------------------------- 4. it splits in two
def part4():
    print("4. Decomposition.  rho(-1) is f(x) -> (-1/p) f(-x), central, so even and odd functions")
    print("   are separately invariant: dimensions (p+1)/2 and (p-1)/2.  A representation is")
    print("   irreducible iff its character chi has <chi, chi> = (1/|G|) sum |chi(g)|^2 = 1.")
    for p in (7, 11):
        G = group(p)
        w = Weil1(p)
        Pe = np.array([[(1 if x == y else 0) + (1 if (x + y) % p == 0 else 0) for y in range(p)]
                       for x in range(p)]) / 2
        Po = np.eye(p) - Pe
        ce, co, ca = characters(w, G, Pe), characters(w, G, Po), characters(w, G)
        print(f"   p = {p:2}:  <chi,chi> whole = {inner(ca, ca):.4f},  even part (dim {round(ce[0].real)}) "
              f"{inner(ce, ce):.4f},  odd part (dim {round(co[0].real)}) {inner(co, co):.4f}")
    print("   The trace of rho(u(b)) is sum_x psi(b x^2) = G(b): the character of the Weil")
    print("   representation on unipotent elements IS the Gauss sum.")
    print("   Cuspidality.  N = {u(b)} plays the role of tau -> tau + 1, and the N-invariant vectors")
    print("   play the role of a constant term.  An N-invariant f has psi(b x^2) f(x) = f(x) for all")
    print("   b, so it lives at x = 0: the delta function, which is even.  So the odd half has no")
    print("   'constant term': it is a cuspidal representation (half of one, of dimension (p-1)/2;")
    print("   SL2(F_p) has exactly two of these, the other from Q = a x^2 with a a non-residue).\n")


# ------------------------------------------------- 5. a finite theta correspondence
def decompose(p, coeffs, torus, label):
    """Split functions on V = F_p^2 by characters of a cyclic group acting by isometries."""
    G = group(p)
    w = WeilV(p, coeffs)
    idx = lambda v: v[0] * p + v[1]
    n = len(torus)
    gen = torus[1]
    # order the torus as powers of a generator
    elems, cur = [], (1, 0, 0, 1)
    for _ in range(n):
        elems.append(cur)
        cur = tuple(sum(gen[2 * i + k] * cur[2 * k + j] for k in range(2)) % p
                    for i in range(2) for j in range(2))
    assert len(set(elems)) == n, "torus element is not a generator"
    L = []
    for h in elems:
        A = np.zeros((p * p, p * p))
        for x, y in itertools.product(range(p), repeat=2):
            hv = ((h[0] * x + h[1] * y) % p, (h[2] * x + h[3] * y) % p)
            A[idx(hv), idx((x, y))] = 1
        L.append(A)
    g0 = random.choice(G)
    print(f"   {label}: torus of order {n}; it commutes with SL2:  |L rho(g) - rho(g) L| = "
          f"{err(L[1] @ w(g0), w(g0) @ L[1]):.0e}")
    chars = {}
    Nfix = sum(w((1, b, 0, 1)) for b in range(p)) / p  # projector onto N-invariants
    print("     character k of the torus   dim   <chi,chi>   N-invariants   same rep as")
    for k in range(n):
        P = sum(np.exp(-2j * np.pi * k * j / n) * L[j] for j in range(n)) / n
        ch = characters(w, G, P)
        dim = round(ch[0].real)
        nf = round(np.trace(P @ Nfix).real)
        same = [j for j in chars if abs(inner(ch, chars[j]) - 1) < 1e-6 and inner(chars[j], chars[j]) > 0.5]
        chars[k] = ch
        print(f"     k = {k:2}                    {dim:5}    {inner(ch, ch):6.3f}        {nf:3}          "
              f"{'k = ' + str(same[0]) if same else '-'}")
    return chars


def part5():
    p = 7
    print("5. A finite theta correspondence.  Take V = F_p^2 with a quadratic form Q; the Weil")
    print("   representation on functions on V is the tensor product of part 3's (dimension p^2).")
    print("   O(V) acts too, by f(v) -> f(h^-1 v), and commutes with SL2.  Split the functions by")
    print("   characters of a torus in O(V); each piece is an SL2 representation.  p = 7.")
    print("   (a) Anisotropic: V = F_49 = F_7(i), Q = x^2 + y^2 = the norm.  The torus is the norm-one")
    print("       group {z : z zbar = 1}, cyclic of order p + 1 = 8, acting by multiplication.")
    # z = 2 + 2i has norm 8 = 1 mod 7; multiplication by x + iy is the matrix (x -y; y x)
    gen = None
    for x, y in itertools.product(range(p), repeat=2):
        if (x * x + y * y) % p == 1:
            m, cur, order = (x, (-y) % p, y, x), (1, 0, 0, 1), 0
            while True:
                cur = gmul(m, cur, p)
                order += 1
                if cur == (1, 0, 0, 1):
                    break
            if order == p + 1:
                gen = m
                break
    decompose(p, (1, 1), [None, gen] + [None] * (p - 1), "anisotropic plane")
    print("     Read the table: k and -k give the same SL2 representation (complex conjugation is")
    print("     also in O(V) and swaps them); the characters with k != -k give (p-1)/2 = 3")
    print("     irreducible representations of dimension p - 1 = 6 with NO N-invariants: these")
    print("     are all the cuspidal representations of SL2(F_7) of that dimension, the finite")
    print("     'discrete series'.  The character of order 2 (k = 4) splits into the two cuspidal")
    print("     representations of dimension (p-1)/2 (part 4's odd half and its twin).  The trivial")
    print("     character (k = 0) is the exception: dimension p with an N-invariant, the Steinberg")
    print("     representation, which lives on the Eisenstein side (it sits inside a principal series).")
    print("   (b) Split: Q = x^2 - y^2 = (x+y)(x-y), whose torus (u, v) -> (t u, v/t) in the")
    print("       coordinates u = x+y, v = x-y is F_p^*, cyclic of order p - 1 = 6.")
    r = next(t for t in range(2, p) if all(pow(t, e, p) != 1 for e in range(1, p - 1)))
    ir = pow(r, p - 2, p)
    i2 = pow(2, p - 2, p)
    # (x, y) -> u = x + y, v = x - y -> (r u, v / r) -> back: x = (u + v)/2, y = (u - v)/2
    a = (r + ir) * i2 % p
    b = (r - ir) * i2 % p
    decompose(p, (1, p - 1), [None, (a, b, b, a)] + [None] * (p - 3), "split plane")
    print("     Now the pieces are principal series (dimension p + 1 = 8, irreducible for k != -k)")
    print("     and they DO have N-invariants: the analogue of Eisenstein series, whose constant")
    print("     terms are not zero.  (k = 3, of order 2, splits into two halves of dimension")
    print("     (p+1)/2; k = 0 is trivial + trivial + Steinberg, and the reflections in O(V), not")
    print("     just the torus, are needed to separate it.)  Lesson 6's dichotomy, in finite form:")
    print("        split quadratic space       ->  principal series  ->  Eisenstein series")
    print("        anisotropic (CM) space      ->  cuspidal          ->  cusp forms, discrete series")
    print("   In both tables, away from k = 0, the map {k, -k} -> representation is one-to-one,")
    print("   and the two tables share nothing but Steinberg: Howe duality, the")
    print("   rule that makes the theta correspondence a correspondence.\n")


if __name__ == "__main__":
    random.seed(7)
    part1()
    part2()
    part3()
    part4()
    part5()
