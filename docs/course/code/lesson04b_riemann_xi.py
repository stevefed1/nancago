"""Lesson 4b: Riemann's xi at 1/2.  Taylor coefficients from his positive kernel, and what
positivity does not give.

Run:  python3 lesson04b_riemann_xi.py      (needs mpmath; a few minutes)

Riemann (1859): xi "can be developed in powers of tt as a very rapidly converging series".
In w = s - 1/2 every coefficient is positive and they fall fast.  Yet the truncations, with
exactly the same coefficients, have almost all their zeros off the critical line; the
true zeros appear one at a time as N grows.  Positivity is not what puts zeros on the line.
  xi(1/2 + w) = 8 int_0^oo Phi(u) cosh(2 w u) du,
Phi(u) = sum_n (2 pi^2 n^4 e^{9u} - 3 pi n^2 e^{5u}) exp(-pi n^2 e^{4u}) > 0."""
import mpmath as mp
mp.mp.dps = 60
Phi = lambda u: mp.nsum(lambda n: (2*mp.pi**2*n**4*mp.e**(9*u) - 3*mp.pi*n**2*mp.e**(5*u))
                        * mp.e**(-mp.pi*n**2*mp.e**(4*u)), [1, mp.inf])
M = 30
b = [8*mp.quad(lambda u: Phi(u)*(2*u)**(2*n), [0, 0.25, 0.5, 1, 2]) / mp.factorial(2*n) for n in range(M+1)]
xi = lambda s: s*(s-1)/2 * mp.pi**(-s/2) * mp.gamma(s/2) * mp.zeta(s)
print(f"check: b_0 = {mp.nstr(b[0], 12)},  xi(1/2) = {mp.nstr(xi(mp.mpf(1)/2), 12)}")
print(f"check: sum b_n 0.3^(2n) = {mp.nstr(mp.fsum(b[n]*mp.mpf(0.3)**(2*n) for n in range(M+1)), 12)},"
      f"  xi(0.8) = {mp.nstr(xi(mp.mpf(0.8)), 12)}")
print("\nxi(1/2 + w) = sum b_n w^(2n), every b_n > 0 (Phi > 0):")
for n in (0, 1, 2, 3, 5, 10, 20, 30):
    print(f"  b_{n:<2} = {mp.nstr(b[n], 6):>12}" + (f"   b_n/b_(n-1) = {mp.nstr(b[n]/b[n-1], 4)}" if n else ""))
print("\nTruncate: P_N(w) = sum_{n<=N} b_n w^(2n): the same positive, fast-decreasing")
print("coefficients.  A zero on the critical line is w = i t, i.e. u = w^2 real and < 0.")
for N in (4, 8, 12, 16, 20, 25, 30):
    roots = mp.polyroots(list(reversed(b[:N+1])), maxsteps=2000, extraprec=600)
    on = sorted(mp.sqrt(-u.real) for u in roots if abs(u.imag) < 1e-20*abs(u) and u.real < 0)
    print(f"  N={N:2}: {len(on):2} of {N:2} zero pairs on the line; t = {', '.join(mp.nstr(t, 6) for t in on[:4])}")
print("  zeta's zeros: t =", ", ".join(mp.nstr(mp.zetazero(k).imag, 6) for k in range(1, 5)))
