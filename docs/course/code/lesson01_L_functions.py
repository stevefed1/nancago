"""Lesson 1: from zeta to L-functions, with nothing but loops.

Run:  python3 lesson01_L_functions.py   (part 6 uses mpmath if it is installed)
"""

import cmath
import math

N = 10**5


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(range(p * p, n + 1, p)))
    return [p for p in range(n + 1) if sieve[p]]


PRIMES = primes_upto(N)


# ---------------------------------------------------------------- 1. Dirichlet series
# A Dirichlet series sum a(n)/n^s is stored as the list a[1..M].  Multiplying two of them
# is like multiplying power series, except the indices MULTIPLY:  q^m q^n = q^(m+n), but
# m^-s n^-s = (mn)^-s.  So the product's coefficient is a sum over divisors.
def dmul(a, b, M):
    c = [0] * (M + 1)
    for m in range(1, M + 1):
        if a[m]:
            for n in range(1, M // m + 1):
                c[m * n] += a[m] * b[n]
    return c


def dinv(a, M):
    """1/(sum a(n) n^-s), by 'long division' (needs a(1) = 1)."""
    b = [0] * (M + 1)
    b[1] = 1
    for n in range(2, M + 1):  # coefficient n of a*b must vanish
        b[n] = -sum(a[d] * b[n // d] for d in range(2, n + 1) if n % d == 0)
    return b


def part1():
    M = 30
    one = [0] + [1] * M                       # zeta(s) = sum 1/n^s
    mu = dinv(one, M)
    print("1. 1/zeta(s) = sum mu(n)/n^s.  Coefficients by long division:")
    print("   ", mu[1:])
    print("    mu(n) = 0 if a square divides n, else (-1)^(number of prime factors)")
    print("    zeta^2 has coefficients d(n), the number of divisors:",
          dmul(one, one, M)[1:13], "...\n")


# ---------------------------------------------------------------- 2. Euler products
def part2():
    s = 2
    series = sum(1 / n**s for n in range(1, N + 1))
    product = math.prod(1 / (1 - p**-s) for p in PRIMES)
    print("2. Euler product at s = 2 (works because 1/n^s is completely multiplicative):")
    print(f"    sum_n 1/n^2        = {series:.10f}")
    print(f"    prod_p 1/(1-p^-2)  = {product:.10f}")
    print(f"    pi^2/6             = {math.pi**2 / 6:.10f}\n")


# ---------------------------------------------------------------- 3. characters
def characters(q):
    """All Dirichlet characters mod a prime q: chi(g^k) = exp(2 pi i j k/(q-1))."""
    g = next(g for g in range(2, q) if all(pow(g, (q - 1) // r, q) != 1
                                           for r in PRIMES if (q - 1) % r == 0))
    log = {pow(g, k, q): k for k in range(q - 1)}  # discrete logarithm table
    chis = []
    for j in range(q - 1):
        chis.append(lambda n, j=j: 0 if n % q == 0 else
                    cmath.exp(2j * cmath.pi * j * log[n % q] / (q - 1)))
    return g, chis


def part3():
    q = 5
    g, chis = characters(q)
    print(f"3. Characters mod {q} (generator {g}).  Each is multiplicative, period {q}:")
    for j, chi in enumerate(chis):
        vals = [chi(n) for n in range(1, q)]
        print(f"    chi_{j}: ", "  ".join(f"{v.real:+.0f}{v.imag:+.0f}i" for v in vals))
    # orthogonality: (1/phi(q)) sum_chi conj(chi(a)) chi(n) = [n = a mod q]
    a = 3
    sieve = [round(abs(sum(chi(a).conjugate() * chi(n) for chi in chis) / (q - 1)))
             for n in range(1, 11)]
    print(f"    (1/4) sum_chi conj(chi({a})) chi(n), n = 1..10:", sieve,
          f" <- picks out n = {a} mod {q}")
    print("    The indicator of a residue class is not multiplicative, so it has no")
    print("    Euler product; the characters are, and orthogonality recovers the class.\n")


# ---------------------------------------------------------------- 4. Dirichlet's theorem
def chi4(n):
    return (0, 1, 0, -1)[n % 4]


def part4():
    L1 = sum(chi4(n) / n for n in range(1, 4 * N))
    print("4. L(s, chi_4) = 1 - 1/3^s + 1/5^s - 1/7^s + ...")
    print(f"    L(1, chi_4) = {L1:.8f}   pi/4 = {math.pi / 4:.8f}   (Leibniz)")
    print("    log L(s,chi) = sum_p chi(p)/p^s + (bounded).  At s -> 1, log zeta -> oo, and")
    print("    log L(s,chi_4) stays finite since L(1,chi_4) != 0.  Adding and subtracting:")
    for s in (1.5, 1.2, 1.1, 1.05):
        S1 = sum(p**-s for p in PRIMES if p % 4 == 1)
        S3 = sum(p**-s for p in PRIMES if p % 4 == 3)
        print(f"      s = {s:<4}  sum_(p=1 mod 4) p^-s = {S1:.4f}   sum_(p=3 mod 4) = {S3:.4f}")
    print("    both sums blow up together: infinitely many primes in each class.")
    lead, first = 0, None
    c1 = c3 = 0
    for p in PRIMES:
        c1 += p % 4 == 1
        c3 += p % 4 == 3
        if c1 > c3 and first is None:
            first = p
        lead += c3 >= c1
    print(f"    But the race is biased: #(p=3) >= #(p=1) for {lead} of the {len(PRIMES)} "
          f"primes below {N};")
    print(f"    the 1 mod 4 team first leads at p = {first} (Chebyshev's bias).\n")


# ---------------------------------------------------------------- 5. class numbers
def kronecker(d, n):
    """chi_D(n) = (D/n) for D = -d, d prime = 3 mod 4: here simply (n/d)."""
    if n % d == 0:
        return 0
    return 1 if pow(n, (d - 1) // 2, d) == 1 else -1


def class_number(D):
    """Count reduced forms ax^2+bxy+cy^2, b^2-4ac = D < 0: |b| <= a <= c, b >= 0 if
    |b| = a or a = c."""
    h, a = 0, 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and not (a == c and b < 0):
                    h += 1
        a += 1
    return h


def part5():
    print("5. Quadratic characters and class numbers:  L(1, chi_D) = pi h(D)/sqrt|D|")
    for d in (7, 23, 47, 71, 163, 199):
        L1 = sum(kronecker(d, n) / n for n in range(1, 40 * N))
        h = class_number(-d)
        print(f"    d = {d:3}:  L(1) = {L1:.5f}   pi h/sqrt d = {math.pi * h / math.sqrt(d):.5f}"
              f"   h = {h}  (counted reduced forms)")
    print("    An analytic value counts an algebraic object: Dirichlet's class number formula.\n")


# ---------------------------------------------------------------- 6. zeros
def part6():
    try:
        import mpmath
    except ImportError:
        print("6. (install mpmath to find zeros)\n")
        return
    mpmath.mp.dps = 20
    L = lambda s: mpmath.dirichlet(s, [0, 1, 0, -1])
    zeros = [mpmath.findroot(L, mpmath.mpc(0.5, t)) for t in (6.0, 10.2, 12.6, 16.3)]
    print("6. First zeros of L(s, chi_4), found by Newton's method from rough guesses:")
    for z in zeros:
        print(f"    s = {mpmath.nstr(z.real, 12)} + {mpmath.nstr(z.imag, 12)} i")
    print("    All on Re s = 1/2: the Generalized Riemann Hypothesis, for this L.\n")


# ---------------------------------------------------------------- 7. the RH-proof weight
def part7(d=163, X=N):
    print(f"7. The weight Lambda(n)(1 - chi_K(n)) for K = Q(sqrt(-{d})):")
    print("    a prime p with chi_K(p) = -1 is 'inert' in K (weight 2 log p); with +1 it")
    print("    'splits' (weight 0).  Since sum Lambda(n) chi(n) = o(x), the sum is ~ x, and")
    print("    GRH for chi_K is the statement that the error is about sqrt(x):")
    lam = [0.0] * (X + 1)
    for p in PRIMES:
        pk = p
        while pk <= X:
            lam[pk] = math.log(p)
            pk *= p
    total, nxt = 0.0, 10
    for n in range(1, X + 1):
        if lam[n]:
            total += lam[n] * (1 - kronecker(d, n))
        if n == nxt:
            print(f"      x = {n:>6}:  sum = {total:10.1f}   (sum - x)/sqrt(x) = "
                  f"{(total - n) / math.sqrt(n):+.2f}")
            nxt *= 10
    inert = [p for p in PRIMES[:40] if kronecker(d, p) == -1]
    print(f"    for d = 163, every prime below 41 is inert: {inert[:12]} ...")
    print("    (the same fact as n^2 + n + 41 being prime for n < 40).")


if __name__ == "__main__":
    for part in (part1, part2, part3, part4, part5, part6, part7):
        part()
