# A speed run to modularity, in projects

*First draft, 2026-12-17. A sequence of programming projects that takes someone who knows
precalculus (polynomials, synthetic division) and a first programming language to the point
where they have checked, for themselves, the coincidence at the heart of the Taniyama–Shimura
conjecture, and know what the graduate theories are for. Python throughout; big integers are
built in, and `fractions.Fraction` gives exact arithmetic.*

## The principle

Every project has the same four parts:

- **Build**: a program the student writes, using only loops, lists, sets and integers.
- **See**: a coincidence the program shows, before any theory explains it.
- **Who**: the person who first saw it, and how they saw it without a computer (usually: by
  computing, by hand, for years).
- **Pays off in**: the later projects that reuse the program. A project nobody reuses is cut.

The tree has a few recurring objects (Euclid's algorithm, power series, the group
$\mathrm{SL}_2(\mathbb Z)$, the Mellin transform, elliptic curves) and a few transforms that
carry them between areas (Fourier/Poisson, Mellin, the $q$-expansion). That small set is why
the same names keep coming back, and it is the "minimum spanning tree".

## The map

```mermaid
flowchart BT
  E["0 · Euclid: gcd, inverses mod n"]
  CF["1 · continued fractions"]
  GE["2 · Gaussian elimination, exact"]
  PS["3 · polynomials and power series"]
  FFT["4 · FFT and big-integer multiplication"]
  QS["5 · q-series: partitions, θ, η"]
  AGM["6 · Newton and the AGM: π, log, exp"]
  BQF["7 · binary quadratic forms, class numbers"]
  SL["8 · SL₂(ℤ) pictures; SL₂(ℝ) root isolation"]
  GRP["9 · groups: ℤ/n, then elliptic curves"]
  PR["10 · primes: sieves, factoring, ECM"]
  ZM["11 · Γ, Mellin, ζ; Bernoulli and Euler numbers"]
  EXP["12 · π(x) from the zeros of ζ"]
  PT["13 · points mod p, Hasse's bound"]
  MF["14 · Δ, τ(n), Hecke; j and CM near-integers"]
  CAP["15 · capstone: 11a, a_p = coefficients, BSD"]
  E --> CF --> BQF
  E --> GRP
  GE --> BQF
  CF --> SL
  BQF --> SL
  PS --> FFT --> AGM
  PS --> QS --> MF
  PS --> AGM
  FFT --> PR
  E --> PR
  GRP --> PR
  CF --> PR
  QS --> ZM
  FFT --> ZM
  ZM --> EXP
  PR --> EXP
  GRP --> PT --> CAP
  BQF --> MF
  MF --> CAP
  AGM --> CAP
  ZM --> CAP
```

## Arc I: arithmetic as algorithms

### 0 · Euclid's algorithm

- **Build:** `gcd(a, b)`, then the extended version returning $(g, x, y)$ with
  $ax + by = g$; from it, `inverse(a, n)`. Count the steps, and find the inputs that take the
  most steps (consecutive Fibonacci numbers).
- **See:** the quotients the algorithm throws away are the continued fraction of $a/b$. The
  pairs $(x, y)$ it keeps are the convergents. Arithmetic mod $n$ is a field exactly when $n$
  is prime.
- **Who:** Euclid (*Elements* VII); Bachet (1621) for the inverse; Lamé (1844) for the
  Fibonacci worst case, often called the first result in complexity theory.
- **Pays off in:** 1 (same loop), 9 (inverses make $\mathbb Z/p$ a group under
  multiplication), 10 (RSA, Pollard), 13 (the chord-and-tangent law divides mod $p$).

### 1 · Continued fractions

- **Build:** the expansion of a real number, and of a rational exactly. Convergents as
  products of $2\times 2$ matrices $\begin{pmatrix} a & 1 \\ 1 & 0\end{pmatrix}$. The
  numerical question: how many digits of $x$ does it take to get $n$ correct partial
  quotients? (Answer by experiment, then with Lochs' theorem: about 1.03 digits each.) Run
  it on $\sqrt n$ and watch it become periodic.
- **See:** the convergents are the best approximations there are (22/7, 355/113). The
  period of $\sqrt{61}$ hands you $1766319049^2 - 61\cdot 226153980^2 = 1$.
- **What the student gets**, beyond $\mathrm{SL}_2(\mathbb Z)$:
  - *Pell's equation*, solved instantly where brute force fails, and the units of
    $\mathbb Z[\sqrt n]$ (the start of algebraic number theory).
  - *Factoring*: Morrison and Brillhart's continued fraction method (CFRAC) factored the
    Fermat number $2^{128}+1$ in 1970. Small quadratic residues $p_k^2 - n q_k^2$ come from
    the convergents of $\sqrt n$; project 10 builds it.
  - *Real things*: calendars (leap-year rules are convergents of 365.2422), gear trains,
    why 12 notes to the octave ($\log_2 3/2 \approx 7/12$).
  - *Root finding* in project 8, and the near-miss factory's convergent station.
- **Who:** Euler (the continued fraction of $e$), Lagrange (periodic iff quadratic),
  Brahmagupta and Bhāskara II (Pell's equation, the *chakravāla* method, centuries earlier).

### 2 · Gaussian elimination, exactly

- **Build:** row reduction over `Fraction`, then over $\mathbb Z/p$ (using project 0's
  inverses). Determinant, rank, solving, inverse. Watch floating point fail on the Hilbert
  matrix while `Fraction` succeeds, and watch the fractions' sizes grow.
- **Build, too:** the wedge product. Bilinearity plus $v \wedge v = 0$ forces
  $v \wedge w = -w \wedge v$ (expand $(v+w)\wedge(v+w)$), so signed area is not a choice. In
  the plane, $(a, b) \wedge (c, d) = ad - bc$. Represent $\Lambda^k(\mathbb Q^n)$ by sorted
  index tuples, and compute $Ae_1 \wedge \dots \wedge Ae_n$.
- **See:**
  - $\Lambda^n$ is one-dimensional, so a linear map can only act on it by multiplying by a
    number: that number *is* the determinant. Multiplicativity
    ($\det AB = \det A \det B$), the sign change on swapping rows, and "zero iff the columns are
    dependent" all follow at once. Elimination computes it, since each row operation acts on
    $v_1 \wedge \dots \wedge v_n$ in a known way.
  - An integer matrix of determinant $\pm 1$ has an integer inverse: this is
    $\mathrm{GL}_2(\mathbb Z)$, and the reason a change of variables can be undone in
    integers. Determinant $+1$ means the map preserves signed area: $\mathrm{SL}_2(\mathbb Z)$.
- **Who:** the *Nine Chapters on the Mathematical Art* (China, about 200 BCE); Gauss, for
  least squares in his orbit of Ceres (1801).
- **Pays off in:** 7 (changing the variables of a quadratic form is a matrix
  $\begin{pmatrix} p & q \\ r & s\end{pmatrix}$ acting on a symmetric matrix), 10 (the
  quadratic sieve's final step is elimination mod 2).

### 3 · Polynomials and power series

- **Build:** a polynomial class: add, multiply, synthetic division, evaluation by Horner.
  Then truncated power series: the same class, cut off at $q^N$. Inverse of a series
  ($1/(1-q) = 1 + q + q^2 + \dots$), and $\exp$, $\log$ of a series.
- **See:** $1/(1-q-q^2)$ has the Fibonacci numbers as coefficients. A recurrence *is* a
  rational function. Dividing by a series is long division, run forever.
- **Who:** Newton (series, and his binomial series); Euler (generating functions);
  de Moivre (recurrences from rational functions).
- **Pays off in:** everything after. The q-series of project 5 are products of these.

### 4 · The FFT, and multiplying large integers

- **Build:** the discrete Fourier transform as a matrix (slow), then recursive Cooley–Tukey
  (fast). Multiply polynomials with it. Then integers: split into digits, multiply as
  polynomials, carry. Time schoolbook against FFT and find the crossover. Then the exact
  version, a number-theoretic transform mod a prime $p = c\cdot 2^k + 1$ (a root of unity
  mod $p$ instead of $e^{2\pi i/n}$, using project 0).
- **See:** multiplication costs about $n \log n$, not $n^2$. The same transform separates
  the notes in a chord (signal processing). It is project 3's multiplication, in disguise.
- **Who:** Gauss had the algorithm in 1805, to interpolate the orbits of the asteroids
  Pallas and Juno, and never published it; Cooley and Tukey (1965). Schönhage–Strassen
  (1971); Harvey and van der Hoeven (2019) reached $O(n \log n)$.
- **Pays off in:** 6 (with fast multiplication, quadratically convergent iterations win),
  10 (big primes), 11 (the Fourier transform, then the Mellin transform as its
  multiplicative cousin).

### Interlude · families of eigenfunctions

- **Build:** the DFT matrix's eigenvalues (only $1, -i, -1, i$, since $F^4 = I$) and
  their multiplicities; Hermite functions $H_n(x)e^{-x^2/2}$ and their Fourier transforms
  (eigenvalue $(-i)^n$); Chebyshev polynomials from $T_n(\cos\theta) = \cos n\theta$.
- **See:** each orthogonal family is the eigenbasis of a symmetric operator that commutes
  with a symmetry: $e^{in\theta}$ (rotations of the circle), Hermite (rotations of the
  time–frequency plane: the fractional Fourier transform), Legendre and spherical harmonics
  (rotations of the sphere), Dirichlet characters ($(\mathbb Z/q)^\times$), Hecke
  eigenforms and Maass forms ($\mathrm{SL}_2(\mathbb Z)$). Even and odd Hermite functions
  play cosine and sine, which is why odd characters need the factor $n$ in $\theta_\chi$.
  The trace of the DFT is the quadratic Gauss sum, so the eigenvalue multiplicities fix its
  sign (Schur, 1921).
- **Pays off in:** lesson 2's twisted θ, and the Weil representation: the Fourier
  transform is $\tau \to -1/\tau$ acting on functions, which is why θ is modular.

## Arc II: series that converge too fast

### 5 · q-series: partitions, θ, η

- **Build:** $\prod_{n\ge1} (1-q^n)$ as a loop of multiplications instead of additions,
  truncated at $q^N$. Count partitions $p(n)$ by brute force, then as the coefficients of
  $1/\prod(1-q^n)$. Compute $\theta(q) = \sum_n q^{n^2}$ and its powers.
- **See:**
  - Euler's pentagonal number theorem: the product has coefficients only $0, \pm 1$, at
    $n = k(3k-1)/2$. Turn it into the recurrence for $p(n)$, and reach $p(200)$ like
    MacMahon did by hand in 1918.
  - Jacobi's triple product, checked coefficient by coefficient.
  - $\theta^2$ and $\theta^4$ count representations as sums of two and four squares; guess
    the formula from the table (Jacobi's four-square theorem: $8\sum_{4\nmid d \mid n} d$).
  - $\theta$ converges absurdly fast: $\sum_n e^{-n^2/100} = 10\sqrt\pi$ to 427 digits. Why
    is answered in project 11 (Poisson summation).
- **Who:** Euler (1740s, partitions and the pentagonal theorem, found by multiplying out the
  product by hand); Jacobi (*Fundamenta Nova*, 1829); Hardy, Ramanujan, MacMahon.
- **Pays off in:** 11 (θ gives the functional equation of ζ), 14 ($\eta^{24} = \Delta$),
  15 (the capstone's power series is an η-product).

### 6 · Newton's method and the AGM: π, log and exp

- **Build:** Newton for $1/a$ and $\sqrt a$ using only multiplication; count the doubling of
  correct digits. The arithmetic–geometric mean $a, b \to (a+b)/2, \sqrt{ab}$. The
  Gauss–Legendre (Brent–Salamin) algorithm for π. Then $\log x$ from the AGM, and $\exp$ by
  Newton inversion of $\log$. Compare with Taylor series at 10, 100, 10 000 digits.
- **See:** why the AGM matters only now: it is quadratically convergent, so with project 4's
  fast multiplication, $\log$, $\exp$ and π cost about $\log n$ multiplications of
  $n$-digit numbers. Taylor series win at 16 digits and lose badly at 10 000.
- **The coincidence:** $\mathrm{AGM}(1, \sqrt 2) = \pi/\varpi$, where
  $\varpi = 2\int_0^1 dt/\sqrt{1-t^4}$, the lemniscate's half-length. Gauss found it on
  30 May 1799 by computing both to 11 decimals, and wrote in his diary that it would open a
  whole new field of analysis. It did: the AGM computes elliptic integrals, which are the
  periods of elliptic curves.
- **Who:** Gauss; Legendre; Brent and Salamin (1976).
- **Pays off in:** 15 (the period $\Omega$ of the capstone curve, which BSD needs, is an AGM).

### Side project · Bernoulli and Euler numbers

- **Build:** both from their generating functions ($x/(e^x-1)$, $1/\cosh x$) with
  project 3's series division, exactly in `Fraction`.
- **See:** $\zeta(2k)/\pi^{2k}$ is the rational number Euler predicted (compare partial sums
  of $\sum 1/n^{2k}$), and so is $\beta(2k+1)/\pi^{2k+1}$ with Euler numbers. The famous
  trap: 500 000 terms of Leibniz's series for π are wrong in the 6th digit but right in the
  following ones, except at isolated digits, which are off by amounts given by the Euler
  numbers (1, 1, 5, 61, …).
- **Who:** Jacob Bernoulli (*Ars Conjectandi*, 1713, sums of powers); Euler (the Basel
  problem, 1735, after computing $\sum 1/n^2$ to 20 digits by Euler–Maclaurin summation).

### 6½ · Trig functions with a second period

- **Build:** sin as the inverse of $\int_0^x dt/\sqrt{1-t^2}$, by Newton's method. Then
  the same with $\sqrt{(1-t^2)(1-k^2t^2)}$: Jacobi's $\mathrm{sn}(u, k)$, with $\mathrm{cn}$,
  $\mathrm{dn}$. The quarter period $K$ by the AGM (project 6). Complex arguments.
- **See:**
  - The identities survive: $\mathrm{sn}^2 + \mathrm{cn}^2 = 1$,
    $\mathrm{dn}^2 + k^2\mathrm{sn}^2 = 1$; $k \to 0$ gives sin, $k \to 1$ gives tanh.
  - The addition formula (Fagnano, Euler) is a group law on the curve
    $y^2 = (1-x^2)(1-k^2x^2)$: elliptic curves enter as the addition theorem of these
    functions. It is algebraic, so it works mod $p$ (project 13).
  - A second period $2iK'$: sn lives on a lattice, i.e. on a torus.
  - The period ratio $\tau = iK'/K$ and the nome $q = e^{i\pi\tau}$: $k^2 =
    \theta_2^4/\theta_3^4$, and sn is a ratio of θ-functions. This is where q-series came
    from (Jacobi, 1829).
  - A lattice has many bases; changing basis is $\mathrm{SL}_2(\mathbb Z)$ acting on τ.
    $k^2$ changes (six values: $\lambda, 1-\lambda, 1/\lambda, \dots$), but
    $j = 256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)$ does not, and equals the
    $E_4, E_6$ q-series value.
- **Who:** Fagnano, Euler, Legendre, Gauss (the lemniscate and the AGM), Abel and Jacobi
  (inversion, double periodicity, 1827–29), Weierstrass (℘).
- **Pays off in:** 8 (the fundamental domain is "which bases are the same lattice"),
  14 (Eisenstein series are lattice sums; $j$), 15 (the curve over ℂ is the torus).
  Lang's *Complex Analysis* XIV, Nancago's layer 0.

## Arc III: symmetry

### 7 · Binary quadratic forms and class numbers

- **Build:** forms $ax^2 + bxy + cy^2$ of discriminant $D = b^2 - 4ac$; which integers they
  represent (loops). Gauss reduction to $|b| \le a \le c$, by completing the square
  and the two moves $x \to x + ky$ and $(x, y) \to (-y, x)$. Count reduced forms: the class
  number $h(D)$. Tabulate $h(D)$ for $D < 0$.
- **See:**
  - $p = x^2 + y^2$ exactly when $p \equiv 1 \bmod 4$ (Fermat), and the reduced forms say
    which primes the other forms of the same $D$ catch.
  - Reduction is Euclid's algorithm again, and the moves are the generators of
    $\mathrm{SL}_2(\mathbb Z)$.
  - The list of $D$ with $h(D) = 1$ stops at $-163$ (Gauss's conjecture; Heegner, Baker,
    Stark). $n^2 + n + 41$ is prime for $n < 40$ because $h(-163) = 1$.
  - Composition makes the classes a group. For $D = -23$, $h = 3$.
- **Who:** Lagrange (reduction, 1773); Gauss (*Disquisitiones*, 1801, composition and his
  class-number tables, computed by hand).
- **Pays off in:** 8 (reduction is the fundamental domain), 14 (class numbers are the degrees
  of $j$ at CM points), the near-miss factory.

### 8 · SL₂(ℤ) pictures, and SL₂(ℝ) as a root finder

- **Build (pictures):** Möbius maps $z \to (az+b)/(cz+d)$ on the upper half-plane. Draw the
  Farey tessellation and the fundamental domain's images; colour each point by how many
  reduction steps bring it home. A movie: a geodesic through the tessellation, with its
  continued fraction read off from the left/right turns it makes. This is the reward for
  projects 1 and 7: the same reduction, seen.
- **See (wedges):** $p/q$ and $r/s$ are Farey neighbours exactly when
  $(p, q) \wedge (r, s) = \pm 1$, i.e. the parallelogram they span has area 1 and (Pick) no
  lattice points inside. Consecutive convergents of a continued fraction always are.
  $\mathrm{SL}_2$ is the group of maps preserving the wedge; its Lie algebra
  $\mathfrak{sl}_2$ (trace-zero matrices) exponentiates to elliptic, parabolic and
  hyperbolic elements: rotations about a point, the cusp's translations, and the periodic
  continued fractions of quadratic irrationals.
- **Build (root finder):** Vincent's theorem (1836): apply $x \to x+1$ and
  $x \to 1/(x+1)$ to a polynomial until Descartes' rule of signs shows 0 or 1 sign changes.
  This isolates every real root, and the path to each root is its continued fraction.
  Run it on degree 100 and 1000 with exact integers. Compare with Newton, which wanders when
  roots cluster.
- **Why find roots of polynomials at all?** Because the numbers we care about are roots:
  - eigenvalues (the characteristic polynomial);
  - the Pisot numbers behind near-integers like $\varphi^n$ and the plastic number's powers;
  - the class polynomial of project 14, whose largest root is $j(\tau)$;
  - certified computation: computer algebra systems isolate real roots this way
    (Collins–Akritas, 1976), because it never gives a wrong answer.
- **Who:** Vincent; Klein and Fricke (the modular group's pictures, 1890s); Ford circles;
  Series (geodesics and continued fractions, 1985).

### 9 · Groups: ℤ/n, then elliptic curves

- **Build:** groups as Python objects with an operation; check the axioms by brute force for
  $\mathbb Z/n$ under $+$ and $(\mathbb Z/n)^\times$ under $\times$. Orders of elements,
  Lagrange's theorem by experiment, primitive roots, the discrete logarithm. Then the chord
  and tangent law on $y^2 = x^3 + ax + b$ over $\mathbb Q$ (with `Fraction`) and over
  $\mathbb Z/p$.
- **See:**
  - Associativity of the curve's law is not obvious, and the program checks it on thousands
    of triples. Its proof is a real theorem.
  - Over $\mathbb Q$, a point's coordinates' heights roughly quadruple each doubling; torsion
    points do not grow at all. $(-2, 3)$ on $y^2 = x^3 + 17$ generates fractions with
    enormous denominators.
  - Over $\mathbb Z/p$ the group is finite, and often cyclic. Diffie–Hellman works in it.
- **Who:** Diophantus (chords, without the group), Newton (the curve's classification),
  Poincaré (1901, the group law), Mordell (1922, finitely generated over $\mathbb Q$).
- **Pays off in:** 10 (ECM), 13, 15.

### 10 · Primes: sieves, factoring, and ECM

- **Build:** the sieve of Eratosthenes, segmented; $\pi(x)$ to $10^9$. Primality: Fermat,
  then Miller–Rabin. Factoring, in order of strength: trial division, Pollard's $\rho$ and
  $p-1$, CFRAC (project 1) or the quadratic sieve (project 2's elimination mod 2), and
  Lenstra's elliptic curve method (1985).
- **See:** Pollard's $p-1$ succeeds when $p-1$ is smooth, because $(\mathbb Z/p)^\times$ has
  order $p-1$. ECM replaces that one group by many elliptic curves mod $p$, whose orders
  vary near $p+1$, and tries until one is smooth. That is why elliptic curves are worth the
  group theory: a group with a *variable* order.
- **Who:** Eratosthenes; Fermat; Pollard (1974, 1975); Pomerance (quadratic sieve, 1981);
  H. W. Lenstra (ECM).
- **Pays off in:** 12, 13 (the orders "near $p+1$" are Hasse's bound).

## Arc IV: analysis that counts

### 11 · Γ, the Mellin transform, and ζ

- **Build:** $\Gamma(s) = \int_0^\infty x^{s-1} e^{-x}\,dx$ by brute-force Riemann sums, then
  better quadrature; check $\Gamma(n) = (n-1)!$ and $\Gamma(1/2) = \sqrt\pi$. The Mellin
  transform $\int_0^\infty f(x) x^{s-1}\,dx$ as a function of $s$. Then the integral
  $\int_0^\infty x^{s-1}/(e^x - 1)\,dx$, against $\Gamma(s)\zeta(s)$ from the series.
- **See:**
  - Expanding $1/(e^x-1) = \sum_n e^{-nx}$ turns a Mellin transform into a Dirichlet series.
    Any power series in $q = e^{-x}$ becomes $\Gamma(s)\sum a_n n^{-s}$: this is the
    q-series ↔ Dirichlet-series widget, and it is how project 5's series become
    L-functions in project 15.
  - Poisson summation: $\theta(1/t) = \sqrt t\,\theta(t)$, checked numerically, explains the
    427-digit coincidence of project 5. The Mellin transform of θ turns it into the
    functional equation of ζ, and continues ζ to $s < 1$, where $\zeta(-1) = -1/12$ is not a
    sum at all.
  - The zeros of ζ on the line $\mathrm{Re}\,s = 1/2$: find the first ten by sign changes of
    Hardy's $Z(t)$.
- **Who:** Euler (Γ, ζ at even integers, the product over primes); Riemann (1859); Mellin
  (1890s); Siegel found Riemann's own zero computations in his unpublished papers (1932).
- **Connects to Lang:** *Complex Analysis* XV (Γ, Mellin, ζ) and XVI (the prime number
  theorem), which Nancago is formalizing.

### 12 · π(x) from the zeros of ζ

- **Build:** Euler's product, checked numerically. $\mu(n)$ and Mertens' $M(x)$ by sieve.
  Then Riemann's explicit formula: $\psi(x) = x - \sum_\rho x^\rho/\rho - \log 2\pi - \dots$,
  summed over the first 10, 100, 1000 zeros, against the true staircase.
- **See:** the primes are a sum of waves, one per zero. Each zero adds a frequency, and the
  staircase sharpens like a Fourier series of a square wave (project 4). $\mu$ looks like a
  coin flip but cancels better than one (the Riemann hypothesis is equivalent to
  $M(x) = O(x^{1/2+\varepsilon})$).
- **Who:** Gauss (guessed $\pi(x) \approx \mathrm{Li}(x)$ at 15, from his own prime
  tables); Riemann; Hadamard and de la Vallée Poussin (1896); Mertens; Odlyzko and te Riele
  (1985, disproved Mertens' conjecture with lattice reduction).

### 12½ · Positivity: Pringsheim, Landau, Newman

Why a one-sided bound is enough, and so why the RH proof's whole machine (Theorems A, B, C)
aims at an *upper* bound only. Easy to state and easy to get subtly wrong, so this one is
built slowly. Lesson 4 is the first pass.

- **Build:**
  - Pringsheim by its proof, not its statement: $\lvert f^{(k)}(re^{i\theta})\rvert \le f^{(k)}(r)$
    for every $k$, the radius of each re-expansion read off its coefficients (root test),
    and the rearrangement of a double series of positive terms that turns "analytic at $R$"
    into "converges past $R$".
  - The cautions, one experiment each: a singularity where $f$ stays bounded
    ($\sum z^n/n^2$ at 1); ties on other rays ($1/(1-z^k)$); signs hiding a wall ($\eta$ is
    entire, $\zeta$ is not).
  - Landau for Laplace transforms of positive measures (moment generating functions), then
    for Dirichlet series.
  - The criterion: a bound $\psi(x) - x \le Cx^\beta$ in, no zeros with real part above $\beta$
    out; a fake zero against it; why real zeros need their own argument.
  - The RH proof's form (`Criterion.lean`, `Landau.lean`): the weight on $n \equiv 1 \bmod q$,
    orthogonality making every zero push the same way, the twisted family and the choice of
    $d$, the smoothing $\sum \lambda(n)(1/n - 1/x)$ and its residues $n(s)/(\varphi(q)\,s(1-s))$.
  - The other direction, Tauberian: Newman's contour proof of the prime number theorem
    (analytic continuation to $\mathrm{Re}\, s \ge 1$ in, convergence out). The RH proof uses it
    (`Lib/Analytic/Primes.lean`, a Siegel–Walfisz-type count).
- **See:** positivity turns information about *size* into information about *where the
  singularities are*, in one direction only; Tauberian theorems go back, and need more.
  Riemann's $\xi$ has positive Taylor coefficients at $\tfrac12$, but that says nothing about
  zeros on the line (lesson 4b: truncations with the same coefficients have their zeros off it).
- **Who:** Vivanti (1893) and Pringsheim (1894); Landau (1905); D. J. Newman (1980);
  Montgomery–Vaughan, *Multiplicative Number Theory I*, §15.1.

### Side project · The de Bruijn–Newman constant

- **Build:** Riemann's kernel $\Phi$ (lesson 4b); the deformation
  $H_t(z) = \int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du$, which runs the heat equation backwards in
  $t$; track the zeros of $H_t$ as $t$ moves. Watch zeros collide on the real line at
  negative $t$ and leave it as complex pairs.
- **See:** $\Lambda$ is the smallest $t$ from which every $H_t$ has only real zeros. de Bruijn
  (1950): $\Lambda \le \tfrac12$. RH $\iff \Lambda \le 0$. Newman (1976) conjectured
  $\Lambda \ge 0$, "RH, if true, is only barely true"; Rodgers and Tao (2018) proved it.
  Polymath 15 (2019): $\Lambda \le 0.22$. With RH, $\Lambda = 0$ exactly: the zeros are
  balanced so finely that the slightest backward heat flow pushes some off the line.
- **Who:** de Bruijn; C. M. Newman (not D. J. Newman of 12½); Rodgers and Tao; Polymath 15;
  Csordas, Smith and Varga (the collisions, computed).

### 13 · Counting points mod p, and Hasse's bound

- **Build:** $\#E(\mathbb F_p)$ by a loop over $x$ and a set of squares; $a_p = p + 1 - \#E$.
  Plot $a_p/(2\sqrt p)$ for $p < 10^5$. Count points over $\mathbb F_{p^2}$ too (a field
  class) and check $\#E(\mathbb F_{p^2}) = p^2 + 1 - (a_p^2 - 2p)$.
- **Start with the circle:** $x^2 + y^2 = 1$ mod $p$ has $p - \chi_4(p)$ points, and
  rotation $(x_1x_2 - y_1y_2,\ x_1y_2 + x_2y_1)$ makes them a cyclic group. The error
  $\chi_4(p) = \pm 1$ says whether $\sqrt{-1}$ exists mod $p$ (whether the two points at
  infinity are there), so the circle's "L-function" is $L(s, \chi_4)$, and
  $L(1, \chi_4) = \pi/4$ is a rational multiple of the circle's period. This is the
  degree-1 version of everything below: characters for the circle, modular forms for
  elliptic curves; the class number formula for the circle, BSD for the curve. The circle is
  sn's curve at $k = 0$.
- **See:**
  - $|a_p| \le 2\sqrt p$ always (Hasse, 1933): this is the Riemann hypothesis for the curve's
    zeta function, proved, and checkable in a loop.
  - The histogram of $a_p/(2\sqrt p)$ is a semicircle (Sato–Tate, proved 2008–2011), unless
    the curve has complex multiplication ($y^2 = x^3 - x$), when half the $a_p$ vanish and
    the rest are $2a$ with $p = a^2 + b^2$ (project 7 again).
  - Counts over $\mathbb F_{p^2}$ follow from $a_p$ alone: the zeta function is a rational
    function with two roots of size $\sqrt p$.
  - Why, in exterior algebra: Frobenius acts on a 2-dimensional space $H^1$ with
    eigenvalues $\alpha, \beta$. On $\Lambda^0$ it acts by 1, on $\Lambda^1 = H^1$ with trace
    $\alpha + \beta = a_p$, on $\Lambda^2$ by the determinant $\alpha\beta = p$. The count is
    the alternating sum of traces (Lefschetz):
    $\#E(\mathbb F_{p^n}) = 1 - (\alpha^n + \beta^n) + p^n$. For the capstone curve at
    $p = 13$: $a_{13} = 4$, prediction 180 points over $\mathbb F_{169}$, brute force 180.
    Hasse's bound is $|\alpha| = |\beta| = \sqrt p$, given the determinant; Deligne's proof
    of the Weil conjectures works with the whole tower $\Lambda^k$.
- **Who:** Gauss (counted the solutions of $x^2 + y^2 + x^2y^2 \equiv 1 \bmod p$ in the last
  entry of his diary, 1814); Artin (1924); Hasse; Weil (curves, 1948; the conjectures, 1949).

## Arc V: modular forms

### 14 · Δ, τ(n), Hecke operators; j and complex multiplication

- **Build:** $\Delta = q\prod(1-q^n)^{24} = \sum \tau(n) q^n$ (project 5); Eisenstein series
  $E_4 = 1 + 240\sum\sigma_3(n)q^n$, $E_6$; check $\Delta = (E_4^3 - E_6^2)/1728$. Then
  $j = E_4^3/\Delta = q^{-1} + 744 + 196884q + \dots$ evaluated at $\tau = (1+\sqrt{-163})/2$.
- **See:**
  - $\tau(mn) = \tau(m)\tau(n)$ when $\gcd(m, n) = 1$, and $\tau(p^2) = \tau(p)^2 - p^{11}$.
    That multiplicativity is an Euler product (project 12) hiding in a q-series: Hecke's
    theory.
  - $|\tau(p)| \le 2p^{11/2}$ (Ramanujan's conjecture, Deligne 1974): Hasse's bound again.
  - $e^{\pi\sqrt{163}}$ is within $10^{-12}$ of an integer because $j$ at that point is the
    integer $-640320^3$, which holds because $h(-163) = 1$ (project 7). For $h = 2, 3$, $j$
    is a root of a quadratic or cubic, and its other roots are small. The near-miss factory
    made all of these.
- **Who:** Ramanujan (1916, conjectured τ's properties from a table of 30 values);
  Mordell (1917); Hecke (1936); Hermite and Kronecker (j at CM points); Heegner (1952).

### 15 · Capstone: a curve and a power series

- **Build:** with project 13's counter, $a_p$ for $E: y^2 + y = x^3 - x^2 - 10x - 20$; with
  project 5's product, the coefficients of $q\prod_{n\ge1}(1-q^n)^2(1-q^{11n})^2$.
- **See:**

  | $p$ | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | $p + 1 - \#E(\mathbb F_p)$ | −2 | −1 | 1 | −2 | 1 | 4 | −2 | 0 | −1 | 0 | 7 | 3 | −8 | −6 | 8 |
  | coefficient of $q^p$ | −2 | −1 | 1 | −2 | 1 | 4 | −2 | 0 | −1 | 0 | 7 | 3 | −8 | −6 | 8 |

  (Checked with PARI/GP, 2026-12-17; at $p = 11$ the curve is singular mod 11, and the count
  includes the singular point.) Taniyama–Shimura is this table, for every elliptic curve
  over $\mathbb Q$.
- **Extend:** feed the coefficients to project 11's widget to get $L(E, s)$. Compute the real
  period $\Omega$ with project 6's AGM. Then $L(E, 1)/\Omega = 1/5$, a rational number (checked
  with PARI/GP), and the 5 is the number of rational torsion points: the Birch and
  Swinnerton-Dyer conjecture, found in the 1960s on the EDSAC computer in Cambridge.
- **Who:** Eichler (1954, this curve: the first case); Taniyama and Shimura (1955–1960s);
  Weil (1967); Wiles and Taylor–Wiles (1995, semistable); Breuil, Conrad, Diamond and Taylor
  (2001, all).

## Beyond the capstone

Where the notebooks stop and something else has to carry the student:

- **SL₂(ℝ) and the hyperbolic plane properly:** Maass forms, the Selberg trace formula.
  Still computational in places (Hejhal computed Maass forms; geodesic lengths are
  continued fractions).
- **Class field theory:** seen through its shadows. $j(\tau)$ generates the Hilbert class
  field (project 14); which primes split is decided by which forms represent them
  (project 7).
- **Galois representations:** traces of Frobenius are point counts (project 13), and the
  action on torsion points is computable (division polynomials).
- **Transcendence and periods:** lattice reduction (LLL) and the near-miss factory; why it is
  so much harder to *prove* than to see.
- **The abstraction cliff:** schemes, étale cohomology, $p$-adic Hodge theory. Here Lean is
  the constructive language: a definition is code one can unfold. See the RH
  [tech tree](../rh/Tech-Tree.md), whose layer 0 is where Nancago stands.

## Existing code to reuse

The near-miss experiments ([`scripts/nearmiss/`](../../scripts/nearmiss/README.md)) already contain
working versions of parts of projects 1, 7, 8 and 14: continued fractions and convergent
scoring, Pisot powers, $j$ and Weber invariants at CM points, Hauptmoduln at Heegner points,
Ramanujan–Sato series for $1/\pi$, and Apéry-like recurrences for $\zeta(3)$.

## Lessons so far

The course as taught follows the map loosely; each lesson is a runnable script in `code/`.
Where the lessons lead (the candidate books) is drawn in the [research tree](Research-Tree.md).

| lesson | script | covers |
|---|---|---|
| 1 · from ζ to L-functions | `lesson01_L_functions.py` | Dirichlet series as "power series whose exponents multiply", μ by long division, Euler products, characters and orthogonality, Dirichlet's theorem, Chebyshev's bias, the class number formula, zeros, the weight $\Lambda(n)(1-\chi_K(n))$ of the RH proof |
| 2 · the functional equation | `lesson02_functional_equation.py` | Poisson summation (with a DFT), Mellin of θ, split-and-fold continuation, ζ(−1), zeros on the line, Gauss sums, root numbers, $L(3,\chi_4) = \pi^3/32$ ↔ Euler numbers |
| 3 · trig with a second period | `lesson03_elliptic_trig.py` | the circle mod $p$ and $\chi_4$, sn by inversion, the addition formula as a group law, $a_p$ for the lemniscate, the second period, the nome and θ, $\mathrm{SL}_2(\mathbb Z)$ on bases, $j$, reduction, D = −23, a picture of the tessellation (`out/sl2z.png`) |
| 4 · Landau | `lesson04_landau.py` | Landau's lemma as Pringsheim's theorem (ζ vs η Taylor coefficients), the explicit formula computed from 100 zeros (`out/explicit.png`), a fake zero against a one-sided bound, the criterion and its Mellin identity, the RH proof's version: weight $\Lambda(n)(1-(n/d))$ on $n \equiv 1 \bmod q$, orthogonality making every zero push the same way, the twisted family, Mertens in progressions; `lesson04b_riemann_xi.py`: Riemann's ξ at ½ has positive, fast-falling Taylor coefficients, yet its truncations' zeros are mostly off the line |
| 5 · Eisenstein series | `lesson05_eisenstein.py` | lattice power sums as q-series (σ and Bernoulli), weight and $E_k(-1/\tau) = \tau^k E_k$, $E_2$'s failure, $g_2, g_3$ and the lemniscate ($g_2(i) = 4\varpi^4$), $\dim M_k$ by rank, $E_4^2 = E_8$ and the σ₇ identity, $691E_{12} = 441E_4^3 + 250E_6^2$, Δ $= \eta^{24}$, τ(n) ≡ σ₁₁(n) mod 691, the valence formula and the zeros of $E_k$ on the arc (Rankin–Swinnerton-Dyer) |
| 6 · θ-series of quadratic forms | `lesson06_theta.py` | $r_2(m) = 4\sum_{d\mid m}\chi_4(d)$, modularity as Poisson summation on a lattice (hexagonal check, level 4 for $\sum q^{n^2}$), Jacobi's four and eight squares from $N E_2(N\tau) - E_2(\tau)$ and dimension counting, $\theta_{E_8} = E_4$ by direct count, Milnor's $E_8 \oplus E_8$ vs $D_{16}^+$, the three forms of $D = -23$: genus average = Eisenstein (Siegel–Weil), difference $= 2\eta(\tau)\eta(23\tau)$ and $x^3 - x - 1$, $x^2+xy+41y^2$ and Euler's primes, the class number formula as a mass |
| 7 · the finite Weil representation | `lesson07_weil.py` | the DFT of $\psi(ax^2)$ is a Gauss sum times $\psi(-x^2/a)$ ($\tau \to -1/\tau$ on $\mathbb F_p$), multiply-by-phase and DFT satisfy $\mathrm{SL}_2$'s relations only up to scalars, the Weil index $\sqrt p/G(a)$ fixes them, $\rho(g)\rho(h) = \rho(gh)$ checked on all of $\mathrm{SL}_2(\mathbb F_5)$, even/odd halves irreducible, characters on unipotents are Gauss sums, cuspidal = no $N$-invariants; a finite theta correspondence for $p = 7$: the norm form of $\mathbb F_{49}$ gives the cuspidal representations, the split plane the principal series, sharing only Steinberg |
