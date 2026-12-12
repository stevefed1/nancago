# Plan: the book of sphere packing in dimension 8

*Written 2026-12-11. Background:
[recent formalizations survey](../surveys/Recent-Formalizations-2026.md).*

## Why this one

Viazovska's theorem (2016): no packing of equal balls in $\mathbb R^8$ is denser than the
$E_8$ lattice packing, of density $\pi^4/384$. It is formalized and sorry-free: the
project of Birkbeck, Hariharan, Mehta, Lee and others, finished by Math, Inc.'s "Gauss"
agent on 2026-02-23 ([repository](https://github.com/math-inc/Sphere-Packing-Lean),
[arXiv 2604.23468](https://arxiv.org/abs/2604.23468)). The human proof is about 20 pages
and famously beautiful.

Of our three projects, this is the one where both a short human proof and a finished
Lean proof exist, so the book is "write the readable path through a known proof". It
is also where Lang's book is heading: modular forms and Fourier analysis.

## The proof

1. **Packings and density.** Definitions; lattice packings; the density of $E_8$.
2. **The Cohn–Elkies bound (2003).** If $f : \mathbb R^8 \to \mathbb R$ is a Schwartz
   function, $f(0) = \hat f(0) > 0$, $f(x) \le 0$ for $|x| \ge r$, and $\hat f \ge 0$, then
   every packing has density at most $\operatorname{vol} B(r/2) \cdot f(0)/\hat f(0)$. The proof
   is Poisson summation over a lattice (then an averaging argument for periodic
   packings, and an approximation of general packings by periodic ones).
3. **The magic function.** Viazovska builds $f$ with $r = \sqrt 2$ as $f = a + b$,
   eigenfunctions of the Fourier transform with eigenvalues $+1$ and $-1$. Each is a
   Laplace-type transform of a quasimodular form, built from $E_2$, $E_4$, $E_6$, or of a
   weakly holomorphic modular form for $\Gamma(2)$, built from Jacobi theta functions.
4. **The inequalities.** $f(x) \le 0$ for $|x| \ge \sqrt 2$ and $\hat f \ge 0$ reduce to the
   positivity of explicit $q$-series. Part of this is a computer-assisted estimate.

## What our pinned Mathlib has (checked 2026-12-11)

- Modular forms: `Mathlib/NumberTheory/ModularForms/` has level one, Eisenstein series
  (including $E_2$), the discriminant `Δ` with its product formula
  (`discriminant_eq_q_prod`), Dedekind eta, Jacobi theta, $q$-expansions, Petersson,
  dimension formulas.
- Poisson summation: `Mathlib/Analysis/Fourier/PoissonSummation.lean`, **one-dimensional**
  (sums over $\mathbb Z$). The Cohn–Elkies bound needs it for a lattice in
  $\mathbb R^8$; the sphere-packing project must have proved that, and it is a natural
  chapter.
- No sphere packing and no $E_8$ lattice (Mathlib's `E8` in `ADEInequality.lean` and
  `CoxeterMatrix.E₈` are other things).

## How we work

1. **Read the human proof first**: Viazovska's paper, and Cohn's expository *Notices*
   article. Outline the book, chapter by chapter, before opening the Lean repository.
2. **Then read the repository**: freeze a commit; run the [Phase 3](../ROADMAP.md)
   checklist on it (statement fidelity of the density theorem is the interesting part);
   draw its maps with our weaver. The same untrusted-code precautions as in the
   [RH plan](RH-Audit.md#step-0-handling-untrusted-code) apply.
3. **Write the book** following the human proof, citing their Lean where it is good, and
   rewriting it where it is unreadable (we expect the agent-finished parts to be). Mark
   each place where the formal proof and the human one diverge.
4. Prefer Mathlib's own definitions wherever the repository duplicates them.

## Relation to Lang

Lang's later chapters supply the classical background: elliptic functions and the
Weierstrass $\wp$-function (XIV), and Gamma and zeta, with the theta-function proof of the
functional equation (XV). Those chapters, and Chapter III's general Cauchy theorem that
they rest on, are the Nancago route to this book. The book can start before they are
done, citing Mathlib for now.

## Open questions

- Dimension 24 (Cohn–Kumar–Miller–Radchenko–Viazovska) is also formalized. Is it a
  second volume, or an appendix showing what changes?
- How much of the computer-assisted inequality (step 4) belongs in a book, and how much
  in an appendix?
