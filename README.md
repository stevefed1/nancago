# Nancago

*A neo-Bourbaki approach to formalizing mathematics with Lean and automated theorem proving.*

The name comes from Nancago, the fictional university (Nancy + Chicago) that the
Bourbaki group gave as its affiliation. Bourbaki set out to give a single, coherent,
rigorous account of all of mathematics. We have the same aim, in a form that a machine
checks and a human can still read.

## Goals

1. **Prove things.** Every statement in this repository is checked by Lean's kernel,
   on top of [Mathlib](https://github.com/leanprover-community/mathlib4), the
   community library of formalized mathematics.
2. **Explain proofs to humans.** We follow classic texts, starting with Serge Lang. We
   state each result as the author does, show where it lives in Mathlib, and give a proof
   whose steps mirror the textbook argument.
3. **Map the territory.** We record where textbook developments and Mathlib agree, differ,
   or leave gaps, and look for shared structure across fields.
4. **Audit new results.** When someone claims a formal proof of a major theorem, we check
   that it proves the real statement and rests on no extra axioms.

## How to read this repository

Nancago is written as a **literate program**, after Knuth. Each `.lean` file is a chapter:
prose and mathematics in comments, interleaved with code that Lean checks. The script
`scripts/weave.py` renders every `.lean` file into a web page under [`site/`](site/).
**The pages under `site/` are the readable edition. The `.lean` files are the source, and
they are what Lean verifies.** To read it, serve the repository with any static web server
and open `site/index.html` (this README, with links to every chapter). For example, run
`python3 -m http.server` in a checkout and visit `http://localhost:8000/site/`. (GitHub
shows the HTML files as source code, so the links below work on the site, not on GitHub.)
The site loads nothing from other servers.

Tactic proofs are hard to read without seeing the *goal state*, meaning what is known and
what remains to be proved at each step. An editor shows it in a side panel. The book
prints it instead, in grey under each tactic line (the **goal states** checkbox at the
top of each page hides them). Each code block has a **Copy** button, and each page a **Copy
page as Markdown** button that copies the whole section as plain Markdown, ready to paste
into a conversation with an LLM; both include the goal states only when they are shown.
Those comments are extracted from
Lean when the book is built (`scripts/GoalStates.lean`), so they cannot drift from the
code.

**The code is hyperlinked.** Every name in a code block links to where it is defined: in
this book, or at the exact line of Lean's or Mathlib's source, at the version we build
against. The colour says which: the book's own names are blue, Mathlib's orange, and Lean's
core library teal. Hover over a name to see its type. Local variables show their type on
hover too.

Under each declaration, links show how it fits into the book:

| label | meaning |
|---|---|
| **About** | the definitions a theorem's statement mentions |
| **Built from** | the definitions a definition is made of |
| **Unfolds** | the definitions a proof opens up, to work with what they mean |
| **Uses** | the earlier results a proof cites |
| **Uses from Mathlib** | Mathlib results a proof cites by name |
| **Used by**, **Used to build**, **Unfolded by**, **Results about it** | the same, in reverse |

A link to another page is marked with its section (`§4`). Each chapter also has a
**map**: its definitions and named results as boxes, one band per section, with an arrow
wherever one calls another directly; point at a box to light up its calls. These are read off what Lean checked (`scripts/Deps.lean`, `scripts/GoalStates.lean`), so
the book's call graph is exact: you can follow a big theorem back to the axioms it rests
on. One caveat: a proof can unfold a definition implicitly, by computation, which leaves
no record in the proof. We recover most of these from the goal states.

## The book

### Start here
- [**A Lean primer for mathematicians who know Haskell**](site/Primer.html): propositions
  as types, tactics, typeclasses, coercions, junk values, filters, and a line-by-line
  reading of Mathlib's proof of the Fundamental Theorem of Algebra.
- [**Questions and answers**](site/FAQ.html): syntax and concepts that trip up newcomers,
  answered with checked examples.

### Serge Lang, *Complex Analysis* (GTM 103, 4th ed.)
- **Chapter I. Complex Numbers and Functions**
  - [Map of the chapter](site/Lang/ComplexAnalysis/Ch01/Map.html): every definition and
    named result as a box, one band per section, with an arrow for each direct call.
  - [§1 Definition](site/Lang/ComplexAnalysis/Ch01/S01_Definition.html): Lang's axioms for
    the complex numbers as a Lean interface; conjugation, inverses, Theorems 1.1 and 1.2
    proved from the axioms alone; Mathlib's ℂ shown to be a model; and a coda proving
    that every model *is* ℂ, in exactly two ways ($`i \mapsto \pm i`$).
  - [§2 Polar Form](site/Lang/ComplexAnalysis/Ch01/S02_PolarForm.html): $`e^{i\theta}`$,
    polar form, Theorems 2.1 and 2.2 ($`e^{\alpha+\beta} = e^\alpha e^\beta`$), de Moivre;
    Mathlib's `Complex.exp` recovered.
  - [§3 Complex Valued Functions](site/Lang/ComplexAnalysis/Ch01/S03_ComplexValuedFunctions.html):
    real and imaginary parts; the power function wraps a sector around the disc; the
    $`n`$-th roots of a complex number and the roots of unity.
  - [§4 Limits and Compact Sets](site/Lang/ComplexAnalysis/Ch01/S04_LimitsAndCompactSets.html):
    open and closed sets, limits, Cauchy sequences, Theorems 4.1–4.5, 4.8 and 4.9
    (compact ⇔ closed and bounded, maxima, uniform continuity, Heine–Borel). Uses no
    calculus, and from real analysis only the completeness of $`\mathbb R`$.
  - [§5 Complex Differentiability](site/Lang/ComplexAnalysis/Ch01/S05_ComplexDifferentiability.html):
    the rules for limits (products, quotients, substitution), then the derivative and its
    sum, product, quotient and chain rules; powers, polynomials and rational functions;
    holomorphic isomorphisms. Uses neither calculus nor completeness; Mathlib's
    `HasDerivAt` recovered.
  - [§6 The Cauchy–Riemann Equations](site/Lang/ComplexAnalysis/Ch01/S06_CauchyRiemann.html):
    holomorphic ⇒ the vector field $`(u, v)`$ is differentiable with a rotation-and-scaling
    Jacobian, the Cauchy–Riemann equations,
    $`\Delta_F = \lvert f'\rvert^2`$; the converse, and Exercise 1 via the mean value theorem.
  - [§7 Angles under Holomorphic Maps](site/Lang/ComplexAnalysis/Ch01/S07_AnglesUnderHolomorphicMaps.html):
    curves and the chain rule along them, the cosine and sine of an angle from the scalar
    product (checked against polar form), Theorem 7.1 (holomorphic maps with
    $`f'(z_0) \ne 0`$ preserve angles), conjugation reverses them, and $`z \mapsto z^2`$:
    conformal but not invertible.
- **Chapter II. Power Series**
  - [Map of the chapter](site/Lang/ComplexAnalysis/Ch02/Map.html)
  - [§1 Formal Power Series](site/Lang/ComplexAnalysis/Ch02/S01_FormalPowerSeries.html):
    power series as sequences of coefficients, over any commutative ring; order,
    the inverse of a series with nonzero constant term (from the geometric series),
    congruences mod $`T^N`$, composition and its rules (Lang's reduction to
    polynomials), quotients; $`1/\cos T`$ and $`1/\sin T`$ to order 4. The laws of
    arithmetic, which Lang omits, are carried over from Mathlib.
  - [§2 Convergent Power Series](site/Lang/ComplexAnalysis/Ch02/S02_ConvergentPowerSeries.html):
    absolute convergence, the sup norm and uniform convergence (Theorems 2.1–2.3), power
    series on discs (Theorem 2.4), $`e^z`$, $`\sin z`$, $`\cos z`$ continuous everywhere;
    the radius of convergence (Theorem 2.5), the lim sup and
    $`1/r = \limsup \lvert a_n\rvert^{1/n}`$ (Theorem 2.6, Corollaries 2.7–2.8); three
    examples from Stirling's formula, the ratio test and the binomial series.
  - [§3 Relations Between Formal and Convergent Series](site/Lang/ComplexAnalysis/Ch02/S03_FormalAndConvergent.html):
    sums and products of convergent series converge to the sums and products of the
    values (Theorem 3.1, through Cauchy products); a convergent series is determined by its
    values near $`0`$ (Theorem 3.2); hence $`\exp(iz) = \cos z + i\sin z`$,
    $`e^{z+w} = e^ze^w`$, Chapter I's $`e^z`$ is the exponential series, and
    $`\sin^2 z + \cos^2 z = 1`$; inverses (Theorem 3.3) and compositions (Theorem 3.4)
    of convergent series converge, by Lang's dominating series.
  - [§4 Analytic Functions](site/Lang/ComplexAnalysis/Ch02/S04_AnalyticFunctions.html):
    analytic functions, uniqueness of the expansion, sums, products, quotients and
    composites; Theorem 4.1 (a power series is analytic on its disc of convergence), with
    the interchange of summation of an absolutely convergent double series that Lang
    assumes; the expansion of $`z^2/(z + 2)`$ at $`1`$.
  - [§5 Differentiation of Power Series](site/Lang/ComplexAnalysis/Ch02/S05_DifferentiationOfPowerSeries.html):
    the derived series has the same radius of convergence (Theorem 5.1 (i), from
    $`n^{1/n} \to 1`$), and a power series is holomorphic on its disc with the derived
    series as derivative (Theorem 5.1 (ii)); the Taylor coefficients
    $`a_n = f^{(n)}(z_0)/n!`$; the integrated series, local primitives of analytic
    functions, and a local logarithm as a primitive of $`1/z`$.
  - [§6 The Inverse and Open Mapping Theorems](site/Lang/ComplexAnalysis/Ch02/S06_InverseAndOpenMapping.html):
    the formal inverse of a series with $`a_1 \neq 0`$ and its convergence (Theorem 6.1,
    with a direct estimate in place of Lang's closed form), local analytic inverses where
    $`f'(z_0) \neq 0`$; $`f = a_0 + \psi(z - z_0)^m`$ in a local coordinate (Theorem 6.3,
    with the $`m`$-th root taken from Theorem 6.1), the open mapping theorem (Theorem 6.2),
    and injective analytic maps are analytic isomorphisms (Theorem 6.4); Examples 1–4.
  - [§7 The Local Maximum Modulus Principle](site/Lang/ComplexAnalysis/Ch02/S07_LocalMaximumModulus.html):
    a maximum of $`\lvert f\rvert`$ or of $`\operatorname{Re} f`$ makes $`f`$ locally
    constant (Theorem 7.1, Corollary 7.2), and the fundamental theorem of algebra by
    Lang's compactness argument (Theorem 7.3).
- [What Lang assumes from calculus and real analysis](site/Lang/ComplexAnalysis/Prerequisites.html):
  the facts about $`\cos`$, $`\sin`$, $`e^x`$, $`\pi`$ and polar coordinates that the book
  uses (up to Stirling's formula and Taylor series, in II §2–3), as an interface (Mathlib
  implements it today; our own calculus could replace it),
  and the facts about $`\mathbb R`$ it relies on: three forms of completeness and the
  mean value theorem.

### Serge Lang, *Algebra* (GTM 211)
- *Not started.*

### Audits of external formal proofs
- *Not started.* See the [audit checklist](docs/ROADMAP.md#phase-3-audits-of-recent-results).

## Project documents
- [Roadmap](docs/ROADMAP.md): phases, chapter-by-chapter Mathlib coverage, and audit targets.
- [Survey: Lang *Complex Analysis* Ch. I–III vs Mathlib](docs/surveys/Lang-ComplexAnalysis-Ch01-03.md): section-by-section coverage and gaps.
- [Contributor conventions](CLAUDE.md) (also read by coding agents, as `AGENTS.md`): file
  layout, proof style, the literate format, the workflow for a new section, and pitfalls.

## Building

```sh
lake exe cache get          # download prebuilt Mathlib (after every Mathlib bump)
lake build                  # check every proof
python3 scripts/weave.py    # regenerate site/ from the .lean sources (needs Node.js)
```

To see what a theorem ultimately rests on:

```lean
#print axioms Nancago.Lang.ComplexAnalysis.Ch01.triangle
-- [propext, Classical.choice, Quot.sound]: the three standard axioms. Anything else is a red flag.
```

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0` (see `lean-toolchain` and `lakefile.toml`).
