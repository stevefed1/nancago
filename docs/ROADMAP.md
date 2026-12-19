# Roadmap

## Phase 0: Foundations (now)

- [x] Lake project depending on Mathlib; first chapter file builds.
- [x] Literate format: `.lean` sources woven to web pages under `site/` by `scripts/weave.py`.
- [x] Goal states extracted from Lean and printed under each tactic line in the book.
- [x] FAQ ([`site/FAQ.html`](../site/FAQ.html)), grown from reader questions.
- [x] **Lean primer** ([`site/Primer.html`](../site/Primer.html)): how types, `Prop`,
      typeclasses, coercions, and filters encode ordinary mathematics, written for a
      Haskell programmer.
- [ ] **Mathlib map**: a guided tour of Mathlib's directory structure aligned with
      Bourbaki's *Éléments* and Lang's tables of contents.

## Phase 1: Lang, *Complex Analysis* (GTM 103, 4th ed.)

For each chapter: survey what Mathlib has, fill in gaps, and write the
Lang-to-Mathlib bridge file with human-readable proofs.

Chapters I–III have been surveyed against Mathlib, with every name checked:
[survey](surveys/Lang-ComplexAnalysis-Ch01-03.md). Rows marked "guess" are not yet surveyed.

| Ch. | Title (Lang) | Mathlib coverage |
|-----|---|---|
| I   | Complex Numbers and Functions | **Surveyed.** Full, except classical Cauchy–Riemann and oriented angles (formulated differently). |
| II  | Power Series | **Surveyed.** Mostly full. Formal and convergent series are not linked; local normal form $`h^m`$ missing. |
| III | Cauchy's Theorem, First Part | **Surveyed.** Local theory full (Goursat, disc primitives, Cauchy formula, Liouville). General path integrals, the continuous-homotopy Cauchy theorem, and global primitives are **missing**. |
| IV  | Winding Numbers and Cauchy's Theorem | Guess: **missing** (no winding number in Mathlib). |
| V   | Applications of Cauchy's Integral Formula | Guess: partial (`RemovableSingularity`, `LocallyUniformLimit`). |
| VI  | Calculus of Residues | Guess: **weak** (residue theorem, argument principle, Rouché). |
| VII | Conformal Mappings | Guess: partial (`Schwarz`, `UpperHalfPlane`, `Conformal`). |
| VIII| Harmonic Functions | Guess: partial (`Harmonic/*`, `Poisson`). |
| IX  | Schwarz Reflection | ? |
| X   | The Riemann Mapping Theorem | Guess: in progress upstream (`RiemannMapping`, lemmas private). |
| XI  | Analytic Continuation Along Curves | ? |
| XII | Applications of Max Modulus & Jensen's Formula | Guess: good (`AbsMax`, `JensenFormula`, `PhragmenLindelof`, `BorelCaratheodory`). |
| XIII| Entire and Meromorphic Functions | Guess: partial (`ValueDistribution`). |
| XIV | Elliptic Functions | ? (`NumberTheory/ModularForms`) |
| XV  | The Gamma and Zeta Functions | Guess: good (`SpecialFunctions/Gamma`, `LSeries/RiemannZeta`). |
| XVI | The Prime Number Theorem | Guess: partial; full PNT in the external *PrimeNumberTheoremAnd* project. |

**The Ch. III gaps are the critical path.** Ch. IV (winding numbers, global Cauchy) and
Ch. VI (residues) depend on general path integrals: the fundamental theorem of calculus
along paths, ML-estimates, the continuous-homotopy Cauchy theorem, and global primitives
on simply connected domains. Building these is real new mathematics for Lean, and the most
likely thing we can contribute back to Mathlib.

## Phase 2: Lang, *Algebra* (GTM 211)

Groups, rings, modules, polynomials, Galois theory, linear and multilinear algebra,
representations, homological algebra. Mathlib's coverage here is very broad, so this
phase is mostly about alignment and exposition, plus filling specific gaps.

## Phase 3: Audits of recent results

Standard checklist for any claimed formal proof:

1. **Statement fidelity.** Is the final theorem's type the real conjecture? For RH,
   Mathlib already defines `RiemannHypothesis` (`NumberTheory/LSeries/RiemannZeta.lean`),
   so the claim must be `theorem : RiemannHypothesis`. For problems Mathlib does not state
   (e.g. Navier–Stokes regularity), the definitions themselves are the main thing to audit.
2. **Axioms.** `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
   No `sorryAx`, no project-specific `axiom` declarations.
3. **Trust boundary.** Check the Lean/Mathlib versions, any `implemented_by`/`extern`/`native_decide`
   use (which trusts compiled code), and custom elaborators or `macro`s that could hide content.
4. **Exposition.** Produce a human-readable outline of the proof's architecture.

Candidate targets: Fermat's Last Theorem (Wiles–Taylor; the ongoing Lean FLT project led
by Kevin Buzzard), the Prime Number Theorem projects, and any recent claimed
resolutions of famous conjectures. What has appeared in 2026:
[survey](surveys/Recent-Formalizations-2026.md).

Plans (2026-12), in the suggested order:

1. [Audit the Alpöge–Claude RH proof](plans/RH-Audit.md), starting with whether its
   `True` predicate can be removed. Small and decisive; it decides whether a book follows.
2. [The book of sphere packing in dimension 8](plans/SpherePacking-8.md): a short human
   proof and a finished Lean proof both exist; modular forms and Fourier analysis.
3. [Fermat's Last Theorem, ourselves](plans/FLT-Ourselves.md): a long-running experiment
   in building a proof at this scale with an LLM, blinded from the existing formal proof.
4. [Audit Alpöge's 41 statements](plans/Alpoge-41-Audit.md) (abc, Vojta, ERH and others):
   statement fidelity first, through Sutherland's readable edition of the coded proofs.

## Phase 4: Everything else

Grow outward along Bourbaki's architecture (sets, algebra, topology, functions of a real
variable, topological vector spaces, integration, Lie theory, commutative algebra,
spectral theory), looking for unifying patterns along the way.
