# Roadmap

## Phase 0: Foundations (now)

- [x] Lake project depending on Mathlib; first chapter file builds.
- [x] Literate format: `.lean` sources woven to `book/*.md` by `scripts/weave.py`.
- [x] **Lean primer** ([`book/Primer.md`](../book/Primer.md)): how types, `Prop`,
      typeclasses, coercions, and filters encode ordinary mathematics, written for a
      Haskell programmer.
- [ ] **Mathlib map**: a guided tour of Mathlib's directory structure aligned with
      Bourbaki's *Éléments* and Lang's tables of contents.

## Phase 1: Lang, *Complex Analysis* (GTM 103, 4th ed.)

For each chapter: survey what Mathlib has, fill in gaps, and write the
Lang-to-Mathlib bridge file with human-readable proofs.

| Ch. | Title (Lang)                                   | Mathlib coverage (initial guess, to be verified)                                  |
|-----|------------------------------------------------|-----------------------------------------------------------------------------|
| I   | Complex Numbers and Functions                  | Strong: `Analysis/Complex/Basic`, `Norm`, `Exponential`, `Arg`                |
| II  | Power Series                                   | Strong: `Analysis/Analytic/*`, `FormalMultilinearSeries`                     |
| III | Cauchy's Theorem, First Part                   | Good: `CauchyIntegral` (rectangles/annuli), `HasPrimitives`, `Liouville`       |
| IV  | Winding Numbers and Cauchy's Theorem           | **Weak**: general homology version of Cauchy is a likely gap                  |
| V   | Applications of Cauchy's Integral Formula      | Partial: `RemovableSingularity`, `LocallyUniformLimit`, Laurent series?        |
| VI  | Calculus of Residues                           | **Weak**: residue theorem in general form, argument principle, Rouché       |
| VII | Conformal Mappings                             | Partial: `Schwarz`, `UpperHalfPlane`, `Conformal`                             |
| VIII| Harmonic Functions                             | Partial: `Harmonic/*`, `Poisson`                                              |
| IX  | Schwarz Reflection                             | ?                                                                           |
| X   | The Riemann Mapping Theorem                    | Present: `RiemannMapping`                                                     |
| XI  | Analytic Continuation Along Curves             | ?                                                                           |
| XII | Applications of Max Modulus & Jensen's Formula | Good: `AbsMax`, `JensenFormula`, `PhragmenLindelof`, `BorelCaratheodory`      |
| XIII| Entire and Meromorphic Functions               | Partial: Weierstrass products?, `ValueDistribution` (Nevanlinna)              |
| XIV | Elliptic Functions                             | ? (`NumberTheory/ModularForms`, Weierstrass ℘)                                 |
| XV  | The Gamma and Zeta Functions                   | Good: `SpecialFunctions/Gamma`, `LSeries/RiemannZeta`                         |
| XVI | The Prime Number Theorem                       | Partial in Mathlib; full PNT in the external *PrimeNumberTheoremAnd* project  |

Gaps in Chapters IV and VI are where we are most likely to write new proofs and
contribute back to Mathlib.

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
resolutions of famous conjectures.

## Phase 4: Everything else

Grow outward along Bourbaki's architecture (sets, algebra, topology, functions of a real
variable, topological vector spaces, integration, Lie theory, commutative algebra,
spectral theory), looking for unifying patterns along the way.
