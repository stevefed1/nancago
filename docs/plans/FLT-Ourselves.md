# Plan: proving Fermat's Last Theorem ourselves

*Written 2026-12-11. Background:
[recent formalizations survey](../surveys/Recent-Formalizations-2026.md).*

## Why

FLT has been formalized: by Claude at Anthropic (2026-09, about 13M lines in 11 days), and
Kevin Buzzard's human-led project at Imperial continues. Our goal is not another copy.
It is to learn **what building a proof at this scale looks like when a person and an LLM
do it together**, from the inside and in the open, and to produce a readable book of it.

## Blinding rules

So that the experiment means something, at first we do **not** read:

- Anthropic's FLT formalization, its write-up, or its code;
- Buzzard's review of it.

Recorded honestly: Claude's training data (to mid-2026) includes public material on
Buzzard's FLT project and its blueprint, and the standard literature. That cannot be
unlearned, so "blind" means "we do not look things up from those sources", not "Claude
has never seen them". **Allowed** (decided 2026-12-12): the public blueprint of Buzzard's
Imperial FLT project, and the published literature. Only his review of Anthropic's proof
stays off limits. We record each time we break blinding, and why.

## The proof we follow

Wiles's proof, completed with Taylor–Wiles (1995), in its textbook shape:

1. **Reductions.** It suffices to treat $n = 4$ and odd primes $p \ge 5$. Mathlib already
   has `FermatLastTheorem`, `FermatLastTheoremFor`, `fermatLastTheoremFour` and
   `fermatLastTheoremThree` (`Mathlib/NumberTheory/FLT/`).
2. **The Frey curve.** From $a^p + b^p = c^p$, the curve $y^2 = x(x - a^p)(x + b^p)$ is
   semistable, with a very small conductor.
3. **Its Galois representation.** The mod $p$ representation $\bar\rho$ on the
   $p$-torsion points is irreducible (Mazur) and unramified away from 2 and $p$, and
   finite at $p$.
4. **Level lowering (Ribet).** If $\bar\rho$ is modular, it comes from a weight 2 newform
   of level 2. There are none: $S_2(\Gamma_0(2)) = 0$. Contradiction.
5. **Modularity (Wiles, Taylor–Wiles).** Semistable elliptic curves over $\mathbb Q$ are
   modular. The heart is an $R = \mathbb T$ theorem: a universal deformation ring equals a
   Hecke algebra. It is proved by patching, starting from residual modularity (via
   Langlands–Tunnell at $p = 3$ and the 3–5 switch).

Each line hides books. A rough list of what must exist in Lean: elliptic curves and
their torsion; Galois representations and their ramification; modular forms and Hecke
operators for $\Gamma_0(N)$; modular curves and their Jacobians (Ribet); deformation
theory of Galois representations; commutative algebra (complete intersections);
Langlands–Tunnell, the deepest outside input, which may enter as a clearly labelled
hypothesis at first.

## How we work

- **Phase 0, the map before the proof.** Write the whole proof as statements:
  definitions plus theorems ending in `sorry`, in a separate branch, never on `main`
  (CLAUDE.md: no `sorry` on `main`). Draw the chapter map of it with the weaver. This is
  the "blueprint", built by us.
- **Phase 1, Mathlib survey.** For each node: does Mathlib have it (verify each name with
  `#check`), partly have it, or not at all? Do this before proving anything, as for Lang.
- **Phase 2, prove from the leaves up,** merging only sorry-free pieces into `main` as
  book chapters, each in the literate format with "clearly" steps and exercises.
- The *statement* of FLT stays Mathlib's `FermatLastTheorem`, so our final theorem is
  checked against the same statement as everyone else's.

## What we measure (the actual experiment)

Keep a log, `docs/plans/FLT-Log.md`, one entry per session:

- what we attempted, and whether it worked;
- lines of Lean, sorries remaining, and build time;
- where the LLM was fast, where it was wrong, and how we caught it (failed builds,
  false lemma statements, statements that were true but vacuous);
- every place the human (you) supplied the idea, and every place Claude did;
- every blinding break.

After the first milestone, compare with Anthropic's write-up and Buzzard's review: what
they did that we didn't, and why.

## First milestone

Steps 1–2 and the statement of the whole of Step 3: FLT for $p \ge 5$ reduced, in Lean,
to "the Frey curve's mod $p$ representation is not modular of level 2", with the Frey
curve constructed and its semistability proved. Small enough to finish, and it forces
the elliptic curve and Galois representation infrastructure to be in place.

## Relation to Lang

Lang's *Complex Analysis* (modular forms via elliptic functions, Chapters XIV–XV) and
his *Algebra* (Phase 2 of the roadmap: Galois theory, commutative algebra) are the
natural prerequisites. Nancago's chapters should be cited from the FLT book wherever
they exist.
