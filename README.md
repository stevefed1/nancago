# Nancago

*A neo-Bourbaki approach to formalizing mathematics with Lean and automated theorem proving.*

The name nods to Nancago, the fictional university (Nancy + Chicago) that the
Bourbaki group gave as its affiliation. Bourbaki's ambition was to give a single,
coherent, rigorous account of all of mathematics. Nancago's aim is the same,
but in a form a machine checks and a human can still read.

## Goals

1. **Prove things.** Every statement in this repo is checked by Lean's kernel.
2. **Explain proofs to humans.** Each file follows a classic text (starting with Serge
   Lang), quotes or paraphrases its statements, and gives a proof that mirrors the
   textbook argument. Where Mathlib already has the result, we explain how its proof
   relates to the textbook proof.
3. **Map the territory.** We align textbook developments (Lang, Bourbaki, …) with
   [Mathlib](https://github.com/leanprover-community/mathlib4) and record where
   the two agree, differ, or leave gaps.
4. **Audit new results.** We check claimed formal proofs of major results by
   confirming that the statement proved is the real one and that no extra axioms
   are used.

## Layout

```
Nancago/
  Lang/
    ComplexAnalysis/   -- Lang, *Complex Analysis* (GTM 103), chapter by chapter
      Ch01/S01_Definition.lean
    Algebra/           -- Lang, *Algebra* (GTM 211), later
  Audit/               -- analyses of external formal proofs (planned)
docs/
  ROADMAP.md           -- what we are doing, in what order
```

File naming: `Ch<NN>/S<NN>_<Title>.lean` matches Lang's chapter and section.

## Building

```sh
lake exe cache get   # download prebuilt Mathlib (do this after every Mathlib bump)
lake build
```

To check what a theorem ultimately rests on:

```lean
#print axioms Nancago.Lang.ComplexAnalysis.Ch01.triangle
-- [propext, Classical.choice, Quot.sound]  ← the three standard axioms; anything else is a red flag
```

Toolchain: Lean `v4.36.0`, Mathlib tag `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).
