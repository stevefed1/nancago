# Plan: auditing, then possibly writing the book of, the Alpöge–Claude RH proof

*Written 2026-12-11. Background and sources:
[recent formalizations survey](../surveys/Recent-Formalizations-2026.md). This is the
first concrete target of the roadmap's [Phase 3](../ROADMAP.md#phase-3-audits-of-recent-results).*

## Why

On 2026-11-20 Levent Alpöge released, with Claude, a Lean proof (about 17.4M lines, 175,187
files) of Mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`)
and of GRH for Dirichlet $L$-functions. The Lean FRO and the Mathlib Initiative certified
it the next day. Alpöge released no written proof, only Lean and a four-page note. Since
2026-11-25 the repository's main branch is a much shorter rewrite by Sernau and colleagues
at Anthropic with Claude (its size is unconfirmed; we have seen "about 76k lines" quoted
but not in a primary source).

There is a public dispute: Nielsen argues the proof is vacuous because a predicate
`anyGeometry` is defined as `fun _ _ _ => True`. Schiller's audit
([arXiv 2611.37492](https://arxiv.org/abs/2611.37492)) of the **original** archive confirms
that `anyGeometry` is reached from `riemannHypothesis` and its non-trivial alternative
`geoOf` is not, and that the axioms are only `propext`, `Classical.choice`, `Quot.sound`.
It does not establish whether the certificate is removable, and the **rewrite** has not
been checked.

The logical point is settled in principle: a trivially true hypothesis inside a
kernel-checked proof of the right statement cannot make the theorem false. What it can do
is make the code's *names* lie about what the proof does, which is the question our
machinery (dependency links, maps, goal states) exists to answer.

## Frozen versions (2026-12-12)

We study two editions of the same proof, and freeze each at one commit. The checkouts live
outside `/workspace`, read-only, in `/home/ubuntu/rh/` (on the VM's disk, like `.lake`).

| tree | repository | commit | Lean | Mathlib | size (all lines) |
|---|---|---|---|---|---|
| terse | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) `grh-compact/` | `72fead10` | v4.35.0 | `56a00585` | 794 files, 113k (76k of code) |
| readable, original | same, `grh/` | `72fead10` | v4.35.0 | `56a00585` | 803 files, 477k |
| readable, maintained | [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) `main` | `0f55afae` | v4.37.0-rc1 | `31ce06ea` | 811 files, 490k |
| dependency of the above | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | `1fb0789b` | v4.37.0-rc1 | `31ce06ea` | 53,534 files, 12.8M; the proof reaches 5,020 files, 1.25M |
| dependency (citations only) | [mathlib-initiative/literature-links](https://github.com/mathlib-initiative/literature-links) | `330833d6` | | | 6 files; not imported by the proof |

The community repository's `main` started from `grh/` at `72fead10` and is being cleaned up by
many contributors (pull requests numbered near 18,000 by 2026-12-12; batches merged every
~20 minutes). It lowered `maxHeartbeats` from 4,000,000 to Lean's default 200,000. Its branch
`alpoge` holds the earlier cleanup of the original 17M-line archive, and `original` the
archive itself.

The terse edition needs nothing beyond Mathlib. The maintained one also needs the part of Tau
Ceti it imports, which is 2.5 times its own size.

**Decision (2026-12-12): we do not rebuild to re-verify.** The certification already did that,
and re-running it ourselves would only move the question of which caches and checkers to trust.
We assume that the code, if run, does what it says, and build only when a question about the
text needs Lean's elaborated view to answer it (e.g. a definition that may reduce to `True`).
A text search of all three trees, and of the 5,020 reached Tau Ceti files, found no code that
runs at build time (`initialize`, `#eval`, `run_cmd`, `extern`, `implemented_by`, `unsafe`,
`native_decide`, `opaque`, `axiom`). The only `syntax`/`macro_rules` are three tactic
abbreviations in `New/Reduction/Data/Magnitudes.lean`, and the only `sorry`s are in
`Challenge.lean` and in comments.

## Step 0: handling untrusted code

Compiling Lean runs code: macros, elaborators, `initialize`, `#eval`, and `extern` /
`implemented_by`. So the archive is untrusted until read.

- Download it into its own empty directory outside `/workspace` (on the VM's disk, like
  `.lake`; the original took Schiller 52 hours to build, so start with the rewrite).
- Before building, grep it for `initialize`, `#eval`, `run_cmd`, `elab`, `macro`,
  `syntax`, `extern`, `implemented_by`, `native_decide`, `axiom`, `unsafe`, and
  `opaque`, and read every hit.
- Build with no network access and no credentials in the environment (no git config,
  no PAT).
- Never run its scripts; run ours against it.

## Step 1: the Phase 3 checklist on the rewrite

1. **Statement fidelity.** The final theorems' types are literally Mathlib's
   `RiemannHypothesis` (and the GRH statement against Mathlib's Dirichlet characters).
   Check the Mathlib commit they build against, and that `RiemannHypothesis` there is the
   same definition as in ours.
2. **Axioms.** `#print axioms` on each final theorem.
3. **Trust boundary.** The grep list above, plus the Lean toolchain version.
4. **Independent replay.** Re-check the exported environment with a second checker (the
   certification used `comparator`, `con-leche`, `con-ron`); at least `lean4checker`.

Expected outcome: all pass, since the certification did this. The value is that we did
it ourselves and wrote down how.

## Step 2: the vacuity question, on the rewrite

- Does `anyGeometry`, or a trivially inhabited replacement, survive in the rewrite? Search
  for definitions whose body is `True`, `fun … => True`, `Unit`, `PUnit`, or a structure
  with no fields, and for instances built from `trivial`.
- For each, run the dependency walk from `riemannHypothesis`: who constructs it, who
  consumes it, and whether any consumer pattern-matches on it (Schiller: "no recursor of
  `OAt` or `GeoCl` is reached").
- Attempt the removal: replace the predicate by its definition, delete the field, and
  rebuild. If it builds, the certificate was dead weight and we have a smaller proof. If
  it does not, the error shows exactly where the "geometry" was needed.
- Do the same for the critique's other two points, which Schiller left unexamined: the
  degenerate `geoDegenerate` witness, and lattice and height quantities equal by `rfl`.

This step is small and decisive, and it decides whether Step 3 is worth doing.

## Step 3: the map

Run `scripts/Deps.lean` (or a variant that works on a foreign package) over the rewrite,
and draw its chapter maps with the existing weaver. A map of the proof, from
`RiemannHypothesis` down, in the shape of Banks's exposition
([arXiv 2612.09198](https://arxiv.org/abs/2612.09198)):

- Theorem 1.2, a one-sided bound $\mathsf R_{q_0}(x) \le (128\,\varphi(q_0)+32)\,x^{-1/2+\varepsilon}$
  on a smoothed prime-sum remainder;
- Proposition 3.2, a Landau-type criterion turning that into a zero-free half-plane;
- the functional equation;
- Theorems A, B, C on lattices of forms (short forms, enough forms, a lower bound on
  covolume via Siegel–Weil and Rallis);
- the chain of $m \approx \sqrt x$ theta lifts that plays the role of multiplicity in
  Stepanov's function-field argument.

The weaver will need changes for this scale: goal states take 5–10 s per file, so extract
them only for the files a page shows; and the map must collapse modules into boxes.

## Step 4: the book (only if Step 2 comes out clean)

Write it Lang-style on top of the rewrite: the human outline first (Banks), then each
step with its Lean, the places where "clearly" hides work, and exercises.

- **Prerequisites from Nancago's own track.** Lang XV (Gamma and zeta: the functional
  equation) and XVI (the prime number theorem, and the explicit-formula style of
  argument behind Proposition 3.2).
- **The rest is far beyond Lang:** automorphic forms on unitary groups, theta
  correspondences, Siegel–Weil, the Rallis inner product formula, Iwasawa theory. Those
  chapters will lean on the proof's own definitions, and we should say so.

## Open questions

- ~~Where is the rewrite's repository, and at which commit do we freeze it?~~ Answered
  above, under "Frozen versions".
- ~~Is the original archive worth a 52-hour build?~~ No build for now (see the decision
  above); we cite Schiller for the original.
- Do the written accounts Banks mentions (Liu, Wang, Rubinstein's working guide) give us
  a human proof to check the map against?

## Not in scope

Alpöge's 2026-12-07 claims (abc, Vojta, effective Mordell and others) are 41 Lean
*statements*, each ending in `sorry`, with the key definition withheld. There is nothing
to audit until proofs appear. Checking that the statements say what they claim is
possible, and is a later exercise.
