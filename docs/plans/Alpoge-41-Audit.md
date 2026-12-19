# Plan: auditing Alpöge's 41 statements (abc, Vojta, ERH and others)

*Written 2026-12-19. Background: the [survey](../surveys/Recent-Formalizations-2026.md) and
the [research tree](../course/Research-Tree.md#other-candidates-that-land-on-this-tree).
A Phase 3 target of the [roadmap](../ROADMAP.md#phase-3-audits-of-recent-results), after
the [RH audit](RH-Audit.md), whose method it reuses.*

## Why

On 2026-12-07 Levent Alpöge published 41 statements as Lean files (abc over ℚ and over
number fields, Szpiro, effective Roth, subspace and Ridout, effective Mordell, Faltings and
Shafarevich, torsion and Serre uniformity, Vojta, Bombieri–Lang, Zilber–Pink,
Bogomolov–Miyaoka–Yau, the extended Riemann hypothesis, Artin holomorphy, Dedekind's
conjecture, Skolem's problem, and others), each ending in `sorry`. On 2026-12-12 the proofs
followed, as 14 archives in which every identifier and module name is a code. On
2026-12-16 Andrew Sutherland published a readable edition with every proof checked.

Sutherland's verification settles that Lean accepts proofs of the published statements. It
explicitly leaves open the question our checklist puts first: **do the statements say what
their names claim?** With proofs this large and names this new, that question is where an
audit can still add something, and it is small enough to finish.

Two further reasons, from the research tree:

- Project 14 proves ERH, Artin holomorphy and Dedekind's conjecture, which sit on the same
  branch as the November RH proof. Whether it reuses that argument or a new one is a
  question about the mathematics, not the code, and it decides how the two would share a
  book.
- The rest lands on our transcendence branch (Roth, subspace, Skolem) and on the
  arithmetic geometry under FLT (abc, Szpiro, Mordell, Serre uniformity).

## Frozen version

| tree | repository | commit | Lean | Mathlib | size |
|---|---|---|---|---|---|
| readable edition | [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude) | `91ea0fd9` (2026-12-16) | v4.34.1 | `d13f23b7` | 15 projects, 100,481 files |
| published statements | its `statements/` (copy of `alpo.ge/statements_only.tar.gz`) | same | | | 41 files, about 390 kB |
| coded archives | its `original/`, with SHA-256 sums | same | | | 14 archives |

Check out read-only under `/home/ubuntu/alpoge41/`, as for the RH trees. Record the SHA-256
sums of the archives against the ones Alpöge published, if he published any.

## Step 0: handling untrusted code

As in the [RH plan](RH-Audit.md#step-0-handling-untrusted-code): read, do not build first.
Text-search all 15 projects for code that runs at build time (`initialize`, `#eval`,
`run_cmd`, `extern`, `implemented_by`, `unsafe`, `native_decide`, `opaque`, `axiom`,
`syntax`, `macro_rules`, `elab`). We do not rebuild to re-verify (the same decision as for
RH; builds take 14–51 minutes per project on 192 cores); we build only when a question
about the text needs Lean's elaborated view.

## Step 1: statement fidelity (the main deliverable)

For each of the 41 statements, a short entry in `docs/alpoge41/Statements.md`:

1. **The conjecture as the literature states it**, with a primary reference (Vojta's
   conjecture as in Vojta's notes, abc as Masser–Oesterlé, ERH for Dedekind zeta
   functions, and so on).
2. **What the Lean statement says**, read definition by definition down to Mathlib. Every
   definition the statement file introduces gets checked: heights, conductors, radicals,
   "effective" (is the bound a function we could compute, or an existential?), the
   quantifiers over number fields and degrees, and the ranges of ε.
3. **A verdict**: faithful; faithful but weaker or stronger than the usual form (say how);
   or not the conjecture. Also flag statements that are true for a trivial reason
   (vacuous hypotheses, a definition that collapses), which is the RH dispute's question
   asked of the statements themselves.
4. **Tests where possible**: instantiate the statement on known cases (abc triples of high
   quality, e.g. 2 + 3¹⁰·109 = 23⁵; known Mordell curves; Skolem on small recurrences) and
   check by computation that the Lean definitions give the expected numbers. A wrong
   radical or height shows up here first.

Order: the statements that sit on our tree first (`ExtendedRiemannHypothesis`,
`ArtinHolomorphy`, `DedekindConjecture`, `AbcInequalityRationals`, `EffectiveRoth`,
`SkolemProblem`, `TorsionConjecture`), then the rest.

## Step 2: project 14 against the RH proof

Sutherland notes that the common framework exists in two versions, one for projects 01–13
and one for project 14 (`l-function-zeros`). Compare project 14 with the November RH proof
by text, with the tools in `scripts/rh/`:

- Does it contain theta lifts, Siegel–Weil, discrete series, a determinant bound, or
  Landau's criterion (the RH proof's ingredients, per our
  [tech tree](../rh/Tech-Tree.md))?
- Is its final step a one-sided bound turned into zero-freeness, as in the RH proof?
- How much of its framework is shared with projects 01–13, i.e. does ERH come from the new
  Diophantine machinery or from the automorphic one?

## Step 3: the key definition

The announcement called one definition the key to everything (reported as "absolute
shtuki"). Find it through the edition's chosen names (`names/renames.tsv`) and the
explorer; record where it sits in the import graph, which of the 41 depend on it, and what
it is built from. Read it, but do not guess at its meaning beyond what the Lean says.

## Step 4: the map (only after Steps 1–3)

Draw the 1,581 framework modules that all 56 proofs use against our tree's graduate layer:
which standard theories appear (heights, Arakelov theory, abelian varieties, Galois
representations, automorphic forms), and which are new. This decides whether any of it
becomes a book, and which.

## Open questions

- Did Alpöge publish checksums for the December 12 archives? If not, the edition's
  `original/` is the only reference copy we can name.
- The 60 further theorems: audit their standalone statements too, or only the 41?
- Sutherland's names are "descriptive guesses". Where our reading disagrees with one, we
  record it, and could send corrections upstream.
- OpenAI's abc proof (Dec 12) is a separate claim; compare the two abc statements once its
  Lean is located.

## Not in scope

- Rebuilding or re-checking the proofs.
- The dispute about how the proofs were released; we record it in the survey and move on.
- Reading the machine-named proof bodies line by line.
