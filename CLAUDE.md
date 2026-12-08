# Nancago: notes for Claude

## Safety
- The git remote uses a PAT. **Never print git config or remote URLs** (`git remote -v`,
  `git config --list`, `cat .git/config`, etc.). `git pull`/`commit`/`push` are fine.

## Build
- `lake build` builds everything; `lake env lean <file>` checks a single scratch file.
- Use `exact?`, `apply?`, `simp?` in a scratch file to find Mathlib lemma names; names
  change often, so do not trust memory.
- After bumping Mathlib in `lakefile.toml`, run `lake update` then `lake exe cache get`.

## Conventions
- Files live at `Nancago/<Source>/<Book>/Ch<NN>/S<NN>_<Title>.lean` and are imported from
  `Nancago.lean`. Namespace mirrors the path (`Nancago.Lang.ComplexAnalysis.Ch01`).
- Each file starts with a module docstring: which section of the source, how the file is
  organised, and a Lang→Mathlib notation table where relevant.
- For each result: cite Lang (page/section), name the Mathlib equivalent, and give a proof
  whose structure mirrors the textbook (`calc`, named `have` steps) with a short prose
  explanation in the docstring. Prefer readable proofs over golfed ones.
- When we restate a Mathlib result under our own name, add a `'` suffix or use `example`
  to avoid clashing with Mathlib.
- No `sorry` on `main`. Work in progress goes behind a branch or is clearly marked.
