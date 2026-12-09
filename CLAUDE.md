# Nancago: notes for Claude

## Safety
- The git remote uses a PAT, and the token appears in **both keys and values** of the git
  config (e.g. a `url.<token-bearing-url>.insteadof` key). **Never print any part of the
  git config**: not `git remote -v`, not `git config --list`, not `--name-only`, not
  `.git/config`. `git pull`/`commit`/`push` are fine, but pipe their output through
  `sed -E 's#//[^@/ ]*@#//***@#g'`.
- The remote repository uses SHA-256 object format.

## Build
- `/workspace` is a bind mount from the host (macOS), where Lean's mmap-heavy loading of
  `.olean` files is ~10× slower (`import Mathlib`: 22 s vs 2 s). So `/workspace/.lake` is
  a separate Docker volume on the VM's own disk. Keep it that way; if it is ever empty or
  missing, run `lake exe cache get && lake build`.
- `lake build` builds everything; `lake env lean <file>` checks a single scratch file.
- Use `exact?`, `apply?`, `simp?` in a scratch file to find Mathlib lemma names.
  This Mathlib deprecates `push_neg`; write `push Not at h`. Names
  change often, so never trust memory: verify every name you write in prose too.
- After bumping Mathlib in `lakefile.toml`, run `lake update` then `lake exe cache get`.

## Literate format
- `.lean` files are the single source of truth. `python3 scripts/weave.py` renders
  `Nancago/**/*.lean` to `book/**/*.md`. **Re-run it and commit `book/` with every change**;
  `python3 scripts/weave.py --check` fails if `book/` is stale.
- `/-! … -/` comments become prose; `/-- … -/` docstrings become prose just above their
  declaration; everything else becomes a ```lean block. Plain `--` and `/- -/` comments stay
  inside the code.
- In `.lean` sources, write math as plain `$…$` and `$$…$$` (doc-gen4's syntax). The weaver
  rewrites inline `$x$` to GitHub's ``$`x`$``, because GitHub's plain `$…$` fails next to
  other characters (`"$A$"`, `($B$)`). In **hand-written** `.md` files, write ``$`x`$``
  directly. Display `$$…$$` becomes a ```` ```math ```` block (otherwise a wrapped line
  starting with `+ ` turns into a bullet point). Keep each inline math expression on one line (the weaver won't convert one
  that wraps). Inside tables, write $|z|$ as `\lvert z\rvert`, because a bare `|` breaks the table.
- Code blocks are woven as `<pre>` HTML, not ```` ```lean ```` fences, because GitHub
  allows no links inside fences. Every name links to its definition (book anchor, or the
  pinned source line in Lean/Mathlib) with its signature as `title` hover text. The data
  comes from `scripts/GoalStates.lean`, which also outputs `refs`. Check how GitHub
  sanitizes HTML with its API: `curl -s https://api.github.com/markdown -X POST --data
  '{"text": "…", "mode": "gfm"}'` (no auth needed). GitHub keeps `<a href title>`,
  `<span title>`, `<b>` and `<i>` in `<pre>`, and drops `<abbr>`, `class` and `style`.
- Under each declaration the weaver adds dependency links (About, Built from, Unfolds,
  Uses, Uses from Mathlib, and their reverses, with long reverse lists folded into
  `<details>`). These come from `lake env lean scripts/Deps.lean` (cached in
  `.lake/nancago/deps.json`; it runs `lake build` first), plus definitions that vanish
  from a goal across `change`/`show`/`dsimp`, and Mathlib facts named in the proof
  source. Links go to the anchor of the code block holding the declaration, so give each
  important declaration its own docstring (and block).
- The weaver also inserts **goal states** under tactic lines. It gets them by running
  `lake env lean --run scripts/GoalStates.lean <file>` (about 5–10 s per file) and caches
  them in `.lake/nancago/goals/`, keyed on the file, the extractor and `lake-manifest.json`.
  Never hand-write `-- ⊢ …` comments; let the weaver produce them. The display rules are
  in `annotations()` in `weave.py`.
- When a theorem does not need every section variable, write `omit [h] in` before its
  docstring (Lean's order); the weaver moves that line down into the theorem's code.
- Proofs meant for reading should make dependencies visible where it helps, e.g.
  `linarith only [h₁, h₂]`. To demonstrate that something *fails*, use
  `fail_if_success tac`, which Lean checks.
- Links between chapters point at the woven `.md` files, relative to `book/`.
- When adding a chapter, import it in `Nancago.lean` and link it from the README's "The book".

## Source texts
- `private/` (git-ignored) holds the user's PDFs of the books. **Never commit or quote
  them at length.** Read them with the scratch venv (`pypdf` for text, `pymupdf` to render
  pages to PNG, which shows formulas that text extraction drops). Lang's *Complex
  Analysis*: printed page n = PDF page n + 13.
- Follow the text section by section: Lang's order, his numbering, his proofs. Cite pages.

## Conventions
- Files: `Nancago/<Source>/<Book>/Ch<NN>/S<NN>_<Title>.lean`. Namespace mirrors the path
  (`Nancago.Lang.ComplexAnalysis.Ch01`).
- Files use Lean's module system: `module`, then `public import …`, the module docstring,
  `@[expose] public section` (everything public, definition bodies unfoldable by later
  chapters, as `change` needs), and a final `end`. Importers then skip proof bodies,
  which roughly halves memory. `scripts/` files stay non-module so the audit can see
  proofs.
- Each file opens with a module docstring: which section of the source, and a
  Lang→Mathlib notation table where relevant.
- For each result: cite Lang (chapter/section; page only if verified), name the Mathlib
  equivalent, and give a proof whose structure mirrors the textbook (`calc`, named `have`
  steps) with a short prose explanation. Prefer readable proofs over golfed ones.
- When restating a Mathlib result under our own name, add a `'` suffix or use `example`.
- **Axiomatic definitions become interfaces.** When an author defines an object by
  axioms (e.g. Lang's ℂ in I §1), make it a `class`, prove the section's results for an
  arbitrary instance (so only the axioms are usable), then prove Mathlib's object is an
  instance ("model") and add bridge lemmas to Mathlib's notions.
- **Ground rules for textbook proofs.** When the author says a result follows "from the
  definitions", the main proof must use only: the definitions (unfolded with `change`,
  following the `obtain ⟨a, b⟩ := z` / `change` / `congr 1` / `ring` recipe), facts about ℝ,
  and earlier results of ours. `simp` on ℂ goals usually cites Mathlib's general lemmas
  (e.g. `map_add`), so avoid it there. Mathlib's formulation goes in a separate
  **Mathlib's view** aside as an `example`. Check with
  `lake env lean scripts/CitedTheorems.lean` (it looks inside Lean's auxiliary proofs too,
  and also forbids Mathlib's topology/filter theorems: completeness of ℝ enters only via
  `Reals.*` in `Prerequisites.lean`), adding a `#cited_theorems … except …` line for
  each new chapter namespace (with a comment justifying each exemption).
- Exercises the author leaves to the reader ("Proof?") get a hint plus a solution
  wrapped in `<details>` (a `/-! <details><summary>Solution</summary> -/` comment before
  the code, `/-! </details> -/` after).
- Do not commit long verbatim passages of copyrighted textbooks; paraphrase, and quote
  only theorem statements.
- No `sorry` on `main`.
