# Nancago: notes for agents

Instructions for anyone, human or coding agent, working on this repository. Claude Code
reads this file as `CLAUDE.md`; other agents find it as `AGENTS.md`, a link to it. Keep
them one file.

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
  `Nancago/**/*.lean` to `site/**/*.html`, and `README.md` to `site/index.html`.
  **Re-run it and commit `site/` with every change**; `python3 scripts/weave.py --check`
  fails if `site/` is stale. Preview with `python3 -m http.server` and a browser (or
  headless Chromium's `--screenshot`).
- `/-! … -/` comments become prose (Markdown); `/-- … -/` docstrings become prose just
  above their declaration; everything else becomes a Lean code block. Plain `--` and
  `/- -/` comments stay inside the code.
- Write math as `$…$` and `$$…$$` (doc-gen4's syntax), in `.lean` sources and in the
  README alike. KaTeX typesets it in the browser; at build time `scripts/render.mjs`
  checks that every formula parses, and converts the Markdown (markdown-it). Keep each
  inline formula on one line. Inside tables, write $|z|$ as `\lvert z\rvert`, because a
  bare `|` breaks the table.
- **The site loads nothing from other servers.** KaTeX, markdown-it and Graphviz
  (`@viz-js/viz`, WebAssembly, used only at build time to lay out the chapter maps) come
  from npm, pinned to exact versions with integrity hashes in `scripts/package-lock.json`
  (`node_modules` is git-ignored; the weaver runs `npm ci --ignore-scripts` when it is
  missing). The weaver copies KaTeX's script, stylesheet, fonts and license into
  `site/assets/katex/`. Our own stylesheet and script are `scripts/assets/`. Each page has
  a Content-Security-Policy allowing only its own files; keep inline scripts out (data
  goes in `<script type="application/json">`, which is not executed).
- In code, every name links to its definition (book anchor, or the pinned source line in
  Lean/Mathlib) and shows its signature on hover. The data comes from
  `scripts/GoalStates.lean`, which also outputs `refs`. Each page stores each distinct
  hover text once, in a table at the end, and elements refer to it as `data-h="n"`.
- Under each declaration the weaver adds dependency links (About, Built from, Unfolds,
  Uses, Uses from Mathlib, and their reverses, with long reverse lists folded into
  `<details>`). These come from `lake env lean scripts/Deps.lean` (cached in
  `.lake/nancago/deps.json`; it runs `lake build` first), plus definitions that vanish
  from a goal across `change`/`show`/`dsimp`, and Mathlib facts named in the proof
  source. Links go to the anchor of the code block holding the declaration, so give each
  important declaration its own docstring (and block).
- The weaver also inserts **goal states** under tactic lines (readers can hide them). It
  gets them by running
  `lake env lean --run scripts/GoalStates.lean <file>` (about 5–10 s per file) and caches
  them in `.lake/nancago/goals/`, keyed on the file, the extractor and `lake-manifest.json`.
  Never hand-write `-- ⊢ …` comments; let the weaver produce them. The display rules are
  in `annotations()` in `weave.py`.
- When a theorem does not need every section variable, write `omit [h] in` before its
  docstring (Lean's order); the weaver moves that line down into the theorem's code.
- Proofs meant for reading should make dependencies visible where it helps, e.g.
  `linarith only [h₁, h₂]`. To demonstrate that something *fails*, use
  `fail_if_success tac`, which Lean checks.
- Links between chapters point at the woven `.html` pages, relative to the page.
- The sidebar lists every page, and under the current one its `##`/`###` headings
  (not declarations); `nancago.js` highlights the heading being read and keeps it in view
  in the sidebar. Hidden under 800px wide, where the page's own Contents list serves.
- Copy buttons (per code block, and "Copy page as Markdown") are added by
  `scripts/assets/nancago.js`. The page copy joins the source's prose, which the weaver
  stores in `<script type="application/json" id="plain">`, with each code block's text
  as shown (`null` entries), so code is not stored twice.
- Lemmas Lang uses without comment, which Lean needs before their first use, go in a
  section headed `## Appendix: …` near the top of the file. The weaver moves each such
  section (up to the next `##` heading) to the end of the page, so the page opens like
  Lang's section.
- In code and dependency links, colours tell the source apart: the book's own names in
  blue, Mathlib's in orange (class `x`), Lean core's in teal (class `c`). Dependency links
  to another page carry a small section label (`§4`, `II §4`, `Prerequisites`).
- **Chapter maps.** For every `Ch<NN>` directory the weaver writes `Map.html` (no source
  file): a box for each definition and each **named result**, one band per page, and an
  arrow wherever one calls another directly (`uses`, `unfolds`, `builtFrom`; not
  `about`). A named result is a fact whose docstring opens with its name in bold:
  `**Theorem 4.1.**`, `**Chain rule.**`, `**Theorem 1.2, first part:**` (the bold text,
  plus a short `, qualifier` before a colon, becomes the label; "Theorem N.M" labels are
  shaded). So **give every result Lang numbers or names a bold lead**, and leave helper
  lemmas without one: they are folded into the results that call them. Interfaces
  (classes with fields, like `LangComplex` and `Calculus`), instances and notations are
  left out.
  Graphviz lays out each band separately (`scripts/graph.mjs`); the weaver stacks them
  and draws the calls between bands itself, since Graphviz would route those around the
  bands and make the map very wide. "Shortcuts" (calls that a longer chain also makes)
  can be hidden by the reader.
- When adding a chapter, import it in `Nancago.lean` and link it (and its map) from the
  README's "The book".

## Source texts
- `private/` (git-ignored) holds the user's PDFs of the books. **Never commit or quote
  them at length.** Read them with the scratch venv (`pypdf` for text, `pymupdf` to render
  pages to PNG, which shows formulas that text extraction drops). Lang's *Complex
  Analysis*: printed page n = PDF page n + 13.
- Follow the text section by section: Lang's order, his numbering, his proofs. Cite pages.

## Workflow for a new section
1. Read the section in the PDF: extract the text, and render the pages to PNG and look at
   them, since text extraction drops formulas. Note every numbered result, definition,
   example and exercise, and the page numbers.
2. Plan the file before writing it: the definitions (as Lang gives them), the results in
   his order, what he uses without saying (these go in an `## Appendix: …` section), and
   which earlier results each proof needs. Check Mathlib's names for the "Mathlib's view"
   asides with `exact?`/`#check` in a scratch file.
3. Write the file. Check it alone with `lake env lean <file>` while working (fast), then
   `lake build`, which must finish **without warnings** (linters included).
4. Run the audit, `lake env lean scripts/CitedTheorems.lean`, after adding a
   `#cited_theorems` line for any new namespace.
5. Weave (`python3 scripts/weave.py`) and look at the page in headless Chromium: math
   typesets, goal states make sense, dependency links and the chapter map look right.
6. Update the README entry for the chapter, then commit the sources and `site/` together,
   and push with the output filtered (see Safety).

## Pitfalls (learned the hard way)
- **Our `C` is only a commutative ring with Lang's axioms**, not a field and not
  `NoZeroDivisors`, so Mathlib lemmas such as `mul_ne_zero` and `pow_ne_zero` do not
  apply. Use ours: `mul_ne_zero'`, `pow_ne_zero'` (§5). Simplify $i^2$ with
  `linear_combination e * i_mul_i (C := C)`.
- **Stuck instances:** when Lean cannot infer the model, name it: `foo (C := C)`.
- **Dot notation follows definitions.** `HasDeriv` unfolds to `HasLimit`, so `hf.mul`
  with `hf : HasDeriv …` resolves to `HasDeriv.mul` when it exists, else to
  `HasLimit.mul`; call `HasLimit.mul hf …` explicitly when you mean the limit rule. Inside
  `HasDeriv.*` theorems, a bare `inv` would resolve to a theorem `HasDeriv.inv` rather
  than our `inv`, which is why the quotient rules are named `.recip`.
- **Linters:** a `show` that changes the goal must be `change`; lines are at most 100
  characters. A `ring` that succeeds only through its `ring_nf` fallback prints a "Try
  this" message with no location: restructure the step rather than leave it.
- **Deprecated in this Mathlib:** `push_neg` (write `push Not`), `if_pos`/`if_neg` (write
  `simp only [h, ↓reduceIte]`), `Set.mem_setOf_eq` (write `Set.mem_ofPred_eq`).
- **An appendix comes first in the Lean file**, before its first use; the weaver moves
  it to the end of the page. Do not put it at the end of the source.
- **Only the listed prerequisites exist.** `Calculus` and `Reals` in `Prerequisites.lean`
  provide exactly the facts listed there (no `cos (-x) = cos x`, for instance). Derive what
  else you need from them, or add a field with a note saying where Lang uses it.
- `(fun h => …) h` may need `dsimp only` before `rw` can see through it.
- `open scoped Nat` (for `n !`) also makes `φ` notation (Euler's totient): don't name
  variables `φ`. Dot notation `h.foo` looks in the namespace of `h`'s type, so a lemma
  about Chapter I's `SeqLim` declared in `Ch02` must be called by its full name.

## Design decisions (each explained where it is made)
- Axiomatic definitions are interfaces plus a model (`LangComplex`, §1; `Calculus`,
  Prerequisites); see Conventions.
- Functions are total (`C → C`), and limits are taken over a set: `HasLimit f S α w`
  (§4). Lang's "$f$ defined on an open set $U$" becomes a hypothesis where it matters.
- The derivative is a relation, `HasDeriv f z a`, not a function $f'$; it is unique
  (`HasDeriv.unique`), and $h$ ranges over all $h \neq 0$ (§5, "Conventions").
- Curves are defined on all of $\mathbb R$, not on $[a, b]$: only values near $t_0$
  matter (§7).
- $1/w$ is `inv w`, since we never declared $\mathbb C$ a field (§1, §5).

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
