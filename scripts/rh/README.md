# Text-only analysis of the RH proofs

Scripts for [the RH plan](../../docs/plans/RH-Audit.md). They read the frozen checkouts in
`/home/ubuntu/rh/` (see the plan's "Frozen versions") as text and never build or run them.
Trees are named `terse` (`grh-compact/`), `readable` (`grh/`), `community` and `tauceti`
(`leantext.TREES`), or given by path. Output goes to `/home/ubuntu/rh/out/`.

| script | what it does |
|---|---|
| `leantext.py` | shared: comments, imports, declarations, identifiers, as Lean's parser roughly sees them |
| `stats.py` | file sizes, longest import chain, heartbeat overrides, tactic frequencies |
| `folders.py` | folders with their sizes and the folders they import from |
| `tauceti_closure.py` | the Tau Ceti files a tree reaches through imports |
| `decls.py` | every declaration with docstring, signature and references to the tree's other declarations |
| `foldermap.py` | the folder map: top folders of `New` and `Lib`, arrows weighted by references (SVG) |
| `exclusive.py` | for each `Lib` folder, the share of it that only one part of `New` reaches |
| `match.py` | pairs the declarations of two editions, from hand-chosen landmarks outward |

Everything here approximates Lean. In particular a reference graph read from text misses
whatever Lean finds by itself: instances, `simp`/`grind`/`aesop` lemmas, structure fields.
So "not reached from `riemannHypothesis`" does not mean unused. Where a question needs the
exact answer, build that part and ask Lean.
