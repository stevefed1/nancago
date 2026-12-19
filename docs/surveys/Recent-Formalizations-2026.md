# Survey: recent formal mathematics in Lean (2026)

*First pass, compiled 2026-12-11 from web searches. This is a scouting list, not an audit.
Most sources are preprints, project pages and press coverage; nothing below has been
checked by us. The **Source** column says how strong the evidence is:*

- **primary**: the project's own repository, paper, or an official statement;
- **secondary**: press or blog coverage only;
- **claim**: the result is asserted, but what the Lean files prove is unclear or disputed.

*Known gaps: the list is not exhaustive (the user has heard of 30+ results in the last
month alone). See "How to complete this list" at the end.*

## Three kinds of entry

1. **New results**: the theorem was open, and the proof (often AI-generated) arrived with
   a Lean proof. Here Lean is the referee, and the main questions are whether the Lean
   statement is the real conjecture, and what the proof's idea is.
2. **Formalizations of known proofs**: a celebrated theorem, already accepted, now
   machine-checked. These are the natural candidates for "writing the book", because the
   human proof exists to compare against.
3. **Infrastructure**: libraries, datasets and platforms that change what is easy.

## 1. New results with Lean proofs

| Date (2026) | Result | Area | Who | Lean status | Source |
|---|---|---|---|---|---|
| Nov 20 | **Riemann Hypothesis**, and GRH for Dirichlet L-functions | analytic number theory | Levent Alpöge, with Claude | ~17.4M lines, depends only on Mathlib; proves Mathlib's `RiemannHypothesis`. Certified by a joint Lean FRO / Mathlib Initiative statement (Nov 21): kernel plus independent checkers (`con-leche`, `con-ron`, others), statement compared with `comparator`. A rewrite by Sernau et al. (Anthropic, Nov 25) is the repository's main branch since then (the ~76k-line size is unconfirmed). Exposition: Banks, [arXiv 2612.09198](https://arxiv.org/abs/2612.09198). Audit of the `True` predicate (`anyGeometry`) on the original archive: Schiller, [arXiv 2611.37492](https://arxiv.org/abs/2611.37492), which finds it reached from `riemannHypothesis` but does not establish whether it is removable; the rewrite has not been checked for it. Disputed: Nielsen argues that a "geometry" predicate defined as `True` makes the proof vacuous; independent audits agree that the predicate is `True` but dispute that this matters. | primary ([blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)) |
| 2026 (date unverified) | VP ≠ VNP (Valiant's conjecture) | algebraic complexity | Anthropic (Claude) | Lean formalization claimed; not yet human-verified | secondary |
| 2026 (date unverified) | More than 2/3 of the nontrivial zeros of ζ lie on the critical line | analytic number theory | Claude | sorry-free development reported, unchecked | secondary |
| Dec 7, 12 | abc over ℚ and number fields, Szpiro, effective Roth, subspace and Ridout, effective Mordell, Faltings and Shafarevich, torsion and Serre uniformity, Vojta, Bombieri–Lang, Zilber–Pink, Bogomolov–Miyaoka–Yau, ERH, Artin holomorphy, Dedekind, Skolem; 41 statements in all | Diophantine geometry, L-functions | Alpöge and an anonymous colleague, with Claude | Statements published Dec 7 (41 Lean files ending in `sorry`); proofs released Dec 12 as 14 archives in which every identifier and module name is a code (`w911996`, `P.M00010`), 100,481 files in 15 Lake projects (Lean v4.34.1). Sutherland (MIT) published a **readable edition** (commit `91ea0fd9`, Dec 16): 2,193 names chosen by reading, 282,317 codes renamed by a dictionary (reversible byte for byte), 12 proof edits, an explorer; all 448 checks of the 59 target theorems pass (con-leche, con-ron, nanoda, Lean kernels, `comparator`, lean4lean), and the source proves 60 further theorems. Whether the statements say what is intended is "not settled". The obfuscation was publicly criticised (Glazer, Litt). | primary ([readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude), [explorer](https://math.mit.edu/~drew/alpoge-anon-claude/explorer/), [statement guide](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)) |
| Dec 12 | abc conjecture (and, reportedly, Vojta, Zilber–Pink, ERH) | Diophantine geometry | OpenAI | Lean code released, reported more readable; no mathematician had vouched for it by Dec 14 | secondary ([report](https://www.matweb.cz/en/abc-conjecture-proved-by-ai-two-claims-in-one-week/)) |
| Oct 16–26 | **Refutation of the Exponential Time Hypothesis**: k-CNF model counting in subexponential time, polynomial space | complexity | OpenAI | Lean formalization (Oct 17); reportedly a slightly weaker bound than the paper; being checked with Impagliazzo, Paturi, Williams; follow-ups by Anthropic, O'Donnell, Kintali | primary ([blog](https://blog.computationalcomplexity.org/2026/10/the-exponential-time-refutation.html)) |
| Aug 1–3 | Ten problems by OpenAI's internal model "Astra": non-sofic groups; disproof of Connes's rigidity conjecture; Ehrhart's volume conjecture; Erdős #146 and #180; compactness and degeneracy conjectures in extremal graph theory; and others | various | OpenAI | Lean 4 certificates with zero `sorry` (repo `openai/ten-proofs`); not externally verified; one commenter reports that one file proves a weaker bound than claimed | primary ([OpenAI](https://openai.com/index/ten-advances-in-mathematics/)) |
| May | Disproof of Erdős's unit distance conjecture (#90) | combinatorial geometry | OpenAI model; Lean by Logical Intelligence | open-source Lean 4 proof; a simplified version is by nine mathematicians including Alon and Gowers | secondary |
| May | **AlphaProof Nexus**: 9 of 353 open Erdős problems, 44 of 492 OEIS conjectures | combinatorics, number theory | Google DeepMind | all Lean-checked; reportedly in *Science* (Oct 8, unverified) | primary ([arXiv 2605.22763](https://arxiv.org/abs/2605.22763)) |
| Apr 16 | Erdős #741 | combinatorics | DeepMind prover agent | full solution (Lean) | primary ([Tao's wiki](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems)) |
| Jan 29 | Erdős #1051 | combinatorics | Aletheia | full solution (Lean) | primary (Tao's wiki) |
| Jan | Erdős #728 | number theory | GPT-5.2 Pro (argument), Harmonic's Aristotle (Lean) | full formal proof | primary ([arXiv 2601.07421](https://arxiv.org/abs/2601.07421)) |
| Jan | Erdős #397 | number theory | GPT-5.2 Pro, Aristotle | formalized; turned out to be a 2012 China TST problem (a rediscovery) | secondary |
| Sep | Forsythe's conjecture for restarted conjugate gradients | numerical analysis | — | Lean proof of the main theorem, `comparator`-checked | primary ([arXiv 2609.04659](https://arxiv.org/abs/2609.04659)) |
| Oct | Disproof of Ramaekers's conjecture | — | — | Lean formalization | primary ([arXiv 2610.16323](https://arxiv.org/abs/2610.16323)) |
| Aug 28 | Sharp star threshold for spectral extremizers in induced hypercube subgraphs | spectral graph theory | — | audited build, standard axioms only | primary ([Zenodo](https://zenodo.org/records/22143108)) |
| Aug 20 | Pod deployability in Kubernetes with inter-pod affinity is PSPACE-complete | complexity | — | Lean artifact | primary ([Zenodo](https://zenodo.org/records/22025656)) |
| 2026 | Erdős #1173 | combinatorics | an AI agent | Lean proof claimed, unreviewed | secondary |

## 2. Formalizations of known proofs

| Date | Theorem | Area | Who | Status | Source |
|---|---|---|---|---|---|
| 2026-09 | **Fermat's Last Theorem** | number theory | Anthropic (Claude), in 11 days | complete end-to-end proof, ~13M lines, ~29,500 intermediate theorems; Buzzard reports only the three standard axioms. Buzzard's human-led Imperial project continues (funded to 2029); Andrew Yang's modularity lifting work (Jul 2026) is part of it. | primary ([Anthropic](https://anthropic.com/research/formalizing-fermats-last-theorem)) |
| 2026-09/10 | **Poincaré conjecture** (3-dimensional, smooth and topological) | geometric topology | Qin–Liao–Khaitan–Chow ([arXiv 2609.33842](https://arxiv.org/abs/2609.33842)); separately Dong et al. / FrenzyMath, AI-assisted from a blueprint ([arXiv 2610.08329](https://arxiv.org/abs/2610.08329)) | both report no `sorry` and no project axioms | primary |
| 2026-10 | **Thurston's geometrization conjecture** (Hamilton–Perelman proof) | geometric topology | Chow et al. | Lean formalization | primary ([arXiv 2610.13897](https://arxiv.org/abs/2610.13897)) |
| earlier | Hamilton's three-manifold theorem | geometric analysis | Chow–Liao–Qin | Lean formalization (the precursor of the above) | primary |
| 2026-02-23 | **Sphere packing in dimension 8** (Viazovska) | discrete geometry, modular forms | Birkbeck, Hariharan, Mehta, Lee et al.; finished by Math, Inc.'s "Gauss" agent | sorry-free; dimension 24 is also done (Math, Inc.); final codebase ~180k lines | primary ([repo](https://github.com/math-inc/Sphere-Packing-Lean), [arXiv 2604.23468](https://arxiv.org/abs/2604.23468)) |
| 2025-07 (paper 2026-09) | **Carleson's theorem** (a.e. convergence of Fourier series) | harmonic analysis | van Doorn et al., 13 main contributors | sorry-free, standard axioms | primary ([arXiv 2609.31334](https://arxiv.org/abs/2609.31334)) |
| 2026-04 | De Giorgi–Nash–Moser theory | PDE | — | "first machine-checked major theorem of modern PDE theory" | primary ([arXiv 2604.05984](https://arxiv.org/abs/2604.05984)) |
| date unverified | Strong Prime Number Theorem | analytic number theory | Math, Inc. (AI-generated, building on PrimeNumberTheoremAnd) | ~25k lines, 3 weeks; possibly 2025 | primary ([repo](https://math-inc.github.io/strongpnt)) |
| date unverified | Borel determinacy | set theory | — | published in *Annals of Formalized Mathematics* | primary ([AFM](https://afm.episciences.org/17712)) |
| 2026-06/11 | Fundamental theorem of asset pricing (three settings) | mathematical finance | Coelho | sorry-free, standard axioms | primary ([arXiv 2606.28990](https://arxiv.org/abs/2606.28990)) |
| 2026-01 | Spherically complete spaces (non-Archimedean functional analysis, part 1) | functional analysis | — | Lean formalization | primary ([arXiv 2601.21734](https://arxiv.org/abs/2601.21734)) |

## 3. Infrastructure

| Date | What | Notes |
|---|---|---|
| 2026-12-05 | **DeepMind PaperLib**: AI-generated Lean formalizations of ~28,000 math and CS papers (85,000+ files on Mathlib) | the README warns "we expect there to be mistakes"; no paper yet |
| 2026 | Mathlib Initiative roadmap: "Formal Frontier Phase 1" due by the end of December 2026 | [roadmap](https://mathlib-initiative.org/roadmap/) |
| 2026-07 | Mathlib size: 133,810 definitions, 281,979 theorems, 772 contributors | from a paper quoting Mathlib's statistics page |
| 2026-10 | Annals Challenge: hand-written Lean statements (not proofs) of 50 *Annals* main results, 2020–2026 | [arXiv 2610.18301](https://arxiv.org/abs/2610.18301) |
| 2026-09 | Lean Pool: an AI-maintained archive of formalized mathematics | [arXiv 2609.25199](https://arxiv.org/abs/2609.25199) |
| 2026-08 | Prove2Me: an open collaborative platform for formalization (credited in one paper with an FLT proof; unconfirmed) | [arXiv 2608.28433](https://arxiv.org/abs/2608.28433) |
| 2026 | Erdős problems database: about 565 solved and 652 open (August, via *Quanta*) | [erdosproblems.com](https://www.erdosproblems.com) |

## Alpöge's two announcements, side by side

- **RH/GRH (Nov 20)**: proof released, in Lean only. His note (alpo.ge/remark.pdf)
  describes the idea as a descendant of Stepanov's proof of RH over function fields,
  which uses an auxiliary function vanishing to high *multiplicity*. Over the integers
  multiplicity "is hard to find", like differentiating whole numbers. Instead, a chain of
  theta lifts between definite unitary groups wins one order of multiplicity per lift,
  and Claude proposed a chain of length about $\sqrt X$ for a von Mangoldt sum of length
  $X$. The core estimate is an *upper* bound on a smoothed prime-sum remainder (explicit
  constant, "sufficiently large $x$"), resting on a *lower* bound for covolumes of
  lattices (Siegel–Weil, Rallis). Nothing in it is called "effective".
- **abc, Vojta and others (Dec 7, proofs Dec 12)**: here "effective" is the point: explicit,
  computable bounds on the heights of solutions, not just finiteness (Faltings's proof of
  Mordell gives none). The proofs arrived with every name replaced by a code; Sutherland's
  readable edition (Dec 16) restores readable names and checks every proof. Our plan:
  [audit of the 41 statements](../plans/Alpoge-41-Audit.md).

## What this changes for Nancago

- **The roadmap's Phase 3 is live.** Its first audit target, a claimed Lean proof of RH,
  now exists, has an official certification, and has a public dispute. The certification
  follows four criteria close to ours (statement, compilation, statement match, kernel
  validity). The dispute is about the step our checklist calls *exposition*: a predicate
  named for geometry but defined as `True` does not invalidate a kernel-checked proof of
  the right statement, but it does mean that the code's names don't tell you what the
  proof does. Understanding a 17-million-line proof is exactly the problem our machinery
  (goal states, maps, marking where the human story and the formal one diverge) was built
  for.
- **Book candidates** (formalized known proofs, with human expositions to follow):
  sphere packing in dimension 8 (also close to Lang: modular forms, Fourier analysis),
  Carleson, Poincaré, the strong PNT (Lang's Chapter XVI), FLT.
- **New-result candidates** are smaller: individual Erdős problems are short enough to
  write up in full, as practice before the large ones.

## How to complete this list

- The Lean Zulip's announcements and project streams.
- arXiv searches for "Lean" by month, and MathArena's tracker of arXiv Lean papers.
- Tao's wiki of AI contributions to Erdős problems.
- The Lean FRO and Mathlib Initiative pages, and the Xena blog.
- Ask the user for the results they have heard about, and check each against a primary
  source.
