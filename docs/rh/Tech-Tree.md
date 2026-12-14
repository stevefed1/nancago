# A tech tree for the RH proof

*First sketch, 2026-12-13. Sources: the folder titles of the community edition
(`GUIDE.md`, `CONTENTS.md`, `REFERENCES.md` at `0f55afae`), the folder-to-folder reference
counts from `scripts/rh/decls.py` (text only; see its caveats), and the Tau Ceti files the
proof imports (`tauceti_closure.py`). Read nothing below as "the proof uses theorem X" until
we have followed that branch by hand.*

## The shape in one picture

Arrows point from what is used to what uses it. Layer 0 is what we have (Lang); layers 1–4
are graduate theories; layer 5 is the proof's own argument (`New`, about 195k lines). The
middle layers are mostly the community edition's `Lib` (about 294k lines), which, in the
words of its guide, proves parts of standard theories "often in a weaker form that suffices
here and with its own definitions" (Galois representations matching Hecke polynomials for
most Frobenii only; no Weil–Deligne representations).

```mermaid
flowchart BT
  subgraph L0["0 · Lang"]
    CA["Complex Analysis:<br/>Jensen, Phragmén–Lindelöf, Hadamard (XII–XIII)<br/>elliptic functions, σ (XIV)<br/>Γ, Mellin, Stirling, ζ (XV)<br/>prime number theorem (XVI)"]
    ALG["Algebra:<br/>Galois theory, finite-group representations,<br/>hermitian forms and Witt, tensor algebra,<br/>homological algebra"]
  end
  subgraph L1["1 · foundations"]
    MEAS["measure, Fourier,<br/>harmonic analysis on groups"]
    CALG["commutative algebra,<br/>valuations, Dedekind domains"]
    AG["schemes"]
    LIE["Lie groups and algebras"]
  end
  subgraph L2["2 · number theory"]
    ANT["algebraic number theory,<br/>local fields, adeles"]
    ANA["analytic NT: Dirichlet L,<br/>zero-free regions, Landau, Tauberian<br/>(Lib/Analytic, 3k)"]
    CFT["class field theory,<br/>Galois cohomology, Poitou–Tate,<br/>Greenberg–Wiles (Lib/ClassField, 26k)"]
    CYC["cyclotomic fields: Stickelberger,<br/>Kolyvagin, odd Sha (Lib/Cyclotomic, 4k)"]
    CM["complex multiplication: σ, θ,<br/>Kronecker limit, Chowla–Selberg (Lib/CM, 8k)"]
  end
  subgraph L3["3 · groups and forms"]
    FINLIE["GL_n over finite fields: Green,<br/>Schur–Weyl (Lib/LocalGL, Lib/GLn, 17k)"]
    DS["real groups: discrete series,<br/>Bessel functions (Lib/DiscreteSeries, 27k)"]
    AUT["adelic automorphic forms, Hecke,<br/>reduction theory, trace formula (Lib/Adelic, 27k)"]
    WEIL["Weil representation, theta lifts,<br/>seesaw (Lib/Weil, 35k)"]
    SW["Siegel–Weil, Rallis inner product<br/>(Lib/SiegelWeil, 15k)"]
  end
  subgraph L4["4 · arithmetic geometry"]
    SHIM["abelian schemes, Shimura varieties,<br/>integral models (Lib/Shimura, 33k)"]
    ET["étale and Hodge cohomology<br/>(Lib/Cohomology, 22k)"]
    PH["p-adic Hodge theory: period rings,<br/>crystalline, Kisin (Lib/PadicHodge, 17k)"]
    PC["p-adic comparison theorems<br/>(Lib/PadicComparison, 13k)"]
    GR["Galois representations of automorphic<br/>forms, pseudocharacters, Taylor–Wiles<br/>(Lib/GaloisRep, 20k)"]
  end
  subgraph L5["5 · the proof (New)"]
    RED["Reduction: one-sided bound ⇒ GRH ⇒ RH;<br/>Theorems A, B, C ⇒ (⋆)"]
    DER["Derivatives of theta functions"]
    UB["Upper bound: composite lift"]
    SPAN["Spanning: a second moment"]
    DET["Lower bound: the determinant"]
    ONE["Lower bound: one lift"]
    CONG["Lower bound: congruences"]
  end

  CA --> ANA & CM & DS
  ALG --> ANT & FINLIE & WEIL
  MEAS --> AUT & DS
  CALG --> ANT & AG
  LIE --> DS
  ANT --> CFT & AUT
  CFT --> CYC & GR & PH
  AG --> SHIM & ET
  AUT --> WEIL --> SW
  ET --> PC --> PH --> GR
  SHIM --> GR
  CM --> DER
  ANA --> RED
  WEIL --> UB & DET & ONE & DER
  DS --> SPAN
  AUT --> SPAN & UB & DET & ONE
  SW --> DET
  FINLIE --> UB & ONE
  PH & CFT & GR --> CONG
  CYC --> GR
  DER --> UB
  UB & SPAN --> RED
  CONG --> DET
  ONE & DET --> RED
```

The proof's three theorems sit on different parts of the tree:

| | Theorem | leans most on |
|---|---|---|
| A, short forms | `UpperBound`, `Derivatives` | Weil representation, adelic forms, CM theta functions, GL_n over finite fields |
| B, enough forms | `Spanning` | discrete series and Bessel functions, adelic forms, Siegel–Weil |
| C, integral forms are long | `Determinant`, `OneLift`, `Congruences` | theta lifts and Siegel–Weil (steps 2–3); p-adic Hodge theory, class field theory, Galois representations (step 1) |

Lang's *Complex Analysis* feeds the tree in three places: the analytic number theory at the
very top (`Reduction/Zeros`: the prime number theorem for R_q, a zero-free region, Landau's
lemma, L(s, χ) as a Mellin transform), the CM theta and σ functions behind `Derivatives`
(his XIV), and, less directly, the analysis on real groups behind `Spanning`.

## The strategy in one paragraph (first reading, to be confirmed)

`MainInequality` names its ancestors: "bounds for sums over primes by size against
divisibility" (Gelfond–Schnirelman, after Chebyshev; Granville–Stark; Bombieri's account of
Stepanov's method for curves over finite fields). The shape: a nonzero algebraic quantity
(a determinant of theta lifts of automorphic forms over the CM field E ⊃ K = ℚ(√−d)) is
divisible by many primes, since derivatives of CM theta functions at inert primes p
gain p-adic divisibility (`Derivatives`, "derivatives that count primes", the weight
Λ(n)(1 − χ_K(n)) counting inert primes twice and split primes not at all); and it is
small (Theorems A, B, archimedean sizes). The product formula over all primes ℓ (Theorem C,
with its ℓ-adic denominators controlled by Galois representations and Selmer groups) says
divisibility cannot exceed size, so the prime sum cannot exceed its expected value by much:
a one-sided bound, which is exactly what Landau's criterion needs. Orthogonality of the
characters mod q brings in every L(s, ψ) mod q, which is why the result is GRH; `grh` takes
q₀ = 18480·q and the character induced from the given one.

## Measured, not drawn: the folder map

![Folder map of the community edition](folder-map.svg)

`scripts/rh/foldermap.py`: one box per top folder of `New` (blue) and `Lib` (orange), and an
arrow from a folder to each folder that references it at least 150 times (text references,
`decls.py`), thicker for more; the weaker direction of a two-way pair is dashed. `Lib/General`
is used by everything and its arrows are left out.

The biggest suppliers (General left out):

| user | biggest suppliers |
|---|---|
| `New/Congruences` | PadicHodge 2118, ClassField 1517, GaloisRep 1130, Adelic 908 |
| `New/Determinant` | Adelic 1657, Weil 1526, ClassField 450 |
| `New/OneLift` | Adelic 1711, Weil 1163, GLn 431 |
| `New/UpperBound` | Adelic 2367, Weil 1554, GLn 355, Derivatives 280 |
| `New/Spanning` | DiscreteSeries 2210, Adelic 2090, Weil 340, SiegelWeil 236 |
| `New/Derivatives` | CM 482, Weil 364, Adelic 287 |
| `New/Reduction` | UpperBound 107, Adelic 42, Derivatives 17, Analytic 16 |
| `Lib/GaloisRep` | Adelic 2013, ClassField 724, Weil 292, LocalGL 157, Shimura 151 |
| `Lib/PadicComparison` | Cohomology 1630, PadicHodge 366 |

`Lib` is a layer under `New`: no `Lib` file imports a `New` module. (A first version of this
note said otherwise; the extractor then resolved references across files that cannot see
each other, and now admits only declarations of the file's own import closure.) Inside each,
folders are not layers (the guide's warning): `New/UpperBound` and `New/Reduction` use each
other, and so do `Lib/Cohomology` and `Lib/PadicComparison`.

### Which theories serve one part only

Direct references understate this: `New` barely names Shimura varieties or étale cohomology,
which reach it through `GaloisRep` and `PadicHodge`. `scripts/rh/exclusive.py` follows
references through `Lib` and asks, for each line of `Lib` reached, which parts of `New`
reach it:

| `Lib` folder | reached only by |
|---|---|
| Analytic | `Reduction` 100% (the zero-free half-plane) |
| CM | `Derivatives` 95% (Theorem A's side) |
| DiscreteSeries | `Spanning` 59% (Theorem B), rest shared |
| SiegelWeil | `Determinant` 41%, `Spanning` 18%, rest shared |
| GaloisRep, PadicHodge, PadicComparison, Cohomology, Shimura, Cyclotomic | `Congruences` 95–100% |
| LocalGL; ClassField; General | `Congruences` 67%; 46%; 48% |
| Adelic, Weil, GLn | mostly shared |

So step 1 of Theorem C is the one large exclusive branch (about 60k lines of `Lib`, plus half
of class field theory), and there are three small ones: analytic number theory for the
reduction, complex multiplication for the derivatives, discrete series for spanning.

`Adelic` and `Weil` feed almost everything: the proof is, at bottom, about theta lifts of
automorphic forms on unitary groups. The arithmetic geometry (Cohomology, PadicComparison,
PadicHodge, Shimura, GaloisRep) feeds exactly one part of the argument, `Congruences`.

## How many books

The shelf between Lang and the proof, as standard graduate texts (one candidate each; the
proof needs only slices of most):

| layer | subjects | books |
|---|---|---|
| 1 | real analysis and measure; commutative algebra; schemes; homological algebra; Lie groups | 5 |
| 2 | algebraic number theory; analytic number theory; class field theory and Galois cohomology; cyclotomic fields; complex multiplication | 5 |
| 3 | real reductive groups and discrete series; finite groups of Lie type; adelic automorphic forms; the theta correspondence and Siegel–Weil | 4–5 |
| 4 | abelian varieties and Néron models; Shimura varieties and integral models; étale cohomology; p-adic Hodge theory; Galois representations and patching | 5–6 |
| | **total** | **about 20** |

Several of these (the theta correspondence, p-adic comparison, integral models of Shimura
varieties) have no single textbook; the literature is lecture notes and papers, which is
where a Nancago volume would add most.

The proof itself, measured by its Lean: 490k lines in the community edition. Our Lang
volume runs about 140 Lean lines per printed page, but it builds ℂ from axioms; at the
density of a research monograph (perhaps 200–300 lines per page) the community edition is
roughly 1,600–2,500 pages, so **4–6 volumes**: about two for `New` (the argument) and three
or four for `Lib` (each theory "in the form needed here").

## Where Tau Ceti fits

Tau Ceti is not part of the research. Its README: "a repository of formal mathematics with
human-directed and human-reviewed roadmaps, implemented and maintained by AI contributors,
subject to adversarial review", incubated by the Lean FRO and the Mathlib Initiative. Humans
write the roadmaps (TauCetiRoadmap, which cite standard texts) and the review rubrics; AIs
write and review the Lean. Its goal is a reusable library of *known* mathematics, beyond
Mathlib, "so that downstream projects reach the research frontier"; it says it does not aim
at Bourbaki-style curation. At our pin it has 12.8M lines across all of mathematics (analysis
2.3M, geometry 1.8M, algebra 1.4M, number theory 0.9M, …).

The new mathematics is Alpöge's (with Claude), in `New`. Between them sits `Lib`, the
project's own background, written for this proof, often in weakened forms. So there are
three strata: Mathlib and Tau Ceti (general, known, reusable), `Lib` (known, specialised),
`New` (new).

The 1.25M lines of Tau Ceti the proof imports are not all elementary. By area: number
fields 63k, matrices 57k, group cohomology 47k, topological algebra 47k, **class field
theory 42k** (class formations, Tate cohomology, Brauer groups, the global existence
theorem, the local Artin map), special functions 35k, complex analysis 34k, local fields
29k, perfectoid and Huber rings 19k. Importing is not using, though: all of Tau Ceti's class
field theory arrives through two imports (`Lib/ClassField/Global` imports its Hilbert 90 for
ideles, `Lib/GaloisRep/Hilbert90` its Hasse norm theorem), while `Lib/ClassField` (26k lines)
proves its own `artin_reciprocity`. How much of the imported 1.25M lines the proof actually
uses needs Lean (or Tau Ceti's declarations in our text graph).

