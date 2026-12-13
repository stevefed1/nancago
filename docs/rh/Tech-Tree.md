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

## Measured, not drawn: who references whom

Counts of text references from one folder's declarations to another's (community edition,
threshold 15, `dot` guesses included). The ones the picture rests on:

| user | biggest suppliers |
|---|---|
| `New/Congruences` | PadicHodge 2069, ClassField 1496, GaloisRep 1078, Adelic 991 |
| `New/Determinant` | Adelic 1642, Weil 1481, SiegelWeil 239 |
| `New/OneLift` | Adelic 1686, Weil 1104, GLn 429 |
| `New/UpperBound` | Adelic 2372, Weil 1446, GLn 349, Derivatives 278 |
| `New/Spanning` | DiscreteSeries 2220, Adelic 2117, Weil 317, SiegelWeil 237 |
| `New/Derivatives` | CM 450, Weil 301, Adelic 293 |
| `New/Reduction` | UpperBound 108, Adelic 43, Analytic 16 |
| `Lib/GaloisRep` | Adelic 1927, ClassField 719, Weil 281, LocalGL 172, Shimura 155 |
| `Lib/PadicComparison` | Cohomology 1609, PadicHodge 374 |

`Lib` is not a layer under `New`: most `Lib` folders also reference `New/UpperBound` and
`New/Reduction` (where the data and notation live), as the guide warns ("folders are not
layers").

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
or four for `Lib` (each theory "in the form needed here"). The Tau Ceti files it imports
(1.25M lines) are mostly the general material of layers 1–2, which the textbooks above
cover.
