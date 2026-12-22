# A research tree: from the lessons to the candidate books

*First draft, 2026-12-19. Combines the course ([projects](Projects.md), lessons in `code/`)
with the [RH tech tree](../rh/Tech-Tree.md) and the three plans
([RH audit](../plans/RH-Audit.md), [sphere packing](../plans/SpherePacking-8.md),
[FLT](../plans/FLT-Ourselves.md)), plus the transcendence thread (e + π) we explored. Each
lesson is a tech; a target is unlocked when everything feeding it is. The RH branches
follow our first, unconfirmed reading of the proof's strategy.*

## The tree

Arrows point from a tech to what it unlocks. Green: done. Blue: course lessons still to
write (code-first, each a runnable script). Orange: graduate theories (books, papers; code
reaches only their shadows). Red: targets.

```mermaid
flowchart BT
  subgraph COURSE["Course: code-first lessons"]
    L1["L1 · ζ → L-functions:<br/>characters, Euler products, class number formula"]
    L2["L2 · functional equation:<br/>Poisson, Mellin, Gauss sums"]
    L3["L3 · trig with a second period:<br/>sn, the group law, SL₂(ℤ), j"]
    EIG["Interlude · Fourier eigenfunctions:<br/>Hermite, DFT, Schur's Gauss sign"]
    LAN["L4 · Landau and the explicit formula:<br/>positive coefficients, one-sided bounds ⇒ no zeros"]
    PTS["Points mod p: circle, k = 0, 1, generic;<br/>Hasse, Λ² and Frobenius"]
    EIS["L5 · Eisenstein series as lattice sums;<br/>proof by dimension counting (E₈ = E₄²)"]
    DEL["Δ, τ(n), Hecke operators;<br/>L(Δ, s), degree-2 Euler factors"]
    THQ["L6 · θ-series of quadratic forms, level N;<br/>Jacobi's 4 squares; Siegel–Weil glimpse"]
    CMJ["j and complex multiplication:<br/>class polynomials, near-integers"]
    FWR["L7 · finite Weil representation:<br/>SL₂(𝔽_p) from the DFT and Gaussians"]
    CAP["Capstone 11a: a_p = coefficients;<br/>Fricke symmetry; BSD 1/5"]
    WT1["weight 1: η(τ)η(23τ), x³ − x − 1;<br/>Galois representations preview"]
    E8L["the E₈ lattice: θ_E₈ = E₄ (240 roots);<br/>Poisson summation on a lattice"]
    QM["quasimodular E₂; Ramanujan's ODEs;<br/>Laplace transforms of modular forms"]
    LLL["LLL, Padé approximants,<br/>the near-miss factory"]
  end
  subgraph GRAD["Graduate theories"]
    TATE["Tate's thesis:<br/>adeles, ideles, local zeta integrals"]
    NEW["Γ₀(N), newforms, Atkin–Lehner;<br/>dimension formulas"]
    CMT["CM theory: Kronecker limit formula,<br/>Chowla–Selberg (Lib/CM)"]
    WEIL["Weil representation, theta lifts,<br/>seesaw (Lib/Weil)"]
    SW["Siegel–Weil, Rallis inner product<br/>(Lib/SiegelWeil)"]
    ADEL["adelic automorphic forms on unitary groups,<br/>Hecke, trace formula (Lib/Adelic)"]
    DS["SL₂(ℝ) and real groups: discrete series,<br/>Bessel functions, Maass forms"]
    FIN["GL_n over finite fields:<br/>Green, Schur–Weyl (Lib/LocalGL, GLn)"]
    CFT["class field theory,<br/>Galois cohomology"]
    GAL["Galois representations,<br/>ℓ-adic, Selmer groups"]
    PH["étale cohomology, p-adic Hodge theory,<br/>Shimura varieties"]
    DEF["deformation rings, R = T,<br/>Taylor–Wiles patching"]
    CE["Schwartz functions in ℝⁿ,<br/>Cohn–Elkies bound"]
    TR["transcendence: Hermite–Lindemann,<br/>Baker, Nesterenko, Schanuel"]
  end
  subgraph TARGETS["Targets"]
    RED["RH · Reduction:<br/>one-sided bound ⇒ GRH ⇒ RH"]
    RHA["RH · Theorem A:<br/>derivatives of CM theta, upper bound"]
    RHB["RH · Theorem B:<br/>spanning, a second moment"]
    RHC["RH · Theorem C:<br/>determinant, one lift, congruences"]
    SP8["Sphere packing in dimension 8"]
    FLT["Fermat's Last Theorem"]
    EPI["e + π and the Schanuel family"]
    A14["Alpöge 41 · project 14:<br/>ERH, Artin holomorphy, Dedekind"]
    A41["Alpöge 41 · Diophantine:<br/>abc, Roth, Mordell, Vojta, Zilber–Pink"]
  end

  L1 --> L2 --> LAN
  L1 --> LAN
  L2 --> EIG --> FWR
  L1 --> PTS
  L3 --> PTS
  L3 --> EIS --> DEL --> CAP
  L2 --> THQ
  EIS --> THQ --> CMJ
  L3 --> CMJ
  PTS --> CAP
  CAP --> WT1
  CMJ --> WT1
  EIS --> E8L
  THQ --> E8L
  EIS --> QM
  DEL --> QM

  L2 --> TATE
  DEL --> NEW
  CAP --> NEW
  CMJ --> CMT
  THQ --> CMT
  FWR --> WEIL
  THQ --> WEIL
  WEIL --> SW
  THQ --> SW
  TATE --> ADEL
  NEW --> ADEL
  L3 --> DS
  FWR --> FIN
  WT1 --> CFT
  CMJ --> CFT
  WT1 --> GAL
  PTS --> GAL
  CFT --> GAL
  PH --> GAL
  GAL --> DEF
  L2 --> CE
  LLL --> TR
  QM --> TR

  LAN --> RED
  CMT --> RHA
  WEIL --> RHA
  ADEL --> RHA
  FIN --> RHA
  ADEL --> RHB
  DS --> RHB
  SW --> RHB
  SW --> RHC
  WEIL --> RHC
  ADEL --> RHC
  CFT --> RHC
  GAL --> RHC
  PH --> RHC
  RHA --> RED
  RHB --> RED
  RHC --> RED

  CE --> SP8
  EIG --> SP8
  E8L --> SP8
  QM --> SP8
  L3 --> SP8

  CAP --> FLT
  NEW --> FLT
  GAL --> FLT
  DEF --> FLT

  TR --> EPI

  LAN --> A14
  WT1 --> A14
  GAL --> A14
  TR --> A41
  CAP --> A41
  GAL --> A41
  PH --> A41

  classDef done fill:#d8f0d8,stroke:#3a7d3a,color:#111
  classDef todo fill:#dde8f8,stroke:#3a5d9d,color:#111
  classDef grad fill:#fbe6cf,stroke:#b5762a,color:#111
  classDef goal fill:#f8d8d8,stroke:#a33,color:#111
  class L1,L2,L3,LAN,EIS,THQ,FWR done
  class EIG,PTS,DEL,THQ,CMJ,FWR,CAP,WT1,E8L,QM,LLL todo
  class TATE,NEW,CMT,WEIL,SW,ADEL,DS,FIN,CFT,GAL,PH,DEF,CE,TR grad
  class RED,RHA,RHB,RHC,SP8,FLT,EPI,A14,A41 goal
```

`LLL` and `PTS` are partly built already: the near-miss factory ([`scripts/nearmiss/`](../../scripts/nearmiss/README.md)) and
lesson 3's point counts.

## Distance to each target

| target | course techs that feed it | graduate techs between | the code-level shadow |
|---|---|---|---|
| **RH · Reduction** | L1, L2, Landau | none | the weight $\Lambda(n)(1-\chi_K(n)) \ge 0$; a series with positive coefficients cannot hide a zero (Landau) |
| **RH · Theorem A** | θ-series, CM, finite Weil rep | CM theory, Weil rep, adelic forms, GL_n over 𝔽_q | θ-series of $x^2+xy+41y^2$ and their derivatives; the Weil rep of $\mathrm{SL}_2(\mathbb F_p)$ |
| **RH · Theorem B** | L3, θ-series | discrete series, Siegel–Weil, adelic forms | Maass forms (Hejhal's computations); Bessel functions |
| **RH · Theorem C** | θ-series, weight 1, points mod p | Siegel–Weil, class field theory, Galois reps, p-adic Hodge, Shimura | Frobenius traces; division polynomials; congruences between forms |
| **Sphere packing 8** | L2, interlude, Eisenstein, E₈, E₂ | Cohn–Elkies only | all of it: θ_E₈ = E₄, Fourier eigenfunctions with eigenvalue ±1, Laplace transforms of q-series, positivity checked numerically |
| **FLT** | capstone, points mod p | newforms, Galois reps, deformations, R = T | $S_2(\Gamma_0(2)) = 0$ by dimension count; the Frey curve's $a_p$ |
| **e + π** | LLL, E₂ | transcendence theory | near misses; Nesterenko's theorem rests on Ramanujan's ODEs for $E_2, E_4, E_6$ (we have not read OpenAI's method) |

Reading the table:

- **Sphere packing is the nearest target.** Every input but one is a course lesson; the
  one graduate tech (Cohn–Elkies) is Poisson summation on a lattice, which lesson 2 already
  does in one dimension. And Viazovska's magic function is your Laplace-transform analogy
  made literal: a Laplace transform of a modular form, split into Fourier eigenfunctions
  with eigenvalues $+1$ and $-1$, the even "cosine" and odd "sine" of the interlude.
- **The RH proof is near at its top and far at its bottom.** The reduction (Landau's
  criterion) is one lesson away. Theorems A and B need the theta correspondence, which has a
  finite, fully computable model. Theorem C's congruences need the whole arithmetic-geometry
  layer; the course can only show its shadows.
- **FLT shares the RH proof's bottom layer** (Galois representations) and adds deformation
  theory. The capstone is its natural entry; "there is no weight-2 newform of level 2" is a
  dimension count we can do.
- **e + π** branches off early (LLL, $E_2$) and joins nothing else; a separate book.

## The spine: theta

The [RH tech tree](../rh/Tech-Tree.md#which-theories-serve-one-part-only) says `Adelic`
and `Weil` feed almost everything: "the proof is, at bottom, about theta lifts of
automorphic forms on unitary groups". In this tree theta runs the whole way up:

| step | where | what θ does |
|---|---|---|
| $\theta(1/t) = \sqrt t\,\theta(t)$ | L2 | gives ζ its functional equation |
| $\theta_\chi$ | L2 | gives $L(s,\chi)$ its functional equation, with the Gauss sum |
| Jacobi's θ₁…θ₄ | L3 | express sn; $k^2 = \theta_2^4/\theta_3^4$ |
| θ-series of a quadratic form | θ-series lesson | counts representations; averaged over a genus it is an Eisenstein series (Siegel–Weil) |
| θ_E₈ = E₄ | E₈ lesson | the sphere-packing lattice is a modular form |
| the Weil representation | interlude → finite Weil rep | the Fourier transform is $\tau \to -1/\tau$; θ is modular because the Gaussian is fixed |
| theta lifts | graduate | move forms between groups (dual pairs); the RH proof's main tool |

So the lesson order that approaches the RH proof fastest, while serving sphere packing on
the way:

1. **Landau and the explicit formula.** Closes the analytic loop and unlocks the
   Reduction. Short.
2. **Eisenstein series and dimension counting.**
3. **θ-series of quadratic forms**, including the three forms of $D = -23$ and their
   average (Siegel–Weil in its first case).
4. **The finite Weil representation**: matrices for $S$ (a DFT) and $T$ (a Gaussian
   multiplier) on functions on $\mathbb F_p$, checked to satisfy $\mathrm{SL}_2$'s
   relations; then a finite theta correspondence. This is the toy model of `Lib/Weil`.
5. **Δ and Hecke; j and CM.** The CM branch feeds Theorem A's derivatives.
6. **E₈ and $E_2$**, then a sphere-packing mini-book: by here, it is in reach.
7. **Capstone 11a, weight 1**: toward FLT and Theorem C's Galois side.

## How a target becomes a book

A target becomes a book project (see the plans) when its column of course techs is done
and each graduate tech in its path has a chosen source. For the RH proof the sources are
`Lib`'s folders; the [plan](../plans/RH-Audit.md) audits first, and only then writes.

## Other candidates that land on this tree

From the [survey of 2026 results](../surveys/Recent-Formalizations-2026.md) (unaudited;
each needs checking against a primary source before we commit to it):

| candidate | kind | where it attaches | note |
|---|---|---|---|
| Strong prime number theorem (Math, Inc.) | known proof, formalized | Landau lesson → RH · Reduction | Lang XVI; the zero-free region the RH proof's `Reduction/Zeros` also needs |
| More than 2/3 of ζ's zeros on the line (Claude) | new, reported only | L2 → Landau | Levinson–Conrey: mollifiers and Mellin transforms; secondary source only |
| Sphere packing in dimension 24 (Math, Inc.) | known proof, formalized | the sphere-packing branch, with Δ | the Leech lattice; a second volume after dimension 8 |
| Alpöge's 41 statements, proofs released Dec 12 with coded names; [readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude) Dec 16 | new, proofs checked (448 checks pass), fidelity open | project 14 (ERH, Artin holomorphy, Dedekind) on the RH branch; Roth, subspace, Ridout, Skolem on the transcendence branch; abc and Szpiro beside FLT; Mordell, Faltings, Shafarevich, torsion, Serre uniformity on the arithmetic-geometry layer; Vojta, Bombieri–Lang, Zilber–Pink above it | [audit plan](../plans/Alpoge-41-Audit.md) |
| Erdős problems in number theory (#728, #397) | new, small, formalized | L1-level elementary number theory | practice-sized write-ups |
| VP ≠ VNP (Claude) | new, claimed | GL_n over finite fields, Schur–Weyl (loosely) | algebraic complexity; representation theory is the only shared ground |
| Carleson's theorem | known proof, formalized | Fourier analysis (L2, the interlude) | real harmonic analysis, a different branch above the Fourier node |

The rest of the survey (Poincaré and geometrization, De Giorgi–Nash–Moser, the ETH
refutation, combinatorial Erdős problems, finance, numerical analysis) sits on other trees.
