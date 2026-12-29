# The near-miss factory

Searches for numbers that come surprisingly close to "nice" values, each scored the same
way:

- **S**: digits of agreement beyond what the size of the target affords (for an integer:
  digits after the point; for p/q: digits beyond 1/q²; for two searched expressions:
  digits beyond the birthday bound).
- **C**: log₁₀ of the number of candidates the generator tried (the look-elsewhere cost).
- **score = S − C**: digits that the size of the search cannot explain. About 0 is
  luck; e^{π√163} scores about 12, and has a reason (complex multiplication).

Used in the course: [Projects](../../docs/course/Projects.md) (projects 1, 7, 8, 14) and the
[research tree](../../docs/course/Research-Tree.md) (the `LLL` node).

| script | what it does |
|---|---|
| `factory.py` | the shared scorer, plus generators: Pisot powers, $e^{a\pi\sqrt n/b}$, $\pi$ from $\log N/\sqrt n$, Borwein-type integrals, a small grammar of expressions in 1–9, π, e |
| `stations.py` | Weber class invariants, Hauptmoduln of Γ₀(N), Ramanujan–Sato series for 1/π |
| `lemniscate.py` | higher-order lemniscate constants $\varpi_n = 2\int_0^1 dt/\sqrt{1-t^n}$ ($\varpi_2 = \pi$, $\varpi_4 = \varpi$; for $n = 2m$ the petal length of $r^m = \cos m\theta$): exact relations between them by `lindep` ($\varpi_6 = \tfrac{\sqrt3}{2}\varpi_3$, $\varpi_{12} = 3^{-3/4}\sqrt{2+\sqrt3}\,\varpi_4$), and monomial fits in 2, 3, 5, φ, π, where $\Gamma(1/4) \approx \sqrt{12\sqrt\pi/\varphi}$ ranks 25th and scores below 0 |
| `merge.py` | runs every station and merges hits into `leaderboard.json`, one row per number |
| `nearmiss.py` | the first version: partial-quotient statistics, rational near misses, the modular explanation of $e^{\pi\sqrt n}$, polynomial curves through (e, π) |
| `zeta.py` | Apéry-like recurrences and sums for ζ(3) and ζ(5) |
| `quadratic.py` | approximating a real by quadratic surds, against height |
| `traps.gp` | PARI demos of near misses that fool you (θ, the moonshine cascade, Ramanujan's exact sums, Gregory's series) |
| `powers.py` | coincidences between powers (2¹⁰ ≈ 10³, 2¹⁹ ≈ 3¹², π³ ≈ 31) as continued-fraction convergents; abc quality; PSLQ on logs; a mental-math table from three commas |
| `bases.py` | round numbers in transcendental bases, over 24 famous constants with their proven/open status; e⁶ = (110000.000000000 1…)_π is the only hit that survives the search size |

`results/` holds the outputs of the December 2026 runs (the largest, `zA23.json`, 1 MB, is
left out; rerun `zeta.py A2 A3` to regenerate it).

## Running

Python 3 with `cypari2`, `mpmath` and `numpy` (`bases.py` and `powers.py` need only
`mpmath`). Run from this directory, since the stations import `factory`:

```
python3 factory.py 6 > results/factory6.json   # grammar up to cost 6
python3 stations.py W H R > results/stations.json
python3 lemniscate.py > results/lemniscate.json
python3 merge.py                               # writes leaderboard.json
python3 bases.py
```

`factory.py` sets PARI to 1200 digits and 4 GB; the grammar at cost 7 takes minutes.
