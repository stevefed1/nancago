# Theorem C in the two editions

*Notes toward the book, 2026-12-12. Read from the text of the frozen trees (see
[the plan](../plans/RH-Audit.md#frozen-versions-2026-12-12)) with `scripts/rh/`; nothing was
built. "Terse" is `grh-compact/` at `72fead10`; "community" is
leanprover-community/riemann-hypothesis at `0f55afae`. Paths are under `src/New/`.*

## Verdict

The two editions prove Theorem C by **the same argument**, with different names and a
different factoring into lemmas. The community edition renamed its vocabulary (its
`GUIDE.md`, end of §3: "volume for determinant, … fit for regular, and auxiliary pair for
descent pair"; also "column for source form", "row for target form") and pulled one
reusable lattice lemma out into `Reduction/Lattices/TwistedLattice`.

An earlier pass of our matcher reported that the lower-bound folders had no counterpart
at all. That was a bug in our extractor (it resolved `open Data` inside `namespace New` to
`Data`, not `New.Data`, and so lost the link from `star_inequality` to Theorem C). Fixed,
about half of every terse folder on the lower-bound side pairs with a community
declaration (`Selmer` 47%, `Lift` 59%, `Rows` 52%, `Exchange` 45%), as on the upper-bound
side.

## The argument

Notation: `D : Data P` the data; d the dimension of the target forms; for an m-fold twist ϑ,
Θ_ϑ the chain of m theta lifts, and Z(ϑ) = det(Θ_ϑ* Θ_ϑ) on the target forms; Z_j the same for
the j-th single lift. A *height* bound `HeightLe` is a bound on a family of numbers, one for
each prime ℓ and each ι : ℂ ≅ ℚ̄_ℓ (in the community edition, Tau Ceti's notion).

Theorem C says: if y₁, …, y_n are independent target forms with n ≥ (1 − 4/b²)d, of index at
most δ and covolume at most c (resp. V), then

$$ d\,(h_{\text{main}} - 3 f a \log^4 b) \le c + 2\delta. $$

The proof bounds the family Z(ξ_ι)/Z(1) from both sides, for one well-chosen twist ξ_ι per ι:

1. **Twists with few congruences.** For each ι there is an m-fold twist ξ_ι whose powers have
   small denominators and small ratios of L-values ("fit", "regular"). This is where the
   Galois representations, Selmer groups and p-adic Hodge theory come in.
2. **From above, by the family.** Complete y to a basis with auxiliary forms (forms whose
   twisted lifts are integral up to known scalars), and apply a lattice lemma: covolume and
   index of y bound the height of Z(ξ_ι)/Z(1), plus the cost of the completion (at most d·b).
3. **From below, by the lifts.** Z factors into the single-lift determinants Z_j, up to a
   scalar of controlled height. Each ratio Z_j(1)/Z_j(ξ_ι^j) has height at most
   d·k·(B₀ log b − 𝖴), where 𝖴 is the cost of one direction ("the rows repay the cost of the
   idle directions"). Multiplying over j gives height of Z(1)/Z(ξ_ι) at most about
   d(f a log⁴ b − h_main).
4. **Combine.** The two ratios multiply to 1, so the heights add up to at least 0, which is
   the inequality.

## Correspondence

| step | terse | community |
|---|---|---|
| Theorem C | `Data.integral_forms_long`, Endgame/LongForms:63 | `Data.integral_forms_long`, Determinant/Twist/LongForms:326 |
| the volume Z(ϑ) | `Data.𝔷`, Rows/RowVolume:30 | `Data.chainDeterminant`, Determinant/Chain/NormOfChain:114 |
| single-lift volume Z_j | `Data.liftVolume`, Rows/RowVolume:23 | `Data.liftDeterminant`, Determinant/Chain/NormOfChain:84 |
| 1. "fit" / "regular" twists | `Data.IsFitFamily`, Selmer/FitTwists:256 | `Data.IsRegularFamily` (extends `HasSmallRatios`), Determinant/Twist/FitTwists:243 |
| 1. they exist | `exists_isFitFamily`, Selmer/FitTwistsExist:24 | `exists_isRegularFamily`, Congruences/FitTwistsExist:540 |
| 2. auxiliary forms | `Data.crude_rows`, Exchange/CrudeRows:191 | `Data.exists_span_isAuxiliaryForm_eq_top`, Determinant/Twist/LongForms:97 |
| 2. the lattice lemma | `one_determinant`, Heights/OneDeterminant:129 | `TwistedLattice.covolume_add_index_nonneg`, Reduction/Lattices/TwistedLattice:480 |
| 2. height from the family | `Data.heightLe_volume_rows`, Endgame/LongForms:39 | `Data.integral_forms_long_with_completion_cost`, Determinant/Twist/LongForms:294 |
| 3. Z factors | `Data.volume_iota_eq_prod_liftVolume`, Rows/RowVolume:37 | `Data.exists_chainDeterminant_one_div_eq`, Determinant/Twist/LongForms:182 |
| 3. cost of one lift | `Data.heightLe_liftVolume_ratio`, Rows/LiftVolumeHeight:103 | `Data.heightLe_liftDeterminant_ratio`, OneLift/LiftVolumeHeight:834 |
| 3. height of Z(1)/Z(ξ) | `Data.heightLe_volume_ratio_sq`, Endgame/LongForms:19 | `Data.heightLe_chainDeterminant_one_div`, Determinant/Twist/LongForms:216 |

`scripts/rh/match.py` carries these pairs as landmarks.

## Differences worth a sentence in the book

- **Constants.** The admissible data ask for different separations of scales. Terse
  (`Data/AdmissibleData`, field `scale`): 10¹²c ≤ log log b, (log b)¹⁰⁰ ≤ x, x^(10⁶) ≤ x₁,
  x₁^(10⁶) ≤ b. Community (`Reduction/Data/AdmissibleData`): 100c ≤ log log b,
  (log b)¹⁰⁰ ≤ x, x^1000 ≤ x₁, x₁^100 ≤ b. Here c is `P.c` and `P.constantBound` respectively,
  which we have not yet compared. Correspondingly the "small ratios" condition bounds the
  inverse ratios of L-values by x⁹⁹⁹ in the terse edition and by x₁ in the community one.
- **Theorem B** bounds the number of translates by 5d·log(1 + b²) (terse) and
  5d·log(1 + 2b²) (community).
- **Packaging.** Terse bundles denominators and ratios into one `IsFitFamily`; community
  splits them (`HasSmallRatios`, then `IsRegularFamily` adds the denominator budget), and keeps
  the completion cost explicit in a separate theorem before absorbing it.

## Open

- Step 1 is most of the lower bound by size: the community `Congruences` folder (1,579
  declarations, Galois representations, Selmer groups, crystalline lifting) against the
  terse `Selmer`, `Lift`, `Patching`, `GaloisRep`. Next to follow by hand.
- Weakly paired elsewhere, so candidates for "proved by other arguments": terse `RealPlace`
  (19% paired), `DiscreteSeries` (14%), `Heights` (17%); community `Appendix` ("discrete
  series with a large gap", 3%).
- Terse `TwistedHecke` (74 declarations) is reached by text references from
  `riemannHypothesis` in only 1 declaration. Either Lean reaches it in ways the text does
  not show (instances, `simp`/`grind` lemmas), or it is unused. A question to settle with
  Lean.
