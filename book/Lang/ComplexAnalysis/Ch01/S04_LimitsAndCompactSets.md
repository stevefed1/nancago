<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S04_LimitsAndCompactSets.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Chapter I, §4. Limits and Compact Sets

*Lang, Complex Analysis, pp. 17–26.*

This is where complex analysis meets real analysis. Lang defines discs, open and closed
sets, limits and compactness, all in terms of the distance $`\lvert z - w\rvert`$, and
proves the basic theorems about compact sets (4.1–4.9).

**What this section needs from real analysis.** Apart from the algebra of inequalities,
exactly three facts about $`\mathbb R`$, all forms of its *completeness*, stated in
[the prerequisites](../Prerequisites.md):

* `Reals.cauchy_tendsto`: real Cauchy sequences converge;
* `Reals.bolzano_weierstrass`: bounded real sequences have convergent subsequences;
* `Reals.exists_lub`: bounded nonempty sets of reals have least upper bounds.

Everything else comes from Lang's axioms for $`\mathbb C`$ (§1), above all the triangle
inequality (Theorem 1.2). No calculus is used: this section does not mention $`\cos`$,
$`\sin`$ or $`e^x`$. Follow the **Uses** links to see exactly where completeness enters.

**Conventions.** Lang indexes sequences from $`1`$; Lean's natural numbers start at $`0`$, so
our sequences are $`z_0, z_1, \dots`$ and we use $`1/(n+1)`$ where Lang writes $`1/n`$. Lang
treats a function "on $`S`$"; we take a function `f : C → C` together with a set `S` and
only look at its values on `S`.

| Lang | here |
|---|---|
| $`D(\alpha, r)`$, $`\bar D(\alpha, r)`$ | `disc α r`, `closedDisc α r` |
| $`U`$ is open | `IsOpenSet U` |
| boundary point, adherent point, interior point | `IsBoundaryPt`, `IsAdherent`, `IsInteriorPt` |
| $`S`$ closed, $`\bar S`$, $`S`$ bounded | `IsClosedSet S`, `closureOf S`, `IsBoundedSet S` |
| $`\lim_{z \to \alpha,\, z \in S} f(z) = w`$ | `HasLimit f S α w` |
| $`f`$ continuous at $`\alpha`$, on $`S`$ | `ContinuousAt' f S α`, `ContinuousOn' f S` |
| $`\lim_{n\to\infty} z_n = w`$, Cauchy | `SeqLim z w`, `IsCauchySeq z` |
| point of accumulation of $`\{z_n\}`$ | `IsAccumPt z v` |
| $`S`$ compact | `IsCompactSet S` |

<a id="contents"></a>

## Contents

- [Distances](#distances)
  - [`cabs_sub_comm`](#decl-cabs-sub-comm): $`\lvert z - w\rvert = \lvert w - z\rvert`$.
  - [`dist_triangle`](#decl-dist-triangle): The triangle inequality for distances,
  - [`cabs_le_cabs_sub_add`](#decl-cabs-le-cabs-sub-add): $`\lvert z\rvert \le \lvert z - w\rvert + \lvert w\rvert`$.
  - [`cabs_ofReal`](#decl-cabs-ofreal): A real number's absolute value as a complex number is its usual absolute value.
  - [`eq_zero_of_cabs_eq_zero`](#decl-eq-zero-of-cabs-eq-zero): $`\lvert z\rvert = 0`$ only for $`z = 0`$.
  - [`abs_re_le_cabs`](#decl-abs-re-le-cabs): $`\lvert x\rvert \le \lvert z\rvert`$ and $`\lvert y\rvert \le \lvert z\rvert`$, where $`z = x + iy`$: Lang's first inequality on p.
  - [`cabs_le_abs_re_add_abs_im`](#decl-cabs-le-abs-re-add-abs-im): $`\lvert z\rvert \le \lvert x\rvert + \lvert y\rvert`$: Lang's second inequality on p.
- [Discs and open sets (p. 17)](#discs-and-open-sets-p-17)
  - [`disc`](#decl-disc): The open disc $`D(\alpha, r)`$: the $`z`$ with $`\lvert z - \alpha\rvert < r`$.
  - [`closedDisc`](#decl-closeddisc): The closed disc $`\bar D(\alpha, r)`$: the $`z`$ with $`\lvert z - \alpha\rvert \le r`$.
  - [`center_mem_disc`](#decl-center-mem-disc): The centre lies in its own disc.
  - [`closedUnitDisc_eq`](#decl-closedunitdisc-eq): The closed unit disc of §3 is $`\bar D(0, 1)`$.
  - [`IsOpenSet`](#decl-isopenset): $`U`$ is **open** if every point of $`U`$ is the centre of some disc contained in $`U`$.
  - [`isOpenSet_upperHalfPlane`](#decl-isopenset-upperhalfplane): **Example.** The upper half plane $`y > 0`$ is open: around a point $`\alpha`$ with $`\mathrm{Im}\,\alpha > 0`$, the disc of radius $`\mathrm{Im}\,\alpha`$ stays in the half plane, because
  - [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant): **Example.** The open first quadrant $`x > 0`$, $`y > 0`$ is open: use the disc of radius $`\min(\mathrm{Re}\,\alpha, \mathrm{Im}\,\alpha)`$.
  - [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant): **Example.** The closed first quadrant $`x \ge 0`$, $`y \ge 0`$ is *not* open: every disc around $`0`$ contains the negative real number $`-r/2`$.
- [Boundary, adherent and interior points (pp. 18–19)](#boundary-adherent-and-interior-points-pp-18-19)
  - [`IsBoundaryPt`](#decl-isboundarypt): $`\alpha`$ is a **boundary point** of $`S`$ if every disc around $`\alpha`$ contains points of $`S`$ and points not in $`S`$.
  - [`IsAdherent`](#decl-isadherent): $`\alpha`$ is **adherent** to $`S`$ if every disc around $`\alpha`$ contains a point of $`S`$.
  - [`IsInteriorPt`](#decl-isinteriorpt): $`\alpha`$ is an **interior point** of $`S`$ if some disc around $`\alpha`$ lies in $`S`$.
  - [`isAdherent_iff`](#decl-isadherent-iff): "Thus an adherent point can be a boundary point or an interior point of $`S`$." If no disc around $`\alpha`$ lies inside $`S`$, every disc contains a point outside $`S`$.
  - [`IsClosedSet`](#decl-isclosedset): $`S`$ is **closed** if it contains all its boundary points.
  - [`mem_of_isAdherent`](#decl-mem-of-isadherent): A closed set contains every point adherent to it: such a point is a boundary point or an interior point, and either way it lies in $`S`$.
  - [`isOpenSet_compl`](#decl-isopenset-compl): "The complement of a closed set is then open." A point $`\alpha`$ outside $`S`$ is not a boundary point, so some disc around it misses $`S`$.
  - [`closureOf`](#decl-closureof): The **closure** $`\bar S`$: $`S`$ together with its boundary points.
  - [`mem_closureOf_iff`](#decl-mem-closureof-iff): The closure consists exactly of the points adherent to $`S`$.
  - [`IsBoundedSet`](#decl-isboundedset): $`S`$ is **bounded** if $`\lvert z\rvert \le B`$ for all $`z \in S`$, for some $`B > 0`$.
- [Limits and continuity (pp. 19–20)](#limits-and-continuity-pp-19-20)
  - [`HasLimit`](#decl-haslimit): $`\lim_{z \to \alpha,\, z \in S} f(z) = w`$: given $`\varepsilon > 0`$ there is $`\delta > 0`$ such that $`\lvert f(z) - w\rvert < \varepsilon`$ whenever $`z \in S`$ and $`\lvert z - \alpha\rvert < \delta`$.
  - [`ContinuousAt'`](#decl-continuousat): $`f`$ is **continuous at** $`\alpha \in S`$ if $`\lim_{z \to \alpha} f(z) = f(\alpha)`$.
  - [`ContinuousOn'`](#decl-continuouson): $`f`$ is **continuous on** $`S`$ if it is continuous at every point of $`S`$.
  - [`SeqLim`](#decl-seqlim): $`\lim_{n \to \infty} z_n = w`$: given $`\varepsilon > 0`$ there is $`N`$ with $`\lvert z_n - w\rvert < \varepsilon`$ for all $`n \ge N`$.
  - [`SeqLim.unique`](#decl-seqlim-unique): A sequence has at most one limit: if $`z_n \to w`$ and $`z_n \to w'`$, then $`\lvert w - w'\rvert \le \lvert w - z_n\rvert + \lvert z_n - w'\rvert`$ is as small as we like.
  - [`SeqLim.comp_continuousAt`](#decl-seqlim-comp-continuousat): **Continuity and sequences.** If $`f`$ is continuous at $`v`$ and $`z_n \to v`$ with all $`z_n \in S`$, then $`f(z_n) \to f(v)`$.
  - [`SeqLim.comp_strictMono`](#decl-seqlim-comp-strictmono): A subsequence $`z_{\varphi(0)}, z_{\varphi(1)}, \dots`$ (with $`\varphi(0) < \varphi(1) < \cdots`$) has the same limit, since $`\varphi(k) \ge k`$.
  - [`Reals.SeqTendsto.comp_strictMono`](#decl-reals-seqtendsto-comp-strictmono): The same for real sequences.
  - [`SeqLim.add`](#decl-seqlim-add): **Limits of sums.** If $`z_n \to w`$ and $`z'_n \to w'`$ then $`z_n + z'_n \to w + w'`$.
- [Cauchy sequences (p. 20)](#cauchy-sequences-p-20)
  - [`IsCauchySeq`](#decl-iscauchyseq): $`\{z_n\}`$ is a **Cauchy sequence**: given $`\varepsilon > 0`$ there is $`N`$ with $`\lvert z_m - z_n\rvert < \varepsilon`$ for all $`m, n \ge N`$.
  - [`isCauchySeq_iff`](#decl-iscauchyseq-iff): A complex sequence is Cauchy exactly when its real and imaginary parts are, because
  - [`seqLim_of_re_im`](#decl-seqlim-of-re-im): If the real and imaginary parts converge, to $`a`$ and $`b`$, then $`z_n \to a + bi`$.
  - [`IsCauchySeq.exists_seqLim`](#decl-iscauchyseq-exists-seqlim): **Complex Cauchy sequences converge**, because real ones do.
- [Compact sets (pp. 21–22)](#compact-sets-pp-21-22)
  - [`IsAccumPt`](#decl-isaccumpt): $`v`$ is a **point of accumulation** of $`\{z_n\}`$ if for every $`\varepsilon > 0`$ there are infinitely many $`n`$ with $`\lvert z_n - v\rvert < \varepsilon`$.
  - [`IsAccumPtSet`](#decl-isaccumptset): $`v`$ is a **point of accumulation of a set** $`S`$ if every disc around $`v`$ contains infinitely many elements of $`S`$.
  - [`IsAccumPtSet.isAdherent`](#decl-isaccumptset-isadherent): "In particular, a point of accumulation of $`S`$ is adherent to $`S`$."
  - [`IsCompactSet`](#decl-iscompactset): $`S`$ is **compact** if every sequence of elements of $`S`$ has a point of accumulation in $`S`$.
  - [`IsAccumPt.exists_subseq`](#decl-isaccumpt-exists-subseq): A point of accumulation is the limit of a subsequence.
  - [`isAccumPt_of_subseq`](#decl-isaccumpt-of-subseq): Conversely, the limit of a subsequence is a point of accumulation.
  - [`IsAccumPt.eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim): A convergent sequence has only one point of accumulation, its limit: a subsequence converging to $`v`$ also converges to the limit $`w`$, and limits are unique.
  - [`IsAdherent.exists_seq`](#decl-isadherent-exists-seq): A point adherent to $`S`$ is the limit of a sequence in $`S`$: choose $`z_n \in S`$ with $`\lvert z_n - \alpha\rvert < 1/(n+1)`$.
- [Theorem 4.1: compact means closed and bounded (p. 22)](#theorem-4-1-compact-means-closed-and-bounded-p-22)
  - [`isCompactSet_iff`](#decl-iscompactset-iff): **Theorem 4.1.** A set of complex numbers is compact if and only if it is closed and bounded.
- [Theorems 4.2–4.5 (pp. 22–24)](#theorems-4-2-4-5-pp-22-24)
  - [`IsCompactSet.nonempty_iInter`](#decl-iscompactset-nonempty-iinter): **Theorem 4.2.** Let $`S`$ be compact and $`S_0 \supset S_1 \supset \cdots`$ nonempty closed subsets of $`S`$.
  - [`IsCompactSet.image`](#decl-iscompactset-image): **Theorem 4.3.** The image of a compact set under a continuous function is compact.
  - [`IsCompactSet.exists_max`](#decl-iscompactset-exists-max): **Theorem 4.4.** A continuous real-valued function on a nonempty compact set has a maximum.
  - [`IsCompactSet.uniformContinuous`](#decl-iscompactset-uniformcontinuous): **Theorem 4.5.** A continuous function on a compact set is uniformly continuous: given $`\varepsilon`$ there is $`\delta`$ such that $`\lvert f(z) - f(w)\rvert < \varepsilon`$ whenever $`z, w \in S`$ and $`\lvert z - w\rvert < \delta`$.
- [Theorems 4.8 and 4.9: finite coverings (pp. 25–26)](#theorems-4-8-and-4-9-finite-coverings-pp-25-26)
  - [`IsCompactSet.finite_disc_cover`](#decl-iscompactset-finite-disc-cover): **Theorem 4.8.** A compact set is covered by finitely many open discs of any given radius $`r > 0`$.
  - [`IsCompactSet.finite_subcover`](#decl-iscompactset-finite-subcover): **Theorem 4.9 (Heine–Borel).** Every open covering of a compact set has a finite subcovering.

<pre>
<b>module</b>

<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Ch01.S03_ComplexValuedFunctions
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>open</b> <b>scoped</b> algebraMap

<b>namespace</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>namespace</b> LangComplex

<b>variable</b> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="S01_Definition.md#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>]
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="distances"></a>

## Distances

Facts about $`\lvert z - w\rvert`$ that Lang uses without comment. Each follows from §1.

<a id="decl-cabs-sub-comm"></a>

$`\lvert z - w\rvert = \lvert w - z\rvert`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : C">w</span> - <span title="z : C">z</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ cabs (z - w) = cabs (w - z)</i>
  rw [← <a href="S01_Definition.md#decl-cabs-neg" title="LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z">cabs_neg</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L401" title="neg_sub {α : Type u_1} [SubtractionMonoid α] (a b : α) : -(a - b) = b - a">neg_sub</a>]
  <i>-- after rewriting with `← cabs_neg`:</i>
  <i>--   ⊢ cabs (-(z - w)) = cabs (w - z)</i>
  <i>-- after rewriting with `neg_sub`:</i>
  <i>--   ⊢ cabs (w - z) = cabs (w - z)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`cabs_neg`](S01_Definition.md#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z")<br>**Used by:** [`unique`](#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`uniformContinuous`](#decl-iscompactset-uniformcontinuous "LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε > 0 → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r"), [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w")</sub>

<a id="decl-dist-triangle"></a>

The triangle inequality for distances,
```math
\lvert a - c\rvert \le \lvert a - b\rvert + \lvert b - c\rvert.
```
This is Theorem 1.2 applied to $`(a - b) + (b - c)`$.

<pre>
<b>theorem</b> <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> (<span title="a : C">a</span> <span title="b : C">b</span> <span title="c : C">c</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="a : C">a</span> - <span title="c : C">c</span>) ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="a : C">a</span> - <span title="b : C">b</span>) + <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="b : C">b</span> - <span title="c : C">c</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b c : C</i>
  <i>-- ⊢ cabs (a - c) ≤ cabs (a - b) + cabs (b - c)</i>
  <b>have</b> <span title="h : cabs (a - b + (b - c)) ≤ cabs (a - b) + cabs (b - c)">h</span> := <a href="S01_Definition.md#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> (<span title="a : C">a</span> - <span title="b : C">b</span>) (<span title="b : C">b</span> - <span title="c : C">c</span>)
  <i>-- h : cabs (a - b + (b - c)) ≤ cabs (a - b) + cabs (b - c)</i>
  <i>-- ⊢ cabs (a - c) ≤ cabs (a - b) + cabs (b - c)</i>
  rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L738" title="sub_add_sub_cancel {G : Type u_3} [AddGroup G] (a b c : G) : a - b + (b - c) = a - c">sub_add_sub_cancel</a>] <b>at</b> <span title="h : cabs (a - b + (b - c)) ≤ cabs (a - b) + cabs (b - c)">h</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`triangle`](S01_Definition.md#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")<br>**Used by:** [`unique`](#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`uniformContinuous`](#decl-iscompactset-uniformcontinuous "LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε > 0 → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r"), [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w")</sub>

<a id="decl-cabs-le-cabs-sub-add"></a>

$`\lvert z\rvert \le \lvert z - w\rvert + \lvert w\rvert`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w">cabs_le_cabs_sub_add</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) + <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ cabs z ≤ cabs (z - w) + cabs w</i>
  <b>have</b> <span title="h : cabs (z - w + w) ≤ cabs (z - w) + cabs w">h</span> := <a href="S01_Definition.md#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) <span title="w : C">w</span>
  <i>-- h : cabs (z - w + w) ≤ cabs (z - w) + cabs w</i>
  <i>-- ⊢ cabs z ≤ cabs (z - w) + cabs w</i>
  rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L88" title="sub_add_cancel {G : Type u_1} [AddGroup G] (a b : G) : a - b + b = a">sub_add_cancel</a>] <b>at</b> <span title="h : cabs (z - w + w) ≤ cabs (z - w) + cabs w">h</span>
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t">re_ofReal</a> (<span title="t : ℝ">t</span> : ℝ) : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) = <span title="t : ℝ">t</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- t : ℝ</i>
  <i>-- ⊢ re ↑t = t</i>
  <b>have</b> <span title="h : ↑t = ↑t + ↑0 * i">h</span> : (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) = (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- h : ↑t = ↑t + ↑0 * i</i>
  <i>-- ⊢ re ↑t = t</i>
  rw [<span title="h : ↑t = ↑t + ↑0 * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ re (↑t + ↑0 * i) = t</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ t = t</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0">im_ofReal</a> (<span title="t : ℝ">t</span> : ℝ) : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) = 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- t : ℝ</i>
  <i>-- ⊢ im ↑t = 0</i>
  <b>have</b> <span title="h : ↑t = ↑t + ↑0 * i">h</span> : (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) = (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- h : ↑t = ↑t + ↑0 * i</i>
  <i>-- ⊢ im ↑t = 0</i>
  rw [<span title="h : ↑t = ↑t + ↑0 * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ im (↑t + ↑0 * i) = 0</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ 0 = 0</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>`cabs_le_cabs_sub_add` **About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`triangle`](S01_Definition.md#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")<br>**Used by:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`mul`](S05_ComplexDifferentiability.md#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀")</sub>

<sub>`re_ofReal` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a")<br>**Used by:** [`cabs_ofReal`](#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}")</sub>

<sub>`im_ofReal` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")<br>**Used by:** [`cabs_ofReal`](#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}")</sub>

<a id="decl-cabs-ofreal"></a>

A real number's absolute value as a complex number is its usual absolute value.

<pre>
<b>theorem</b> <a href="#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a> (<span title="t : ℝ">t</span> : ℝ) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) = |<span title="t : ℝ">t</span>| := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- t : ℝ</i>
  <i>-- ⊢ cabs ↑t = |t|</i>
  rw [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t">re_ofReal</a>, <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0">im_ofReal</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L217" title="zero_pow {M₀ : Type u_1} [MonoidWithZero M₀] {n : ℕ} : n ≠ 0 → 0 ^ n = 0">zero_pow</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/NeZero.lean#L37" title="two_ne_zero {α : Type u_2} [Zero α] [OfNat α 2] [NeZero 2] : 2 ≠ 0">two_ne_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L188" title="Real.sqrt_sq_eq_abs (x : ℝ) : √(x ^ 2) = |x|">Real.sqrt_sq_eq_abs</a>]
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re ↑t ^ 2 + im ↑t ^ 2) = |t|</i>
  <i>-- after rewriting with `re_ofReal`:</i>
  <i>--   ⊢ √(t ^ 2 + im ↑t ^ 2) = |t|</i>
  <i>-- after rewriting with `im_ofReal`:</i>
  <i>--   ⊢ √(t ^ 2 + 0 ^ 2) = |t|</i>
  <i>-- after rewriting with `zero_pow two_ne_zero`:</i>
  <i>--   ⊢ √(t ^ 2 + 0) = |t|</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   ⊢ √(t ^ 2) = |t|</i>
  <i>-- after rewriting with `Real.sqrt_sq_eq_abs`:</i>
  <i>--   ⊢ |t| = |t|</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (0 : <span title="C : Type u_1">C</span>) = 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ cabs 0 = 0</i>
  <b>have</b> <span title="h : cabs ↑0 = |0|">h</span> := <a href="#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a> (C := <span title="C : Type u_1">C</span>) 0
  <i>-- h : cabs ↑0 = |0|</i>
  <i>-- ⊢ cabs 0 = 0</i>
  rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L122" title="algebraMap.coe_zero {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑0 = 0">algebraMap.coe_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>] <b>at</b> <span title="h : cabs ↑0 = |0|">h</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>`cabs_ofReal` **About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_ofReal`](#decl-cabs-le-cabs-sub-add "LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t"), [`im_ofReal`](#decl-cabs-le-cabs-sub-add "LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0")<br>**Used by:** [`cabs_zero`](#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}"), [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v"), [`cabs_one`](S05_ComplexDifferentiability.md#decl-cabs-one "LangComplex.cabs_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 1 = 1"), [`isAdherent_ne_zero`](S05_ComplexDifferentiability.md#decl-isadherent-ne-zero "LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0")</sub>

<sub>`cabs_zero` **About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`cabs_ofReal`](#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|")</sub>

<details><summary><sub><code>cabs_zero</code> <b>Used by</b> (7)</sub></summary>

<sub>[`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r"), [`mul_ne_zero'`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0"), [`const`](S05_ComplexDifferentiability.md#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`tendsto`](S05_ComplexDifferentiability.md#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`hasDeriv_iff_exists_phi`](S05_ComplexDifferentiability.md#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

</details>

<a id="decl-eq-zero-of-cabs-eq-zero"></a>

$`\lvert z\rvert = 0`$ only for $`z = 0`$.

<pre>
<b>theorem</b> <a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="h : cabs z = 0">h</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> = 0) : <span title="z : C">z</span> = 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- h : cabs z = 0</i>
  <i>-- ⊢ z = 0</i>
  <b>have</b> <span title="hsq : re z ^ 2 + im z ^ 2 = 0">hsq</span> : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2 = 0 := <b>by</b> rw [← <a href="S01_Definition.md#decl-cabs-sq" title="LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2">cabs_sq</a>, <span title="h : cabs z = 0">h</span>]; ring
  <i>-- hsq : re z ^ 2 + im z ^ 2 = 0</i>
  <i>-- ⊢ z = 0</i>
  <b>have</b> <span title="hre : re z = 0">hre</span> : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> = 0 := <b>by</b> nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)]
  <i>-- hre : re z = 0</i>
  <i>-- ⊢ z = 0</i>
  <b>have</b> <span title="him : im z = 0">him</span> : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> = 0 := <b>by</b> nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)]
  <i>-- him : im z = 0</i>
  <i>-- ⊢ z = 0</i>
  rw [<a href="S01_Definition.md#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span>, <span title="hre : re z = 0">hre</span>, <span title="him : im z = 0">him</span>]
  <i>-- after rewriting with `re_add_im z`:</i>
  <i>--   ⊢ ↑(re z) + ↑(im z) * i = 0</i>
  <i>-- after rewriting with `hre`:</i>
  <i>--   ⊢ ↑0 + ↑(im z) * i = 0</i>
  <i>-- after rewriting with `him`:</i>
  <i>--   ⊢ ↑0 + ↑0 * i = 0</i>
  push_cast
  <i>-- ⊢ 0 + 0 * i = 0</i>
  ring
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> - <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ re (z - w) = re z - re w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.2780831658._hygCtx._hyg.41 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ re (↑a + ↑b * i - w) = re (↑a + ↑b * i) - re w</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.2780831658._hygCtx._hyg.47 : w = ↑c + ↑d * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ re (↑a + ↑b * i - (↑c + ↑d * i)) = re (↑a + ↑b * i) - re (↑c + ↑d * i)</i>
  <b>have</b> <span title="h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i">h</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + <span title="b : ℝ">b</span> * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> - (<span title="c : ℝ">c</span> + <span title="d : ℝ">d</span> * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = ((<span title="a : ℝ">a</span> - <span title="c : ℝ">c</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="b : ℝ">b</span> - <span title="d : ℝ">d</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    push_cast; ring
  <i>-- h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i</i>
  <i>-- ⊢ re (↑a + ↑b * i - (↑c + ↑d * i)) = re (↑a + ↑b * i) - re (↑c + ↑d * i)</i>
  rw [<span title="h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ re (↑(a - c) + ↑(b - d) * i) = re (↑a + ↑b * i) - re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a - c = re (↑a + ↑b * i) - re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a - c = a - re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a - c = a - c</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> - <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ im (z - w) = im z - im w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.779437578._hygCtx._hyg.41 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ im (↑a + ↑b * i - w) = im (↑a + ↑b * i) - im w</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.779437578._hygCtx._hyg.47 : w = ↑c + ↑d * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ im (↑a + ↑b * i - (↑c + ↑d * i)) = im (↑a + ↑b * i) - im (↑c + ↑d * i)</i>
  <b>have</b> <span title="h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i">h</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + <span title="b : ℝ">b</span> * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> - (<span title="c : ℝ">c</span> + <span title="d : ℝ">d</span> * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = ((<span title="a : ℝ">a</span> - <span title="c : ℝ">c</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="b : ℝ">b</span> - <span title="d : ℝ">d</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    push_cast; ring
  <i>-- h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i</i>
  <i>-- ⊢ im (↑a + ↑b * i - (↑c + ↑d * i)) = im (↑a + ↑b * i) - im (↑c + ↑d * i)</i>
  rw [<span title="h : ↑a + ↑b * i - (↑c + ↑d * i) = ↑(a - c) + ↑(b - d) * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ im (↑(a - c) + ↑(b - d) * i) = im (↑a + ↑b * i) - im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b - d = im (↑a + ↑b * i) - im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b - d = b - im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b - d = b - d</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>`eq_zero_of_cabs_eq_zero` **About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_add_im`](S01_Definition.md#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`cabs_sq`](S01_Definition.md#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2")</sub>

<details><summary><sub><code>eq_zero_of_cabs_eq_zero</code> <b>Used by</b> (7)</sub></summary>

<sub>[`unique`](#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`mul_ne_zero'`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`isOpenSet_ne_zero`](S05_ComplexDifferentiability.md#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<sub>`re_sub` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a")<br>**Used by:** [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<sub>`im_sub` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")<br>**Used by:** [`isOpenSet_upperHalfPlane`](#decl-isopenset-upperhalfplane "LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < im z}"), [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<a id="decl-abs-re-le-cabs"></a>

$`\lvert x\rvert \le \lvert z\rvert`$ and $`\lvert y\rvert \le \lvert z\rvert`$, where
$`z = x + iy`$: Lang's first inequality on p. 20.

<pre>
<b>theorem</b> <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : |<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>| ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L245" title="Real.abs_le_sqrt {x y : ℝ} (h : x ^ 2 ≤ y) : |x| ≤ √y">Real.abs_le_sqrt</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean#L367" title="le_add_of_nonneg_right {α : Type u_1} {a b : α} [AddZeroClass α] [LE α] [AddLeftMono α] (h : 0 ≤ b) : a ≤ a + b">le_add_of_nonneg_right</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> _))

<b>theorem</b> <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : |<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>| ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L245" title="Real.abs_le_sqrt {x y : ℝ} (h : x ^ 2 ≤ y) : |x| ≤ √y">Real.abs_le_sqrt</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean#L375" title="le_add_of_nonneg_left {α : Type u_1} {a b : α} [AddZeroClass α] [LE α] [AddRightMono α] (h : 0 ≤ b) : a ≤ b + a">le_add_of_nonneg_left</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> _))
</pre>

<sub>`abs_re_le_cabs` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used by:** [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<sub>`abs_im_le_cabs` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used by:** [`isOpenSet_upperHalfPlane`](#decl-isopenset-upperhalfplane "LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < im z}"), [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<a id="decl-cabs-le-abs-re-add-abs-im"></a>

$`\lvert z\rvert \le \lvert x\rvert + \lvert y\rvert`$: Lang's second inequality on
p. 20.

<pre>
<b>theorem</b> <a href="#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ≤ |<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>| + |<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>| := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ cabs z ≤ |re z| + |im z|</i>
  rw [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L180" title="Real.sqrt_sq {x : ℝ} (h : 0 ≤ x) : √(x ^ 2) = x">Real.sqrt_sq</a> (<b>by</b> positivity : 0 ≤ |<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>| + |<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>|)]
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re z ^ 2 + im z ^ 2) ≤ |re z| + |im z|</i>
  <i>-- after rewriting with `← Real.sqrt_sq (by positivity : 0 ≤ |re z| + |im z|)`:</i>
  <i>--   ⊢ √(re z ^ 2 + im z ^ 2) ≤ √((|re z| + |im z|) ^ 2)</i>
  apply <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L208" title="Real.sqrt_le_sqrt {x y : ℝ} (h : x ≤ y) : √x ≤ √y">Real.sqrt_le_sqrt</a>
  <i>-- ⊢ re z ^ 2 + im z ^ 2 ≤ (|re z| + |im z|) ^ 2</i>
  nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Abs.lean#L84" title="sq_abs {α : Type u_1} [Ring α] [LinearOrder α] (a : α) : |a| ^ 2 = a ^ 2">sq_abs</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Abs.lean#L84" title="sq_abs {α : Type u_1} [Ring α] [LinearOrder α] (a : α) : |a| ^ 2 = a ^ 2">sq_abs</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L107" title="abs_nonneg {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] [AddRightMono α] (a : α) : 0 ≤ |a|">abs_nonneg</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L107" title="abs_nonneg {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] [AddRightMono α] (a : α) : 0 ≤ |a|">abs_nonneg</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used by:** [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="discs-and-open-sets-p-17"></a>

## Discs and open sets (p. 17)

<a id="decl-disc"></a>

The open disc $`D(\alpha, r)`$: the $`z`$ with $`\lvert z - \alpha\rvert < r`$.

<pre>
<b>def</b> <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) (<span title="r : ℝ">r</span> : ℝ) : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span> := {<span title="z : C">z</span> | <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>) &lt; <span title="r : ℝ">r</span>}
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used to build:** [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop"), [`IsBoundaryPt`](#decl-isboundarypt "LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsInteriorPt`](#decl-isinteriorpt "LangComplex.IsInteriorPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsAccumPtSet`](#decl-isaccumptset "LangComplex.IsAccumPtSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (v : C) : Prop") · **Results about it:** [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r")</sub>

<a id="decl-closeddisc"></a>

The closed disc $`\bar D(\alpha, r)`$: the $`z`$ with $`\lvert z - \alpha\rvert \le r`$.

<pre>
<b>def</b> <a href="#decl-closeddisc" title="LangComplex.closedDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">closedDisc</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) (<span title="r : ℝ">r</span> : ℝ) : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span> := {<span title="z : C">z</span> | <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>) ≤ <span title="r : ℝ">r</span>}

<b>theorem</b> <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a> {<span title="α : C">α</span> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>} {<span title="r : ℝ">r</span> : ℝ} : <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span> ↔ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>) &lt; <span title="r : ℝ">r</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L1028" title="Iff.rfl {a : Prop} : a ↔ a">Iff.rfl</a>
</pre>

<sub>`closedDisc` **Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Unfolded by:** [`closedUnitDisc_eq`](#decl-closedunitdisc-eq "LangComplex.closedUnitDisc_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : closedUnitDisc = closedDisc 0 1") · **Results about it:** [`closedUnitDisc_eq`](#decl-closedunitdisc-eq "LangComplex.closedUnitDisc_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : closedUnitDisc = closedDisc 0 1")</sub>

<sub>`mem_disc` **About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")</sub>

<details><summary><sub><code>mem_disc</code> <b>Used by</b> (13)</sub></summary>

<sub>[`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r"), [`isOpenSet_upperHalfPlane`](#decl-isopenset-upperhalfplane "LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < im z}"), [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}"), [`exists_seq`](#decl-isadherent-exists-seq "LangComplex.IsAdherent.exists_seq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {α : C} (h : IsAdherent S α) : ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r"), [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`isAdherent_ne_zero`](S05_ComplexDifferentiability.md#decl-isadherent-ne-zero "LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0"), [`isOpenSet_ne_zero`](S05_ComplexDifferentiability.md#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<a id="decl-center-mem-disc"></a>

The centre lies in its own disc.

<pre>
<b>theorem</b> <a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) {<span title="r : ℝ">r</span> : ℝ} (<span title="hr : 0 &lt; r">hr</span> : 0 &lt; <span title="r : ℝ">r</span>) : <span title="α : C">α</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α : C</i>
  <i>-- r : ℝ</i>
  <i>-- hr : 0 &lt; r</i>
  <i>-- ⊢ α ∈ disc α r</i>
  rw [<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
  <i>-- after rewriting with `mem_disc`:</i>
  <i>--   ⊢ cabs (α - α) &lt; r</i>
  <i>-- after rewriting with `sub_self`:</i>
  <i>--   ⊢ cabs 0 &lt; r</i>
  <i>-- after rewriting with `cabs_zero`:</i>
  <i>--   ⊢ 0 &lt; r</i>
  exact <span title="hr : 0 &lt; r">hr</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C") · **Uses:** [`cabs_zero`](#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α"), [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`mem_closureOf_iff`](#decl-mem-closureof-iff "LangComplex.mem_closureOf_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α")</sub>

<a id="decl-closedunitdisc-eq"></a>

The closed unit disc of §3 is $`\bar D(0, 1)`$.

<pre>
<b>theorem</b> <a href="#decl-closedunitdisc-eq" title="LangComplex.closedUnitDisc_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : closedUnitDisc = closedDisc 0 1">closedUnitDisc_eq</a> : (<a href="S03_ComplexValuedFunctions.md#decl-closedunitdisc" title="LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C">closedUnitDisc</a> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) = <a href="#decl-closeddisc" title="LangComplex.closedDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">closedDisc</a> 0 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ closedUnitDisc = closedDisc 0 1</i>
  ext <span title="z : C">z</span>
  <i>-- z : C</i>
  <i>-- ⊢ z ∈ closedUnitDisc ↔ z ∈ closedDisc 0 1</i>
  change <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ≤ 1 ↔ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - 0) ≤ 1
  <i>-- ⊢ cabs z ≤ 1 ↔ cabs (z - 0) ≤ 1</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`closedUnitDisc`](S03_ComplexValuedFunctions.md#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C"), [`closedDisc`](#decl-closeddisc "LangComplex.closedDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C") · **Unfolds:** [`closedUnitDisc`](S03_ComplexValuedFunctions.md#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C"), [`closedDisc`](#decl-closeddisc "LangComplex.closedDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")</sub>

<a id="decl-isopenset"></a>

$`U`$ is **open** if every point of $`U`$ is the centre of some disc contained in $`U`$.

<pre>
<b>def</b> <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> (<span title="U : Set C">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="α : C">α</span> ∈ <span title="U : Set C">U</span>, ∃ <span title="r : ℝ">r</span> &gt; 0, <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span> ⊆ <span title="U : Set C">U</span>
</pre>

<sub>**Built from:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")<br>**Used to build:** [`IsHolomorphicIso`](S05_ComplexDifferentiability.md#decl-isholomorphiciso "LangComplex.IsHolomorphicIso {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U V : Set C) : Prop")</sub>

<details><summary><sub><b>Results about it</b> (7)</sub></summary>

<sub>[`isOpenSet_upperHalfPlane`](#decl-isopenset-upperhalfplane "LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < im z}"), [`isOpenSet_firstQuadrant`](#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`not_isOpenSet_closedQuadrant`](#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}"), [`isOpenSet_compl`](#decl-isopenset-compl "LangComplex.isOpenSet_compl {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) : IsOpenSet Sᶜ"), [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i"), [`isOpenSet_ne_zero`](S05_ComplexDifferentiability.md#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<a id="decl-isopenset-upperhalfplane"></a>

**Example.** The upper half plane $`y > 0`$ is open: around a point $`\alpha`$ with
$`\mathrm{Im}\,\alpha > 0`$, the disc of radius $`\mathrm{Im}\,\alpha`$ stays in the half
plane, because
```math
\lvert\mathrm{Im}\,z - \mathrm{Im}\,\alpha\rvert \le \lvert z - \alpha\rvert.
```

<pre>
<b>theorem</b> <a href="#decl-isopenset-upperhalfplane" title="LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 &lt; im z}">isOpenSet_upperHalfPlane</a> : <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | 0 &lt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>} := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ IsOpenSet {z | 0 &lt; im z}</i>
  intro <span title="α : C">α</span> <span title="hα : α ∈ {z | 0 &lt; im z}">hα</span>
  <i>-- α : C</i>
  <i>-- hα : α ∈ {z | 0 &lt; im z}</i>
  <i>-- ⊢ ∃ r &gt; 0, disc α r ⊆ {z | 0 &lt; im z}</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>, <span title="hα : α ∈ {z | 0 &lt; im z}">hα</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc α (im α)">hz</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- hz : z ∈ disc α (im α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; im z}</i>
  <b>have</b> <span title="h : |im (z - α)| ≤ cabs (z - α)">h</span> := <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>)
  <i>-- h : |im (z - α)| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; im z}</i>
  rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>] <b>at</b> <span title="h : |im (z - α)| ≤ cabs (z - α)">h</span>
  <i>-- h : |im z - im α| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; im z}</i>
  change 0 &lt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>
  <i>-- ⊢ 0 &lt; im z</i>
  <b>have</b> <span title="this : cabs (z - α) &lt; im α"></span>:= <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mp <span title="hz : z ∈ disc α (im α)">hz</span>
  <i>-- this : cabs (z - α) &lt; im α</i>
  <i>-- ⊢ 0 &lt; im z</i>
  linarith only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Abs.lean#L61" title="abs_le {G : Type u_1} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {a b : G} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b">abs_le</a>.mp (<span title="h : |im z - im α| ≤ cabs (z - α)">h</span>.trans <span title="this : cabs (z - α) &lt; im α">this</span>.le), <span title="this : cabs (z - α) &lt; im α">this</span>, <span title="h : |im z - im α| ≤ cabs (z - α)">h</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L239" title="neg_abs_le {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] (a : α) : -|a| ≤ a">neg_abs_le</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> - <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>)]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop") · **Uses:** [`im_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_im_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")</sub>

<a id="decl-isopenset-firstquadrant"></a>

**Example.** The open first quadrant $`x > 0`$, $`y > 0`$ is open: use the disc of radius
$`\min(\mathrm{Re}\,\alpha, \mathrm{Im}\,\alpha)`$.

<pre>
<b>theorem</b> <a href="#decl-isopenset-firstquadrant" title="LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 &lt; re z ∧ 0 &lt; im z}">isOpenSet_firstQuadrant</a> : <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | 0 &lt; <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ∧ 0 &lt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>} := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ IsOpenSet {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  rintro <span title="α : C">α</span> ⟨<span title="hx : 0 &lt; re α">hx</span>, <span title="hy : 0 &lt; im α">hy</span>⟩
  <i>-- α : C</i>
  <i>-- hx : 0 &lt; re α</i>
  <i>-- hy : 0 &lt; im α</i>
  <i>-- ⊢ ∃ r &gt; 0, disc α r ⊆ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span>) (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hx : 0 &lt; re α">hx</span> <span title="hy : 0 &lt; im α">hy</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc α (min (re α) (im α))">hz</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- hz : z ∈ disc α (min (re α) (im α))</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  <b>have</b> <span title="hd : cabs (z - α) &lt; min (re α) (im α)">hd</span> := <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mp <span title="hz : z ∈ disc α (min (re α) (im α))">hz</span>
  <i>-- hd : cabs (z - α) &lt; min (re α) (im α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  <b>have</b> <span title="h1 : |re (z - α)| ≤ cabs (z - α)">h1</span> := <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>)
  <i>-- h1 : |re (z - α)| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  <b>have</b> <span title="h2 : |im (z - α)| ≤ cabs (z - α)">h2</span> := <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>)
  <i>-- h2 : |im (z - α)| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>] <b>at</b> <span title="h1 : |re (z - α)| ≤ cabs (z - α)">h1</span>
  <i>-- h1 : |re z - re α| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>] <b>at</b> <span title="h2 : |im (z - α)| ≤ cabs (z - α)">h2</span>
  <i>-- h2 : |im z - im α| ≤ cabs (z - α)</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  <b>have</b> <span title="m1 : min (re α) (im α) ≤ re α">m1</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span>) (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>)
  <i>-- m1 : min (re α) (im α) ≤ re α</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  <b>have</b> <span title="m2 : min (re α) (im α) ≤ im α">m2</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span>) (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>)
  <i>-- m2 : min (re α) (im α) ≤ im α</i>
  <i>-- ⊢ z ∈ {z | 0 &lt; re z ∧ 0 &lt; im z}</i>
  constructor
  <i>-- case left</i>
  <i>-- ⊢ 0 &lt; re z</i>
  <i>--</i>
  <i>-- case right</i>
  <i>-- ⊢ 0 &lt; im z</i>
  · linarith only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L239" title="neg_abs_le {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] (a : α) : -|a| ≤ a">neg_abs_le</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> - <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span>), <span title="h1 : |re z - re α| ≤ cabs (z - α)">h1</span>, <span title="hd : cabs (z - α) &lt; min (re α) (im α)">hd</span>, <span title="m1 : min (re α) (im α) ≤ re α">m1</span>]
    <i>-- ✓ goal closed</i>
  · linarith only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L239" title="neg_abs_le {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] (a : α) : -|a| ≤ a">neg_abs_le</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> - <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>), <span title="h2 : |im z - im α| ≤ cabs (z - α)">h2</span>, <span title="hd : cabs (z - α) &lt; min (re α) (im α)">hd</span>, <span title="m2 : min (re α) (im α) ≤ im α">m2</span>]
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop") · **Uses:** [`re_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_re_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")</sub>

<a id="decl-not-isopenset-closedquadrant"></a>

**Example.** The closed first quadrant $`x \ge 0`$, $`y \ge 0`$ is *not* open: every
disc around $`0`$ contains the negative real number $`-r/2`$.

<pre>
<b>theorem</b> <a href="#decl-not-isopenset-closedquadrant" title="LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}">not_isOpenSet_closedQuadrant</a> : ¬ <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | 0 ≤ <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ∧ 0 ≤ <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>} := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}</i>
  intro <span title="h : IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}">h</span>
  <i>-- h : IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h0 : 0 ∈ {z | 0 ≤ re z ∧ 0 ≤ im z}">h0</span> : (0 : <span title="C : Type u_1">C</span>) ∈ {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | 0 ≤ <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ∧ 0 ≤ <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>} := <b>by</b>
    change 0 ≤ <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (0 : <span title="C : Type u_1">C</span>) ∧ 0 ≤ <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (0 : <span title="C : Type u_1">C</span>)
    <i>-- ⊢ 0 ≤ re 0 ∧ 0 ≤ im 0</i>
    rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L122" title="algebraMap.coe_zero {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑0 = 0">algebraMap.coe_zero</a> (R := ℝ) (A := <span title="C : Type u_1">C</span>), <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t">re_ofReal</a>, <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0">im_ofReal</a>]
    <i>-- after rewriting with `← algebraMap.coe_zero (R := ℝ) (A := C)`:</i>
    <i>--   ⊢ 0 ≤ re ↑0 ∧ 0 ≤ im ↑0</i>
    <i>-- after rewriting with `re_ofReal`:</i>
    <i>--   ⊢ 0 ≤ 0 ∧ 0 ≤ im ↑0</i>
    <i>-- after rewriting with `im_ofReal`:</i>
    <i>--   ⊢ 0 ≤ 0 ∧ 0 ≤ 0</i>
    exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨</a><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/PartialOrder.lean#L66" title="le_rfl {α : Type u_1} [Preorder α] {a : α} : a ≤ a">le_rfl</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/PartialOrder.lean#L66" title="le_rfl {α : Type u_1} [Preorder α] {a : α} : a ≤ a">le_rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟩</a>
  <i>-- h0 : 0 ∈ {z | 0 ≤ re z ∧ 0 ≤ im z}</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <span title="hsub : disc 0 r ⊆ {z | 0 ≤ re z ∧ 0 ≤ im z}">hsub</span>⟩ := <span title="h : IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}">h</span> 0 <span title="h0 : 0 ∈ {z | 0 ≤ re z ∧ 0 ≤ im z}">h0</span>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- hsub : disc 0 r ⊆ {z | 0 ≤ re z ∧ 0 ≤ im z}</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hin : ↑(-(r / 2)) ∈ disc 0 r">hin</span> : ((-(<span title="r : ℝ">r</span> / 2) : ℝ) : <span title="C : Type u_1">C</span>) ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> (0 : <span title="C : Type u_1">C</span>) <span title="r : ℝ">r</span> := <b>by</b>
    rw [<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>, <a href="#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L74" title="abs_neg {α : Type u_1} [Lattice α] [AddGroup α] (a : α) : |(-a)| = |a|">abs_neg</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L91" title="abs_of_pos {α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : 0 &lt; a) : |a| = a">abs_of_pos</a> (<b>by</b> positivity)]
    <i>-- after rewriting with `mem_disc`:</i>
    <i>--   ⊢ cabs (↑(-(r / 2)) - 0) &lt; r</i>
    <i>-- after rewriting with `sub_zero`:</i>
    <i>--   ⊢ cabs ↑(-(r / 2)) &lt; r</i>
    <i>-- after rewriting with `cabs_ofReal`:</i>
    <i>--   ⊢ |(-(r / 2))| &lt; r</i>
    <i>-- after rewriting with `abs_neg`:</i>
    <i>--   ⊢ |r / 2| &lt; r</i>
    <i>-- after rewriting with `abs_of_pos (by positivity)`:</i>
    <i>--   ⊢ r / 2 &lt; r</i>
    linarith only [<span title="hr : r &gt; 0">hr</span>]
  <i>-- hin : ↑(-(r / 2)) ∈ disc 0 r</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : 0 ≤ re ↑(-(r / 2))"></span>:= (<span title="hsub : disc 0 r ⊆ {z | 0 ≤ re z ∧ 0 ≤ im z}">hsub</span> <span title="hin : ↑(-(r / 2)) ∈ disc 0 r">hin</span>).1
  <i>-- this : 0 ≤ re ↑(-(r / 2))</i>
  <i>-- ⊢ False</i>
  rw [<a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t">re_ofReal</a>] <b>at</b> <span title="this : 0 ≤ re ↑(-(r / 2))">this</span>
  <i>-- this : 0 ≤ -(r / 2)</i>
  <i>-- ⊢ False</i>
  linarith only [<span title="this : 0 ≤ -(r / 2)">this</span>, <span title="hr : r &gt; 0">hr</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop") · **Uses:** [`re_ofReal`](#decl-cabs-le-cabs-sub-add "LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t"), [`im_ofReal`](#decl-cabs-le-cabs-sub-add "LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0"), [`cabs_ofReal`](#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="boundary-adherent-and-interior-points-pp-18-19"></a>

## Boundary, adherent and interior points (pp. 18–19)

<a id="decl-isboundarypt"></a>

$`\alpha`$ is a **boundary point** of $`S`$ if every disc around $`\alpha`$ contains points
of $`S`$ and points not in $`S`$.

<pre>
<b>def</b> <a href="#decl-isboundarypt" title="LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsBoundaryPt</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : Prop :=
  ∀ <span title="r : ℝ">r</span> &gt; 0, (∃ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span>) ∧ (∃ <span title="z : C">z</span> ∉ <span title="S : Set C">S</span>, <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span>)
</pre>

<sub>**Built from:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")<br>**Used to build:** [`IsClosedSet`](#decl-isclosedset "LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop"), [`closureOf`](#decl-closureof "LangComplex.closureOf {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Set C") · **Results about it:** [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α")</sub>

<a id="decl-isadherent"></a>

$`\alpha`$ is **adherent** to $`S`$ if every disc around $`\alpha`$ contains a point of
$`S`$.

<pre>
<b>def</b> <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="r : ℝ">r</span> &gt; 0, ∃ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span>
</pre>

<sub>**Built from:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")</sub>

<details><summary><sub><b>Results about it</b> (7)</sub></summary>

<sub>[`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α"), [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`mem_closureOf_iff`](#decl-mem-closureof-iff "LangComplex.mem_closureOf_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α"), [`isAdherent`](#decl-isaccumptset-isadherent "LangComplex.IsAccumPtSet.isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {v : C} (h : IsAccumPtSet S v) : IsAdherent S v"), [`exists_seq`](#decl-isadherent-exists-seq "LangComplex.IsAdherent.exists_seq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {α : C} (h : IsAdherent S α) : ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`isAdherent_ne_zero`](S05_ComplexDifferentiability.md#decl-isadherent-ne-zero "LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0")</sub>

</details>

<a id="decl-isinteriorpt"></a>

$`\alpha`$ is an **interior point** of $`S`$ if some disc around $`\alpha`$ lies in $`S`$.

<pre>
<b>def</b> <a href="#decl-isinteriorpt" title="LangComplex.IsInteriorPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsInteriorPt</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : Prop := ∃ <span title="r : ℝ">r</span> &gt; 0, <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> <span title="r : ℝ">r</span> ⊆ <span title="S : Set C">S</span>
</pre>

<sub>**Built from:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")<br>**Results about it:** [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α")</sub>

<a id="decl-isadherent-iff"></a>

"Thus an adherent point can be a boundary point or an interior point of $`S`$." If no
disc around $`\alpha`$ lies inside $`S`$, every disc contains a point outside $`S`$.

<pre>
<b>theorem</b> <a href="#decl-isadherent-iff" title="LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α">isAdherent_iff</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) :
    <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="α : C">α</span> ↔ <a href="#decl-isboundarypt" title="LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsBoundaryPt</a> <span title="S : Set C">S</span> <span title="α : C">α</span> ∨ <a href="#decl-isinteriorpt" title="LangComplex.IsInteriorPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsInteriorPt</a> <span title="S : Set C">S</span> <span title="α : C">α</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- α : C</i>
  <i>-- ⊢ IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ IsAdherent S α → IsBoundaryPt S α ∨ IsInteriorPt S α</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ IsBoundaryPt S α ∨ IsInteriorPt S α → IsAdherent S α</i>
  · intro <span title="h : IsAdherent S α">h</span>
    <i>-- case mp</i>
    <i>-- h : IsAdherent S α</i>
    <i>-- ⊢ IsBoundaryPt S α ∨ IsInteriorPt S α</i>
    by_cases <span title="hint : IsInteriorPt S α">hint</span> : <a href="#decl-isinteriorpt" title="LangComplex.IsInteriorPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsInteriorPt</a> <span title="S : Set C">S</span> <span title="α : C">α</span>
    <i>-- case pos</i>
    <i>-- hint : IsInteriorPt S α</i>
    <i>-- ⊢ IsBoundaryPt S α ∨ IsInteriorPt S α</i>
    <i>--</i>
    <i>-- case neg</i>
    <i>-- hint : ¬IsInteriorPt S α</i>
    <i>-- ⊢ IsBoundaryPt S α ∨ IsInteriorPt S α</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L671" title="Or.inr {a b : Prop} (h : b) : a ∨ b">Or.inr</a> <span title="hint : IsInteriorPt S α">hint</span>
      <i>-- ✓ goal closed</i>
    · left
      <i>-- case neg</i>
      <i>-- ⊢ IsBoundaryPt S α</i>
      intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
      <i>-- case neg</i>
      <i>-- r : ℝ</i>
      <i>-- hr : r &gt; 0</i>
      <i>-- ⊢ (∃ z ∈ S, z ∈ disc α r) ∧ ∃ z ∉ S, z ∈ disc α r</i>
      refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨</a><span title="h : IsAdherent S α">h</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟩</a>
      <i>-- case neg</i>
      <i>-- ⊢ ∃ z ∉ S, z ∈ disc α r</i>
      by_contra <span title="hout : ¬∃ z ∉ S, z ∈ disc α r">hout</span>
      <i>-- case neg</i>
      <i>-- hout : ¬∃ z ∉ S, z ∈ disc α r</i>
      <i>-- ⊢ False</i>
      exact <span title="hint : ¬IsInteriorPt S α">hint</span> ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc α r">hz</span> =&gt; <b>by</b>
        by_contra <span title="hzS : z ∉ S">hzS</span>
        <i>-- hzS : z ∉ S</i>
        <i>-- ⊢ False</i>
        exact <span title="hout : ¬∃ z ∉ S, z ∈ disc α r">hout</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hzS : z ∉ S">hzS</span>, <span title="hz : z ∈ disc α r">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>⟩
      <i>-- ✓ goal closed</i>
  · rintro (<span title="h : IsBoundaryPt S α">h</span> | ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <span title="hsub : disc α r ⊆ S">hsub</span>⟩)
    <i>-- case mpr.inl</i>
    <i>-- h : IsBoundaryPt S α</i>
    <i>-- ⊢ IsAdherent S α</i>
    <i>--</i>
    <i>-- case mpr.inr</i>
    <i>-- r : ℝ</i>
    <i>-- hr : r &gt; 0</i>
    <i>-- hsub : disc α r ⊆ S</i>
    <i>-- ⊢ IsAdherent S α</i>
    · exact <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span> =&gt; (<span title="h : IsBoundaryPt S α">h</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>).1
      <i>-- ✓ goal closed</i>
    · intro <span title="s : ℝ">s</span> <span title="hs : s &gt; 0">hs</span>
      <i>-- case mpr.inr</i>
      <i>-- s : ℝ</i>
      <i>-- hs : s &gt; 0</i>
      <i>-- ⊢ ∃ z ∈ S, z ∈ disc α s</i>
      exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="α : C">α</span>, <span title="hsub : disc α r ⊆ S">hsub</span> (<a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> <span title="α : C">α</span> <span title="hr : r &gt; 0">hr</span>), <a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> <span title="α : C">α</span> <span title="hs : s &gt; 0">hs</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsBoundaryPt`](#decl-isboundarypt "LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsInteriorPt`](#decl-isinteriorpt "LangComplex.IsInteriorPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop") · **Uses:** [`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r")<br>**Used by:** [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`mem_closureOf_iff`](#decl-mem-closureof-iff "LangComplex.mem_closureOf_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<a id="decl-isclosedset"></a>

$`S`$ is **closed** if it contains all its boundary points.

<pre>
<b>def</b> <a href="#decl-isclosedset" title="LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsClosedSet</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="α : C">α</span>, <a href="#decl-isboundarypt" title="LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsBoundaryPt</a> <span title="S : Set C">S</span> <span title="α : C">α</span> → <span title="α : C">α</span> ∈ <span title="S : Set C">S</span>
</pre>

<sub>**Built from:** [`IsBoundaryPt`](#decl-isboundarypt "LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop")<br>**Results about it:** [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`isOpenSet_compl`](#decl-isopenset-compl "LangComplex.isOpenSet_compl {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) : IsOpenSet Sᶜ"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`nonempty_iInter`](#decl-iscompactset-nonempty-iinter "LangComplex.IsCompactSet.nonempty_iInter {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {T : ℕ → Set C} (hTS : ∀ (n : ℕ), T n ⊆ S) (hT : ∀ (n : ℕ), IsClosedSet (T n)) (hne : ∀ (n : ℕ), (T n).Nonempty) (hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n) : ∃ v, ∀ (n : …")</sub>

<a id="decl-mem-of-isadherent"></a>

A closed set contains every point adherent to it: such a point is a boundary point
or an interior point, and either way it lies in $`S`$.

<pre>
<b>theorem</b> <a href="#decl-mem-of-isadherent" title="LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S">mem_of_isAdherent</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsClosedSet S">hS</span> : <a href="#decl-isclosedset" title="LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsClosedSet</a> <span title="S : Set C">S</span>) {<span title="α : C">α</span> : <span title="C : Type u_1">C</span>} (<span title="h : IsAdherent S α">h</span> : <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="α : C">α</span>) :
    <span title="α : C">α</span> ∈ <span title="S : Set C">S</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsClosedSet S</i>
  <i>-- α : C</i>
  <i>-- h : IsAdherent S α</i>
  <i>-- ⊢ α ∈ S</i>
  rcases (<a href="#decl-isadherent-iff" title="LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α">isAdherent_iff</a> <span title="S : Set C">S</span> <span title="α : C">α</span>).mp <span title="h : IsAdherent S α">h</span> <b>with</b> <span title="hb : IsBoundaryPt S α">hb</span> | ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <span title="hsub : disc α r ⊆ S">hsub</span>⟩
  <i>-- case inl</i>
  <i>-- hb : IsBoundaryPt S α</i>
  <i>-- ⊢ α ∈ S</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- hsub : disc α r ⊆ S</i>
  <i>-- ⊢ α ∈ S</i>
  · exact <span title="hS : IsClosedSet S">hS</span> <span title="α : C">α</span> <span title="hb : IsBoundaryPt S α">hb</span>
    <i>-- ✓ goal closed</i>
  · exact <span title="hsub : disc α r ⊆ S">hsub</span> (<a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> <span title="α : C">α</span> <span title="hr : r &gt; 0">hr</span>)
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsClosedSet`](#decl-isclosedset "LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r"), [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α")<br>**Used by:** [`isOpenSet_compl`](#decl-isopenset-compl "LangComplex.isOpenSet_compl {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) : IsOpenSet Sᶜ"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`nonempty_iInter`](#decl-iscompactset-nonempty-iinter "LangComplex.IsCompactSet.nonempty_iInter {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {T : ℕ → Set C} (hTS : ∀ (n : ℕ), T n ⊆ S) (hT : ∀ (n : ℕ), IsClosedSet (T n)) (hne : ∀ (n : ℕ), (T n).Nonempty) (hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n) : ∃ v, ∀ (n : …"), [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v")</sub>

<a id="decl-isopenset-compl"></a>

"The complement of a closed set is then open." A point $`\alpha`$ outside $`S`$ is not a
boundary point, so some disc around it misses $`S`$.

<pre>
<b>theorem</b> <a href="#decl-isopenset-compl" title="LangComplex.isOpenSet_compl {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) : IsOpenSet Sᶜ">isOpenSet_compl</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsClosedSet S">hS</span> : <a href="#decl-isclosedset" title="LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsClosedSet</a> <span title="S : Set C">S</span>) : <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> <span title="S : Set C">S</span>ᶜ := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsClosedSet S</i>
  <i>-- ⊢ IsOpenSet Sᶜ</i>
  intro <span title="α : C">α</span> <span title="hα : α ∈ Sᶜ">hα</span>
  <i>-- α : C</i>
  <i>-- hα : α ∈ Sᶜ</i>
  <i>-- ⊢ ∃ r &gt; 0, disc α r ⊆ Sᶜ</i>
  by_contra <span title="h : ¬∃ r &gt; 0, disc α r ⊆ Sᶜ">h</span>
  <i>-- h : ¬∃ r &gt; 0, disc α r ⊆ Sᶜ</i>
  <i>-- ⊢ False</i>
  apply <span title="hα : α ∈ Sᶜ">hα</span>
  <i>-- ⊢ α ∈ S</i>
  apply <a href="#decl-mem-of-isadherent" title="LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S">mem_of_isAdherent</a> <span title="hS : IsClosedSet S">hS</span>
  <i>-- ⊢ IsAdherent S α</i>
  intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- ⊢ ∃ z ∈ S, z ∈ disc α r</i>
  by_contra <span title="hno : ¬∃ z ∈ S, z ∈ disc α r">hno</span>
  <i>-- hno : ¬∃ z ∈ S, z ∈ disc α r</i>
  <i>-- ⊢ False</i>
  exact <span title="h : ¬∃ r &gt; 0, disc α r ⊆ Sᶜ">h</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc α r">hz</span> <span title="hzS : z ∈ S">hzS</span> =&gt; <span title="hno : ¬∃ z ∈ S, z ∈ disc α r">hno</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hzS : z ∈ S">hzS</span>, <span title="hz : z ∈ disc α r">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop"), [`IsClosedSet`](#decl-isclosedset "LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S")</sub>

<a id="decl-closureof"></a>

The **closure** $`\bar S`$: $`S`$ together with its boundary points.

<pre>
<b>def</b> <a href="#decl-closureof" title="LangComplex.closureOf {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Set C">closureOf</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span> := <span title="S : Set C">S</span> ∪ {<span title="α : C">α</span> | <a href="#decl-isboundarypt" title="LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsBoundaryPt</a> <span title="S : Set C">S</span> <span title="α : C">α</span>}
</pre>

<sub>**Built from:** [`IsBoundaryPt`](#decl-isboundarypt "LangComplex.IsBoundaryPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop")<br>**Results about it:** [`mem_closureOf_iff`](#decl-mem-closureof-iff "LangComplex.mem_closureOf_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α")</sub>

<a id="decl-mem-closureof-iff"></a>

The closure consists exactly of the points adherent to $`S`$.

<pre>
<b>theorem</b> <a href="#decl-mem-closureof-iff" title="LangComplex.mem_closureOf_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α">mem_closureOf_iff</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : <span title="α : C">α</span> ∈ <a href="#decl-closureof" title="LangComplex.closureOf {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Set C">closureOf</a> <span title="S : Set C">S</span> ↔ <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="α : C">α</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- α : C</i>
  <i>-- ⊢ α ∈ closureOf S ↔ IsAdherent S α</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ α ∈ closureOf S → IsAdherent S α</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ IsAdherent S α → α ∈ closureOf S</i>
  · rintro (<span title="hS : α ∈ S">hS</span> | <span title="hb : α ∈ {α | IsBoundaryPt S α}">hb</span>)
    <i>-- case mp.inl</i>
    <i>-- hS : α ∈ S</i>
    <i>-- ⊢ IsAdherent S α</i>
    <i>--</i>
    <i>-- case mp.inr</i>
    <i>-- hb : α ∈ {α | IsBoundaryPt S α}</i>
    <i>-- ⊢ IsAdherent S α</i>
    · exact <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="α : C">α</span>, <span title="hS : α ∈ S">hS</span>, <a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> <span title="α : C">α</span> <span title="hr : r &gt; 0">hr</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- ✓ goal closed</i>
    · exact <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span> =&gt; (<span title="hb : α ∈ {α | IsBoundaryPt S α}">hb</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>).1
      <i>-- ✓ goal closed</i>
  · intro <span title="h : IsAdherent S α">h</span>
    <i>-- case mpr</i>
    <i>-- h : IsAdherent S α</i>
    <i>-- ⊢ α ∈ closureOf S</i>
    rcases (<a href="#decl-isadherent-iff" title="LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α">isAdherent_iff</a> <span title="S : Set C">S</span> <span title="α : C">α</span>).mp <span title="h : IsAdherent S α">h</span> <b>with</b> <span title="hb : IsBoundaryPt S α">hb</span> | ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <span title="hsub : disc α r ⊆ S">hsub</span>⟩
    <i>-- case mpr.inl</i>
    <i>-- hb : IsBoundaryPt S α</i>
    <i>-- ⊢ α ∈ closureOf S</i>
    <i>--</i>
    <i>-- case mpr.inr</i>
    <i>-- r : ℝ</i>
    <i>-- hr : r &gt; 0</i>
    <i>-- hsub : disc α r ⊆ S</i>
    <i>-- ⊢ α ∈ closureOf S</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L671" title="Or.inr {a b : Prop} (h : b) : a ∨ b">Or.inr</a> <span title="hb : IsBoundaryPt S α">hb</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L669" title="Or.inl {a b : Prop} (h : a) : a ∨ b">Or.inl</a> (<span title="hsub : disc α r ⊆ S">hsub</span> (<a href="#decl-center-mem-disc" title="LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 &lt; r) : α ∈ disc α r">center_mem_disc</a> <span title="α : C">α</span> <span title="hr : r &gt; 0">hr</span>))
      <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`closureOf`](#decl-closureof "LangComplex.closureOf {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Set C") · **Uses:** [`center_mem_disc`](#decl-center-mem-disc "LangComplex.center_mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r"), [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α")</sub>

<a id="decl-isboundedset"></a>

$`S`$ is **bounded** if $`\lvert z\rvert \le B`$ for all $`z \in S`$, for some $`B > 0`$.

<pre>
<b>def</b> <a href="#decl-isboundedset" title="LangComplex.IsBoundedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsBoundedSet</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∃ <span title="B : ℝ">B</span> &gt; 0, ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ≤ <span title="B : ℝ">B</span>
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Results about it:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="limits-and-continuity-pp-19-20"></a>

## Limits and continuity (pp. 19–20)

<a id="decl-haslimit"></a>

$`\lim_{z \to \alpha,\, z \in S} f(z) = w`$: given $`\varepsilon > 0`$ there is
$`\delta > 0`$ such that $`\lvert f(z) - w\rvert < \varepsilon`$ whenever $`z \in S`$ and
$`\lvert z - \alpha\rvert < \delta`$. (Lang assumes $`\alpha`$ adherent to $`S`$; otherwise the
condition holds for every $`w`$.)

<pre>
<b>def</b> <a href="#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : Prop :=
  ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>) &lt; <span title="δ : ℝ">δ</span> → <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="w : C">w</span>) &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used to build:** [`ContinuousAt'`](#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop"), [`HasDeriv`](S05_ComplexDifferentiability.md#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop")</sub>

<details><summary><sub><b>Results about it</b> (11)</sub></summary>

<sub>[`const`](S05_ComplexDifferentiability.md#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`id`](S05_ComplexDifferentiability.md#decl-haslimit-id "LangComplex.HasLimit.id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : HasLimit (fun z => z) S α α"), [`mono`](S05_ComplexDifferentiability.md#decl-haslimit-mono "LangComplex.HasLimit.mono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S T : Set C} {α w : C} (h : HasLimit f S α w) (hTS : T ⊆ S) : HasLimit f T α w"), [`congr`](S05_ComplexDifferentiability.md#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`add`](S05_ComplexDifferentiability.md#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`mul`](S05_ComplexDifferentiability.md#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`comp_continuousAt`](S05_ComplexDifferentiability.md#decl-haslimit-comp-continuousat "LangComplex.HasLimit.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S T : Set C} {α v : C} (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) : HasLimit (fun z => g (f z)) S α (g v)"), [`recip`](S05_ComplexDifferentiability.md#decl-haslimit-recip "LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w)"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`tendsto`](S05_ComplexDifferentiability.md#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`hasDeriv_iff_exists_phi`](S05_ComplexDifferentiability.md#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0")</sub>

</details>

<a id="decl-continuousat"></a>

$`f`$ is **continuous at** $`\alpha \in S`$ if $`\lim_{z \to \alpha} f(z) = f(\alpha)`$.

<pre>
<b>def</b> <a href="#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : Prop := <a href="#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> (<span title="f : C → C">f</span> <span title="α : C">α</span>)
</pre>

<sub>**Built from:** [`HasLimit`](#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop")<br>**Used to build:** [`ContinuousOn'`](#decl-continuouson "LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop") · **Unfolded by:** [`comp`](S05_ComplexDifferentiability.md#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)") · **Results about it:** [`comp_continuousAt`](#decl-seqlim-comp-continuousat "LangComplex.SeqLim.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {v : C} {z : ℕ → C} (hf : ContinuousAt' f S v) (hz : SeqLim z v) (hS : ∀ (n : ℕ), z n ∈ S) : SeqLim (fun n => f (z n)) (f v)"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`comp_continuousAt`](S05_ComplexDifferentiability.md#decl-haslimit-comp-continuousat "LangComplex.HasLimit.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S T : Set C} {α v : C} (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) : HasLimit (fun z => g (f z)) S α (g v)"), [`continuousAt`](S05_ComplexDifferentiability.md#decl-hasderiv-continuousat "LangComplex.HasDeriv.continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : ContinuousAt' f S z")</sub>

<a id="decl-continuouson"></a>

$`f`$ is **continuous on** $`S`$ if it is continuous at every point of $`S`$.

<pre>
<b>def</b> <a href="#decl-continuouson" title="LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop">ContinuousOn'</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="α : C">α</span> ∈ <span title="S : Set C">S</span>, <a href="#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span>
</pre>

<sub>**Built from:** [`ContinuousAt'`](#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop")<br>**Results about it:** [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)"), [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v"), [`uniformContinuous`](#decl-iscompactset-uniformcontinuous "LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε > 0 → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε")</sub>

<a id="decl-seqlim"></a>

$`\lim_{n \to \infty} z_n = w`$: given $`\varepsilon > 0`$ there is $`N`$ with
$`\lvert z_n - w\rvert < \varepsilon`$ for all $`n \ge N`$.

<pre>
<b>def</b> <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>) (<span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="N : ℕ">N</span>, ∀ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - <span title="w : C">w</span>) &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")</sub>

<details><summary><sub><b>Results about it</b> (10)</sub></summary>

<sub>[`unique`](#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`comp_continuousAt`](#decl-seqlim-comp-continuousat "LangComplex.SeqLim.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {v : C} {z : ℕ → C} (hf : ContinuousAt' f S v) (hz : SeqLim z v) (hS : ∀ (n : ℕ), z n ∈ S) : SeqLim (fun n => f (z n)) (f v)"), [`comp_strictMono`](#decl-seqlim-comp-strictmono "LangComplex.SeqLim.comp_strictMono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w : C} (h : SeqLim z w) {φ : ℕ → ℕ} (hφ : StrictMono φ) : SeqLim (z ∘ φ) w"), [`add`](#decl-seqlim-add "LangComplex.SeqLim.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z z' : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z' w') : SeqLim (fun n => z n + z' n) (w + w')"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`exists_seqLim`](#decl-iscauchyseq-exists-seqlim "LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w"), [`exists_subseq`](#decl-isaccumpt-exists-subseq "LangComplex.IsAccumPt.exists_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v : C} (h : IsAccumPt z v) : ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v"), [`isAccumPt_of_subseq`](#decl-isaccumpt-of-subseq "LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v"), [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w"), [`exists_seq`](#decl-isadherent-exists-seq "LangComplex.IsAdherent.exists_seq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {α : C} (h : IsAdherent S α) : ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α")</sub>

</details>

<a id="decl-seqlim-unique"></a>

A sequence has at most one limit: if $`z_n \to w`$ and $`z_n \to w'`$, then
$`\lvert w - w'\rvert \le \lvert w - z_n\rvert + \lvert z_n - w'\rvert`$ is as small as we
like.

<pre>
<b>theorem</b> <a href="#decl-seqlim-unique" title="LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'">SeqLim.unique</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="w : C">w</span> <span title="w' : C">w'</span> : <span title="C : Type u_1">C</span>} (<span title="h : SeqLim z w">h</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w : C">w</span>) (<span title="h' : SeqLim z w'">h'</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w' : C">w'</span>) :
    <span title="w : C">w</span> = <span title="w' : C">w'</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- w w' : C</i>
  <i>-- h : SeqLim z w</i>
  <i>-- h' : SeqLim z w'</i>
  <i>-- ⊢ w = w'</i>
  by_contra <span title="hne : ¬w = w'">hne</span>
  <i>-- hne : ¬w = w'</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hpos : 0 &lt; cabs (w - w')">hpos</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : C">w</span> - <span title="w' : C">w'</span>) := <b>by</b>
    rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> (<span title="w : C">w</span> - <span title="w' : C">w'</span>)).lt_or_eq <b>with</b> <span title="hlt : 0 &lt; cabs (w - w')">hlt</span> | <span title="heq : 0 = cabs (w - w')">heq</span>
    <i>-- case inl</i>
    <i>-- hlt : 0 &lt; cabs (w - w')</i>
    <i>-- ⊢ 0 &lt; cabs (w - w')</i>
    <i>--</i>
    <i>-- case inr</i>
    <i>-- heq : 0 = cabs (w - w')</i>
    <i>-- ⊢ 0 &lt; cabs (w - w')</i>
    · exact <span title="hlt : 0 &lt; cabs (w - w')">hlt</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L754" title="sub_eq_zero {G : Type u_3} [AddGroup G] {a b : G} : a - b = 0 ↔ a = b">sub_eq_zero</a>.mp (<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="heq : 0 = cabs (w - w')">heq</span>.symm)) <span title="hne : ¬w = w'">hne</span>
  <i>-- hpos : 0 &lt; cabs (w - w')</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; cabs (w - w') / 2">hN</span>⟩ := <span title="h : SeqLim z w">h</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; cabs (w - w')">hpos</span>)
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, cabs (z n - w) &lt; cabs (w - w') / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="N' : ℕ">N'</span>, <span title="hN' : ∀ n ≥ N', cabs (z n - w') &lt; cabs (w - w') / 2">hN'</span>⟩ := <span title="h' : SeqLim z w'">h'</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; cabs (w - w')">hpos</span>)
  <i>-- N' : ℕ</i>
  <i>-- hN' : ∀ n ≥ N', cabs (z n - w') &lt; cabs (w - w') / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h1 : cabs (z (max N N') - w) &lt; cabs (w - w') / 2">h1</span> := <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; cabs (w - w') / 2">hN</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L161" title="le_max_left {α : Type u_1} [LinearOrder α] (a b : α) : a ≤ max a b">le_max_left</a> _ _)
  <i>-- h1 : cabs (z (max N N') - w) &lt; cabs (w - w') / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h2 : cabs (z (max N N') - w') &lt; cabs (w - w') / 2">h2</span> := <span title="hN' : ∀ n ≥ N', cabs (z n - w') &lt; cabs (w - w') / 2">hN'</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L164" title="le_max_right {α : Type u_1} [LinearOrder α] (a b : α) : b ≤ max a b">le_max_right</a> _ _)
  <i>-- h2 : cabs (z (max N N') - w') &lt; cabs (w - w') / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : cabs (w - w') ≤ cabs (w - z (max N N')) + cabs (z (max N N') - w')"></span>:= <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> <span title="w : C">w</span> (<span title="z : ℕ → C">z</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>)) <span title="w' : C">w'</span>
  <i>-- this : cabs (w - w') ≤ cabs (w - z (max N N')) + cabs (z (max N N') - w')</i>
  <i>-- ⊢ False</i>
  rw [<a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> <span title="w : C">w</span> (<span title="z : ℕ → C">z</span> _)] <b>at</b> <span title="this : cabs (w - w') ≤ cabs (w - z (max N N')) + cabs (z (max N N') - w')">this</span>
  <i>-- this : cabs (w - w') ≤ cabs (z (max N N') - w) + cabs (z (max N N') - w')</i>
  <i>-- ⊢ False</i>
  linarith only [<span title="this : cabs (w - w') ≤ cabs (z (max N N') - w) + cabs (z (max N N') - w')">this</span>, <span title="h1 : cabs (z (max N N') - w) &lt; cabs (w - w') / 2">h1</span>, <span title="h2 : cabs (z (max N N') - w') &lt; cabs (w - w') / 2">h2</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_sub_comm`](#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`eq_zero_of_cabs_eq_zero`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0")<br>**Used by:** [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w")</sub>

<a id="decl-seqlim-comp-continuousat"></a>

**Continuity and sequences.** If $`f`$ is continuous at $`v`$ and $`z_n \to v`$ with all
$`z_n \in S`$, then $`f(z_n) \to f(v)`$. This is the step "since $`f`$ is continuous" in the
proofs of Theorems 4.3 and 4.5.

<pre>
<b>theorem</b> <a href="#decl-seqlim-comp-continuousat" title="LangComplex.SeqLim.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {v : C} {z : ℕ → C} (hf : ContinuousAt' f S v) (hz : SeqLim z v) (hS : ∀ (n : ℕ), z n ∈ S) : SeqLim (fun n =&gt; f (z n)) (f v)">SeqLim.comp_continuousAt</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="v : C">v</span> : <span title="C : Type u_1">C</span>} {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>}
    (<span title="hf : ContinuousAt' f S v">hf</span> : <a href="#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="v : C">v</span>) (<span title="hz : SeqLim z v">hz</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="v : C">v</span>) (<span title="hS : ∀ (n : ℕ), z n ∈ S">hS</span> : ∀ <span title="n : ℕ">n</span>, <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> ∈ <span title="S : Set C">S</span>) :
    <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="f : C → C">f</span> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) (<span title="f : C → C">f</span> <span title="v : C">v</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- S : Set C</i>
  <i>-- v : C</i>
  <i>-- z : ℕ → C</i>
  <i>-- hf : ContinuousAt' f S v</i>
  <i>-- hz : SeqLim z v</i>
  <i>-- hS : ∀ (n : ℕ), z n ∈ S</i>
  <i>-- ⊢ SeqLim (fun n =&gt; f (z n)) (f v)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; f (z n)) n - f v) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε">hfδ</span>⟩ := <span title="hf : ContinuousAt' f S v">hf</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; f (z n)) n - f v) &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs (z n - v) &lt; δ">hN</span>⟩ := <span title="hz : SeqLim z v">hz</span> <span title="δ : ℝ">δ</span> <span title="hδ : δ &gt; 0">hδ</span>
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, cabs (z n - v) &lt; δ</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; f (z n)) n - f v) &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="N : ℕ">N</span>, <b>fun</b> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span> =&gt; <span title="hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε">hfδ</span> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) (<span title="hS : ∀ (n : ℕ), z n ∈ S">hS</span> <span title="n : ℕ">n</span>) (<span title="hN : ∀ n ≥ N, cabs (z n - v) &lt; δ">hN</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`ContinuousAt'`](#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop"), [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop")<br>**Used by:** [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)")</sub>

<a id="decl-seqlim-comp-strictmono"></a>

A subsequence $`z_{\varphi(0)}, z_{\varphi(1)}, \dots`$ (with
$`\varphi(0) < \varphi(1) < \cdots`$) has the same limit, since $`\varphi(k) \ge k`$.

<pre>
<b>theorem</b> <a href="#decl-seqlim-comp-strictmono" title="LangComplex.SeqLim.comp_strictMono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w : C} (h : SeqLim z w) {φ : ℕ → ℕ} (hφ : StrictMono φ) : SeqLim (z ∘ φ) w">SeqLim.comp_strictMono</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="h : SeqLim z w">h</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w : C">w</span>) {<span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ}
    (<span title="hφ : StrictMono φ">hφ</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L86" title="StrictMono {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">StrictMono</a> <span title="φ : ℕ → ℕ">φ</span>) : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<span title="z : ℕ → C">z</span> ∘ <span title="φ : ℕ → ℕ">φ</span>) <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- w : C</i>
  <i>-- h : SeqLim z w</i>
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- ⊢ SeqLim (z ∘ φ) w</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((z ∘ φ) n - w) &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; ε">hN</span>⟩ := <span title="h : SeqLim z w">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, cabs (z n - w) &lt; ε</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((z ∘ φ) n - w) &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="N : ℕ">N</span>, <b>fun</b> <span title="k : ℕ">k</span> <span title="hk : k ≥ N">hk</span> =&gt; <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; ε">hN</span> (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span>) (<span title="hk : k ≥ N">hk</span>.trans (<span title="hφ : StrictMono φ">hφ</span>.id_le <span title="k : ℕ">k</span>))<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop")<br>**Used by:** [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w")</sub>

<a id="decl-reals-seqtendsto-comp-strictmono"></a>

The same for real sequences.

<pre>
<b>theorem</b> <a href="#decl-reals-seqtendsto-comp-strictmono" title="LangComplex.Reals.SeqTendsto.comp_strictMono {x : ℕ → ℝ} {a : ℝ} (h : Reals.SeqTendsto x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Reals.SeqTendsto (x ∘ φ) a">Reals.SeqTendsto.comp_strictMono</a> {<span title="x : ℕ → ℝ">x</span> : ℕ → ℝ} {<span title="a : ℝ">a</span> : ℝ} (<span title="h : Reals.SeqTendsto x a">h</span> : <a href="../Prerequisites.md#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">Reals.SeqTendsto</a> <span title="x : ℕ → ℝ">x</span> <span title="a : ℝ">a</span>)
    {<span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ} (<span title="hφ : StrictMono φ">hφ</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L86" title="StrictMono {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">StrictMono</a> <span title="φ : ℕ → ℕ">φ</span>) : <a href="../Prerequisites.md#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">Reals.SeqTendsto</a> (<span title="x : ℕ → ℝ">x</span> ∘ <span title="φ : ℕ → ℕ">φ</span>) <span title="a : ℝ">a</span> := <b>by</b>
  <i>-- x : ℕ → ℝ</i>
  <i>-- a : ℝ</i>
  <i>-- h : Reals.SeqTendsto x a</i>
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- ⊢ Reals.SeqTendsto (x ∘ φ) a</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, |(x ∘ φ) n - a| &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, |x n - a| &lt; ε">hN</span>⟩ := <span title="h : Reals.SeqTendsto x a">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, |x n - a| &lt; ε</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, |(x ∘ φ) n - a| &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="N : ℕ">N</span>, <b>fun</b> <span title="k : ℕ">k</span> <span title="hk : k ≥ N">hk</span> =&gt; <span title="hN : ∀ n ≥ N, |x n - a| &lt; ε">hN</span> (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span>) (<span title="hk : k ≥ N">hk</span>.trans (<span title="hφ : StrictMono φ">hφ</span>.id_le <span title="k : ℕ">k</span>))<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqTendsto`](../Prerequisites.md#decl-seqtendsto "Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop")<br>**Used by:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<a id="decl-seqlim-add"></a>

**Limits of sums.** If $`z_n \to w`$ and $`z'_n \to w'`$ then $`z_n + z'_n \to w + w'`$.
("As usual, we have the rules for limits of sums, products, quotients as in
calculus.")

<pre>
<b>theorem</b> <a href="#decl-seqlim-add" title="LangComplex.SeqLim.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z z' : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z' w') : SeqLim (fun n =&gt; z n + z' n) (w + w')">SeqLim.add</a> {<span title="z : ℕ → C">z</span> <span title="z' : ℕ → C">z'</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="w : C">w</span> <span title="w' : C">w'</span> : <span title="C : Type u_1">C</span>} (<span title="h : SeqLim z w">h</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w : C">w</span>) (<span title="h' : SeqLim z' w'">h'</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z' : ℕ → C">z'</span> <span title="w' : C">w'</span>) :
    <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> + <span title="z' : ℕ → C">z'</span> <span title="n : ℕ">n</span>) (<span title="w : C">w</span> + <span title="w' : C">w'</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z z' : ℕ → C</i>
  <i>-- w w' : C</i>
  <i>-- h : SeqLim z w</i>
  <i>-- h' : SeqLim z' w'</i>
  <i>-- ⊢ SeqLim (fun n =&gt; z n + z' n) (w + w')</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; ε / 2">hN</span>⟩ := <span title="h : SeqLim z w">h</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, cabs (z n - w) &lt; ε / 2</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  obtain ⟨<span title="N' : ℕ">N'</span>, <span title="hN' : ∀ n ≥ N', cabs (z' n - w') &lt; ε / 2">hN'</span>⟩ := <span title="h' : SeqLim z' w'">h'</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- N' : ℕ</i>
  <i>-- hN' : ∀ n ≥ N', cabs (z' n - w') &lt; ε / 2</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>, <b>fun</b> <span title="n : ℕ">n</span> <span title="hn : n ≥ max N N'">hn</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- n : ℕ</i>
  <i>-- hn : n ≥ max N N'</i>
  <i>-- ⊢ cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  <b>have</b> <span title="h1 : cabs (z n - w) &lt; ε / 2">h1</span> := <span title="hN : ∀ n ≥ N, cabs (z n - w) &lt; ε / 2">hN</span> <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L145" title="le_of_max_le_left {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : a ≤ c">le_of_max_le_left</a> <span title="hn : n ≥ max N N'">hn</span>)
  <i>-- h1 : cabs (z n - w) &lt; ε / 2</i>
  <i>-- ⊢ cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  <b>have</b> <span title="h2 : cabs (z' n - w') &lt; ε / 2">h2</span> := <span title="hN' : ∀ n ≥ N', cabs (z' n - w') &lt; ε / 2">hN'</span> <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L149" title="le_of_max_le_right {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : b ≤ c">le_of_max_le_right</a> <span title="hn : n ≥ max N N'">hn</span>)
  <i>-- h2 : cabs (z' n - w') &lt; ε / 2</i>
  <i>-- ⊢ cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  <b>have</b> <span title="this : cabs (z n - w + (z' n - w')) ≤ cabs (z n - w) + cabs (z' n - w')"></span>:= <a href="S01_Definition.md#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - <span title="w : C">w</span>) (<span title="z' : ℕ → C">z'</span> <span title="n : ℕ">n</span> - <span title="w' : C">w'</span>)
  <i>-- this : cabs (z n - w + (z' n - w')) ≤ cabs (z n - w) + cabs (z' n - w')</i>
  <i>-- ⊢ cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  rw [<b>show</b> <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - <span title="w : C">w</span> + (<span title="z' : ℕ → C">z'</span> <span title="n : ℕ">n</span> - <span title="w' : C">w'</span>) = <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> + <span title="z' : ℕ → C">z'</span> <span title="n : ℕ">n</span> - (<span title="w : C">w</span> + <span title="w' : C">w'</span>) <b>by</b> ring] <b>at</b> <span title="this : cabs (z n - w + (z' n - w')) ≤ cabs (z n - w) + cabs (z' n - w')">this</span>
  <i>-- this : cabs (z n + z' n - (w + w')) ≤ cabs (z n - w) + cabs (z' n - w')</i>
  <i>-- ⊢ cabs ((fun n =&gt; z n + z' n) n - (w + w')) &lt; ε</i>
  linarith only [<span title="this : cabs (z n + z' n - (w + w')) ≤ cabs (z n - w) + cabs (z' n - w')">this</span>, <span title="h1 : cabs (z n - w) &lt; ε / 2">h1</span>, <span title="h2 : cabs (z' n - w') &lt; ε / 2">h2</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop") · **Uses:** [`triangle`](S01_Definition.md#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="cauchy-sequences-p-20"></a>

## Cauchy sequences (p. 20)

"$`\{z_n\}`$ is Cauchy if and only if the sequences $`\{x_n\}`$ and $`\{y_n\}`$ of real and
imaginary parts are also Cauchy. Since we know that real Cauchy sequences converge, we
conclude that complex Cauchy sequences also converge." This is the first place where
completeness of $`\mathbb R`$ is used.

<a id="decl-iscauchyseq"></a>

$`\{z_n\}`$ is a **Cauchy sequence**: given $`\varepsilon > 0`$ there is $`N`$ with
$`\lvert z_m - z_n\rvert < \varepsilon`$ for all $`m, n \ge N`$.

<pre>
<b>def</b> <a href="#decl-iscauchyseq" title="LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop">IsCauchySeq</a> (<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>) : Prop :=
  ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="N : ℕ">N</span>, ∀ <span title="m : ℕ">m</span> ≥ <span title="N : ℕ">N</span>, ∀ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> - <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Results about it:** [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`exists_seqLim`](#decl-iscauchyseq-exists-seqlim "LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w")</sub>

<a id="decl-iscauchyseq-iff"></a>

A complex sequence is Cauchy exactly when its real and imaginary parts are, because
```math
\lvert x_m - x_n\rvert, \lvert y_m - y_n\rvert \le \lvert z_m - z_n\rvert
\le \lvert x_m - x_n\rvert + \lvert y_m - y_n\rvert.
```

<pre>
<b>theorem</b> <a href="#decl-iscauchyseq-iff" title="LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)">isCauchySeq_iff</a> (<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>) :
    <a href="#decl-iscauchyseq" title="LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop">IsCauchySeq</a> <span title="z : ℕ → C">z</span> ↔ <a href="../Prerequisites.md#decl-iscauchy" title="Reals.IsCauchy (x : ℕ → ℝ) : Prop">Reals.IsCauchy</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) ∧ <a href="../Prerequisites.md#decl-iscauchy" title="Reals.IsCauchy (x : ℕ → ℝ) : Prop">Reals.IsCauchy</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- ⊢ IsCauchySeq z ↔ (Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ IsCauchySeq z → (Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ ((Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)) → IsCauchySeq z</i>
  · intro <span title="h : IsCauchySeq z">h</span>
    <i>-- case mp</i>
    <i>-- h : IsCauchySeq z</i>
    <i>-- ⊢ (Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)</i>
    constructor
    <i>-- case mp.left</i>
    <i>-- ⊢ Reals.IsCauchy fun n =&gt; re (z n)</i>
    <i>--</i>
    <i>-- case mp.right</i>
    <i>-- ⊢ Reals.IsCauchy fun n =&gt; im (z n)</i>
    · intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.left</i>
      <i>-- ε : ℝ</i>
      <i>-- hε : ε &gt; 0</i>
      <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε</i>
      obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε">hN</span>⟩ := <span title="h : IsCauchySeq z">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.left</i>
      <i>-- N : ℕ</i>
      <i>-- hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε</i>
      <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε</i>
      refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="N : ℕ">N</span>, <b>fun</b> <span title="m : ℕ">m</span> <span title="hm : m ≥ N">hm</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- case mp.left</i>
      <i>-- m : ℕ</i>
      <i>-- hm : m ≥ N</i>
      <i>-- n : ℕ</i>
      <i>-- hn : n ≥ N</i>
      <i>-- ⊢ |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε</i>
      <b>have</b> <span title="this : |re (z m - z n)| ≤ cabs (z m - z n)"></span>:= <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> - <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)
      <i>-- case mp.left</i>
      <i>-- this : |re (z m - z n)| ≤ cabs (z m - z n)</i>
      <i>-- ⊢ |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε</i>
      rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>] <b>at</b> <span title="this : |re (z m - z n)| ≤ cabs (z m - z n)">this</span>
      <i>-- case mp.left</i>
      <i>-- this : |re (z m) - re (z n)| ≤ cabs (z m - z n)</i>
      <i>-- ⊢ |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε</i>
      exact <span title="this : |re (z m) - re (z n)| ≤ cabs (z m - z n)">this</span>.trans_lt (<span title="hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε">hN</span> <span title="m : ℕ">m</span> <span title="hm : m ≥ N">hm</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span>)
      <i>-- ✓ goal closed</i>
    · intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.right</i>
      <i>-- ε : ℝ</i>
      <i>-- hε : ε &gt; 0</i>
      <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε</i>
      obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε">hN</span>⟩ := <span title="h : IsCauchySeq z">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.right</i>
      <i>-- N : ℕ</i>
      <i>-- hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε</i>
      <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε</i>
      refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="N : ℕ">N</span>, <b>fun</b> <span title="m : ℕ">m</span> <span title="hm : m ≥ N">hm</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- case mp.right</i>
      <i>-- m : ℕ</i>
      <i>-- hm : m ≥ N</i>
      <i>-- n : ℕ</i>
      <i>-- hn : n ≥ N</i>
      <i>-- ⊢ |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε</i>
      <b>have</b> <span title="this : |im (z m - z n)| ≤ cabs (z m - z n)"></span>:= <a href="#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> - <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)
      <i>-- case mp.right</i>
      <i>-- this : |im (z m - z n)| ≤ cabs (z m - z n)</i>
      <i>-- ⊢ |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε</i>
      rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>] <b>at</b> <span title="this : |im (z m - z n)| ≤ cabs (z m - z n)">this</span>
      <i>-- case mp.right</i>
      <i>-- this : |im (z m) - im (z n)| ≤ cabs (z m - z n)</i>
      <i>-- ⊢ |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε</i>
      exact <span title="this : |im (z m) - im (z n)| ≤ cabs (z m - z n)">this</span>.trans_lt (<span title="hN : ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε">hN</span> <span title="m : ℕ">m</span> <span title="hm : m ≥ N">hm</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ N">hn</span>)
      <i>-- ✓ goal closed</i>
  · rintro ⟨<span title="hx : Reals.IsCauchy fun n =&gt; re (z n)">hx</span>, <span title="hy : Reals.IsCauchy fun n =&gt; im (z n)">hy</span>⟩ <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case mpr</i>
    <i>-- hx : Reals.IsCauchy fun n =&gt; re (z n)</i>
    <i>-- hy : Reals.IsCauchy fun n =&gt; im (z n)</i>
    <i>-- ε : ℝ</i>
    <i>-- hε : ε &gt; 0</i>
    <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε</i>
    obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2">hN</span>⟩ := <span title="hx : Reals.IsCauchy fun n =&gt; re (z n)">hx</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
    <i>-- case mpr</i>
    <i>-- N : ℕ</i>
    <i>-- hN : ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2</i>
    <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε</i>
    obtain ⟨<span title="N' : ℕ">N'</span>, <span title="hN' : ∀ m ≥ N', ∀ n ≥ N', |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2">hN'</span>⟩ := <span title="hy : Reals.IsCauchy fun n =&gt; im (z n)">hy</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
    <i>-- case mpr</i>
    <i>-- N' : ℕ</i>
    <i>-- hN' : ∀ m ≥ N', ∀ n ≥ N', |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2</i>
    <i>-- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) &lt; ε</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>, <b>fun</b> <span title="m : ℕ">m</span> <span title="hm : m ≥ max N N'">hm</span> <span title="n : ℕ">n</span> <span title="hn : n ≥ max N N'">hn</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case mpr</i>
    <i>-- m : ℕ</i>
    <i>-- hm : m ≥ max N N'</i>
    <i>-- n : ℕ</i>
    <i>-- hn : n ≥ max N N'</i>
    <i>-- ⊢ cabs (z m - z n) &lt; ε</i>
    <b>have</b> <span title="this : cabs (z m - z n) ≤ |re (z m - z n)| + |im (z m - z n)|"></span>:= <a href="#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> - <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)
    <i>-- case mpr</i>
    <i>-- this : cabs (z m - z n) ≤ |re (z m - z n)| + |im (z m - z n)|</i>
    <i>-- ⊢ cabs (z m - z n) &lt; ε</i>
    rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>] <b>at</b> <span title="this : cabs (z m - z n) ≤ |re (z m - z n)| + |im (z m - z n)|">this</span>
    <i>-- after rewriting with `re_sub`:</i>
    <i>--   case mpr</i>
    <i>--   this : cabs (z m - z n) ≤ |re (z m) - re (z n)| + |im (z m - z n)|</i>
    <i>--   ⊢ cabs (z m - z n) &lt; ε</i>
    <i>-- after rewriting with `im_sub`:</i>
    <i>--   case mpr</i>
    <i>--   this : cabs (z m - z n) ≤ |re (z m) - re (z n)| + |im (z m) - im (z n)|</i>
    <i>--   ⊢ cabs (z m - z n) &lt; ε</i>
    <b>have</b> <span title="h1 : |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2">h1</span> := <span title="hN : ∀ m ≥ N, ∀ n ≥ N, |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2">hN</span> <span title="m : ℕ">m</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L145" title="le_of_max_le_left {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : a ≤ c">le_of_max_le_left</a> <span title="hm : m ≥ max N N'">hm</span>) <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L145" title="le_of_max_le_left {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : a ≤ c">le_of_max_le_left</a> <span title="hn : n ≥ max N N'">hn</span>)
    <i>-- case mpr</i>
    <i>-- h1 : |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2</i>
    <i>-- ⊢ cabs (z m - z n) &lt; ε</i>
    <b>have</b> <span title="h2 : |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2">h2</span> := <span title="hN' : ∀ m ≥ N', ∀ n ≥ N', |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2">hN'</span> <span title="m : ℕ">m</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L149" title="le_of_max_le_right {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : b ≤ c">le_of_max_le_right</a> <span title="hm : m ≥ max N N'">hm</span>) <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L149" title="le_of_max_le_right {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : b ≤ c">le_of_max_le_right</a> <span title="hn : n ≥ max N N'">hn</span>)
    <i>-- case mpr</i>
    <i>-- h2 : |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2</i>
    <i>-- ⊢ cabs (z m - z n) &lt; ε</i>
    linarith only [<span title="this : cabs (z m - z n) ≤ |re (z m) - re (z n)| + |im (z m) - im (z n)|">this</span>, <span title="h1 : |(fun n =&gt; re (z n)) m - (fun n =&gt; re (z n)) n| &lt; ε / 2">h1</span>, <span title="h2 : |(fun n =&gt; im (z n)) m - (fun n =&gt; im (z n)) n| &lt; ε / 2">h2</span>]
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`IsCauchySeq`](#decl-iscauchyseq "LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop"), [`IsCauchy`](../Prerequisites.md#decl-iscauchy "Reals.IsCauchy (x : ℕ → ℝ) : Prop") · **Uses:** [`re_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_re_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|")<br>**Used by:** [`exists_seqLim`](#decl-iscauchyseq-exists-seqlim "LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w")</sub>

<a id="decl-seqlim-of-re-im"></a>

If the real and imaginary parts converge, to $`a`$ and $`b`$, then $`z_n \to a + bi`$.

<pre>
<b>theorem</b> <a href="#decl-seqlim-of-re-im" title="LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a) (hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b) : SeqLim z (↑a + ↑b * i)">seqLim_of_re_im</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ} (<span title="ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a">ha</span> : <a href="../Prerequisites.md#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">Reals.SeqTendsto</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) <span title="a : ℝ">a</span>)
    (<span title="hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b">hb</span> : <a href="../Prerequisites.md#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">Reals.SeqTendsto</a> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) <span title="b : ℝ">b</span>) : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- a b : ℝ</i>
  <i>-- ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a</i>
  <i>-- hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b</i>
  <i>-- ⊢ SeqLim z (↑a + ↑b * i)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, |(fun n =&gt; re (z n)) n - a| &lt; ε / 2">hN</span>⟩ := <span title="ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a">ha</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, |(fun n =&gt; re (z n)) n - a| &lt; ε / 2</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  obtain ⟨<span title="N' : ℕ">N'</span>, <span title="hN' : ∀ n ≥ N', |(fun n =&gt; im (z n)) n - b| &lt; ε / 2">hN'</span>⟩ := <span title="hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b">hb</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- N' : ℕ</i>
  <i>-- hN' : ∀ n ≥ N', |(fun n =&gt; im (z n)) n - b| &lt; ε / 2</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="N : ℕ">N</span> <span title="N' : ℕ">N'</span>, <b>fun</b> <span title="n : ℕ">n</span> <span title="hn : n ≥ max N N'">hn</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- n : ℕ</i>
  <i>-- hn : n ≥ max N N'</i>
  <i>-- ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  <b>have</b> <span title="this : cabs (z n - (↑a + ↑b * i)) ≤ |re (z n - (↑a + ↑b * i))| + |im (z n - (↑a + ↑b * i))|"></span>:= <a href="#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
  <i>-- this :</i>
  <i>--   cabs (z n - (↑a + ↑b * i)) ≤ |re (z n - (↑a + ↑b * i))| + |im (z n - (↑a + ↑b * i))|</i>
  <i>-- ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  rw [<a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>] <b>at</b> <span title="this : cabs (z n - (↑a + ↑b * i)) ≤ |re (z n - (↑a + ↑b * i))| + |im (z n - (↑a + ↑b * i))|">this</span>
  <i>-- after rewriting with `re_sub`:</i>
  <i>--   this :</i>
  <i>--     cabs (z n - (↑a + ↑b * i)) ≤ |re (z n) - re (↑a + ↑b * i)| + |im (z n - (↑a + ↑b * i))|</i>
  <i>--   ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  <i>-- after rewriting with `im_sub`:</i>
  <i>--   this :</i>
  <i>--     cabs (z n - (↑a + ↑b * i)) ≤</i>
  <i>--       |re (z n) - re (↑a + ↑b * i)| + |im (z n) - im (↑a + ↑b * i)|</i>
  <i>--   ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   this : cabs (z n - (↑a + ↑b * i)) ≤ |re (z n) - a| + |im (z n) - im (↑a + ↑b * i)|</i>
  <i>--   ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   this : cabs (z n - (↑a + ↑b * i)) ≤ |re (z n) - a| + |im (z n) - b|</i>
  <i>--   ⊢ cabs (z n - (↑a + ↑b * i)) &lt; ε</i>
  linarith only [<span title="this : cabs (z n - (↑a + ↑b * i)) ≤ |re (z n) - a| + |im (z n) - b|">this</span>, <span title="hN : ∀ n ≥ N, |(fun n =&gt; re (z n)) n - a| &lt; ε / 2">hN</span> <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L145" title="le_of_max_le_left {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : a ≤ c">le_of_max_le_left</a> <span title="hn : n ≥ max N N'">hn</span>), <span title="hN' : ∀ n ≥ N', |(fun n =&gt; im (z n)) n - b| &lt; ε / 2">hN'</span> <span title="n : ℕ">n</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean#L149" title="le_of_max_le_right {α : Type u} [LinearOrder α] {a b c : α} (h : max a b ≤ c) : b ≤ c">le_of_max_le_right</a> <span title="hn : n ≥ max N N'">hn</span>)]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`SeqTendsto`](../Prerequisites.md#decl-seqtendsto "Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`re_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`cabs_le_abs_re_add_abs_im`](#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|")<br>**Used by:** [`exists_seqLim`](#decl-iscauchyseq-exists-seqlim "LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<a id="decl-iscauchyseq-exists-seqlim"></a>

**Complex Cauchy sequences converge**, because real ones do.

<pre>
<b>theorem</b> <a href="#decl-iscauchyseq-exists-seqlim" title="LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w">IsCauchySeq.exists_seqLim</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} (<span title="h : IsCauchySeq z">h</span> : <a href="#decl-iscauchyseq" title="LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop">IsCauchySeq</a> <span title="z : ℕ → C">z</span>) : ∃ <span title="w : C">w</span>, <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- h : IsCauchySeq z</i>
  <i>-- ⊢ ∃ w, SeqLim z w</i>
  obtain ⟨<span title="hx : Reals.IsCauchy fun n =&gt; re (z n)">hx</span>, <span title="hy : Reals.IsCauchy fun n =&gt; im (z n)">hy</span>⟩ := (<a href="#decl-iscauchyseq-iff" title="LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n =&gt; re (z n)) ∧ Reals.IsCauchy fun n =&gt; im (z n)">isCauchySeq_iff</a> <span title="z : ℕ → C">z</span>).mp <span title="h : IsCauchySeq z">h</span>
  <i>-- hx : Reals.IsCauchy fun n =&gt; re (z n)</i>
  <i>-- hy : Reals.IsCauchy fun n =&gt; im (z n)</i>
  <i>-- ⊢ ∃ w, SeqLim z w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a">ha</span>⟩ := <a href="../Prerequisites.md#decl-cauchy-tendsto" title="Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : Reals.IsCauchy x) : ∃ a, Reals.SeqTendsto x a">Reals.cauchy_tendsto</a> <span title="hx : Reals.IsCauchy fun n =&gt; re (z n)">hx</span>
  <i>-- a : ℝ</i>
  <i>-- ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a</i>
  <i>-- ⊢ ∃ w, SeqLim z w</i>
  obtain ⟨<span title="b : ℝ">b</span>, <span title="hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b">hb</span>⟩ := <a href="../Prerequisites.md#decl-cauchy-tendsto" title="Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : Reals.IsCauchy x) : ∃ a, Reals.SeqTendsto x a">Reals.cauchy_tendsto</a> <span title="hy : Reals.IsCauchy fun n =&gt; im (z n)">hy</span>
  <i>-- b : ℝ</i>
  <i>-- hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b</i>
  <i>-- ⊢ ∃ w, SeqLim z w</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, <a href="#decl-seqlim-of-re-im" title="LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a) (hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b) : SeqLim z (↑a + ↑b * i)">seqLim_of_re_im</a> <span title="ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a">ha</span> <span title="hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b">hb</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`IsCauchySeq`](#decl-iscauchyseq "LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop") · **Uses:** [`isCauchySeq_iff`](#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`cauchy_tendsto`](../Prerequisites.md#decl-cauchy-tendsto "Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : Reals.IsCauchy x) : ∃ a, Reals.SeqTendsto x a")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="compact-sets-pp-21-22"></a>

## Compact sets (pp. 21–22)

"We shall now go through the basic results concerning compact sets."

<a id="decl-isaccumpt"></a>

$`v`$ is a **point of accumulation** of $`\{z_n\}`$ if for every $`\varepsilon > 0`$ there
are infinitely many $`n`$ with $`\lvert z_n - v\rvert < \varepsilon`$. "Infinitely many" is
expressed as "beyond every $`N`$ there is such an $`n`$".

<pre>
<b>def</b> <a href="#decl-isaccumpt" title="LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop">IsAccumPt</a> (<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>) (<span title="v : C">v</span> : <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∀ <span title="N : ℕ">N</span>, ∃ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - <span title="v : C">v</span>) &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used to build:** [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Results about it:** [`exists_subseq`](#decl-isaccumpt-exists-subseq "LangComplex.IsAccumPt.exists_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v : C} (h : IsAccumPt z v) : ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v"), [`isAccumPt_of_subseq`](#decl-isaccumpt-of-subseq "LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v"), [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w")</sub>

<a id="decl-isaccumptset"></a>

$`v`$ is a **point of accumulation of a set** $`S`$ if every disc around $`v`$ contains
infinitely many elements of $`S`$.

<pre>
<b>def</b> <a href="#decl-isaccumptset" title="LangComplex.IsAccumPtSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (v : C) : Prop">IsAccumPtSet</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="v : C">v</span> : <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="ε : ℝ">ε</span> &gt; 0, {<span title="z : C">z</span> ∈ <span title="S : Set C">S</span> | <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="v : C">v</span> <span title="ε : ℝ">ε</span>}.Infinite
</pre>

<sub>**Built from:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C")<br>**Results about it:** [`isAdherent`](#decl-isaccumptset-isadherent "LangComplex.IsAccumPtSet.isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {v : C} (h : IsAccumPtSet S v) : IsAdherent S v")</sub>

<a id="decl-isaccumptset-isadherent"></a>

"In particular, a point of accumulation of $`S`$ is adherent to $`S`$."

<pre>
<b>theorem</b> <a href="#decl-isaccumptset-isadherent" title="LangComplex.IsAccumPtSet.isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {v : C} (h : IsAccumPtSet S v) : IsAdherent S v">IsAccumPtSet.isAdherent</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="v : C">v</span> : <span title="C : Type u_1">C</span>} (<span title="h : IsAccumPtSet S v">h</span> : <a href="#decl-isaccumptset" title="LangComplex.IsAccumPtSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (v : C) : Prop">IsAccumPtSet</a> <span title="S : Set C">S</span> <span title="v : C">v</span>) :
    <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="v : C">v</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- v : C</i>
  <i>-- h : IsAccumPtSet S v</i>
  <i>-- ⊢ IsAdherent S v</i>
  intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- ⊢ ∃ z ∈ S, z ∈ disc v r</i>
  obtain ⟨<span title="z : C">z</span>, <span title="hzS : z ∈ S">hzS</span>, <span title="hz : z ∈ disc v r">hz</span>⟩ := (<span title="h : IsAccumPtSet S v">h</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>).nonempty
  <i>-- z : C</i>
  <i>-- hzS : z ∈ S</i>
  <i>-- hz : z ∈ disc v r</i>
  <i>-- ⊢ ∃ z ∈ S, z ∈ disc v r</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hzS : z ∈ S">hzS</span>, <span title="hz : z ∈ disc v r">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`IsAccumPtSet`](#decl-isaccumptset "LangComplex.IsAccumPtSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (v : C) : Prop")</sub>

<a id="decl-iscompactset"></a>

$`S`$ is **compact** if every sequence of elements of $`S`$ has a point of accumulation
in $`S`$.

<pre>
<b>def</b> <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>, (∀ <span title="n : ℕ">n</span>, <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> ∈ <span title="S : Set C">S</span>) → ∃ <span title="v : C">v</span> ∈ <span title="S : Set C">S</span>, <a href="#decl-isaccumpt" title="LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop">IsAccumPt</a> <span title="z : ℕ → C">z</span> <span title="v : C">v</span>
</pre>

<sub>**Built from:** [`IsAccumPt`](#decl-isaccumpt "LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop")</sub>

<details><summary><sub><b>Results about it</b> (7)</sub></summary>

<sub>[`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`nonempty_iInter`](#decl-iscompactset-nonempty-iinter "LangComplex.IsCompactSet.nonempty_iInter {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {T : ℕ → Set C} (hTS : ∀ (n : ℕ), T n ⊆ S) (hT : ∀ (n : ℕ), IsClosedSet (T n)) (hne : ∀ (n : ℕ), (T n).Nonempty) (hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n) : ∃ v, ∀ (n : …"), [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)"), [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v"), [`uniformContinuous`](#decl-iscompactset-uniformcontinuous "LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε > 0 → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r"), [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i")</sub>

</details>

Lang lists an equivalent definition, (b): "every sequence of elements of $`S`$ has a
convergent subsequence whose limit is in $`S`$", and leaves the equivalence to the reader.
Here are the two directions we need: a point of accumulation is the limit of a
subsequence, and conversely.

<a id="decl-isaccumpt-exists-subseq"></a>

A point of accumulation is the limit of a subsequence. Choose $`\varphi(0)`$ with
$`\lvert z_{\varphi(0)} - v\rvert < 1`$, then $`\varphi(1) > \varphi(0)`$ with
$`\lvert z_{\varphi(1)} - v\rvert < 1/2`$, and so on.

<pre>
<b>theorem</b> <a href="#decl-isaccumpt-exists-subseq" title="LangComplex.IsAccumPt.exists_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v : C} (h : IsAccumPt z v) : ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v">IsAccumPt.exists_subseq</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="v : C">v</span> : <span title="C : Type u_1">C</span>} (<span title="h : IsAccumPt z v">h</span> : <a href="#decl-isaccumpt" title="LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop">IsAccumPt</a> <span title="z : ℕ → C">z</span> <span title="v : C">v</span>) :
    ∃ <span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L86" title="StrictMono {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">StrictMono</a> <span title="φ : ℕ → ℕ">φ</span> ∧ <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<span title="z : ℕ → C">z</span> ∘ <span title="φ : ℕ → ℕ">φ</span>) <span title="v : C">v</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- v : C</i>
  <i>-- h : IsAccumPt z v</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  <b>have</b> <span title="h' : ∀ (k N : ℕ), ∃ n ≥ N, cabs (z n - v) &lt; 1 / (↑k + 1)">h'</span> : ∀ <span title="k : ℕ">k</span> <span title="N : ℕ">N</span> : ℕ, ∃ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> - <span title="v : C">v</span>) &lt; 1 / ((<span title="k : ℕ">k</span> : ℝ) + 1) :=
    <b>fun</b> <span title="k : ℕ">k</span> <span title="N : ℕ">N</span> =&gt; <span title="h : IsAccumPt z v">h</span> _ (<b>by</b> positivity) <span title="N : ℕ">N</span>
  <i>-- h' : ∀ (k N : ℕ), ∃ n ≥ N, cabs (z n - v) &lt; 1 / (↑k + 1)</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  choose <span title="g : ℕ → ℕ → ℕ">g</span> <span title="hg_ge : ∀ (k N : ℕ), g k N ≥ N">hg_ge</span> <span title="hg_lt : ∀ (k N : ℕ), cabs (z (g k N) - v) &lt; 1 / (↑k + 1)">hg_lt</span> using <span title="h' : ∀ (k N : ℕ), ∃ n ≥ N, cabs (z n - v) &lt; 1 / (↑k + 1)">h'</span>
  <i>-- g : ℕ → ℕ → ℕ</i>
  <i>-- hg_ge : ∀ (k N : ℕ), g k N ≥ N</i>
  <i>-- hg_lt : ∀ (k N : ℕ), cabs (z (g k N) - v) &lt; 1 / (↑k + 1)</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  <b>let</b> <span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ := <b>fun</b> <span title="k : ℕ">k</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1357" title="Nat.rec {motive : ℕ → Sort u} (zero : motive Nat.zero) (succ : (n : ℕ) → motive n → motive n.succ) (t : ℕ) : motive t">Nat.rec</a> (<span title="g : ℕ → ℕ → ℕ">g</span> 0 0) (<b>fun</b> <span title="k : ℕ">k</span> <span title="prev : ℕ">prev</span> =&gt; <span title="g : ℕ → ℕ → ℕ">g</span> (<span title="k : ℕ">k</span> + 1) (<span title="prev : ℕ">prev</span> + 1)) <span title="k : ℕ">k</span>
  <i>-- φ : ℕ → ℕ := fun k =&gt; Nat.rec (g 0 0) (fun k prev =&gt; g (k + 1) (prev + 1)) k</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  <b>have</b> <span title="hφ_succ : ∀ (k : ℕ), φ (k + 1) = g (k + 1) (φ k + 1)">hφ_succ</span> : ∀ <span title="k : ℕ">k</span>, <span title="φ : ℕ → ℕ">φ</span> (<span title="k : ℕ">k</span> + 1) = <span title="g : ℕ → ℕ → ℕ">g</span> (<span title="k : ℕ">k</span> + 1) (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span> + 1) := <b>fun</b> <span title="k : ℕ">k</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
  <i>-- hφ_succ : ∀ (k : ℕ), φ (k + 1) = g (k + 1) (φ k + 1)</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  <b>have</b> <span title="hφ_close : ∀ (k : ℕ), cabs (z (φ k) - v) &lt; 1 / (↑k + 1)">hφ_close</span> : ∀ <span title="k : ℕ">k</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ℕ → C">z</span> (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span>) - <span title="v : C">v</span>) &lt; 1 / ((<span title="k : ℕ">k</span> : ℝ) + 1) := <b>by</b>
    intro <span title="k : ℕ">k</span>
    <i>-- k : ℕ</i>
    <i>-- ⊢ cabs (z (φ k) - v) &lt; 1 / (↑k + 1)</i>
    cases <span title="k : ℕ">k</span> <b>with</b>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt; exact <span title="hg_lt : ∀ (k N : ℕ), cabs (z (g k N) - v) &lt; 1 / (↑k + 1)">hg_lt</span> 0 0
              <i>-- ✓ goal closed</i>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="k : ℕ">k</span> =&gt;
      rw [<span title="hφ_succ : ∀ (k : ℕ), φ (k + 1) = g (k + 1) (φ k + 1)">hφ_succ</span>]
      <i>-- case succ</i>
      <i>-- ⊢ cabs (z (g (k + 1) (φ k + 1)) - v) &lt; 1 / (↑(k + 1) + 1)</i>
      exact <span title="hg_lt : ∀ (k N : ℕ), cabs (z (g k N) - v) &lt; 1 / (↑k + 1)">hg_lt</span> (<span title="k : ℕ">k</span> + 1) (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span> + 1)
  <i>-- hφ_close : ∀ (k : ℕ), cabs (z (φ k) - v) &lt; 1 / (↑k + 1)</i>
  <i>-- ⊢ ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="φ : ℕ → ℕ">φ</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Basic.lean#L577" title="strictMono_nat_of_lt_succ {α : Type u} [Preorder α] {f : ℕ → α} (hf : ∀ (n : ℕ), f n &lt; f (n + 1)) : StrictMono f">strictMono_nat_of_lt_succ</a> <b>fun</b> <span title="k : ℕ">k</span> =&gt; ?_, <b>fun</b> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- case refine_1</i>
  <i>-- k : ℕ</i>
  <i>-- ⊢ φ k &lt; φ (k + 1)</i>
  <i>--</i>
  <i>-- case refine_2</i>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((z ∘ φ) n - v) &lt; ε</i>
  · rw [<span title="hφ_succ : ∀ (k : ℕ), φ (k + 1) = g (k + 1) (φ k + 1)">hφ_succ</span>]
    <i>-- case refine_1</i>
    <i>-- ⊢ φ k &lt; g (k + 1) (φ k + 1)</i>
    exact <span title="hg_ge : ∀ (k N : ℕ), g k N ≥ N">hg_ge</span> (<span title="k : ℕ">k</span> + 1) (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span> + 1)
    <i>-- ✓ goal closed</i>
  · obtain ⟨<span title="K : ℕ">K</span>, <span title="hK : 1 / (↑K + 1) &lt; ε">hK</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Basic.lean#L214" title="exists_nat_one_div_lt {K : Type u_4} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {ε : K} (hε : 0 &lt; ε) : ∃ n, 1 / (↑n + 1) &lt; ε">exists_nat_one_div_lt</a> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case refine_2</i>
    <i>-- K : ℕ</i>
    <i>-- hK : 1 / (↑K + 1) &lt; ε</i>
    <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((z ∘ φ) n - v) &lt; ε</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="K : ℕ">K</span>, <b>fun</b> <span title="k : ℕ">k</span> <span title="hk : k ≥ K">hk</span> =&gt; ((<span title="hφ_close : ∀ (k : ℕ), cabs (z (φ k) - v) &lt; 1 / (↑k + 1)">hφ_close</span> <span title="k : ℕ">k</span>).trans_le ?_).trans <span title="hK : 1 / (↑K + 1) &lt; ε">hK</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case refine_2</i>
    <i>-- k : ℕ</i>
    <i>-- hk : k ≥ K</i>
    <i>-- ⊢ 1 / (↑k + 1) ≤ 1 / (↑K + 1)</i>
    gcongr
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`IsAccumPt`](#decl-isaccumpt "LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop")<br>**Used by:** [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w"), [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)")</sub>

<a id="decl-isaccumpt-of-subseq"></a>

Conversely, the limit of a subsequence is a point of accumulation.

<pre>
<b>theorem</b> <a href="#decl-isaccumpt-of-subseq" title="LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v">isAccumPt_of_subseq</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ} (<span title="hφ : StrictMono φ">hφ</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L86" title="StrictMono {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">StrictMono</a> <span title="φ : ℕ → ℕ">φ</span>) {<span title="v : C">v</span> : <span title="C : Type u_1">C</span>}
    (<span title="h : SeqLim (z ∘ φ) v">h</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<span title="z : ℕ → C">z</span> ∘ <span title="φ : ℕ → ℕ">φ</span>) <span title="v : C">v</span>) : <a href="#decl-isaccumpt" title="LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop">IsAccumPt</a> <span title="z : ℕ → C">z</span> <span title="v : C">v</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- v : C</i>
  <i>-- h : SeqLim (z ∘ φ) v</i>
  <i>-- ⊢ IsAccumPt z v</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> <span title="N : ℕ">N</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- N : ℕ</i>
  <i>-- ⊢ ∃ n ≥ N, cabs (z n - v) &lt; ε</i>
  obtain ⟨<span title="K : ℕ">K</span>, <span title="hK : ∀ n ≥ K, cabs ((z ∘ φ) n - v) &lt; ε">hK</span>⟩ := <span title="h : SeqLim (z ∘ φ) v">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- N K : ℕ</i>
  <i>-- hK : ∀ n ≥ K, cabs ((z ∘ φ) n - v) &lt; ε</i>
  <i>-- ⊢ ∃ n ≥ N, cabs (z n - v) &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="φ : ℕ → ℕ">φ</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1432" title="Max.max {α : Type u} [self : Max α] : α → α → α">max</a> <span title="K : ℕ">K</span> <span title="N : ℕ">N</span>), (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L164" title="le_max_right {α : Type u_1} [LinearOrder α] (a b : α) : b ≤ max a b">le_max_right</a> <span title="K : ℕ">K</span> <span title="N : ℕ">N</span>).trans (<span title="hφ : StrictMono φ">hφ</span>.id_le _), <span title="hK : ∀ n ≥ K, cabs ((z ∘ φ) n - v) &lt; ε">hK</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L161" title="le_max_left {α : Type u_1} [LinearOrder α] (a b : α) : a ≤ max a b">le_max_left</a> <span title="K : ℕ">K</span> <span title="N : ℕ">N</span>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`IsAccumPt`](#decl-isaccumpt "LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop")<br>**Used by:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)")</sub>

<a id="decl-isaccumpt-eq-of-seqlim"></a>

A convergent sequence has only one point of accumulation, its limit: a subsequence
converging to $`v`$ also converges to the limit $`w`$, and limits are unique.

<pre>
<b>theorem</b> <a href="#decl-isaccumpt-eq-of-seqlim" title="LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w">IsAccumPt.eq_of_seqLim</a> {<span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>} {<span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hv : IsAccumPt z v">hv</span> : <a href="#decl-isaccumpt" title="LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop">IsAccumPt</a> <span title="z : ℕ → C">z</span> <span title="v : C">v</span>)
    (<span title="hw : SeqLim z w">hw</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="w : C">w</span>) : <span title="v : C">v</span> = <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : ℕ → C</i>
  <i>-- v w : C</i>
  <i>-- hv : IsAccumPt z v</i>
  <i>-- hw : SeqLim z w</i>
  <i>-- ⊢ v = w</i>
  obtain ⟨<span title="φ : ℕ → ℕ">φ</span>, <span title="hφ : StrictMono φ">hφ</span>, <span title="hlim : SeqLim (z ∘ φ) v">hlim</span>⟩ := <span title="hv : IsAccumPt z v">hv</span>.exists_subseq
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- hlim : SeqLim (z ∘ φ) v</i>
  <i>-- ⊢ v = w</i>
  exact <span title="hlim : SeqLim (z ∘ φ) v">hlim</span>.unique (<span title="hw : SeqLim z w">hw</span>.comp_strictMono <span title="hφ : StrictMono φ">hφ</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`IsAccumPt`](#decl-isaccumpt "LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop") · **Uses:** [`unique`](#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`comp_strictMono`](#decl-seqlim-comp-strictmono "LangComplex.SeqLim.comp_strictMono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w : C} (h : SeqLim z w) {φ : ℕ → ℕ} (hφ : StrictMono φ) : SeqLim (z ∘ φ) w"), [`exists_subseq`](#decl-isaccumpt-exists-subseq "LangComplex.IsAccumPt.exists_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v : C} (h : IsAccumPt z v) : ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v")<br>**Used by:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<a id="decl-isadherent-exists-seq"></a>

A point adherent to $`S`$ is the limit of a sequence in $`S`$: choose $`z_n \in S`$ with
$`\lvert z_n - \alpha\rvert < 1/(n+1)`$.

<pre>
<b>theorem</b> <a href="#decl-isadherent-exists-seq" title="LangComplex.IsAdherent.exists_seq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {α : C} (h : IsAdherent S α) : ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α">IsAdherent.exists_seq</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> : <span title="C : Type u_1">C</span>} (<span title="h : IsAdherent S α">h</span> : <a href="#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="α : C">α</span>) :
    ∃ <span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span>, (∀ <span title="n : ℕ">n</span>, <span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span> ∈ <span title="S : Set C">S</span>) ∧ <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> <span title="z : ℕ → C">z</span> <span title="α : C">α</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- α : C</i>
  <i>-- h : IsAdherent S α</i>
  <i>-- ⊢ ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α</i>
  <b>have</b> <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, z ∈ disc α (1 / (↑n + 1))">h'</span> : ∀ <span title="n : ℕ">n</span> : ℕ, ∃ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="α : C">α</span> (1 / ((<span title="n : ℕ">n</span> : ℝ) + 1)) := <b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="h : IsAdherent S α">h</span> _ (<b>by</b> positivity)
  <i>-- h' : ∀ (n : ℕ), ∃ z ∈ S, z ∈ disc α (1 / (↑n + 1))</i>
  <i>-- ⊢ ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α</i>
  choose <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="hz : ∀ (n : ℕ), z n ∈ disc α (1 / (↑n + 1))">hz</span> using <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, z ∈ disc α (1 / (↑n + 1))">h'</span>
  <i>-- z : ℕ → C</i>
  <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
  <i>-- hz : ∀ (n : ℕ), z n ∈ disc α (1 / (↑n + 1))</i>
  <i>-- ⊢ ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : ℕ → C">z</span>, <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>, <b>fun</b> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs (z n - α) &lt; ε</i>
  obtain ⟨<span title="K : ℕ">K</span>, <span title="hK : 1 / (↑K + 1) &lt; ε">hK</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Basic.lean#L214" title="exists_nat_one_div_lt {K : Type u_4} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {ε : K} (hε : 0 &lt; ε) : ∃ n, 1 / (↑n + 1) &lt; ε">exists_nat_one_div_lt</a> <span title="hε : ε &gt; 0">hε</span>
  <i>-- K : ℕ</i>
  <i>-- hK : 1 / (↑K + 1) &lt; ε</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs (z n - α) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="K : ℕ">K</span>, <b>fun</b> <span title="n : ℕ">n</span> <span title="hn : n ≥ K">hn</span> =&gt; ((<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mp (<span title="hz : ∀ (n : ℕ), z n ∈ disc α (1 / (↑n + 1))">hz</span> <span title="n : ℕ">n</span>)).trans_le ?_).trans <span title="hK : 1 / (↑K + 1) &lt; ε">hK</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- n : ℕ</i>
  <i>-- hn : n ≥ K</i>
  <i>-- ⊢ 1 / (↑n + 1) ≤ 1 / (↑K + 1)</i>
  gcongr
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`SeqLim`](#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop") · **Uses:** [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="theorem-4-1-compact-means-closed-and-bounded-p-22"></a>

## Theorem 4.1: compact means closed and bounded (p. 22)

<a id="decl-iscompactset-iff"></a>

**Theorem 4.1.** A set of complex numbers is compact if and only if it is closed and
bounded.

*Proof (Lang).* Compact ⇒ bounded: otherwise pick $`z_n \in S`$ with
$`\lvert z_n\rvert > n`$; this sequence has no point of accumulation $`v`$, since
$`\lvert z_n\rvert \le \lvert z_n - v\rvert + \lvert v\rvert`$. Compact ⇒ closed: a point
$`v`$ of the closure is the limit of some $`z_n \in S`$; a point of accumulation of $`\{z_n\}`$
in $`S`$ must be $`v`$. Closed and bounded ⇒ compact: given $`z_n = x_n + iy_n`$ in $`S`$, use
**Bolzano–Weierstrass** twice, first on $`\{x_n\}`$, then on the imaginary parts of the
resulting subsequence. The sub-subsequence converges to some $`a + ib`$, which lies in $`S`$
because $`S`$ is closed.

<pre>
<b>theorem</b> <a href="#decl-iscompactset-iff" title="LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S">isCompactSet_iff</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span> ↔ <a href="#decl-isclosedset" title="LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsClosedSet</a> <span title="S : Set C">S</span> ∧ <a href="#decl-isboundedset" title="LangComplex.IsBoundedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsBoundedSet</a> <span title="S : Set C">S</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- ⊢ IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ IsCompactSet S → IsClosedSet S ∧ IsBoundedSet S</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ IsClosedSet S ∧ IsBoundedSet S → IsCompactSet S</i>
  · intro <span title="hS : IsCompactSet S">hS</span>
    <i>-- case mp</i>
    <i>-- hS : IsCompactSet S</i>
    <i>-- ⊢ IsClosedSet S ∧ IsBoundedSet S</i>
    constructor
    <i>-- case mp.left</i>
    <i>-- ⊢ IsClosedSet S</i>
    <i>--</i>
    <i>-- case mp.right</i>
    <i>-- ⊢ IsBoundedSet S</i>
    · <i>-- closed</i>
      intro <span title="α : C">α</span> <span title="hα : IsBoundaryPt S α">hα</span>
      <i>-- case mp.left</i>
      <i>-- α : C</i>
      <i>-- hα : IsBoundaryPt S α</i>
      <i>-- ⊢ α ∈ S</i>
      obtain ⟨<span title="z : ℕ → C">z</span>, <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>, <span title="hz : SeqLim z α">hz</span>⟩ := ((<a href="#decl-isadherent-iff" title="LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α">isAdherent_iff</a> <span title="S : Set C">S</span> <span title="α : C">α</span>).mpr (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L669" title="Or.inl {a b : Prop} (h : a) : a ∨ b">Or.inl</a> <span title="hα : IsBoundaryPt S α">hα</span>)).exists_seq
      <i>-- case mp.left</i>
      <i>-- z : ℕ → C</i>
      <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
      <i>-- hz : SeqLim z α</i>
      <i>-- ⊢ α ∈ S</i>
      obtain ⟨<span title="v : C">v</span>, <span title="hvS : v ∈ S">hvS</span>, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>
      <i>-- case mp.left</i>
      <i>-- v : C</i>
      <i>-- hvS : v ∈ S</i>
      <i>-- hv : IsAccumPt z v</i>
      <i>-- ⊢ α ∈ S</i>
      exact <span title="hv : IsAccumPt z v">hv</span>.eq_of_seqLim <span title="hz : SeqLim z α">hz</span> ▸ <span title="hvS : v ∈ S">hvS</span>
      <i>-- ✓ goal closed</i>
    · <i>-- bounded</i>
      by_contra <span title="hb : ¬IsBoundedSet S">hb</span>
      <i>-- case mp.right</i>
      <i>-- hb : ¬IsBoundedSet S</i>
      <i>-- ⊢ False</i>
      <b>have</b> <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, ↑n &lt; cabs z">h'</span> : ∀ <span title="n : ℕ">n</span> : ℕ, ∃ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, (<span title="n : ℕ">n</span> : ℝ) &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> := <b>by</b>
        intro <span title="n : ℕ">n</span>
        <i>-- n : ℕ</i>
        <i>-- ⊢ ∃ z ∈ S, ↑n &lt; cabs z</i>
        by_contra <span title="hn : ¬∃ z ∈ S, ↑n &lt; cabs z">hn</span>
        <i>-- hn : ¬∃ z ∈ S, ↑n &lt; cabs z</i>
        <i>-- ⊢ False</i>
        push <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L308" title="Not (a : Prop) : Prop">Not</a> <b>at</b> <span title="hn : ¬∃ z ∈ S, ↑n &lt; cabs z">hn</span>
        <i>-- hn : ∀ z ∈ S, cabs z ≤ ↑n</i>
        <i>-- ⊢ False</i>
        exact <span title="hb : ¬IsBoundedSet S">hb</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="n : ℕ">n</span> + 1, <b>by</b> positivity, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> =&gt; (<span title="hn : ∀ z ∈ S, cabs z ≤ ↑n">hn</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span>).trans (<b>by</b> linarith)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- case mp.right</i>
      <i>-- h' : ∀ (n : ℕ), ∃ z ∈ S, ↑n &lt; cabs z</i>
      <i>-- ⊢ False</i>
      choose <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="hz : ∀ (n : ℕ), ↑n &lt; cabs (z n)">hz</span> using <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, ↑n &lt; cabs z">h'</span>
      <i>-- case mp.right</i>
      <i>-- z : ℕ → C</i>
      <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
      <i>-- hz : ∀ (n : ℕ), ↑n &lt; cabs (z n)</i>
      <i>-- ⊢ False</i>
      obtain ⟨<span title="v : C">v</span>, -, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>
      <i>-- case mp.right</i>
      <i>-- v : C</i>
      <i>-- hv : IsAccumPt z v</i>
      <i>-- ⊢ False</i>
      obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : cabs v + 1 &lt; ↑N">hN</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Defs.lean#L76" title="exists_nat_gt {R : Type u_1} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [Archimedean R] (x : R) : ∃ n, x &lt; ↑n">exists_nat_gt</a> (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1)
      <i>-- case mp.right</i>
      <i>-- N : ℕ</i>
      <i>-- hN : cabs v + 1 &lt; ↑N</i>
      <i>-- ⊢ False</i>
      obtain ⟨<span title="n : ℕ">n</span>, <span title="hn : n ≥ N">hn</span>, <span title="hclose : cabs (z n - v) &lt; 1">hclose</span>⟩ := <span title="hv : IsAccumPt z v">hv</span> 1 <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <span title="N : ℕ">N</span>
      <i>-- case mp.right</i>
      <i>-- n : ℕ</i>
      <i>-- hn : n ≥ N</i>
      <i>-- hclose : cabs (z n - v) &lt; 1</i>
      <i>-- ⊢ False</i>
      <b>have</b> <span title="h1 : cabs (z n) ≤ cabs (z n - v) + cabs v">h1</span> := <a href="#decl-cabs-le-cabs-sub-add" title="LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w">cabs_le_cabs_sub_add</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) <span title="v : C">v</span>
      <i>-- case mp.right</i>
      <i>-- h1 : cabs (z n) ≤ cabs (z n - v) + cabs v</i>
      <i>-- ⊢ False</i>
      <b>have</b> <span title="h2 : ↑N ≤ ↑n">h2</span> : (<span title="N : ℕ">N</span> : ℝ) ≤ <span title="n : ℕ">n</span> := <b>by</b> exact_mod_cast <span title="hn : n ≥ N">hn</span>
      <i>-- case mp.right</i>
      <i>-- h2 : ↑N ≤ ↑n</i>
      <i>-- ⊢ False</i>
      linarith only [<span title="hz : ∀ (n : ℕ), ↑n &lt; cabs (z n)">hz</span> <span title="n : ℕ">n</span>, <span title="h1 : cabs (z n) ≤ cabs (z n - v) + cabs v">h1</span>, <span title="h2 : ↑N ≤ ↑n">h2</span>, <span title="hN : cabs v + 1 &lt; ↑N">hN</span>, <span title="hclose : cabs (z n - v) &lt; 1">hclose</span>]
      <i>-- ✓ goal closed</i>
  · rintro ⟨<span title="hclosed : IsClosedSet S">hclosed</span>, <span title="B : ℝ">B</span>, -, <span title="hbound : ∀ z ∈ S, cabs z ≤ B">hbound</span>⟩ <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>
    <i>-- case mpr</i>
    <i>-- hclosed : IsClosedSet S</i>
    <i>-- B : ℝ</i>
    <i>-- hbound : ∀ z ∈ S, cabs z ≤ B</i>
    <i>-- z : ℕ → C</i>
    <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    <b>have</b> <span title="hre : ∀ (n : ℕ), |re (z n)| ≤ B">hre</span> : ∀ <span title="n : ℕ">n</span>, |<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)| ≤ <span title="B : ℝ">B</span> := <b>fun</b> <span title="n : ℕ">n</span> =&gt; (<a href="#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> _).trans (<span title="hbound : ∀ z ∈ S, cabs z ≤ B">hbound</span> _ (<span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="n : ℕ">n</span>))
    <i>-- case mpr</i>
    <i>-- hre : ∀ (n : ℕ), |re (z n)| ≤ B</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    obtain ⟨<span title="a : ℝ">a</span>, <span title="φ₁ : ℕ → ℕ">φ₁</span>, <span title="hφ₁ : StrictMono φ₁">hφ₁</span>, <span title="ha : Reals.SeqTendsto ((fun n =&gt; re (z n)) ∘ φ₁) a">ha</span>⟩ := <a href="../Prerequisites.md#decl-bolzano-weierstrass" title="Reals.bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ (n : ℕ), |x n| ≤ B) : ∃ a φ, StrictMono φ ∧ Reals.SeqTendsto (x ∘ φ) a">Reals.bolzano_weierstrass</a> <span title="hre : ∀ (n : ℕ), |re (z n)| ≤ B">hre</span>
    <i>-- case mpr</i>
    <i>-- a : ℝ</i>
    <i>-- φ₁ : ℕ → ℕ</i>
    <i>-- hφ₁ : StrictMono φ₁</i>
    <i>-- ha : Reals.SeqTendsto ((fun n =&gt; re (z n)) ∘ φ₁) a</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    <b>have</b> <span title="him : ∀ (k : ℕ), |im (z (φ₁ k))| ≤ B">him</span> : ∀ <span title="k : ℕ">k</span>, |<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : ℕ → C">z</span> (<span title="φ₁ : ℕ → ℕ">φ₁</span> <span title="k : ℕ">k</span>))| ≤ <span title="B : ℝ">B</span> :=
      <b>fun</b> <span title="k : ℕ">k</span> =&gt; (<a href="#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> _).trans (<span title="hbound : ∀ z ∈ S, cabs z ≤ B">hbound</span> _ (<span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> _))
    <i>-- case mpr</i>
    <i>-- him : ∀ (k : ℕ), |im (z (φ₁ k))| ≤ B</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    obtain ⟨<span title="b : ℝ">b</span>, <span title="φ₂ : ℕ → ℕ">φ₂</span>, <span title="hφ₂ : StrictMono φ₂">hφ₂</span>, <span title="hb : Reals.SeqTendsto ((fun n =&gt; im (z (φ₁ n))) ∘ φ₂) b">hb</span>⟩ := <a href="../Prerequisites.md#decl-bolzano-weierstrass" title="Reals.bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ (n : ℕ), |x n| ≤ B) : ∃ a φ, StrictMono φ ∧ Reals.SeqTendsto (x ∘ φ) a">Reals.bolzano_weierstrass</a> <span title="him : ∀ (k : ℕ), |im (z (φ₁ k))| ≤ B">him</span>
    <i>-- case mpr</i>
    <i>-- b : ℝ</i>
    <i>-- φ₂ : ℕ → ℕ</i>
    <i>-- hφ₂ : StrictMono φ₂</i>
    <i>-- hb : Reals.SeqTendsto ((fun n =&gt; im (z (φ₁ n))) ∘ φ₂) b</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    <b>have</b> <span title="hlim : SeqLim (z ∘ φ₁ ∘ φ₂) (↑a + ↑b * i)">hlim</span> : <a href="#decl-seqlim" title="LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop">SeqLim</a> (<span title="z : ℕ → C">z</span> ∘ (<span title="φ₁ : ℕ → ℕ">φ₁</span> ∘ <span title="φ₂ : ℕ → ℕ">φ₂</span>)) ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) :=
      <a href="#decl-seqlim-of-re-im" title="LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n =&gt; re (z n)) a) (hb : Reals.SeqTendsto (fun n =&gt; im (z n)) b) : SeqLim z (↑a + ↑b * i)">seqLim_of_re_im</a> (z := <span title="z : ℕ → C">z</span> ∘ (<span title="φ₁ : ℕ → ℕ">φ₁</span> ∘ <span title="φ₂ : ℕ → ℕ">φ₂</span>)) (<a href="#decl-reals-seqtendsto-comp-strictmono" title="LangComplex.Reals.SeqTendsto.comp_strictMono {x : ℕ → ℝ} {a : ℝ} (h : Reals.SeqTendsto x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Reals.SeqTendsto (x ∘ φ) a">Reals.SeqTendsto.comp_strictMono</a> <span title="ha : Reals.SeqTendsto ((fun n =&gt; re (z n)) ∘ φ₁) a">ha</span> <span title="hφ₂ : StrictMono φ₂">hφ₂</span>) <span title="hb : Reals.SeqTendsto ((fun n =&gt; im (z (φ₁ n))) ∘ φ₂) b">hb</span>
    <i>-- case mpr</i>
    <i>-- hlim : SeqLim (z ∘ φ₁ ∘ φ₂) (↑a + ↑b * i)</i>
    <i>-- ⊢ ∃ v ∈ S, IsAccumPt z v</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, <a href="#decl-mem-of-isadherent" title="LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S">mem_of_isAdherent</a> <span title="hclosed : IsClosedSet S">hclosed</span> ?_, <a href="#decl-isaccumpt-of-subseq" title="LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v">isAccumPt_of_subseq</a> (<span title="hφ₁ : StrictMono φ₁">hφ₁</span>.comp <span title="hφ₂ : StrictMono φ₂">hφ₂</span>) <span title="hlim : SeqLim (z ∘ φ₁ ∘ φ₂) (↑a + ↑b * i)">hlim</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case mpr</i>
    <i>-- ⊢ IsAdherent S (↑a + ↑b * i)</i>
    intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
    <i>-- case mpr</i>
    <i>-- r : ℝ</i>
    <i>-- hr : r &gt; 0</i>
    <i>-- ⊢ ∃ z ∈ S, z ∈ disc (↑a + ↑b * i) r</i>
    obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs ((z ∘ φ₁ ∘ φ₂) n - (↑a + ↑b * i)) &lt; r">hN</span>⟩ := <span title="hlim : SeqLim (z ∘ φ₁ ∘ φ₂) (↑a + ↑b * i)">hlim</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
    <i>-- case mpr</i>
    <i>-- N : ℕ</i>
    <i>-- hN : ∀ n ≥ N, cabs ((z ∘ φ₁ ∘ φ₂) n - (↑a + ↑b * i)) &lt; r</i>
    <i>-- ⊢ ∃ z ∈ S, z ∈ disc (↑a + ↑b * i) r</i>
    exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> _, <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mpr (<span title="hN : ∀ n ≥ N, cabs ((z ∘ φ₁ ∘ φ₂) n - (↑a + ↑b * i)) &lt; r">hN</span> <span title="N : ℕ">N</span> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/PartialOrder.lean#L66" title="le_rfl {α : Type u_1} [Preorder α] {a : α} : a ≤ a">le_rfl</a>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsClosedSet`](#decl-isclosedset "LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop"), [`IsBoundedSet`](#decl-isboundedset "LangComplex.IsBoundedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`cabs_le_cabs_sub_add`](#decl-cabs-le-cabs-sub-add "LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w"), [`abs_re_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`isAdherent_iff`](#decl-isadherent-iff "LangComplex.isAdherent_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α"), [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`comp_strictMono`](#decl-reals-seqtendsto-comp-strictmono "LangComplex.Reals.SeqTendsto.comp_strictMono {x : ℕ → ℝ} {a : ℝ} (h : Reals.SeqTendsto x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Reals.SeqTendsto (x ∘ φ) a"), [`seqLim_of_re_im`](#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`isAccumPt_of_subseq`](#decl-isaccumpt-of-subseq "LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v"), [`eq_of_seqLim`](#decl-isaccumpt-eq-of-seqlim "LangComplex.IsAccumPt.eq_of_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v w : C} (hv : IsAccumPt z v) (hw : SeqLim z w) : v = w"), [`exists_seq`](#decl-isadherent-exists-seq "LangComplex.IsAdherent.exists_seq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} {α : C} (h : IsAdherent S α) : ∃ z, (∀ (n : ℕ), z n ∈ S) ∧ SeqLim z α"), [`bolzano_weierstrass`](../Prerequisites.md#decl-bolzano-weierstrass "Reals.bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ (n : ℕ), |x n| ≤ B) : ∃ a φ, StrictMono φ ∧ Reals.SeqTendsto (x ∘ φ) a")<br>**Used by:** [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="theorems-4-2-4-5-pp-22-24"></a>

## Theorems 4.2–4.5 (pp. 22–24)

<a id="decl-iscompactset-nonempty-iinter"></a>

**Theorem 4.2.** Let $`S`$ be compact and $`S_0 \supset S_1 \supset \cdots`$ nonempty
closed subsets of $`S`$. Then some point lies in every $`S_n`$.

*Proof (Lang).* Pick $`z_n \in S_n`$; let $`v`$ be a point of accumulation. For each $`n`$,
infinitely many $`z_m`$ with $`m \ge n`$ lie in $`S_m \subseteq S_n`$ near $`v`$, so $`v`$ is
adherent to $`S_n`$, and $`S_n`$ is closed.

<pre>
<b>theorem</b> <a href="#decl-iscompactset-nonempty-iinter" title="LangComplex.IsCompactSet.nonempty_iInter {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {T : ℕ → Set C} (hTS : ∀ (n : ℕ), T n ⊆ S) (hT : ∀ (n : ℕ), IsClosedSet (T n)) (hne : ∀ (n : ℕ), (T n).Nonempty) (hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n) : ∃ v, ∀ (n : …">IsCompactSet.nonempty_iInter</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) {<span title="T : ℕ → Set C">T</span> : ℕ → <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>}
    (<span title="hTS : ∀ (n : ℕ), T n ⊆ S">hTS</span> : ∀ <span title="n : ℕ">n</span>, <span title="T : ℕ → Set C">T</span> <span title="n : ℕ">n</span> ⊆ <span title="S : Set C">S</span>) (<span title="hT : ∀ (n : ℕ), IsClosedSet (T n)">hT</span> : ∀ <span title="n : ℕ">n</span>, <a href="#decl-isclosedset" title="LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsClosedSet</a> (<span title="T : ℕ → Set C">T</span> <span title="n : ℕ">n</span>)) (<span title="hne : ∀ (n : ℕ), (T n).Nonempty">hne</span> : ∀ <span title="n : ℕ">n</span>, (<span title="T : ℕ → Set C">T</span> <span title="n : ℕ">n</span>).Nonempty)
    (<span title="hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n">hmono</span> : ∀ <span title="n : ℕ">n</span>, <span title="T : ℕ → Set C">T</span> (<span title="n : ℕ">n</span> + 1) ⊆ <span title="T : ℕ → Set C">T</span> <span title="n : ℕ">n</span>) : ∃ <span title="v : C">v</span>, ∀ <span title="n : ℕ">n</span>, <span title="v : C">v</span> ∈ <span title="T : ℕ → Set C">T</span> <span title="n : ℕ">n</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- T : ℕ → Set C</i>
  <i>-- hTS : ∀ (n : ℕ), T n ⊆ S</i>
  <i>-- hT : ∀ (n : ℕ), IsClosedSet (T n)</i>
  <i>-- hne : ∀ (n : ℕ), (T n).Nonempty</i>
  <i>-- hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n</i>
  <i>-- ⊢ ∃ v, ∀ (n : ℕ), v ∈ T n</i>
  choose <span title="z : ℕ → C">z</span> <span title="hz : ∀ (n : ℕ), z n ∈ T n">hz</span> using <span title="hne : ∀ (n : ℕ), (T n).Nonempty">hne</span>
  <i>-- z : ℕ → C</i>
  <i>-- hz : ∀ (n : ℕ), z n ∈ T n</i>
  <i>-- ⊢ ∃ v, ∀ (n : ℕ), v ∈ T n</i>
  obtain ⟨<span title="v : C">v</span>, -, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="hTS : ∀ (n : ℕ), T n ⊆ S">hTS</span> <span title="n : ℕ">n</span> (<span title="hz : ∀ (n : ℕ), z n ∈ T n">hz</span> <span title="n : ℕ">n</span>))
  <i>-- v : C</i>
  <i>-- hv : IsAccumPt z v</i>
  <i>-- ⊢ ∃ v, ∀ (n : ℕ), v ∈ T n</i>
  <b>have</b> <span title="anti : Antitone T">anti</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L68" title="Antitone {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">Antitone</a> <span title="T : ℕ → Set C">T</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Basic.lean#L560" title="antitone_nat_of_succ_le {α : Type u} [Preorder α] {f : ℕ → α} (hf : ∀ (n : ℕ), f (n + 1) ≤ f n) : Antitone f">antitone_nat_of_succ_le</a> <span title="hmono : ∀ (n : ℕ), T (n + 1) ⊆ T n">hmono</span>
  <i>-- anti : Antitone T</i>
  <i>-- ⊢ ∃ v, ∀ (n : ℕ), v ∈ T n</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="v : C">v</span>, <b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="#decl-mem-of-isadherent" title="LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S">mem_of_isAdherent</a> (<span title="hT : ∀ (n : ℕ), IsClosedSet (T n)">hT</span> <span title="n : ℕ">n</span>) <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- n : ℕ</i>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- ⊢ ∃ z ∈ T n, z ∈ disc v r</i>
  obtain ⟨<span title="m : ℕ">m</span>, <span title="hm : m ≥ n">hm</span>, <span title="hclose : cabs (z m - v) &lt; r">hclose</span>⟩ := <span title="hv : IsAccumPt z v">hv</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span> <span title="n : ℕ">n</span>
  <i>-- m : ℕ</i>
  <i>-- hm : m ≥ n</i>
  <i>-- hclose : cabs (z m - v) &lt; r</i>
  <i>-- ⊢ ∃ z ∈ T n, z ∈ disc v r</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span>, <span title="anti : Antitone T">anti</span> <span title="hm : m ≥ n">hm</span> (<span title="hz : ∀ (n : ℕ), z n ∈ T n">hz</span> <span title="m : ℕ">m</span>), <span title="hclose : cabs (z m - v) &lt; r">hclose</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsClosedSet`](#decl-isclosedset "LangComplex.IsClosedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S")</sub>

<a id="decl-iscompactset-image"></a>

**Theorem 4.3.** The image of a compact set under a continuous function is compact.

*Proof (Lang).* Given $`w_n = f(z_n)`$, a subsequence $`z_{n_k}`$ converges to some
$`v \in S`$, and by continuity $`w_{n_k} = f(z_{n_k}) \to f(v)`$.

<pre>
<b>theorem</b> <a href="#decl-iscompactset-image" title="LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)">IsCompactSet.image</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>}
    (<span title="hf : ContinuousOn' f S">hf</span> : <a href="#decl-continuouson" title="LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop">ContinuousOn'</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span>) : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> (<span title="f : C → C">f</span> '' <span title="S : Set C">S</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- f : C → C</i>
  <i>-- hf : ContinuousOn' f S</i>
  <i>-- ⊢ IsCompactSet (f '' S)</i>
  intro <span title="w : ℕ → C">w</span> <span title="hw : ∀ (n : ℕ), w n ∈ f '' S">hw</span>
  <i>-- w : ℕ → C</i>
  <i>-- hw : ∀ (n : ℕ), w n ∈ f '' S</i>
  <i>-- ⊢ ∃ v ∈ f '' S, IsAccumPt w v</i>
  choose <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="hzw : ∀ (n : ℕ), f (z n) = w n">hzw</span> using <span title="hw : ∀ (n : ℕ), w n ∈ f '' S">hw</span>
  <i>-- w z : ℕ → C</i>
  <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
  <i>-- hzw : ∀ (n : ℕ), f (z n) = w n</i>
  <i>-- ⊢ ∃ v ∈ f '' S, IsAccumPt w v</i>
  obtain ⟨<span title="v : C">v</span>, <span title="hvS : v ∈ S">hvS</span>, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>
  <i>-- v : C</i>
  <i>-- hvS : v ∈ S</i>
  <i>-- hv : IsAccumPt z v</i>
  <i>-- ⊢ ∃ v ∈ f '' S, IsAccumPt w v</i>
  obtain ⟨<span title="φ : ℕ → ℕ">φ</span>, <span title="hφ : StrictMono φ">hφ</span>, <span title="hlim : SeqLim (z ∘ φ) v">hlim</span>⟩ := <span title="hv : IsAccumPt z v">hv</span>.exists_subseq
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- hlim : SeqLim (z ∘ φ) v</i>
  <i>-- ⊢ ∃ v ∈ f '' S, IsAccumPt w v</i>
  <b>have</b> <span title="hfl : SeqLim (fun n =&gt; f ((z ∘ φ) n)) (f v)">hfl</span> := <span title="hlim : SeqLim (z ∘ φ) v">hlim</span>.comp_continuousAt (<span title="hf : ContinuousOn' f S">hf</span> <span title="v : C">v</span> <span title="hvS : v ∈ S">hvS</span>) (<b>fun</b> <span title="k : ℕ">k</span> =&gt; <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span>))
  <i>-- hfl : SeqLim (fun n =&gt; f ((z ∘ φ) n)) (f v)</i>
  <i>-- ⊢ ∃ v ∈ f '' S, IsAccumPt w v</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="f : C → C">f</span> <span title="v : C">v</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="v : C">v</span>, <span title="hvS : v ∈ S">hvS</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>, <a href="#decl-isaccumpt-of-subseq" title="LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v">isAccumPt_of_subseq</a> <span title="hφ : StrictMono φ">hφ</span> <b>fun</b> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((w ∘ φ) n - f v) &lt; ε</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : ∀ n ≥ N, cabs ((fun n =&gt; f ((z ∘ φ) n)) n - f v) &lt; ε">hN</span>⟩ := <span title="hfl : SeqLim (fun n =&gt; f ((z ∘ φ) n)) (f v)">hfl</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- N : ℕ</i>
  <i>-- hN : ∀ n ≥ N, cabs ((fun n =&gt; f ((z ∘ φ) n)) n - f v) &lt; ε</i>
  <i>-- ⊢ ∃ N, ∀ n ≥ N, cabs ((w ∘ φ) n - f v) &lt; ε</i>
  exact ⟨<span title="N : ℕ">N</span>, <b>fun</b> <span title="k : ℕ">k</span> <span title="hk : k ≥ N">hk</span> =&gt; <b>by</b>
    change <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : ℕ → C">w</span> (<span title="φ : ℕ → ℕ">φ</span> <span title="k : ℕ">k</span>) - <span title="f : C → C">f</span> <span title="v : C">v</span>) &lt; <span title="ε : ℝ">ε</span>
    <i>-- ⊢ cabs (w (φ k) - f v) &lt; ε</i>
    rw [← <span title="hzw : ∀ (n : ℕ), f (z n) = w n">hzw</span>]
    <i>-- ⊢ cabs (f (z (φ k)) - f v) &lt; ε</i>
    exact <span title="hN : ∀ n ≥ N, cabs ((fun n =&gt; f ((z ∘ φ) n)) n - f v) &lt; ε">hN</span> <span title="k : ℕ">k</span> <span title="hk : k ≥ N">hk</span>⟩
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`ContinuousOn'`](#decl-continuouson "LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`comp_continuousAt`](#decl-seqlim-comp-continuousat "LangComplex.SeqLim.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {v : C} {z : ℕ → C} (hf : ContinuousAt' f S v) (hz : SeqLim z v) (hS : ∀ (n : ℕ), z n ∈ S) : SeqLim (fun n => f (z n)) (f v)"), [`exists_subseq`](#decl-isaccumpt-exists-subseq "LangComplex.IsAccumPt.exists_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {v : C} (h : IsAccumPt z v) : ∃ φ, StrictMono φ ∧ SeqLim (z ∘ φ) v"), [`isAccumPt_of_subseq`](#decl-isaccumpt-of-subseq "LangComplex.isAccumPt_of_subseq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C} (h : SeqLim (z ∘ φ) v) : IsAccumPt z v")<br>**Used by:** [`exists_max`](#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v")</sub>

<a id="decl-iscompactset-exists-max"></a>

**Theorem 4.4.** A continuous real-valued function on a nonempty compact set has a
maximum.

*Proof (Lang).* The image $`f(S)`$ is compact (Theorem 4.3), hence closed and bounded
(Theorem 4.1). Let $`b`$ be its **least upper bound**. Then $`b`$ is adherent to $`f(S)`$, so
lies in $`f(S)`$ because $`f(S)`$ is closed.

Lang's compactness is about sets of complex numbers, so we view the real values
$`f(z)`$ as complex numbers.

<pre>
<b>theorem</b> <a href="#decl-iscompactset-exists-max" title="LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z =&gt; ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v">IsCompactSet.exists_max</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) (<span title="hne : S.Nonempty">hne</span> : <span title="S : Set C">S</span>.Nonempty)
    {<span title="f : C → ℝ">f</span> : <span title="C : Type u_1">C</span> → ℝ} (<span title="hf : ContinuousOn' (fun z =&gt; ↑(f z)) S">hf</span> : <a href="#decl-continuouson" title="LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop">ContinuousOn'</a> (<b>fun</b> <span title="z : C">z</span> =&gt; (<span title="f : C → ℝ">f</span> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>)) <span title="S : Set C">S</span>) :
    ∃ <span title="v : C">v</span> ∈ <span title="S : Set C">S</span>, ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="f : C → ℝ">f</span> <span title="z : C">z</span> ≤ <span title="f : C → ℝ">f</span> <span title="v : C">v</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- hne : S.Nonempty</i>
  <i>-- f : C → ℝ</i>
  <i>-- hf : ContinuousOn' (fun z =&gt; ↑(f z)) S</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  obtain ⟨<span title="hclosed : IsClosedSet ((fun z =&gt; ↑(f z)) '' S)">hclosed</span>, <span title="B : ℝ">B</span>, -, <span title="hB : ∀ z ∈ (fun z =&gt; ↑(f z)) '' S, cabs z ≤ B">hB</span>⟩ := (<a href="#decl-iscompactset-iff" title="LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S">isCompactSet_iff</a> _).mp (<span title="hS : IsCompactSet S">hS</span>.image <span title="hf : ContinuousOn' (fun z =&gt; ↑(f z)) S">hf</span>)
  <i>-- hclosed : IsClosedSet ((fun z =&gt; ↑(f z)) '' S)</i>
  <i>-- B : ℝ</i>
  <i>-- hB : ∀ z ∈ (fun z =&gt; ↑(f z)) '' S, cabs z ≤ B</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  <b>have</b> <span title="hbdd : ∀ z ∈ S, f z ≤ B">hbdd</span> : ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="f : C → ℝ">f</span> <span title="z : C">z</span> ≤ <span title="B : ℝ">B</span> := <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> =&gt; <b>by</b>
    <b>have</b> <span title="h : cabs ((fun z =&gt; ↑(f z)) z) ≤ B">h</span> := <span title="hB : ∀ z ∈ (fun z =&gt; ↑(f z)) '' S, cabs z ≤ B">hB</span> _ <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- h : cabs ((fun z =&gt; ↑(f z)) z) ≤ B</i>
    <i>-- ⊢ f z ≤ B</i>
    rw [<a href="#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a>] <b>at</b> <span title="h : cabs ((fun z =&gt; ↑(f z)) z) ≤ B">h</span>
    <i>-- h : |f z| ≤ B</i>
    <i>-- ⊢ f z ≤ B</i>
    exact (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L67" title="le_abs_self {α : Type u_1} [Lattice α] [AddGroup α] (a : α) : a ≤ |a|">le_abs_self</a> _).trans <span title="h : |f z| ≤ B">h</span>
  <i>-- hbdd : ∀ z ∈ S, f z ≤ B</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  obtain ⟨<span title="b : ℝ">b</span>, <span title="hub : ∀ x ∈ f '' S, x ≤ b">hub</span>, <span title="happrox : ∀ ε &gt; 0, ∃ x ∈ f '' S, b - ε &lt; x">happrox</span>⟩ := <a href="../Prerequisites.md#decl-exists-lub" title="Reals.exists_lub {S : Set ℝ} (hne : S.Nonempty) (hB : ∃ B, ∀ x ∈ S, x ≤ B) : ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε &gt; 0, ∃ x ∈ S, b - ε &lt; x">Reals.exists_lub</a> (S := <span title="f : C → ℝ">f</span> '' <span title="S : Set C">S</span>) (<span title="hne : S.Nonempty">hne</span>.image <span title="f : C → ℝ">f</span>)
    <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="B : ℝ">B</span>, <b>by</b> rintro _ ⟨<span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <span title="right._@.2405753098._hygCtx._hyg.240 : f z = x✝">rfl</span>⟩; exact <span title="hbdd : ∀ z ∈ S, f z ≤ B">hbdd</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- b : ℝ</i>
  <i>-- hub : ∀ x ∈ f '' S, x ≤ b</i>
  <i>-- happrox : ∀ ε &gt; 0, ∃ x ∈ f '' S, b - ε &lt; x</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  <b>have</b> <span title="hmem : ↑b ∈ (fun z =&gt; ↑(f z)) '' S">hmem</span> : (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) ∈ (<b>fun</b> <span title="z : C">z</span> =&gt; (<span title="f : C → ℝ">f</span> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>)) '' <span title="S : Set C">S</span> := <b>by</b>
    apply <a href="#decl-mem-of-isadherent" title="LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S">mem_of_isAdherent</a> <span title="hclosed : IsClosedSet ((fun z =&gt; ↑(f z)) '' S)">hclosed</span>
    <i>-- ⊢ IsAdherent ((fun z =&gt; ↑(f z)) '' S) ↑b</i>
    intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
    <i>-- r : ℝ</i>
    <i>-- hr : r &gt; 0</i>
    <i>-- ⊢ ∃ z ∈ (fun z =&gt; ↑(f z)) '' S, z ∈ disc (↑b) r</i>
    obtain ⟨_, ⟨<span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <span title="right._@.2405753098._hygCtx._hyg.298 : f z = w✝">rfl</span>⟩, <span title="hlt : b - r &lt; f z">hlt</span>⟩ := <span title="happrox : ∀ ε &gt; 0, ∃ x ∈ f '' S, b - ε &lt; x">happrox</span> <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
    <i>-- z : C</i>
    <i>-- hz : z ∈ S</i>
    <i>-- hlt : b - r &lt; f z</i>
    <i>-- ⊢ ∃ z ∈ (fun z =&gt; ↑(f z)) '' S, z ∈ disc (↑b) r</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>(<span title="f : C → ℝ">f</span> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>), <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- ⊢ ↑(f z) ∈ disc (↑b) r</i>
    rw [<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L156" title="algebraMap.coe_sub {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A] (a b : R) : ↑(a - b) = ↑a - ↑b">algebraMap.coe_sub</a>, <a href="#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Abs.lean#L87" title="abs_sub_lt_iff {G : Type u_1} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {a b c : G} : |a - b| &lt; c ↔ a - b &lt; c ∧ b - a &lt; c">abs_sub_lt_iff</a>]
    <i>-- after rewriting with `mem_disc`:</i>
    <i>--   ⊢ cabs (↑(f z) - ↑b) &lt; r</i>
    <i>-- after rewriting with `← algebraMap.coe_sub`:</i>
    <i>--   ⊢ cabs ↑(f z - b) &lt; r</i>
    <i>-- after rewriting with `cabs_ofReal`:</i>
    <i>--   ⊢ |f z - b| &lt; r</i>
    <i>-- after rewriting with `abs_sub_lt_iff`:</i>
    <i>--   ⊢ f z - b &lt; r ∧ b - f z &lt; r</i>
    <b>have</b> <span title="this : f z ≤ b"></span>:= <span title="hub : ∀ x ∈ f '' S, x ≤ b">hub</span> _ <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- this : f z ≤ b</i>
    <i>-- ⊢ f z - b &lt; r ∧ b - f z &lt; r</i>
    constructor &lt;;&gt; linarith only [<span title="this : f z ≤ b">this</span>, <span title="hlt : b - r &lt; f z">hlt</span>, <span title="hr : r &gt; 0">hr</span>]
  <i>-- hmem : ↑b ∈ (fun z =&gt; ↑(f z)) '' S</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  obtain ⟨<span title="v : C">v</span>, <span title="hv : v ∈ S">hv</span>, <span title="hvb : (fun z =&gt; ↑(f z)) v = ↑b">hvb</span>⟩ := <span title="hmem : ↑b ∈ (fun z =&gt; ↑(f z)) '' S">hmem</span>
  <i>-- v : C</i>
  <i>-- hv : v ∈ S</i>
  <i>-- hvb : (fun z =&gt; ↑(f z)) v = ↑b</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  <b>have</b> <span title="hfv : f v = b">hfv</span> : <span title="f : C → ℝ">f</span> <span title="v : C">v</span> = <span title="b : ℝ">b</span> := <a href="S01_Definition.md#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp <span title="hvb : (fun z =&gt; ↑(f z)) v = ↑b">hvb</span>
  <i>-- hfv : f v = b</i>
  <i>-- ⊢ ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="v : C">v</span>, <span title="hv : v ∈ S">hv</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> =&gt; <span title="hfv : f v = b">hfv</span> ▸ <span title="hub : ∀ x ∈ f '' S, x ≤ b">hub</span> _ <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`ContinuousOn'`](#decl-continuouson "LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`ofReal_inj`](S01_Definition.md#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`cabs_ofReal`](#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`mem_of_isAdherent`](#decl-mem-of-isadherent "LangComplex.mem_of_isAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) : α ∈ S"), [`isCompactSet_iff`](#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S"), [`image`](#decl-iscompactset-image "LangComplex.IsCompactSet.image {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) : IsCompactSet (f '' S)"), [`exists_lub`](../Prerequisites.md#decl-exists-lub "Reals.exists_lub {S : Set ℝ} (hne : S.Nonempty) (hB : ∃ B, ∀ x ∈ S, x ≤ B) : ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε > 0, ∃ x ∈ S, b - ε < x")</sub>

<a id="decl-iscompactset-uniformcontinuous"></a>

**Theorem 4.5.** A continuous function on a compact set is uniformly continuous:
given $`\varepsilon`$ there is $`\delta`$ such that $`\lvert f(z) - f(w)\rvert < \varepsilon`$
whenever $`z, w \in S`$ and $`\lvert z - w\rvert < \delta`$.

*Proof.* If not, there are $`z_n, w_n \in S`$ with $`\lvert z_n - w_n\rvert < 1/(n+1)`$ but
$`\lvert f(z_n) - f(w_n)\rvert \ge \varepsilon`$. Let $`v`$ be a point of accumulation of
$`\{z_n\}`$. For suitable large $`n`$, both $`z_n`$ and $`w_n`$ are close to $`v`$, so $`f(z_n)`$ and
$`f(w_n)`$ are both within $`\varepsilon/2`$ of $`f(v)`$, a contradiction. (Lang passes to
subsequences of both $`\{z_n\}`$ and $`\{w_n\}`$; working with $`v`$ directly is a little
shorter.)

<pre>
<b>theorem</b> <a href="#decl-iscompactset-uniformcontinuous" title="LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε &gt; 0 → ∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε">IsCompactSet.uniformContinuous</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>}
    (<span title="hf : ContinuousOn' f S">hf</span> : <a href="#decl-continuouson" title="LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop">ContinuousOn'</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span>) :
    ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, ∀ <span title="w : C">w</span> ∈ <span title="S : Set C">S</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) &lt; <span title="δ : ℝ">δ</span> → <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="f : C → C">f</span> <span title="w : C">w</span>) &lt; <span title="ε : ℝ">ε</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- f : C → C</i>
  <i>-- hf : ContinuousOn' f S</i>
  <i>-- ⊢ ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε</i>
  by_contra <span title="hno : ¬∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε">hno</span>
  <i>-- hno : ¬∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε</i>
  <i>-- ⊢ False</i>
  push <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L308" title="Not (a : Prop) : Prop">Not</a> <b>at</b> <span title="hno : ¬∃ δ &gt; 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) &lt; δ → cabs (f z - f w) &lt; ε">hno</span>
  <i>-- hno : ∀ δ &gt; 0, ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) &lt; δ ∧ ε ≤ cabs (f z - f w)</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) &lt; 1 / (↑n + 1) ∧ ε ≤ cabs (f z - f w)">h'</span> : ∀ <span title="n : ℕ">n</span> : ℕ, ∃ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, ∃ <span title="w : C">w</span> ∈ <span title="S : Set C">S</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="w : C">w</span>) &lt; 1 / ((<span title="n : ℕ">n</span> : ℝ) + 1) ∧
      <span title="ε : ℝ">ε</span> ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="f : C → C">f</span> <span title="w : C">w</span>) := <b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="hno : ∀ δ &gt; 0, ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) &lt; δ ∧ ε ≤ cabs (f z - f w)">hno</span> _ (<b>by</b> positivity)
  <i>-- h' : ∀ (n : ℕ), ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) &lt; 1 / (↑n + 1) ∧ ε ≤ cabs (f z - f w)</i>
  <i>-- ⊢ False</i>
  choose <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="w : ℕ → C">w</span> <span title="hwS : ∀ (n : ℕ), w n ∈ S">hwS</span> <span title="hzw : ∀ (n : ℕ), cabs (z n - w n) &lt; 1 / (↑n + 1)">hzw</span> <span title="hfar : ∀ (n : ℕ), ε ≤ cabs (f (z n) - f (w n))">hfar</span> using <span title="h' : ∀ (n : ℕ), ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) &lt; 1 / (↑n + 1) ∧ ε ≤ cabs (f z - f w)">h'</span>
  <i>-- z : ℕ → C</i>
  <i>-- hzS : ∀ (n : ℕ), z n ∈ S</i>
  <i>-- w : ℕ → C</i>
  <i>-- hwS : ∀ (n : ℕ), w n ∈ S</i>
  <i>-- hzw : ∀ (n : ℕ), cabs (z n - w n) &lt; 1 / (↑n + 1)</i>
  <i>-- hfar : ∀ (n : ℕ), ε ≤ cabs (f (z n) - f (w n))</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="v : C">v</span>, <span title="hvS : v ∈ S">hvS</span>, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> <span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span>
  <i>-- v : C</i>
  <i>-- hvS : v ∈ S</i>
  <i>-- hv : IsAccumPt z v</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε / 2">hfδ</span>⟩ := <span title="hf : ContinuousOn' f S">hf</span> <span title="v : C">v</span> <span title="hvS : v ∈ S">hvS</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="K : ℕ">K</span>, <span title="hK : 1 / (↑K + 1) &lt; δ / 2">hK</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Basic.lean#L214" title="exists_nat_one_div_lt {K : Type u_4} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {ε : K} (hε : 0 &lt; ε) : ∃ n, 1 / (↑n + 1) &lt; ε">exists_nat_one_div_lt</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hδ : δ &gt; 0">hδ</span>)
  <i>-- K : ℕ</i>
  <i>-- hK : 1 / (↑K + 1) &lt; δ / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="n : ℕ">n</span>, <span title="hn : n ≥ K">hn</span>, <span title="hclose : cabs (z n - v) &lt; δ / 2">hclose</span>⟩ := <span title="hv : IsAccumPt z v">hv</span> (<span title="δ : ℝ">δ</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hδ : δ &gt; 0">hδ</span>) <span title="K : ℕ">K</span>
  <i>-- n : ℕ</i>
  <i>-- hn : n ≥ K</i>
  <i>-- hclose : cabs (z n - v) &lt; δ / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hsmall : 1 / (↑n + 1) ≤ 1 / (↑K + 1)">hsmall</span> : 1 / ((<span title="n : ℕ">n</span> : ℝ) + 1) ≤ 1 / ((<span title="K : ℕ">K</span> : ℝ) + 1) := <b>by</b>
    gcongr
  <i>-- hsmall : 1 / (↑n + 1) ≤ 1 / (↑K + 1)</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hw : cabs (w n - v) &lt; δ">hw</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : ℕ → C">w</span> <span title="n : ℕ">n</span> - <span title="v : C">v</span>) &lt; <span title="δ : ℝ">δ</span> := <b>by</b>
    <b>have</b> <span title="t : cabs (w n - v) ≤ cabs (w n - z n) + cabs (z n - v)">t</span> := <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> (<span title="w : ℕ → C">w</span> <span title="n : ℕ">n</span>) (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) <span title="v : C">v</span>
    <i>-- t : cabs (w n - v) ≤ cabs (w n - z n) + cabs (z n - v)</i>
    <i>-- ⊢ cabs (w n - v) &lt; δ</i>
    rw [<a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> (<span title="w : ℕ → C">w</span> <span title="n : ℕ">n</span>) (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)] <b>at</b> <span title="t : cabs (w n - v) ≤ cabs (w n - z n) + cabs (z n - v)">t</span>
    <i>-- t : cabs (w n - v) ≤ cabs (z n - w n) + cabs (z n - v)</i>
    <i>-- ⊢ cabs (w n - v) &lt; δ</i>
    linarith only [<span title="t : cabs (w n - v) ≤ cabs (z n - w n) + cabs (z n - v)">t</span>, <span title="hzw : ∀ (n : ℕ), cabs (z n - w n) &lt; 1 / (↑n + 1)">hzw</span> <span title="n : ℕ">n</span>, <span title="hsmall : 1 / (↑n + 1) ≤ 1 / (↑K + 1)">hsmall</span>, <span title="hK : 1 / (↑K + 1) &lt; δ / 2">hK</span>, <span title="hclose : cabs (z n - v) &lt; δ / 2">hclose</span>]
  <i>-- hw : cabs (w n - v) &lt; δ</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hz1 : cabs (f (z n) - f v) &lt; ε / 2">hz1</span> := <span title="hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε / 2">hfδ</span> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) (<span title="hzS : ∀ (n : ℕ), z n ∈ S">hzS</span> <span title="n : ℕ">n</span>) (<b>by</b> linarith only [<span title="hclose : cabs (z n - v) &lt; δ / 2">hclose</span>, <span title="hδ : δ &gt; 0">hδ</span>])
  <i>-- hz1 : cabs (f (z n) - f v) &lt; ε / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hw1 : cabs (f (w n) - f v) &lt; ε / 2">hw1</span> := <span title="hfδ : ∀ z ∈ S, cabs (z - v) &lt; δ → cabs (f z - f v) &lt; ε / 2">hfδ</span> (<span title="w : ℕ → C">w</span> <span title="n : ℕ">n</span>) (<span title="hwS : ∀ (n : ℕ), w n ∈ S">hwS</span> <span title="n : ℕ">n</span>) <span title="hw : cabs (w n - v) &lt; δ">hw</span>
  <i>-- hw1 : cabs (f (w n) - f v) &lt; ε / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="t : cabs (f (z n) - f (w n)) ≤ cabs (f (z n) - f v) + cabs (f v - f (w n))">t</span> := <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> (<span title="f : C → C">f</span> (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)) (<span title="f : C → C">f</span> <span title="v : C">v</span>) (<span title="f : C → C">f</span> (<span title="w : ℕ → C">w</span> <span title="n : ℕ">n</span>))
  <i>-- t : cabs (f (z n) - f (w n)) ≤ cabs (f (z n) - f v) + cabs (f v - f (w n))</i>
  <i>-- ⊢ False</i>
  rw [<a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> (<span title="f : C → C">f</span> <span title="v : C">v</span>)] <b>at</b> <span title="t : cabs (f (z n) - f (w n)) ≤ cabs (f (z n) - f v) + cabs (f v - f (w n))">t</span>
  <i>-- t : cabs (f (z n) - f (w n)) ≤ cabs (f (z n) - f v) + cabs (f (w n) - f v)</i>
  <i>-- ⊢ False</i>
  linarith only [<span title="t : cabs (f (z n) - f (w n)) ≤ cabs (f (z n) - f v) + cabs (f (w n) - f v)">t</span>, <span title="hz1 : cabs (f (z n) - f v) &lt; ε / 2">hz1</span>, <span title="hw1 : cabs (f (w n) - f v) &lt; ε / 2">hw1</span>, <span title="hfar : ∀ (n : ℕ), ε ≤ cabs (f (z n) - f (w n))">hfar</span> <span title="n : ℕ">n</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`ContinuousOn'`](#decl-continuouson "LangComplex.ContinuousOn' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`cabs_sub_comm`](#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)")</sub>

**Distances between sets** (p. 24). Lang defines $`d(A, B)`$ as the greatest lower
bound of $`\lvert z - w\rvert`$ for $`z \in A`$, $`w \in B`$, and leaves Theorems 4.6 and 4.7
(the distance is attained) as exercises. We will prove them when a later chapter first
needs them.

<sub>[↑ contents](#contents)</sub>

<a id="theorems-4-8-and-4-9-finite-coverings-pp-25-26"></a>

## Theorems 4.8 and 4.9: finite coverings (pp. 25–26)

<a id="decl-iscompactset-finite-disc-cover"></a>

**Theorem 4.8.** A compact set is covered by finitely many open discs of any given
radius $`r > 0`$.

*Proof (Lang).* If not, choose $`z_0 \in S`$, then $`z_1 \in S`$ outside $`D(z_0, r)`$, then
$`z_2`$ outside $`D(z_0, r) \cup D(z_1, r)`$, and so on. Any two terms are at distance
$`\ge r`$, so no point $`v`$ can have two terms within $`r/2`$ of it: the sequence has no
point of accumulation.

<pre>
<b>theorem</b> <a href="#decl-iscompactset-finite-disc-cover" title="LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 &lt; r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r">IsCompactSet.finite_disc_cover</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) {<span title="r : ℝ">r</span> : ℝ}
    (<span title="hr : 0 &lt; r">hr</span> : 0 &lt; <span title="r : ℝ">r</span>) : ∃ <span title="F : Finset C">F</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="C : Type u_1">C</span>, <span title="S : Set C">S</span> ⊆ ⋃ <span title="c : C">c</span> ∈ <span title="F : Finset C">F</span>, <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="c : C">c</span> <span title="r : ℝ">r</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- r : ℝ</i>
  <i>-- hr : 0 &lt; r</i>
  <i>-- ⊢ ∃ F, S ⊆ ⋃ c ∈ F, disc c r</i>
  classical
  by_contra <span title="hno : ¬∃ F, S ⊆ ⋃ c ∈ F, disc c r">hno</span>
  <i>-- hno : ¬∃ F, S ⊆ ⋃ c ∈ F, disc c r</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h' : ∀ (F : Finset C), ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r">h'</span> : ∀ <span title="F : Finset C">F</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="C : Type u_1">C</span>, ∃ <span title="w : C">w</span> ∈ <span title="S : Set C">S</span>, ∀ <span title="c : C">c</span> ∈ <span title="F : Finset C">F</span>, <span title="w : C">w</span> ∉ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="c : C">c</span> <span title="r : ℝ">r</span> := <b>by</b>
    intro <span title="F : Finset C">F</span>
    <i>-- F : Finset C</i>
    <i>-- ⊢ ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r</i>
    obtain ⟨<span title="w : C">w</span>, <span title="hwS : w ∈ S">hwS</span>, <span title="hw : w ∉ ⋃ c ∈ F, disc c r">hw</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L304" title="Set.not_subset {α : Type u} {s t : Set α} : ¬s ⊆ t ↔ ∃ a ∈ s, a ∉ t">Set.not_subset</a>.mp <b>fun</b> <span title="h : S ⊆ ⋃ c ∈ F, disc c r">h</span> =&gt; <span title="hno : ¬∃ F, S ⊆ ⋃ c ∈ F, disc c r">hno</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="F : Finset C">F</span>, <span title="h : S ⊆ ⋃ c ∈ F, disc c r">h</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- w : C</i>
    <i>-- hwS : w ∈ S</i>
    <i>-- hw : w ∉ ⋃ c ∈ F, disc c r</i>
    <i>-- ⊢ ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r</i>
    exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="w : C">w</span>, <span title="hwS : w ∈ S">hwS</span>, <b>fun</b> <span title="c : C">c</span> <span title="hc : c ∈ F">hc</span> <span title="hwc : w ∈ disc c r">hwc</span> =&gt; <span title="hw : w ∉ ⋃ c ∈ F, disc c r">hw</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L33" title="Set.mem_iUnion₂ {γ : Type u_3} {ι : Sort u_4} {κ : ι → Sort u_7} {x : γ} {s : (i : ι) → κ i → Set γ} : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j">Set.mem_iUnion₂</a>.mpr <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="c : C">c</span>, <span title="hc : c ∈ F">hc</span>, <span title="hwc : w ∈ disc c r">hwc</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- h' : ∀ (F : Finset C), ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r</i>
  <i>-- ⊢ False</i>
  choose <span title="pick : Finset C → C">pick</span> <span title="hpickS : ∀ (F : Finset C), pick F ∈ S">hpickS</span> <span title="hpick : ∀ (F : Finset C), ∀ c ∈ F, pick F ∉ disc c r">hpick</span> using <span title="h' : ∀ (F : Finset C), ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r">h'</span>
  <i>-- pick : Finset C → C</i>
  <i>-- hpickS : ∀ (F : Finset C), pick F ∈ S</i>
  <i>-- hpick : ∀ (F : Finset C), ∀ c ∈ F, pick F ∉ disc c r</i>
  <i>-- ⊢ False</i>
  <i>-- the centres chosen so far, and the next point</i>
  <b>let</b> <span title="pts : ℕ → Finset C">pts</span> : ℕ → <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="C : Type u_1">C</span> := <b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1357" title="Nat.rec {motive : ℕ → Sort u} (zero : motive Nat.zero) (succ : (n : ℕ) → motive n → motive n.succ) (t : ℕ) : motive t">Nat.rec</a> ∅ (<b>fun</b> _ <span title="F : Finset C">F</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L590" title="Insert.insert {α : outParam (Type u)} {γ : Type v} [self : Insert α γ] : α → γ → γ">insert</a> (<span title="pick : Finset C → C">pick</span> <span title="F : Finset C">F</span>) <span title="F : Finset C">F</span>) <span title="n : ℕ">n</span>
  <i>-- pts : ℕ → Finset C := fun n =&gt; Nat.rec ∅ (fun x F =&gt; insert (pick F) F) n</i>
  <i>-- ⊢ False</i>
  <b>let</b> <span title="z : ℕ → C">z</span> : ℕ → <span title="C : Type u_1">C</span> := <b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="pick : Finset C → C">pick</span> (<span title="pts : ℕ → Finset C">pts</span> <span title="n : ℕ">n</span>)
  <i>-- z : ℕ → C := fun n =&gt; pick (pts n)</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hmem : ∀ (m k : ℕ), m &lt; k → z m ∈ pts k">hmem</span> : ∀ <span title="m : ℕ">m</span> <span title="k : ℕ">k</span>, <span title="m : ℕ">m</span> &lt; <span title="k : ℕ">k</span> → <span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> ∈ <span title="pts : ℕ → Finset C">pts</span> <span title="k : ℕ">k</span> := <b>by</b>
    intro <span title="m : ℕ">m</span> <span title="k : ℕ">k</span> <span title="hmk : m &lt; k">hmk</span>
    <i>-- m k : ℕ</i>
    <i>-- hmk : m &lt; k</i>
    <i>-- ⊢ z m ∈ pts k</i>
    induction <span title="k : ℕ">k</span> <b>with</b>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt; omega
              <i>-- ✓ goal closed</i>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="k : ℕ">k</span> <span title="ih : m &lt; k → z m ∈ pts k">ih</span> =&gt;
      change <span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span> ∈ <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L590" title="Insert.insert {α : outParam (Type u)} {γ : Type v} [self : Insert α γ] : α → γ → γ">insert</a> (<span title="pick : Finset C → C">pick</span> (<span title="pts : ℕ → Finset C">pts</span> <span title="k : ℕ">k</span>)) (<span title="pts : ℕ → Finset C">pts</span> <span title="k : ℕ">k</span>)
      <i>-- case succ</i>
      <i>-- ⊢ z m ∈ insert (pick (pts k)) (pts k)</i>
      rcases <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L581" title="Nat.lt_succ_iff_lt_or_eq {m n : ℕ} : m &lt; n.succ ↔ m &lt; n ∨ m = n">Nat.lt_succ_iff_lt_or_eq</a>.mp <span title="hmk : m &lt; k + 1">hmk</span> <b>with</b> <span title="h : m &lt; k">h</span> | <span title="h : m = k">h</span>
      <i>-- case succ.inl</i>
      <i>-- h : m &lt; k</i>
      <i>-- ⊢ z m ∈ insert (pick (pts k)) (pts k)</i>
      <i>--</i>
      <i>-- case succ.inr</i>
      <i>-- h : m = k</i>
      <i>-- ⊢ z m ∈ insert (pick (pts k)) (pts k)</i>
      · exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Insert.lean#L377" title="Finset.mem_insert_of_mem {α : Type u_1} [DecidableEq α] {s : Finset α} {a b : α} (h : a ∈ s) : a ∈ insert b s">Finset.mem_insert_of_mem</a> (<span title="ih : m &lt; k → z m ∈ pts k">ih</span> <span title="h : m &lt; k">h</span>)
        <i>-- ✓ goal closed</i>
      · rw [<span title="h : m = k">h</span>]
        <i>-- case succ.inr</i>
        <i>-- ⊢ z k ∈ insert (pick (pts k)) (pts k)</i>
        exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Insert.lean#L374" title="Finset.mem_insert_self {α : Type u_1} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s">Finset.mem_insert_self</a> _ _
  <i>-- hmem : ∀ (m k : ℕ), m &lt; k → z m ∈ pts k</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="v : C">v</span>, -, <span title="hv : IsAccumPt z v">hv</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <span title="hpickS : ∀ (F : Finset C), pick F ∈ S">hpickS</span> _)
  <i>-- v : C</i>
  <i>-- hv : IsAccumPt z v</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="m : ℕ">m</span>, -, <span title="hm : cabs (z m - v) &lt; r / 2">hm</span>⟩ := <span title="hv : IsAccumPt z v">hv</span> (<span title="r : ℝ">r</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hr : 0 &lt; r">hr</span>) 0
  <i>-- m : ℕ</i>
  <i>-- hm : cabs (z m - v) &lt; r / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="k : ℕ">k</span>, <span title="hk : k ≥ m + 1">hk</span>, <span title="hk' : cabs (z k - v) &lt; r / 2">hk'</span>⟩ := <span title="hv : IsAccumPt z v">hv</span> (<span title="r : ℝ">r</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hr : 0 &lt; r">hr</span>) (<span title="m : ℕ">m</span> + 1)
  <i>-- k : ℕ</i>
  <i>-- hk : k ≥ m + 1</i>
  <i>-- hk' : cabs (z k - v) &lt; r / 2</i>
  <i>-- ⊢ False</i>
  apply <span title="hpick : ∀ (F : Finset C), ∀ c ∈ F, pick F ∉ disc c r">hpick</span> (<span title="pts : ℕ → Finset C">pts</span> <span title="k : ℕ">k</span>) (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span>) (<span title="hmem : ∀ (m k : ℕ), m &lt; k → z m ∈ pts k">hmem</span> <span title="m : ℕ">m</span> <span title="k : ℕ">k</span> (<b>by</b> omega))
  <i>-- pts : ℕ → Finset C := ⋯</i>
  <i>-- z : ℕ → C := ⋯</i>
  <i>-- ⊢ pick (pts k) ∈ disc (z m) r</i>
  rw [<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>]
  <i>-- pts : ℕ → Finset C := fun n =&gt; Nat.rec ∅ (fun x F =&gt; insert (pick F) F) n</i>
  <i>-- z : ℕ → C := fun n =&gt; pick (pts n)</i>
  <i>-- ⊢ cabs (pick (pts k) - z m) &lt; r</i>
  <b>have</b> <span title="t : cabs (z k - z m) ≤ cabs (z k - v) + cabs (v - z m)">t</span> := <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> (<span title="z : ℕ → C">z</span> <span title="k : ℕ">k</span>) <span title="v : C">v</span> (<span title="z : ℕ → C">z</span> <span title="m : ℕ">m</span>)
  <i>-- t : cabs (z k - z m) ≤ cabs (z k - v) + cabs (v - z m)</i>
  <i>-- ⊢ cabs (pick (pts k) - z m) &lt; r</i>
  rw [<a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> <span title="v : C">v</span>] <b>at</b> <span title="t : cabs (z k - z m) ≤ cabs (z k - v) + cabs (v - z m)">t</span>
  <i>-- t : cabs (z k - z m) ≤ cabs (z k - v) + cabs (z m - v)</i>
  <i>-- ⊢ cabs (pick (pts k) - z m) &lt; r</i>
  linarith only [<span title="t : cabs (z k - z m) ≤ cabs (z k - v) + cabs (z m - v)">t</span>, <span title="hm : cabs (z m - v) &lt; r / 2">hm</span>, <span title="hk' : cabs (z k - v) &lt; r / 2">hk'</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`disc`](#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`cabs_sub_comm`](#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`finite_subcover`](#decl-iscompactset-finite-subcover "LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i")</sub>

<a id="decl-iscompactset-finite-subcover"></a>

**Theorem 4.9 (Heine–Borel).** Every open covering of a compact set has a finite
subcovering.

*Proof (Lang).* Suppose not. For each $`n`$, cover $`S`$ by finitely many discs of radius
$`1/(n+1)`$ (Theorem 4.8); one of them, $`D_n`$, must meet $`S`$ in a set not covered by
finitely many $`U_i`$. Pick $`z_n \in D_n \cap S`$ and a point of accumulation $`w`$, with
$`w \in U_{i_0}`$ and $`D(w, \rho) \subseteq U_{i_0}`$. For large $`n`$ with $`z_n`$ near $`w`$,
every point of $`D_n`$ is within $`3/(N+1) < \rho`$ of $`w`$, so $`D_n \subseteq U_{i_0}`$: one
set covers $`D_n \cap S`$ after all. (Lang writes $`2/N`$ here; with his choices the bound
is $`1/N`$ plus the diameter $`2/n`$ of $`D_n`$, so we take $`3/(N+1) < \rho`$.)

<pre>
<b>theorem</b> <a href="#decl-iscompactset-finite-subcover" title="LangComplex.IsCompactSet.finite_subcover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {ι : Type u_2} (U : ι → Set C) (hU : ∀ (i : ι), IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) : ∃ F, S ⊆ ⋃ i ∈ F, U i">IsCompactSet.finite_subcover</a> {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hS : IsCompactSet S">hS</span> : <a href="#decl-iscompactset" title="LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop">IsCompactSet</a> <span title="S : Set C">S</span>) {<span title="ι : Type u_2">ι</span> : Type*}
    (<span title="U : ι → Set C">U</span> : <span title="ι : Type u_2">ι</span> → <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="hU : ∀ (i : ι), IsOpenSet (U i)">hU</span> : ∀ <span title="i : ι">i</span>, <a href="#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> (<span title="U : ι → Set C">U</span> <span title="i : ι">i</span>)) (<span title="hcover : S ⊆ ⋃ i, U i">hcover</span> : <span title="S : Set C">S</span> ⊆ ⋃ <span title="i : ι">i</span>, <span title="U : ι → Set C">U</span> <span title="i : ι">i</span>) :
    ∃ <span title="F : Finset ι">F</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="ι : Type u_2">ι</span>, <span title="S : Set C">S</span> ⊆ ⋃ <span title="i : ι">i</span> ∈ <span title="F : Finset ι">F</span>, <span title="U : ι → Set C">U</span> <span title="i : ι">i</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- hS : IsCompactSet S</i>
  <i>-- ι : Type u_2</i>
  <i>-- U : ι → Set C</i>
  <i>-- hU : ∀ (i : ι), IsOpenSet (U i)</i>
  <i>-- hcover : S ⊆ ⋃ i, U i</i>
  <i>-- ⊢ ∃ F, S ⊆ ⋃ i ∈ F, U i</i>
  classical
  by_contra <span title="hno : ¬∃ F, S ⊆ ⋃ i ∈ F, U i">hno</span>
  <i>-- hno : ¬∃ F, S ⊆ ⋃ i ∈ F, U i</i>
  <i>-- ⊢ False</i>
  <i>-- for each n, some disc of radius 1/(n+1) meets S in a set with no finite subcovering</i>
  <b>have</b> <span title="step : ∀ (n : ℕ), ∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">step</span> : ∀ <span title="n : ℕ">n</span> : ℕ, ∃ <span title="c : C">c</span> : <span title="C : Type u_1">C</span>,
      ¬ ∃ <span title="F : Finset ι">F</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="ι : Type u_2">ι</span>, <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="c : C">c</span> (1 / ((<span title="n : ℕ">n</span> : ℝ) + 1)) ∩ <span title="S : Set C">S</span> ⊆ ⋃ <span title="i : ι">i</span> ∈ <span title="F : Finset ι">F</span>, <span title="U : ι → Set C">U</span> <span title="i : ι">i</span> := <b>by</b>
    intro <span title="n : ℕ">n</span>
    <i>-- n : ℕ</i>
    <i>-- ⊢ ∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
    obtain ⟨<span title="G : Finset C">G</span>, <span title="hG : S ⊆ ⋃ c ∈ G, disc c (1 / (↑n + 1))">hG</span>⟩ := <span title="hS : IsCompactSet S">hS</span>.finite_disc_cover (r := 1 / ((<span title="n : ℕ">n</span> : ℝ) + 1)) (<b>by</b> positivity)
    <i>-- G : Finset C</i>
    <i>-- hG : S ⊆ ⋃ c ∈ G, disc c (1 / (↑n + 1))</i>
    <i>-- ⊢ ∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
    by_contra <span title="hall : ¬∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hall</span>
    <i>-- hall : ¬∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
    <i>-- ⊢ False</i>
    <b>have</b> <span title="hall' : ∀ (c : C), ∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hall'</span> : ∀ <span title="c : C">c</span> : <span title="C : Type u_1">C</span>, ∃ <span title="F : Finset ι">F</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="ι : Type u_2">ι</span>, <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> <span title="c : C">c</span> (1 / ((<span title="n : ℕ">n</span> : ℝ) + 1)) ∩ <span title="S : Set C">S</span> ⊆ ⋃ <span title="i : ι">i</span> ∈ <span title="F : Finset ι">F</span>, <span title="U : ι → Set C">U</span> <span title="i : ι">i</span> :=
      <b>fun</b> <span title="c : C">c</span> =&gt; <b>by</b>
        by_contra <span title="h : ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">h</span>
        <i>-- h : ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
        <i>-- ⊢ False</i>
        exact <span title="hall : ¬∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hall</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="c : C">c</span>, <span title="h : ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">h</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- hall' : ∀ (c : C), ∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
    <i>-- ⊢ False</i>
    choose <span title="F : C → Finset ι">F</span> <span title="hF : ∀ (c : C), disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F c, U i">hF</span> using <span title="hall' : ∀ (c : C), ∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hall'</span>
    <i>-- F : C → Finset ι</i>
    <i>-- hF : ∀ (c : C), disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F c, U i</i>
    <i>-- ⊢ False</i>
    apply <span title="hno : ¬∃ F, S ⊆ ⋃ i ∈ F, U i">hno</span>
    <i>-- ⊢ ∃ F, S ⊆ ⋃ i ∈ F, U i</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="G : Finset C">G</span>.biUnion <span title="F : C → Finset ι">F</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- z : C</i>
    <i>-- hz : z ∈ S</i>
    <i>-- ⊢ z ∈ ⋃ i ∈ G.biUnion F, U i</i>
    obtain ⟨<span title="c : C">c</span>, <span title="hc : c ∈ G">hc</span>, <span title="hzc : z ∈ disc c (1 / (↑n + 1))">hzc</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L33" title="Set.mem_iUnion₂ {γ : Type u_3} {ι : Sort u_4} {κ : ι → Sort u_7} {x : γ} {s : (i : ι) → κ i → Set γ} : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j">Set.mem_iUnion₂</a>.mp (<span title="hG : S ⊆ ⋃ c ∈ G, disc c (1 / (↑n + 1))">hG</span> <span title="hz : z ∈ S">hz</span>)
    <i>-- c : C</i>
    <i>-- hc : c ∈ G</i>
    <i>-- hzc : z ∈ disc c (1 / (↑n + 1))</i>
    <i>-- ⊢ z ∈ ⋃ i ∈ G.biUnion F, U i</i>
    obtain ⟨<span title="i : ι">i</span>, <span title="hi : i ∈ F c">hi</span>, <span title="hzi : z ∈ U i">hzi</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L33" title="Set.mem_iUnion₂ {γ : Type u_3} {ι : Sort u_4} {κ : ι → Sort u_7} {x : γ} {s : (i : ι) → κ i → Set γ} : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j">Set.mem_iUnion₂</a>.mp (<span title="hF : ∀ (c : C), disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F c, U i">hF</span> <span title="c : C">c</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨</a><span title="hzc : z ∈ disc c (1 / (↑n + 1))">hzc</span>, <span title="hz : z ∈ S">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟩</a>)
    <i>-- i : ι</i>
    <i>-- hi : i ∈ F c</i>
    <i>-- hzi : z ∈ U i</i>
    <i>-- ⊢ z ∈ ⋃ i ∈ G.biUnion F, U i</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L33" title="Set.mem_iUnion₂ {γ : Type u_3} {ι : Sort u_4} {κ : ι → Sort u_7} {x : γ} {s : (i : ι) → κ i → Set γ} : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j">Set.mem_iUnion₂</a>.mpr <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="i : ι">i</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Union.lean#L202" title="Finset.mem_biUnion {α : Type u_1} {β : Type u_2} {s : Finset α} {t : α → Finset β} [DecidableEq β] {b : β} : b ∈ s.biUnion t ↔ ∃ a ∈ s, b ∈ t a">Finset.mem_biUnion</a>.mpr <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="c : C">c</span>, <span title="hc : c ∈ G">hc</span>, <span title="hi : i ∈ F c">hi</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>, <span title="hzi : z ∈ U i">hzi</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- step : ∀ (n : ℕ), ∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
  <i>-- ⊢ False</i>
  choose <span title="c : ℕ → C">c</span> <span title="hc : ∀ (n : ℕ), ¬∃ F, disc (c n) (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hc</span> using <span title="step : ∀ (n : ℕ), ∃ c, ¬∃ F, disc c (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">step</span>
  <i>-- c : ℕ → C</i>
  <i>-- hc : ∀ (n : ℕ), ¬∃ F, disc (c n) (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hz : ∀ (n : ℕ), ∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hz</span> : ∀ <span title="n : ℕ">n</span>, ∃ <span title="z : C">z</span>, <span title="z : C">z</span> ∈ <a href="#decl-disc" title="LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C">disc</a> (<span title="c : ℕ → C">c</span> <span title="n : ℕ">n</span>) (1 / ((<span title="n : ℕ">n</span> : ℝ) + 1)) ∩ <span title="S : Set C">S</span> := <b>by</b>
    intro <span title="n : ℕ">n</span>
    <i>-- n : ℕ</i>
    <i>-- ⊢ ∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S</i>
    by_contra <span title="he : ¬∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">he</span>
    <i>-- he : ¬∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S</i>
    <i>-- ⊢ False</i>
    push <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L308" title="Not (a : Prop) : Prop">Not</a> <b>at</b> <span title="he : ¬∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">he</span>
    <i>-- he : ∀ (z : C), z ∉ disc (c n) (1 / (↑n + 1)) ∩ S</i>
    <i>-- ⊢ False</i>
    exact <span title="hc : ∀ (n : ℕ), ¬∃ F, disc (c n) (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hc</span> <span title="n : ℕ">n</span> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>∅, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hz</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> <span title="hz : z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hz</span> (<span title="he : ∀ (z : C), z ∉ disc (c n) (1 / (↑n + 1)) ∩ S">he</span> <span title="z : C">z</span>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- hz : ∀ (n : ℕ), ∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S</i>
  <i>-- ⊢ False</i>
  choose <span title="z : ℕ → C">z</span> <span title="hzD : ∀ (n : ℕ), z n ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hzD</span> using <span title="hz : ∀ (n : ℕ), ∃ z, z ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hz</span>
  <i>-- z : ℕ → C</i>
  <i>-- hzD : ∀ (n : ℕ), z n ∈ disc (c n) (1 / (↑n + 1)) ∩ S</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="w : C">w</span>, <span title="hwS : w ∈ S">hwS</span>, <span title="hw : IsAccumPt z w">hw</span>⟩ := <span title="hS : IsCompactSet S">hS</span> <span title="z : ℕ → C">z</span> (<b>fun</b> <span title="n : ℕ">n</span> =&gt; (<span title="hzD : ∀ (n : ℕ), z n ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hzD</span> <span title="n : ℕ">n</span>).2)
  <i>-- w : C</i>
  <i>-- hwS : w ∈ S</i>
  <i>-- hw : IsAccumPt z w</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="i₀ : ι">i₀</span>, <span title="hi₀ : w ∈ U i₀">hi₀</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SetNotation.lean#L223" title="Set.mem_iUnion {α : Type u} {ι : Sort v} {x : α} {s : ι → Set α} : x ∈ ⋃ i, s i ↔ ∃ i, x ∈ s i">Set.mem_iUnion</a>.mp (<span title="hcover : S ⊆ ⋃ i, U i">hcover</span> <span title="hwS : w ∈ S">hwS</span>)
  <i>-- i₀ : ι</i>
  <i>-- hi₀ : w ∈ U i₀</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="ρ : ℝ">ρ</span>, <span title="hρ : ρ &gt; 0">hρ</span>, <span title="hρU : disc w ρ ⊆ U i₀">hρU</span>⟩ := <span title="hU : ∀ (i : ι), IsOpenSet (U i)">hU</span> <span title="i₀ : ι">i₀</span> <span title="w : C">w</span> <span title="hi₀ : w ∈ U i₀">hi₀</span>
  <i>-- ρ : ℝ</i>
  <i>-- hρ : ρ &gt; 0</i>
  <i>-- hρU : disc w ρ ⊆ U i₀</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="N : ℕ">N</span>, <span title="hN : 1 / (↑N + 1) &lt; ρ / 3">hN</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Basic.lean#L214" title="exists_nat_one_div_lt {K : Type u_4} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {ε : K} (hε : 0 &lt; ε) : ∃ n, 1 / (↑n + 1) &lt; ε">exists_nat_one_div_lt</a> (<b>by</b> positivity : 0 &lt; <span title="ρ : ℝ">ρ</span> / 3)
  <i>-- N : ℕ</i>
  <i>-- hN : 1 / (↑N + 1) &lt; ρ / 3</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="n : ℕ">n</span>, <span title="hn : n ≥ N">hn</span>, <span title="hzw : cabs (z n - w) &lt; 1 / (↑N + 1)">hzw</span>⟩ := <span title="hw : IsAccumPt z w">hw</span> (1 / ((<span title="N : ℕ">N</span> : ℝ) + 1)) (<b>by</b> positivity) <span title="N : ℕ">N</span>
  <i>-- n : ℕ</i>
  <i>-- hn : n ≥ N</i>
  <i>-- hzw : cabs (z n - w) &lt; 1 / (↑N + 1)</i>
  <i>-- ⊢ False</i>
  apply <span title="hc : ∀ (n : ℕ), ¬∃ F, disc (c n) (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i">hc</span> <span title="n : ℕ">n</span>
  <i>-- ⊢ ∃ F, disc (c n) (1 / (↑n + 1)) ∩ S ⊆ ⋃ i ∈ F, U i</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>{<span title="i₀ : ι">i₀</span>}, <b>fun</b> <span title="p : C">p</span> <span title="hp : p ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hp</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- p : C</i>
  <i>-- hp : p ∈ disc (c n) (1 / (↑n + 1)) ∩ S</i>
  <i>-- ⊢ p ∈ ⋃ i ∈ {i₀}, U i</i>
  <b>have</b> <span title="hsmall : 1 / (↑n + 1) ≤ 1 / (↑N + 1)">hsmall</span> : 1 / ((<span title="n : ℕ">n</span> : ℝ) + 1) ≤ 1 / ((<span title="N : ℕ">N</span> : ℝ) + 1) := <b>by</b>
    gcongr
  <i>-- hsmall : 1 / (↑n + 1) ≤ 1 / (↑N + 1)</i>
  <i>-- ⊢ p ∈ ⋃ i ∈ {i₀}, U i</i>
  <b>have</b> <span title="h1 : cabs (p - c n) &lt; 1 / (↑n + 1)">h1</span> := <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mp <span title="hp : p ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hp</span>.1
  <i>-- h1 : cabs (p - c n) &lt; 1 / (↑n + 1)</i>
  <i>-- ⊢ p ∈ ⋃ i ∈ {i₀}, U i</i>
  <b>have</b> <span title="h2 : cabs (z n - c n) &lt; 1 / (↑n + 1)">h2</span> := <a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mp (<span title="hzD : ∀ (n : ℕ), z n ∈ disc (c n) (1 / (↑n + 1)) ∩ S">hzD</span> <span title="n : ℕ">n</span>).1
  <i>-- h2 : cabs (z n - c n) &lt; 1 / (↑n + 1)</i>
  <i>-- ⊢ p ∈ ⋃ i ∈ {i₀}, U i</i>
  <b>have</b> <span title="hpw : cabs (p - w) &lt; ρ">hpw</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="p : C">p</span> - <span title="w : C">w</span>) &lt; <span title="ρ : ℝ">ρ</span> := <b>by</b>
    <b>have</b> <span title="t1 : cabs (p - w) ≤ cabs (p - c n) + cabs (c n - w)">t1</span> := <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> <span title="p : C">p</span> (<span title="c : ℕ → C">c</span> <span title="n : ℕ">n</span>) <span title="w : C">w</span>
    <i>-- t1 : cabs (p - w) ≤ cabs (p - c n) + cabs (c n - w)</i>
    <i>-- ⊢ cabs (p - w) &lt; ρ</i>
    <b>have</b> <span title="t2 : cabs (c n - w) ≤ cabs (c n - z n) + cabs (z n - w)">t2</span> := <a href="#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> (<span title="c : ℕ → C">c</span> <span title="n : ℕ">n</span>) (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>) <span title="w : C">w</span>
    <i>-- t2 : cabs (c n - w) ≤ cabs (c n - z n) + cabs (z n - w)</i>
    <i>-- ⊢ cabs (p - w) &lt; ρ</i>
    rw [<a href="#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> (<span title="c : ℕ → C">c</span> <span title="n : ℕ">n</span>) (<span title="z : ℕ → C">z</span> <span title="n : ℕ">n</span>)] <b>at</b> <span title="t2 : cabs (c n - w) ≤ cabs (c n - z n) + cabs (z n - w)">t2</span>
    <i>-- t2 : cabs (c n - w) ≤ cabs (z n - c n) + cabs (z n - w)</i>
    <i>-- ⊢ cabs (p - w) &lt; ρ</i>
    linarith only [<span title="t1 : cabs (p - w) ≤ cabs (p - c n) + cabs (c n - w)">t1</span>, <span title="t2 : cabs (c n - w) ≤ cabs (z n - c n) + cabs (z n - w)">t2</span>, <span title="h1 : cabs (p - c n) &lt; 1 / (↑n + 1)">h1</span>, <span title="h2 : cabs (z n - c n) &lt; 1 / (↑n + 1)">h2</span>, <span title="hzw : cabs (z n - w) &lt; 1 / (↑N + 1)">hzw</span>, <span title="hsmall : 1 / (↑n + 1) ≤ 1 / (↑N + 1)">hsmall</span>, <span title="hN : 1 / (↑N + 1) &lt; ρ / 3">hN</span>]
  <i>-- hpw : cabs (p - w) &lt; ρ</i>
  <i>-- ⊢ p ∈ ⋃ i ∈ {i₀}, U i</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L33" title="Set.mem_iUnion₂ {γ : Type u_3} {ι : Sort u_4} {κ : ι → Sort u_7} {x : γ} {s : (i : ι) → κ i → Set γ} : x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j">Set.mem_iUnion₂</a>.mpr <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="i₀ : ι">i₀</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Insert.lean#L82" title="Finset.mem_singleton_self {α : Type u_1} (a : α) : a ∈ {a}">Finset.mem_singleton_self</a> _, <span title="hρU : disc w ρ ⊆ U i₀">hρU</span> (<a href="#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>.mpr <span title="hpw : cabs (p - w) &lt; ρ">hpw</span>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>

<b>end</b> LangComplex

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>**About:** [`IsOpenSet`](#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop"), [`IsCompactSet`](#decl-iscompactset "LangComplex.IsCompactSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop") · **Uses:** [`cabs_sub_comm`](#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`mem_disc`](#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`finite_disc_cover`](#decl-iscompactset-finite-disc-cover "LangComplex.IsCompactSet.finite_disc_cover {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {r : ℝ} (hr : 0 < r) : ∃ F, S ⊆ ⋃ c ∈ F, disc c r")</sub>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S04_LimitsAndCompactSets.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S04_LimitsAndCompactSets.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
