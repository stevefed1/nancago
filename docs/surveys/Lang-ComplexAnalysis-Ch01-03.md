# Survey: Lang, *Complex Analysis*, Ch. I–III vs Mathlib

*Mathlib `v4.36.0` (Lean v4.36.0), surveyed 2026-12-08. Every Mathlib name below was
confirmed with `#check` against that version. Lang's per-section contents are from
memory, not from the book. Check them against the text when writing each bridge file.*

**Status key.**
- **Full**: a direct counterpart exists.
- **Partial**: only some cases or pieces exist.
- **Diff**: the same mathematics in a different formulation; the bridge file must translate.
- **Missing**: no counterpart.

## Conventions every bridge file should state

| Lang | Mathlib |
|---|---|
| $`f`$ holomorphic on open $`U`$ | `DifferentiableOn ℂ f U` |
| $`f`$ analytic on $`U`$ | `AnalyticOnNhd ℂ f U` (`AnalyticOn` is a weaker "within" notion) |
| $`f(z) = \sum a_n (z - z_0)^n`$ near $`z_0`$ | `HasFPowerSeriesAt f p z₀`, `p : FormalMultilinearSeries ℂ ℂ E`; for scalar coefficients use `FormalMultilinearSeries.ofScalars ℂ a` |
| functions $`U \to \mathbb C`$ | usually `f : ℂ → E` for any complex Banach space `E` |
| $`\lvert z\rvert`$ | `‖z‖` (the `Complex.abs` API is gone) |
| $`\int_\gamma f(z)\,dz`$ | `∫ᶜ z in γ, ContinuousLinearMap.toSpanSingleton ℂ (f z)`, with `γ : Path a b` on $`[0,1]`$; Mathlib integrates 1-forms |
| $`\oint_{\lvert z - c\rvert = R} f(z)\,dz`$ | `∮ z in C(c, R), f z` (`circleIntegral`) |

## Chapter I. Complex Numbers and Functions

| § | Lang | Mathlib | Status | Notes |
|---|---|---|---|---|
| 1 | $`\mathbb C`$ as $`\mathbb R^2`$, $`i^2=-1`$ | `Complex`, `Complex.ext_iff`, `Complex.I_sq`, `Complex.re_add_im`, `Complex.equivRealProd` | Full | ℂ is a structure ⟨re, im⟩. |
| 1 | conjugate, inverse, absolute value | `starRingEnd ℂ`, `Complex.normSq`, `Complex.mul_conj`, `Complex.inv_def`, `Complex.norm_mul`, `norm_add_le`, `Complex.abs_re_le_norm` | Full | $`z\bar z`$ is stated as `normSq`. |
| 2 | polar form, arg | `Complex.arg`, `Complex.norm_mul_exp_arg_mul_I`, `Complex.arg_mul_cos_add_sin_mul_I`, `Complex.polarCoord` | Full / Diff | `arg` is the principal value in $`(-\pi,\pi]`$; Lang works mod $`2\pi`$. |
| 2 | $`e^{i\theta}`$, de Moivre, roots of unity | `Complex.exp_mul_I`, `Complex.cos_add_sin_mul_I_pow`, `Complex.isPrimitiveRoot_exp`, `Complex.mem_rootsOfUnity` | Full | |
| 3 | $`e^z = e^x(\cos y + i\sin y)`$ | `Complex.exp_eq_exp_re_mul_sin_add_cos`, `Complex.exp_add`, `Complex.exp_ne_zero`, `Complex.norm_exp`, `Complex.exp_periodic`, `Complex.exp_eq_one_iff` | Diff | Mathlib defines exp as a series; Lang's definition is a theorem there. |
| 3 | integrals of $`[a,b] \to \mathbb C`$ | `intervalIntegral`, `intervalIntegral.integral_ofReal` | Full | Bochner integral, not Riemann. |
| 4 | Bolzano–Weierstrass, compact ⇔ closed and bounded, max attained, uniform continuity | `tendsto_subseq_of_bounded`, `Metric.isCompact_iff_isClosed_bounded`, `IsCompact.exists_isMaxOn`, `IsCompact.uniformContinuousOn_of_continuous` | Full | Compact means open-cover compact; Lang's sequential version is a theorem. |
| 4 | distance from a compact set to a disjoint closed set; Lebesgue number | `IsCompact.exists_infDist_eq_dist`, `Disjoint.exists_cthickenings`, `lebesgue_number_lemma_of_metric` | Full / Diff | Stated via thickenings. |
| 5 | complex derivative and its rules | `HasDerivAt`, `deriv`, `HasDerivAt.mul`, `HasDerivAt.div`, `HasDerivAt.comp`, `Polynomial.differentiable`, `Complex.hasDerivAt_exp` | Full | |
| 6 | Cauchy–Riemann | `differentiableAt_complex_iff_differentiableAt_real`, `HasDerivAt.complexToReal_fderiv` | Diff | Coordinate-free. **No** lemma in the form $`u_x = v_y,\ u_y = -v_x`$. |
| 6 | $`u, v`$ harmonic | `InnerProductSpace.HarmonicAt`, `HarmonicAt.analyticAt` | Partial | |
| 7 | angles preserved when $`f' \ne 0`$ | `DifferentiableAt.conformalAt`, `InnerProductGeometry.ConformalAt.preserves_angle`, `Complex.angle_eq_abs_arg` | Diff | Mathlib has unoriented angles between vectors; Lang's statement is about oriented angles between curves (a TODO in `Analysis/Complex/Angle.lean`). |

## Chapter II. Power Series

| § | Lang | Mathlib | Status | Notes |
|---|---|---|---|---|
| 1 | $`\mathbb C[[T]]`$, product, order, units | `PowerSeries`, `PowerSeries.coeff_mul`, `PowerSeries.order`, `PowerSeries.isUnit_iff_constantCoeff`, `PowerSeries.invOfUnit` | Full | |
| 1 | composition $`f(h)`$ when $`h(0)=0`$ | `PowerSeries.subst`, `PowerSeries.HasSubst.of_constantCoeff_zero`, `PowerSeries.subst_comp_subst` | Full / Diff | General machinery, heavier than Lang's. |
| 1 | formal exp, log, derivative | `PowerSeries.exp`, `PowerSeries.log`, `PowerSeries.subst_exp_log`, `PowerSeries.derivative` | Full | |
| 2 | convergence, comparison, M-test | `Summable.of_norm_bounded`, `summable_geometric_of_lt_one`, `tendstoUniformlyOn_tsum` | Full | |
| 2 | radius of convergence, Hadamard's formula | `FormalMultilinearSeries.radius`, `FormalMultilinearSeries.radius_eq_liminf`, `FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto` | Diff | Convergent series live in `FormalMultilinearSeries`, **not** `PowerSeries ℂ`. |
| 2 | exp, sin, cos, $`1/(1-z)`$ as series | `NormedSpace.exp_eq_tsum`, `Complex.hasSum_sin`, `Complex.hasSum_cos` | Full | |
| 3 | convergent series closed under algebra and composition | `AnalyticAt.add/mul/inv/div/comp`, `HasFPowerSeriesAt.comp` | Partial / Diff | **No bridge** from `PowerSeries ℂ` operations to convergent sums. |
| 4 | analytic functions, change of origin, uniqueness of coefficients | `AnalyticAt`, `AnalyticOnNhd`, `HasFPowerSeriesOnBall.changeOrigin`, `HasFPowerSeriesAt.eq_formalMultilinearSeries` | Full | |
| 4 | isolated zeros, order of a zero, identity theorem | `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`, `analyticOrderAt`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` | Full | |
| 5 | term-by-term differentiation; $`a_n = f^{(n)}(z_0)/n!`$ | `HasFPowerSeriesAt.deriv`, `AnalyticAt.contDiffAt`, `HasFPowerSeriesOnBall.factorial_smul`, `Complex.taylorSeries_eq_on_ball` | Full / Diff | |
| 5 | term-by-term integration | none | Missing | |
| 6 | compositional inverse (formal and convergent) | `PowerSeries.substInv`, `FormalMultilinearSeries.leftInv`, `FormalMultilinearSeries.rightInv` | Full / Diff | The formal and convergent sides are not linked. |
| 6 | local analytic inverse | `AnalyticAt.analyticAt_localInverse`, `HasStrictDerivAt.localInverse` | Full / Diff | From the Banach-space inverse function theorem. |
| 6 | open mapping theorem | `AnalyticOnNhd.is_constant_or_isOpen` | Full | |
| 6 | local normal form $`f = f(z_0) + h^m`$ | pieces only | Missing | Needed again in Ch. VII. |
| 7 | local maximum modulus | `Complex.eventually_eq_of_isLocalMax_norm`, `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm` | Full / Diff | Proved by mean value; Lang uses open mapping. |

## Chapter III. Cauchy's Theorem, First Part

**Paths and integrals in Mathlib.** `MeasureTheory/Integral/CurveIntegral/` (new in 2025–26)
integrates a 1-form along a `Path a b` parametrized by $`[0,1]`$. Its API has `curveIntegral_trans`,
`curveIntegral_symm` and `curveIntegral_segment`. It does **not** yet have:
- a fundamental theorem of calculus along a path;
- a general ML-estimate, or path length;
- invariance under reparametrization;
- any link to `circleIntegral`.

| § | Lang | Mathlib | Status | Notes |
|---|---|---|---|---|
| 1 | open connected ⇒ path-connected; $`f' = 0`$ ⇒ constant | `IsOpen.isConnected_iff_isPathConnected`, `IsOpen.is_const_of_deriv_eq_zero` | Full | |
| 2 | path integral, concatenation, reversal | `curveIntegral`, `Path.trans`, `Path.symm`, `curveIntegral_trans`, `curveIntegral_symm` | Partial / Diff | 1-form encoding. |
| 2 | FTC along a path | build from `curveIntegral_eq_intervalIntegral_deriv` | Missing | Easy; a first contribution. |
| 2 | ML-estimate, reparametrization | `norm_curveIntegral_segment_le` (segments only) | Partial / Missing | |
| 2 | $`\oint dz/(z-z_0) = 2\pi i`$ | `circleIntegral.integral_sub_inv_of_mem_ball` | Full | |
| 3 | Goursat for rectangles | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` | Full / Diff | Proved via the divergence theorem, not subdivision. |
| 3 | local primitive on a disc, Morera | `DifferentiableOn.isExactOn_ball`, `Complex.wedgeIntegral`, `Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn` | Full | `wedgeIntegral` is Lang's horizontal-then-vertical construction. |
| 4 | integral along a continuous path via local primitives | none | Missing | Listed as future work in Mathlib. |
| 5 | homotopy form of Cauchy's theorem | `ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt` | Partial | **C² homotopies only**, for closed 1-forms. |
| 5 | simply connected | `IsSimplyConnected`, `SimplyConnectedSpace` | Full / Diff | Defined topologically. |
| 6 | global primitive on simply connected $`U`$ | discs, convex sets, ℂ only | Missing | Explicit TODO in `Analysis/Complex/HasPrimitives.lean`. |
| 6 | logarithm and its branches | `Complex.log`, `Complex.slitPlane`, `Complex.hasDerivAt_log`, `Complex.exists_continuousOn_eqOn_exp_comp` | Partial / Diff | Only a **continuous** branch on simply connected $`U`$ (via covering spaces); holomorphy is not stated. |
| 7 | local Cauchy formula | `DiffContOnCl.circleIntegral_sub_inv_smul`, `DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul` | Full | |
| 7 | holomorphic ⇒ analytic on the largest disc | `DifferentiableOn.hasFPowerSeriesOnBall`, `Complex.analyticOnNhd_iff_differentiableOn` | Full | |
| 7 | Cauchy estimates, Liouville, FTA | `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `Differentiable.apply_eq_apply_of_bounded`, `Complex.exists_root` | Full | Which section of Lang proves these is unverified (probably III §7). |

## Biggest gaps, ranked by how much later chapters depend on them

1. **General path integrals of holomorphic functions** (III §§2, 4).
   - Missing: the fundamental theorem of calculus along a path, ML-estimates, reparametrization invariance, the link between `circleIntegral` and `curveIntegral`, and integrals along continuous paths.
   - Ch. IV (winding numbers) and Ch. VI (residues) depend on these.
2. **Homotopy form of Cauchy's theorem for continuous homotopies**, and "$`\int_\gamma f = 0`$ for closed $`\gamma`$ in simply connected $`U`$" (III §5).
3. **Global primitives on simply connected domains** (III §6). Without them there is no holomorphic $`\log`$ or $`\sqrt[n]{\ }`$ on simply connected $`U`$, and Ch. VII needs both.
4. **Winding numbers** (Ch. IV). Mathlib has no definition: the only "winding" match is in topology (`Topology/Covering/FundamentalGroupCircle.lean`).
5. **A bridge between formal and convergent power series** (II §§1, 3, 6). Mostly needed so Ch. II can follow Lang's own exposition.
6. **The local normal form** $`f = f(z_0) + h^m`$ (II §6).
7. **Two results Mathlib states differently, which only need translating:** classical Cauchy–Riemann (I §6) and oriented angles (I §7).
8. **Term-by-term integration of power series** (II §5).

Also: `Analysis/Complex/RiemannMapping.lean` exists, but its lemmas are currently private, because the full theorem is still in progress upstream.
