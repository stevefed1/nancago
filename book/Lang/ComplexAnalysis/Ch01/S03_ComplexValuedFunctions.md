<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S03_ComplexValuedFunctions.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Chapter I, §3. Complex Valued Functions

*Lang, Complex Analysis, pp. 12–16.*

Lang introduces functions $`f\colon S \to \mathbb C`$, splits them into real and imaginary
parts, and then studies the most important example, the power function $`z \mapsto z^n`$:

* it maps the closed unit disc into itself;
* it maps the sector $`0 \le \theta \le 2\pi/n`$ *onto* the disc, "wrapping the sector
  around the disc";
* every $`z = re^{i\theta}`$ with $`r > 0`$ has exactly $`n`$ $`n`$-th roots, the vertices of a
  regular $`n`$-gon.

The last two need facts about angles that §2 did not: an angle can be chosen in
$`[0, 2\pi)`$, and $`e^{ia} = e^{ib}`$ exactly when $`a - b`$ is a multiple of $`2\pi`$. These
rest on two new entries in the [calculus interface](../Prerequisites.md), `pi_pos` and
`cos_eq_one`. They also use $`n`$-th roots of nonnegative real numbers, a fact about the real
numbers, which we take from Mathlib (`t ^ (n⁻¹ : ℝ)`, written $`t^{1/n}`$).

| Lang | here |
|---|---|
| $`f\colon S \to \mathbb C`$ | `f : S → C` (a set `S` can be used as a type) |
| $`u`$, $`v`$ (real and imaginary parts of $`f`$) | `realPart f`, `imagPart f` |
| $`u(x, y)`$, $`v(x, y)`$ | `realPartXY f x y`, `imagPartXY f x y` |
| $`t^{1/n}`$ ($`t \ge 0`$ real) | `t ^ (n⁻¹ : ℝ)` |
| closed unit disc $`\bar D`$ | `closedUnitDisc` |

<a id="contents"></a>

## Contents

- [Real and imaginary parts of a function (p. 13)](#real-and-imaginary-parts-of-a-function-p-13)
  - [`realPart`](#decl-realpart): The real part $`u`$ of a function $`f`$: $`u(z) = \mathrm{Re}\, f(z)`$.
  - [`imagPart`](#decl-imagpart): The imaginary part $`v`$ of a function $`f`$: $`v(z) = \mathrm{Im}\, f(z)`$.
  - [`realPart_add_imagPart`](#decl-realpart-add-imagpart): $`f(z) = u(z) + iv(z)`$.
  - [`realPartXY`](#decl-realpartxy): $`u(x, y) = \mathrm{Re}\, f(x + iy)`$.
  - [`imagPartXY`](#decl-imagpartxy): $`v(x, y) = \mathrm{Im}\, f(x + iy)`$.
  - [`exampleFn`](#decl-examplefn): Lang's example: $`f(z) = x^3y + i\sin(x + y)`$, where $`z = x + iy`$.
- [The power function (pp. 13–14)](#the-power-function-pp-13-14)
  - [`polar_pow`](#decl-polar-pow): $`(re^{i\theta})^n = r^ne^{in\theta}`$, by de Moivre (§2).
  - [`re_polar_pow`](#decl-re-polar-pow): "For this function, the real part is $`r^n\cos n\theta`$, and the imaginary part is $`r^n\sin n\theta`$."
  - [`cabs_polar`](#decl-cabs-polar): $`\lvert re^{i\theta}\rvert = r`$ for $`r \ge 0`$: the real and imaginary parts are $`r\cos\theta`$ and $`r\sin\theta`$, and $`\cos^2\theta + \sin^2\theta = 1`$.
  - [`cabs_pow`](#decl-cabs-pow): $`\lvert z^n\rvert = \lvert z\rvert^n`$, by induction from Theorem 1.2, $`\lvert zw\rvert = \lvert z\rvert\lvert w\rvert`$.
  - [`closedUnitDisc`](#decl-closedunitdisc): The closed disc of radius 1 centred at the origin: $`\lvert z\rvert \le 1`$.
  - [`pow_mem_closedUnitDisc`](#decl-pow-mem-closedunitdisc): "If $`z`$ is an element of $`\bar D`$, then $`z^n`$ is also an element of $`\bar D`$, and so $`z \mapsto z^n`$ maps $`\bar D`$ into itself."
  - [Angles](#angles)
    - [`expi_add_int_mul_two_pi`](#decl-expi-add-int-mul-two-pi): $`e^{i(\theta + 2\pi k)} = e^{i\theta}`$ for every integer $`k`$.
    - [`polar_form_Ico`](#decl-polar-form-ico): **Polar form with the angle in $`[0, 2\pi)`$.**
    - [`sector`](#decl-sector): The sector of points $`re^{i\theta}`$ with $`0 \le r \le 1`$ and $`0 \le \theta \le 2\pi/n`$ (Lang's Figure 4).
    - [`pow_image_sector`](#decl-pow-image-sector): **The power function wraps the sector around the disc** (p.
- [The $`n`$-th roots of a complex number (pp. 15–16)](#the-th-roots-of-a-complex-number-pp-15-16)
  - [`expi_eq_expi_iff`](#decl-expi-eq-expi-iff): $`e^{ia} = e^{ib}`$ exactly when $`a = b + 2\pi k`$ for some integer $`k`$.
  - [`ofReal_mul_left_cancel`](#decl-ofreal-mul-left-cancel): Cancelling a nonzero real factor: if $`ra = rb`$ with $`r \ne 0`$ then $`a = b`$.
  - [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff): **The $`n`$-th roots** (pp.
  - [`nthRoot_injective`](#decl-nthroot-injective): "The numbers $`w_k`$, $`k = 0, 1, \dots, n-1`$, are all distinct": if two of the angles $`\theta/n + 2\pi k/n`$ differ by a whole number of turns, then $`n`$ divides $`k - j`$, so $`k = j`$.
  - [`zeta`](#decl-zeta): $`\zeta = e^{2\pi i/n}`$.
  - [`zeta_pow`](#decl-zeta-pow): $`\zeta^k = e^{2\pi ik/n}`$.
  - [`zeta_pow_pow`](#decl-zeta-pow-pow): $`(\zeta^k)^n = 1`$.
  - [`nthRoot_eq_mul_zeta_pow`](#decl-nthroot-eq-mul-zeta-pow): "The points $`w_k`$ are just the product of $`e^{i\theta/n}`$ with all the $`n`$-th roots of unity": $`w_k = e^{i\theta/n}\zeta^k`$.

<pre>
<b>module</b>

<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Ch01.S02_PolarForm
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<i>-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.</i>
set_option linter.concreteInstances false

<b>open</b> <b>scoped</b> algebraMap

<b>namespace</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>open</b> Calculus

<b>namespace</b> LangComplex

<b>variable</b> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="S01_Definition.md#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>] [<a href="../Prerequisites.md#decl-calculus" title="Calculus : Type">Calculus</a>]
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="real-and-imaginary-parts-of-a-function-p-13"></a>

## Real and imaginary parts of a function (p. 13)

"We can write $`f(z) = u(z) + iv(z)`$, where $`u(z)`$ and $`v(z)`$ are real numbers." We allow
any domain `X`. Lang's $`S \subseteq \mathbb C`$ is the case `X = S`.

<a id="decl-realpart"></a>

The real part $`u`$ of a function $`f`$: $`u(z) = \mathrm{Re}\, f(z)`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-realpart" title="LangComplex.realPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ">realPart</a> {<span title="X : Type u_2">X</span> : Type*} (<span title="f : X → C">f</span> : <span title="X : Type u_2">X</span> → <span title="C : Type u_1">C</span>) : <span title="X : Type u_2">X</span> → ℝ := <b>fun</b> <span title="z : X">z</span> =&gt; <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="f : X → C">f</span> <span title="z : X">z</span>)
</pre>

<sub>**Built from:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Results about it:** [`realPart_add_imagPart`](#decl-realpart-add-imagpart "LangComplex.realPart_add_imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) (z : X) : f z = ↑(realPart f z) + ↑(imagPart f z) * i")</sub>

<a id="decl-imagpart"></a>

The imaginary part $`v`$ of a function $`f`$: $`v(z) = \mathrm{Im}\, f(z)`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-imagpart" title="LangComplex.imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ">imagPart</a> {<span title="X : Type u_2">X</span> : Type*} (<span title="f : X → C">f</span> : <span title="X : Type u_2">X</span> → <span title="C : Type u_1">C</span>) : <span title="X : Type u_2">X</span> → ℝ := <b>fun</b> <span title="z : X">z</span> =&gt; <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="f : X → C">f</span> <span title="z : X">z</span>)
</pre>

<sub>**Built from:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Results about it:** [`realPart_add_imagPart`](#decl-realpart-add-imagpart "LangComplex.realPart_add_imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) (z : X) : f z = ↑(realPart f z) + ↑(imagPart f z) * i")</sub>

<a id="decl-realpart-add-imagpart"></a>

$`f(z) = u(z) + iv(z)`$.

<pre>
<b>omit</b> [<a href="../Prerequisites.md#decl-calculus" title="Calculus : Type">Calculus</a>] <b>in</b>

<b>theorem</b> <a href="#decl-realpart-add-imagpart" title="LangComplex.realPart_add_imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) (z : X) : f z = ↑(realPart f z) + ↑(imagPart f z) * i">realPart_add_imagPart</a> {<span title="X : Type u_2">X</span> : Type*} (<span title="f : X → C">f</span> : <span title="X : Type u_2">X</span> → <span title="C : Type u_1">C</span>) (<span title="z : X">z</span> : <span title="X : Type u_2">X</span>) :
    <span title="f : X → C">f</span> <span title="z : X">z</span> = (<a href="#decl-realpart" title="LangComplex.realPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ">realPart</a> <span title="f : X → C">f</span> <span title="z : X">z</span> : <span title="C : Type u_1">C</span>) + (<a href="#decl-imagpart" title="LangComplex.imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ">imagPart</a> <span title="f : X → C">f</span> <span title="z : X">z</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> :=
  <a href="S01_Definition.md#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> (<span title="f : X → C">f</span> <span title="z : X">z</span>)
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`realPart`](#decl-realpart "LangComplex.realPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ"), [`imagPart`](#decl-imagpart "LangComplex.imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ") · **Uses:** [`re_add_im`](S01_Definition.md#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")</sub>

"We shall usually write $`z = x + iy`$ … viewing $`u, v`$ as functions of the two real
variables $`x`$ and $`y`$."

<a id="decl-realpartxy"></a>

$`u(x, y) = \mathrm{Re}\, f(x + iy)`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ) : ℝ := <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
</pre>

<sub>**Built from:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Unfolded by:** [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)") · **Results about it:** [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<a id="decl-imagpartxy"></a>

$`v(x, y) = \mathrm{Im}\, f(x + iy)`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ) : ℝ := <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
</pre>

<sub>**Built from:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Unfolded by:** [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)") · **Results about it:** [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<a id="decl-examplefn"></a>

Lang's example: $`f(z) = x^3y + i\sin(x + y)`$, where $`z = x + iy`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-examplefn" title="LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C">exampleFn</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="C : Type u_1">C</span> :=
  ((<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 3 * <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : ℝ) : <span title="C : Type u_1">C</span>) + (<a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> + <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
</pre>

<sub>**Built from:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`sin`](../Prerequisites.md#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")</sub>

Its real part is $`u(x, y) = x^3y`$…

<pre>
<b>example</b> (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ) : <a href="#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> (<a href="#decl-examplefn" title="LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C">exampleFn</a> (C := <span title="C : Type u_1">C</span>)) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> = <span title="x : ℝ">x</span> ^ 3 * <span title="y : ℝ">y</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- x y : ℝ</i>
  <i>-- ⊢ realPartXY exampleFn x y = x ^ 3 * y</i>
  rw [<a href="#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a>, <a href="#decl-examplefn" title="LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C">exampleFn</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `realPartXY`:</i>
  <i>--   ⊢ re (exampleFn (↑x + ↑y * i)) = x ^ 3 * y</i>
  <i>-- after rewriting with `exampleFn`:</i>
  <i>--   ⊢ re</i>
  <i>--         (↑(re (↑x + ↑y * i) ^ 3 * im (↑x + ↑y * i)) +</i>
  <i>--           ↑(sin (re (↑x + ↑y * i) + im (↑x + ↑y * i))) * i) =</i>
  <i>--       x ^ 3 * y</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ re (↑x + ↑y * i) ^ 3 * im (↑x + ↑y * i) = x ^ 3 * y</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ x ^ 3 * im (↑x + ↑y * i) = x ^ 3 * y</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ x ^ 3 * y = x ^ 3 * y</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

…and its imaginary part is $`v(x, y) = \sin(x + y)`$.

<pre>
<b>example</b> (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ) : <a href="#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> (<a href="#decl-examplefn" title="LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C">exampleFn</a> (C := <span title="C : Type u_1">C</span>)) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> = <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (<span title="x : ℝ">x</span> + <span title="y : ℝ">y</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- x y : ℝ</i>
  <i>-- ⊢ imagPartXY exampleFn x y = sin (x + y)</i>
  rw [<a href="#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a>, <a href="#decl-examplefn" title="LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C">exampleFn</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `imagPartXY`:</i>
  <i>--   ⊢ im (exampleFn (↑x + ↑y * i)) = sin (x + y)</i>
  <i>-- after rewriting with `exampleFn`:</i>
  <i>--   ⊢ im</i>
  <i>--         (↑(re (↑x + ↑y * i) ^ 3 * im (↑x + ↑y * i)) +</i>
  <i>--           ↑(sin (re (↑x + ↑y * i) + im (↑x + ↑y * i))) * i) =</i>
  <i>--       sin (x + y)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ sin (re (↑x + ↑y * i) + im (↑x + ↑y * i)) = sin (x + y)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ sin (x + im (↑x + ↑y * i)) = sin (x + y)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ sin (x + y) = sin (x + y)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="the-power-function-pp-13-14"></a>

## The power function (pp. 13–14)

"Let $`f(z) = z^n`$. Then in polar coordinates …
```math
f(z) = r^ne^{in\theta} = r^n(\cos n\theta + i\sin n\theta)."
```

<a id="decl-polar-pow"></a>

$`(re^{i\theta})^n = r^ne^{in\theta}`$, by de Moivre (§2).

<pre>
<b>theorem</b> <a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a> (<span title="r : ℝ">r</span> <span title="θ : ℝ">θ</span> : ℝ) (<span title="n : ℕ">n</span> : ℕ) :
    ((<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>) ^ <span title="n : ℕ">n</span> = ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r θ : ℝ</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L228" title="mul_pow {M : Type u_4} [CommMonoid M] (a b : M) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n">mul_pow</a>, <a href="S02_PolarForm.md#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a>]
  <i>-- after rewriting with `mul_pow`:</i>
  <i>--   ⊢ ↑r ^ n * expi θ ^ n = ↑(r ^ n) * expi (↑n * θ)</i>
  <i>-- after rewriting with `expi_pow`:</i>
  <i>--   ⊢ ↑r ^ n * expi (↑n * θ) = ↑(r ^ n) * expi (↑n * θ)</i>
  push_cast
  <i>-- ⊢ ↑r ^ n * expi (↑n * θ) = ↑r ^ n * expi (↑n * θ)</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`expi_pow`](S02_PolarForm.md#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)")<br>**Used by:** [`re_polar_pow`](#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`im_polar_pow`](#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc"), [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)")</sub>

<a id="decl-re-polar-pow"></a>

"For this function, the real part is $`r^n\cos n\theta`$, and the imaginary part is
$`r^n\sin n\theta`$."

<pre>
<b>theorem</b> <a href="#decl-re-polar-pow" title="LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)">re_polar_pow</a> (<span title="r : ℝ">r</span> <span title="θ : ℝ">θ</span> : ℝ) (<span title="n : ℕ">n</span> : ℕ) :
    <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (((<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>) ^ <span title="n : ℕ">n</span>) = <span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r θ : ℝ</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)</i>
  <b>have</b> <span title="h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i">h</span> : ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>)
      = ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    rw [<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>]
    <i>-- ⊢ ↑(r ^ n) * (↑(cos (↑n * θ)) + ↑(sin (↑n * θ)) * i) =</i>
    <i>--     ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i</i>
    push_cast
    <i>-- ⊢ ↑r ^ n * (↑(cos (↑n * θ)) + ↑(sin (↑n * θ)) * i) =</i>
    <i>--     ↑r ^ n * ↑(cos (↑n * θ)) + ↑r ^ n * ↑(sin (↑n * θ)) * i</i>
    ring
  <i>-- h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i</i>
  <i>-- ⊢ re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)</i>
  rw [<a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>, <span title="h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
  <i>-- after rewriting with `polar_pow`:</i>
  <i>--   ⊢ re (↑(r ^ n) * expi (↑n * θ)) = r ^ n * cos (↑n * θ)</i>
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ re (↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i) = r ^ n * cos (↑n * θ)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ r ^ n * cos (↑n * θ) = r ^ n * cos (↑n * θ)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-re-polar-pow" title="LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)">im_polar_pow</a> (<span title="r : ℝ">r</span> <span title="θ : ℝ">θ</span> : ℝ) (<span title="n : ℕ">n</span> : ℕ) :
    <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (((<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>) ^ <span title="n : ℕ">n</span>) = <span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r θ : ℝ</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)</i>
  <b>have</b> <span title="h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i">h</span> : ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>)
      = ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="r : ℝ">r</span> ^ <span title="n : ℕ">n</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    rw [<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>]
    <i>-- ⊢ ↑(r ^ n) * (↑(cos (↑n * θ)) + ↑(sin (↑n * θ)) * i) =</i>
    <i>--     ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i</i>
    push_cast
    <i>-- ⊢ ↑r ^ n * (↑(cos (↑n * θ)) + ↑(sin (↑n * θ)) * i) =</i>
    <i>--     ↑r ^ n * ↑(cos (↑n * θ)) + ↑r ^ n * ↑(sin (↑n * θ)) * i</i>
    ring
  <i>-- h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i</i>
  <i>-- ⊢ im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)</i>
  rw [<a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>, <span title="h : ↑(r ^ n) * expi (↑n * θ) = ↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i">h</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `polar_pow`:</i>
  <i>--   ⊢ im (↑(r ^ n) * expi (↑n * θ)) = r ^ n * sin (↑n * θ)</i>
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ im (↑(r ^ n * cos (↑n * θ)) + ↑(r ^ n * sin (↑n * θ)) * i) = r ^ n * sin (↑n * θ)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ r ^ n * sin (↑n * θ) = r ^ n * sin (↑n * θ)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>`re_polar_pow` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`cos`](../Prerequisites.md#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ") · **Unfolds:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`polar_pow`](#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)")</sub>

<sub>`im_polar_pow` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`sin`](../Prerequisites.md#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ") · **Unfolds:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`polar_pow`](#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)")</sub>

Lang reads absolute values off the polar form without comment. We record the two
facts he uses: $`\lvert re^{i\theta}\rvert = r`$ when $`r \ge 0`$, and
$`\lvert z^n\rvert = \lvert z\rvert^n`$.

<a id="decl-cabs-polar"></a>

$`\lvert re^{i\theta}\rvert = r`$ for $`r \ge 0`$: the real and imaginary parts are
$`r\cos\theta`$ and $`r\sin\theta`$, and $`\cos^2\theta + \sin^2\theta = 1`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-polar" title="LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r">cabs_polar</a> {<span title="r : ℝ">r</span> : ℝ} (<span title="hr : 0 ≤ r">hr</span> : 0 ≤ <span title="r : ℝ">r</span>) (<span title="θ : ℝ">θ</span> : ℝ) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> ((<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>) = <span title="r : ℝ">r</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r : ℝ</i>
  <i>-- hr : 0 ≤ r</i>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ cabs (↑r * expi θ) = r</i>
  <b>have</b> <span title="h : ↑r * expi θ = ↑(r * cos θ) + ↑(r * sin θ) * i">h</span> : (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> = ((<span title="r : ℝ">r</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="r : ℝ">r</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    rw [<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>]
    <i>-- ⊢ ↑r * (↑(cos θ) + ↑(sin θ) * i) = ↑(r * cos θ) + ↑(r * sin θ) * i</i>
    push_cast
    <i>-- ⊢ ↑r * (↑(cos θ) + ↑(sin θ) * i) = ↑r * ↑(cos θ) + ↑r * ↑(sin θ) * i</i>
    ring
  <i>-- h : ↑r * expi θ = ↑(r * cos θ) + ↑(r * sin θ) * i</i>
  <i>-- ⊢ cabs (↑r * expi θ) = r</i>
  <b>have</b> <span title="hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2">hsq</span> : (<span title="r : ℝ">r</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span>) ^ 2 + (<span title="r : ℝ">r</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span>) ^ 2 = <span title="r : ℝ">r</span> ^ 2 := <b>by</b>
    linear_combination <span title="r : ℝ">r</span> ^ 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1">cos_sq_add_sin_sq</a> <span title="θ : ℝ">θ</span>
  <i>-- hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2</i>
  <i>-- ⊢ cabs (↑r * expi θ) = r</i>
  rw [<span title="h : ↑r * expi θ = ↑(r * cos θ) + ↑(r * sin θ) * i">h</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <span title="hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2">hsq</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L180" title="Real.sqrt_sq {x : ℝ} (h : 0 ≤ x) : √(x ^ 2) = x">Real.sqrt_sq</a> <span title="hr : 0 ≤ r">hr</span>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ cabs (↑(r * cos θ) + ↑(r * sin θ) * i) = r</i>
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (↑(r * cos θ) + ↑(r * sin θ) * i) ^ 2 + im (↑(r * cos θ) + ↑(r * sin θ) * i) ^ 2) =</i>
  <i>--       r</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ √((r * cos θ) ^ 2 + im (↑(r * cos θ) + ↑(r * sin θ) * i) ^ 2) = r</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r</i>
  <i>-- after rewriting with `hsq`:</i>
  <i>--   ⊢ √(r ^ 2) = r</i>
  <i>-- after rewriting with `Real.sqrt_sq hr`:</i>
  <i>--   ⊢ r = r</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`cos_sq_add_sin_sq`](../Prerequisites.md#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1")<br>**Used by:** [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc"), [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)")</sub>

<a id="decl-cabs-pow"></a>

$`\lvert z^n\rvert = \lvert z\rvert^n`$, by induction from Theorem 1.2,
$`\lvert zw\rvert = \lvert z\rvert\lvert w\rvert`$.

<pre>
<b>omit</b> [<a href="../Prerequisites.md#decl-calculus" title="Calculus : Type">Calculus</a>] <b>in</b>

<b>theorem</b> <a href="#decl-cabs-pow" title="LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n">cabs_pow</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) (<span title="n : ℕ">n</span> : ℕ) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> ^ <span title="n : ℕ">n</span>) = <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ^ <span title="n : ℕ">n</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ cabs (z ^ n) = cabs z ^ n</i>
  induction <span title="n : ℕ">n</span> <b>with</b>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt;
    <b>have</b> <span title="h : 1 = ↑1 + ↑0 * i">h</span> : (1 : <span title="C : Type u_1">C</span>) = ((1 : ℝ) : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
    <i>-- case zero</i>
    <i>-- h : 1 = ↑1 + ↑0 * i</i>
    <i>-- ⊢ cabs (z ^ 0) = cabs z ^ 0</i>
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407" title="pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1">pow_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407" title="pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1">pow_zero</a>, <span title="h : 1 = ↑1 + ↑0 * i">h</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
    <i>-- after rewriting with `pow_zero`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ cabs 1 = cabs z ^ 0</i>
    <i>-- after rewriting with `pow_zero`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ cabs 1 = 1</i>
    <i>-- after rewriting with `h`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ cabs (↑1 + ↑0 * i) = 1</i>
    <i>-- after rewriting with `cabs`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ √(re (↑1 + ↑0 * i) ^ 2 + im (↑1 + ↑0 * i) ^ 2) = 1</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ √(1 ^ 2 + im (↑1 + ↑0 * i) ^ 2) = 1</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ √(1 ^ 2 + 0 ^ 2) = 1</i>
    norm_num
    <i>-- ✓ goal closed</i>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="n : ℕ">n</span> <span title="ih : cabs (z ^ n) = cabs z ^ n">ih</span> =&gt; rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L411" title="pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a">pow_succ</a>, <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <span title="ih : cabs (z ^ n) = cabs z ^ n">ih</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L411" title="pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a">pow_succ</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β")<br>**Used by:** [`pow_mem_closedUnitDisc`](#decl-pow-mem-closedunitdisc "LangComplex.pow_mem_closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ∈ closedUnitDisc) (n : ℕ) : z ^ n ∈ closedUnitDisc")</sub>

<a id="decl-closedunitdisc"></a>

The closed disc of radius 1 centred at the origin: $`\lvert z\rvert \le 1`$.

<pre>
<b>def</b> <a href="#decl-closedunitdisc" title="LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C">closedUnitDisc</a> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span> := {<span title="z : C">z</span> | <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ≤ 1}
</pre>

<sub>**Built from:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Unfolded by:** [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc"), [`closedUnitDisc_eq`](S04_LimitsAndCompactSets.md#decl-closedunitdisc-eq "LangComplex.closedUnitDisc_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : closedUnitDisc = closedDisc 0 1") · **Results about it:** [`pow_mem_closedUnitDisc`](#decl-pow-mem-closedunitdisc "LangComplex.pow_mem_closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ∈ closedUnitDisc) (n : ℕ) : z ^ n ∈ closedUnitDisc"), [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc"), [`closedUnitDisc_eq`](S04_LimitsAndCompactSets.md#decl-closedunitdisc-eq "LangComplex.closedUnitDisc_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : closedUnitDisc = closedDisc 0 1")</sub>

<a id="decl-pow-mem-closedunitdisc"></a>

"If $`z`$ is an element of $`\bar D`$, then $`z^n`$ is also an element of $`\bar D`$, and so
$`z \mapsto z^n`$ maps $`\bar D`$ into itself."

<pre>
<b>omit</b> [<a href="../Prerequisites.md#decl-calculus" title="Calculus : Type">Calculus</a>] <b>in</b>

<b>theorem</b> <a href="#decl-pow-mem-closedunitdisc" title="LangComplex.pow_mem_closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ∈ closedUnitDisc) (n : ℕ) : z ^ n ∈ closedUnitDisc">pow_mem_closedUnitDisc</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ∈ closedUnitDisc">hz</span> : <span title="z : C">z</span> ∈ <a href="#decl-closedunitdisc" title="LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C">closedUnitDisc</a>) (<span title="n : ℕ">n</span> : ℕ) :
    <span title="z : C">z</span> ^ <span title="n : ℕ">n</span> ∈ <a href="#decl-closedunitdisc" title="LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C">closedUnitDisc</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- hz : z ∈ closedUnitDisc</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ z ^ n ∈ closedUnitDisc</i>
  change <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> ^ <span title="n : ℕ">n</span>) ≤ 1
  <i>-- ⊢ cabs (z ^ n) ≤ 1</i>
  rw [<a href="#decl-cabs-pow" title="LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n">cabs_pow</a>]
  <i>-- ⊢ cabs z ^ n ≤ 1</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L441" title="pow_le_one₀ {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a : M₀} [PosMulMono M₀] {n : ℕ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : a ^ n ≤ 1">pow_le_one₀</a> (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="z : C">z</span>) <span title="hz : z ∈ closedUnitDisc">hz</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`closedUnitDisc`](#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_pow`](#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n")</sub>

<a id="angles"></a>

### Angles

To show that $`z^n`$ maps a sector *onto* the disc, we need to pick each point's angle in
$`[0, 2\pi)`$. Angles that differ by whole turns give the same point.

<a id="decl-expi-add-int-mul-two-pi"></a>

$`e^{i(\theta + 2\pi k)} = e^{i\theta}`$ for every integer $`k`$.

<pre>
<b>theorem</b> <a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a> (<span title="θ : ℝ">θ</span> : ℝ) (<span title="k : ℤ">k</span> : ℤ) :
    (<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span>) : <span title="C : Type u_1">C</span>) = <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- θ : ℝ</i>
  <i>-- k : ℤ</i>
  <i>-- ⊢ expi (θ + 2 * pi * ↑k) = expi θ</i>
  obtain ⟨<span title="hc : cos (2 * pi * ↑k) = 1">hc</span>, <span title="hs : sin (2 * pi * ↑k) = 0">hs</span>⟩ := <a href="../Prerequisites.md#decl-cos-sin-int-mul-two-pi" title="Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0">cos_sin_int_mul_two_pi</a> <span title="k : ℤ">k</span>
  <i>-- hc : cos (2 * pi * ↑k) = 1</i>
  <i>-- hs : sin (2 * pi * ↑k) = 0</i>
  <i>-- ⊢ expi (θ + 2 * pi * ↑k) = expi θ</i>
  rw [<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a>, <span title="hc : cos (2 * pi * ↑k) = 1">hc</span>, <span title="hs : sin (2 * pi * ↑k) = 0">hs</span>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (θ + 2 * pi * ↑k)) + ↑(sin (θ + 2 * pi * ↑k)) * i = expi θ</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (θ + 2 * pi * ↑k)) + ↑(sin (θ + 2 * pi * ↑k)) * i = ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `cos_add`:</i>
  <i>--   ⊢ ↑(cos θ * cos (2 * pi * ↑k) - sin θ * sin (2 * pi * ↑k)) +</i>
  <i>--         ↑(sin (θ + 2 * pi * ↑k)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `sin_add`:</i>
  <i>--   ⊢ ↑(cos θ * cos (2 * pi * ↑k) - sin θ * sin (2 * pi * ↑k)) +</i>
  <i>--         ↑(sin θ * cos (2 * pi * ↑k) + cos θ * sin (2 * pi * ↑k)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `hc`:</i>
  <i>--   ⊢ ↑(cos θ * 1 - sin θ * sin (2 * pi * ↑k)) +</i>
  <i>--         ↑(sin θ * 1 + cos θ * sin (2 * pi * ↑k)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `hs`:</i>
  <i>--   ⊢ ↑(cos θ * 1 - sin θ * 0) + ↑(sin θ * 1 + cos θ * 0) * i = ↑(cos θ) + ↑(sin θ) * i</i>
  ring_nf
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`cos_add`](../Prerequisites.md#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](../Prerequisites.md#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sin_int_mul_two_pi`](../Prerequisites.md#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")<br>**Used by:** [`polar_form_Ico`](#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ"), [`expi_eq_expi_iff`](#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)"), [`zeta_pow_pow`](#decl-zeta-pow-pow "LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n ^ k) ^ n = 1")</sub>

<a id="decl-polar-form-ico"></a>

**Polar form with the angle in $`[0, 2\pi)`$.**

<pre>
<b>theorem</b> <a href="#decl-polar-form-ico" title="LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ &lt; 2 * pi ∧ z = ↑(cabs z) * expi θ">polar_form_Ico</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) :
    ∃ <span title="θ : ℝ">θ</span> : ℝ, 0 ≤ <span title="θ : ℝ">θ</span> ∧ <span title="θ : ℝ">θ</span> &lt; 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> ∧ <span title="z : C">z</span> = (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ ∃ θ, 0 ≤ θ ∧ θ &lt; 2 * pi ∧ z = ↑(cabs z) * expi θ</i>
  obtain ⟨<span title="θ : ℝ">θ</span>, <span title="hθ : z = ↑(cabs z) * expi θ">hθ</span>⟩ := <a href="S02_PolarForm.md#decl-polar-form" title="LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ">polar_form</a> <span title="z : C">z</span>
  <i>-- θ : ℝ</i>
  <i>-- hθ : z = ↑(cabs z) * expi θ</i>
  <i>-- ⊢ ∃ θ, 0 ≤ θ ∧ θ &lt; 2 * pi ∧ z = ↑(cabs z) * expi θ</i>
  obtain ⟨<span title="k : ℤ">k</span>, <span title="h0 : 0 ≤ θ + 2 * pi * ↑k">h0</span>, <span title="h1 : θ + 2 * pi * ↑k &lt; 2 * pi">h1</span>⟩ := <a href="../Prerequisites.md#decl-exists-int-angle-mem-ico" title="Calculus.exists_int_angle_mem_Ico [Calculus] (θ : ℝ) : ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi">exists_int_angle_mem_Ico</a> <span title="θ : ℝ">θ</span>
  <i>-- k : ℤ</i>
  <i>-- h0 : 0 ≤ θ + 2 * pi * ↑k</i>
  <i>-- h1 : θ + 2 * pi * ↑k &lt; 2 * pi</i>
  <i>-- ⊢ ∃ θ, 0 ≤ θ ∧ θ &lt; 2 * pi ∧ z = ↑(cabs z) * expi θ</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="θ : ℝ">θ</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span>, <span title="h0 : 0 ≤ θ + 2 * pi * ↑k">h0</span>, <span title="h1 : θ + 2 * pi * ↑k &lt; 2 * pi">h1</span>, <b>by</b> rw [<a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a>, ← <span title="hθ : z = ↑(cabs z) * expi θ">hθ</span>]<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`expi_add_int_mul_two_pi`](#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`exists_int_angle_mem_Ico`](../Prerequisites.md#decl-exists-int-angle-mem-ico "Calculus.exists_int_angle_mem_Ico [Calculus] (θ : ℝ) : ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k < 2 * pi")<br>**Used by:** [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc")</sub>

<a id="decl-sector"></a>

The sector of points $`re^{i\theta}`$ with $`0 \le r \le 1`$ and
$`0 \le \theta \le 2\pi/n`$ (Lang's Figure 4).

<pre>
<b>def</b> <a href="#decl-sector" title="LangComplex.sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : Set C">sector</a> (<span title="n : ℕ">n</span> : ℕ) : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span> :=
  {<span title="z : C">z</span> | ∃ <span title="r : ℝ">r</span> <span title="θ : ℝ">θ</span> : ℝ, 0 ≤ <span title="r : ℝ">r</span> ∧ <span title="r : ℝ">r</span> ≤ 1 ∧ 0 ≤ <span title="θ : ℝ">θ</span> ∧ <span title="θ : ℝ">θ</span> ≤ 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / <span title="n : ℕ">n</span> ∧ <span title="z : C">z</span> = (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>}
</pre>

<sub>**Built from:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Results about it:** [`pow_image_sector`](#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc")</sub>

<a id="decl-pow-image-sector"></a>

**The power function wraps the sector around the disc** (p. 14): $`z \mapsto z^n`$ maps
the sector of angle $`2\pi/n`$ onto the closed unit disc.

*Into:* $`(re^{i\theta})^n = r^ne^{in\theta}`$ has absolute value $`r^n \le 1`$.
*Onto:* write $`w = te^{i\varphi}`$ with $`0 \le t \le 1`$ and $`0 \le \varphi < 2\pi`$. Then
$`z = t^{1/n}e^{i\varphi/n}`$ lies in the sector, and $`z^n = w`$.

<pre>
<b>theorem</b> <a href="#decl-pow-image-sector" title="LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 &lt; n) : (fun z =&gt; z ^ n) '' sector n = closedUnitDisc">pow_image_sector</a> {<span title="n : ℕ">n</span> : ℕ} (<span title="hn : 0 &lt; n">hn</span> : 0 &lt; <span title="n : ℕ">n</span>) :
    (<b>fun</b> <span title="z : C">z</span> : <span title="C : Type u_1">C</span> =&gt; <span title="z : C">z</span> ^ <span title="n : ℕ">n</span>) '' <a href="#decl-sector" title="LangComplex.sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : Set C">sector</a> <span title="n : ℕ">n</span> = <a href="#decl-closedunitdisc" title="LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C">closedUnitDisc</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- hn : 0 &lt; n</i>
  <i>-- ⊢ (fun z =&gt; z ^ n) '' sector n = closedUnitDisc</i>
  <b>have</b> <span title="hn' : ↑n ≠ 0">hn'</span> : (<span title="n : ℕ">n</span> : ℝ) ≠ 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharZero/Defs.lean#L75" title="Nat.cast_ne_zero {R : Type u_1} [AddMonoidWithOne R] [CharZero R] {n : ℕ} : ↑n ≠ 0 ↔ n ≠ 0">Nat.cast_ne_zero</a>.mpr <span title="hn : 0 &lt; n">hn</span>.ne'
  <i>-- hn' : ↑n ≠ 0</i>
  <i>-- ⊢ (fun z =&gt; z ^ n) '' sector n = closedUnitDisc</i>
  ext <span title="w : C">w</span>
  <i>-- w : C</i>
  <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n ↔ w ∈ closedUnitDisc</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n → w ∈ closedUnitDisc</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ w ∈ closedUnitDisc → w ∈ (fun z =&gt; z ^ n) '' sector n</i>
  · rintro ⟨<span title="z : C">z</span>, ⟨<span title="r : ℝ">r</span>, <span title="θ : ℝ">θ</span>, <span title="hr0 : 0 ≤ r">hr0</span>, <span title="hr1 : r ≤ 1">hr1</span>, -, -, <span title="right._@.3977449710._hygCtx._hyg.91 : z = ↑r * expi θ">rfl</span>⟩, <span title="right._@.3977449710._hygCtx._hyg.83 : (fun z =&gt; z ^ n) (↑r * expi θ) = w">rfl</span>⟩
    <i>-- case mp</i>
    <i>-- r θ : ℝ</i>
    <i>-- hr0 : 0 ≤ r</i>
    <i>-- hr1 : r ≤ 1</i>
    <i>-- ⊢ (fun z =&gt; z ^ n) (↑r * expi θ) ∈ closedUnitDisc</i>
    change <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (((<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span>) ^ <span title="n : ℕ">n</span>) ≤ 1
    <i>-- case mp</i>
    <i>-- ⊢ cabs ((↑r * expi θ) ^ n) ≤ 1</i>
    rw [<a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>, <a href="#decl-cabs-polar" title="LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r">cabs_polar</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L417" title="pow_nonneg {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a : M₀} [ZeroLEOneClass M₀] [PosMulMono M₀] (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n">pow_nonneg</a> <span title="hr0 : 0 ≤ r">hr0</span> <span title="n : ℕ">n</span>)]
    <i>-- after rewriting with `polar_pow`:</i>
    <i>--   case mp</i>
    <i>--   ⊢ cabs (↑(r ^ n) * expi (↑n * θ)) ≤ 1</i>
    <i>-- after rewriting with `cabs_polar (pow_nonneg hr0 n)`:</i>
    <i>--   case mp</i>
    <i>--   ⊢ r ^ n ≤ 1</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L441" title="pow_le_one₀ {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a : M₀} [PosMulMono M₀] {n : ℕ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : a ^ n ≤ 1">pow_le_one₀</a> <span title="hr0 : 0 ≤ r">hr0</span> <span title="hr1 : r ≤ 1">hr1</span>
    <i>-- ✓ goal closed</i>
  · intro <span title="hw : w ∈ closedUnitDisc">hw</span>
    <i>-- case mpr</i>
    <i>-- hw : w ∈ closedUnitDisc</i>
    <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n</i>
    obtain ⟨<span title="φ : ℝ">φ</span>, <span title="hφ0 : 0 ≤ φ">hφ0</span>, <span title="hφ1 : φ &lt; 2 * pi">hφ1</span>, <span title="hwφ : w = ↑(cabs w) * expi φ">hwφ</span>⟩ := <a href="#decl-polar-form-ico" title="LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ &lt; 2 * pi ∧ z = ↑(cabs z) * expi θ">polar_form_Ico</a> <span title="w : C">w</span>
    <i>-- case mpr</i>
    <i>-- φ : ℝ</i>
    <i>-- hφ0 : 0 ≤ φ</i>
    <i>-- hφ1 : φ &lt; 2 * pi</i>
    <i>-- hwφ : w = ↑(cabs w) * expi φ</i>
    <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n</i>
    set <span title="t : ℝ">t</span> := <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>
    <i>-- case mpr</i>
    <i>-- t : ℝ := cabs w</i>
    <i>-- hwφ : w = ↑t * expi φ</i>
    <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n</i>
    <b>have</b> <span title="ht0 : 0 ≤ t">ht0</span> : 0 ≤ <span title="t : ℝ">t</span> := <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="w : C">w</span>
    <i>-- case mpr</i>
    <i>-- ht0 : 0 ≤ t</i>
    <i>-- ⊢ w ∈ (fun z =&gt; z ^ n) '' sector n</i>
    refine ⟨(((<span title="t : ℝ">t</span> ^ ((<span title="n : ℕ">n</span> : ℝ)⁻¹) : ℝ)) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="φ : ℝ">φ</span> / <span title="n : ℕ">n</span>), ⟨<span title="t : ℝ">t</span> ^ ((<span title="n : ℕ">n</span> : ℝ)⁻¹), <span title="φ : ℝ">φ</span> / <span title="n : ℕ">n</span>,
      <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L163" title="Real.rpow_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y">Real.rpow_nonneg</a> <span title="ht0 : 0 ≤ t">ht0</span> _, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L662" title="Real.rpow_le_one {x z : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1) (hz : 0 ≤ z) : x ^ z ≤ 1">Real.rpow_le_one</a> <span title="ht0 : 0 ≤ t">ht0</span> <span title="hw : w ∈ closedUnitDisc">hw</span> (<b>by</b> positivity), <b>by</b> positivity,
      ?_, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>⟩, ?_⟩
    <i>-- case mpr.refine_1</i>
    <i>-- ⊢ φ / ↑n ≤ 2 * pi / ↑n</i>
    <i>--</i>
    <i>-- case mpr.refine_2</i>
    <i>-- ⊢ (fun z =&gt; z ^ n) (↑(t ^ (↑n)⁻¹) * expi (φ / ↑n)) = w</i>
    · gcongr
      <i>-- ✓ goal closed</i>
    · change ((((<span title="t : ℝ">t</span> ^ ((<span title="n : ℕ">n</span> : ℝ)⁻¹) : ℝ)) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="φ : ℝ">φ</span> / <span title="n : ℕ">n</span>)) ^ <span title="n : ℕ">n</span> = <span title="w : C">w</span>
      <i>-- case mpr.refine_2</i>
      <i>-- ⊢ (↑(t ^ (↑n)⁻¹) * expi (φ / ↑n)) ^ n = w</i>
      rw [<a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L513" title="Real.rpow_inv_natCast_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ (↑n)⁻¹) ^ n = x">Real.rpow_inv_natCast_pow</a> <span title="ht0 : 0 ≤ t">ht0</span> <span title="hn : 0 &lt; n">hn</span>.ne', <span title="hwφ : w = ↑t * expi φ">hwφ</span>]
      <i>-- after rewriting with `polar_pow`:</i>
      <i>--   case mpr.refine_2</i>
      <i>--   ⊢ ↑((t ^ (↑n)⁻¹) ^ n) * expi (↑n * (φ / ↑n)) = w</i>
      <i>-- after rewriting with `Real.rpow_inv_natCast_pow ht0 hn.ne'`:</i>
      <i>--   case mpr.refine_2</i>
      <i>--   ⊢ ↑t * expi (↑n * (φ / ↑n)) = w</i>
      <i>-- after rewriting with `hwφ`:</i>
      <i>--   case mpr.refine_2</i>
      <i>--   ⊢ ↑t * expi (↑n * (φ / ↑n)) = ↑t * expi φ</i>
      congr 2
      <i>-- case mpr.refine_2.e_a</i>
      <i>-- ⊢ ↑n * (φ / ↑n) = φ</i>
      field_simp
      <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`closedUnitDisc`](#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C"), [`sector`](#decl-sector "LangComplex.sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : Set C") · **Unfolds:** [`closedUnitDisc`](#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`polar_pow`](#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)"), [`cabs_polar`](#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`polar_form_Ico`](#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-th-roots-of-a-complex-number-pp-15-16"></a>

## The $`n`$-th roots of a complex number (pp. 15–16)

"We want to describe all complex numbers $`w`$ such that $`w^n = z`$." Lang's argument: write
$`w = te^{i\varphi}`$. Then $`w^n = t^ne^{in\varphi}`$, so $`t^n = r`$, which determines
$`t = r^{1/n}`$. Also $`e^{in\varphi} = e^{i\theta}`$, so $`n\varphi = \theta + 2\pi k`$ for
some integer $`k`$, and $`\varphi = \theta/n + 2\pi k/n`$. Only $`k = 0, \dots, n-1`$ give
different points.

The key step is when two points $`e^{ia}`$, $`e^{ib}`$ coincide.

<a id="decl-expi-eq-expi-iff"></a>

$`e^{ia} = e^{ib}`$ exactly when $`a = b + 2\pi k`$ for some integer $`k`$. If they are
equal, then $`e^{i(a-b)} = e^{ia}e^{-ib} = e^{ib}e^{-ib} = 1`$, so $`\cos(a - b) = 1`$, and
`cos_eq_one` finishes.

<pre>
<b>theorem</b> <a href="#decl-expi-eq-expi-iff" title="LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k">expi_eq_expi_iff</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) :
    (<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) = <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="b : ℝ">b</span> ↔ ∃ <span title="k : ℤ">k</span> : ℤ, <span title="a : ℝ">a</span> = <span title="b : ℝ">b</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ expi a = expi b → ∃ k, a = b + 2 * pi * ↑k</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ (∃ k, a = b + 2 * pi * ↑k) → expi a = expi b</i>
  · intro <span title="h : expi a = expi b">h</span>
    <i>-- case mp</i>
    <i>-- h : expi a = expi b</i>
    <i>-- ⊢ ∃ k, a = b + 2 * pi * ↑k</i>
    <b>have</b> <span title="h1 : expi (a - b) = 1">h1</span> : (<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="a : ℝ">a</span> - <span title="b : ℝ">b</span>) : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
      rw [← <a href="S02_PolarForm.md#decl-expi-zero" title="LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1">expi_zero</a> (C := <span title="C : Type u_1">C</span>), ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a> <span title="b : ℝ">b</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L240" title="sub_eq_add_neg {G : Type u_1} [SubNegMonoid G] (a b : G) : a - b = a + -b">sub_eq_add_neg</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L240" title="sub_eq_add_neg {G : Type u_1} [SubNegMonoid G] (a b : G) : a - b = a + -b">sub_eq_add_neg</a>,
        ← <a href="S02_PolarForm.md#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>, ← <a href="S02_PolarForm.md#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>, <span title="h : expi a = expi b">h</span>]
    <i>-- case mp</i>
    <i>-- h1 : expi (a - b) = 1</i>
    <i>-- ⊢ ∃ k, a = b + 2 * pi * ↑k</i>
    <b>have</b> <span title="hc : cos (a - b) = 1">hc</span> : <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (<span title="a : ℝ">a</span> - <span title="b : ℝ">b</span>) = 1 := <b>by</b>
      <b>have</b> <span title="h1' : 1 = ↑1 + ↑0 * i">h1'</span> : (1 : <span title="C : Type u_1">C</span>) = ((1 : ℝ) : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
      <i>-- h1' : 1 = ↑1 + ↑0 * i</i>
      <i>-- ⊢ cos (a - b) = 1</i>
      rw [← <a href="S02_PolarForm.md#decl-re-expi" title="LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ">re_expi</a> (C := <span title="C : Type u_1">C</span>), <span title="h1 : expi (a - b) = 1">h1</span>, <span title="h1' : 1 = ↑1 + ↑0 * i">h1'</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
    <i>-- case mp</i>
    <i>-- hc : cos (a - b) = 1</i>
    <i>-- ⊢ ∃ k, a = b + 2 * pi * ↑k</i>
    obtain ⟨<span title="k : ℤ">k</span>, <span title="hk : a - b = 2 * pi * ↑k">hk</span>⟩ := <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_eq_one [self : Calculus] (x : ℝ) : cos x = 1 → ∃ k, x = 2 * pi * ↑k">cos_eq_one</a> (<span title="a : ℝ">a</span> - <span title="b : ℝ">b</span>) <span title="hc : cos (a - b) = 1">hc</span>
    <i>-- case mp</i>
    <i>-- k : ℤ</i>
    <i>-- hk : a - b = 2 * pi * ↑k</i>
    <i>-- ⊢ ∃ k, a = b + 2 * pi * ↑k</i>
    exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="k : ℤ">k</span>, <b>by</b> linarith only [<span title="hk : a - b = 2 * pi * ↑k">hk</span>]<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- ✓ goal closed</i>
  · rintro ⟨<span title="k : ℤ">k</span>, <span title="h._@.2138758439._hygCtx._hyg.276 : a = b + 2 * pi * ↑k">rfl</span>⟩
    <i>-- case mpr</i>
    <i>-- b : ℝ</i>
    <i>-- k : ℤ</i>
    <i>-- ⊢ expi (b + 2 * pi * ↑k) = expi b</i>
    exact <a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a> <span title="b : ℝ">b</span> <span title="k : ℤ">k</span>
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`re_expi`](S02_PolarForm.md#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`expi_add`](S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_zero`](S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`expi_add_int_mul_two_pi`](#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`cos_eq_one`](../Prerequisites.md#decl-calculus "Calculus.cos_eq_one [self : Calculus] (x : ℝ) : cos x = 1 → ∃ k, x = 2 * pi * ↑k")<br>**Used by:** [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)"), [`nthRoot_injective`](#decl-nthroot-injective "LangComplex.nthRoot_injective {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (θ : ℝ) {j k : ℕ} (hj : j < n) (hk : k < n) (h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)) : j = k")</sub>

<a id="decl-ofreal-mul-left-cancel"></a>

Cancelling a nonzero real factor: if $`ra = rb`$ with $`r \ne 0`$ then $`a = b`$. (Multiply
by $`r^{-1}`$.)

<pre>
<b>omit</b> [<a href="S01_Definition.md#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>] [<a href="../Prerequisites.md#decl-calculus" title="Calculus : Type">Calculus</a>] <b>in</b>

<b>theorem</b> <a href="#decl-ofreal-mul-left-cancel" title="LangComplex.ofReal_mul_left_cancel {C : Type u_1} [CommRing C] [Algebra ℝ C] {r : ℝ} (hr : r ≠ 0) {a b : C} (h : ↑r * a = ↑r * b) : a = b">ofReal_mul_left_cancel</a> {<span title="r : ℝ">r</span> : ℝ} (<span title="hr : r ≠ 0">hr</span> : <span title="r : ℝ">r</span> ≠ 0) {<span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>}
    (<span title="h : ↑r * a = ↑r * b">h</span> : (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <span title="a : C">a</span> = (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <span title="b : C">b</span>) : <span title="a : C">a</span> = <span title="b : C">b</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r : ℝ</i>
  <i>-- hr : r ≠ 0</i>
  <i>-- a b : C</i>
  <i>-- h : ↑r * a = ↑r * b</i>
  <i>-- ⊢ a = b</i>
  <b>have</b> <span title="h1 : ↑r⁻¹ * ↑r = 1">h1</span> : ((<span title="r : ℝ">r</span>⁻¹ : ℝ) : <span title="C : Type u_1">C</span>) * (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
    rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L138" title="algebraMap.coe_mul {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] (a b : R) : ↑(a * b) = ↑a * ↑b">algebraMap.coe_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/NeZero.lean#L55" title="inv_mul_cancel₀ {G₀ : Type u_3} [GroupWithZero G₀] {a : G₀} (h : a ≠ 0) : a⁻¹ * a = 1">inv_mul_cancel₀</a> <span title="hr : r ≠ 0">hr</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L126" title="algebraMap.coe_one {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑1 = 1">algebraMap.coe_one</a>]
  <i>-- h1 : ↑r⁻¹ * ↑r = 1</i>
  <i>-- ⊢ a = b</i>
  <b>calc</b> <span title="a : C">a</span> = ((<span title="r : ℝ">r</span>⁻¹ : ℝ) : <span title="C : Type u_1">C</span>) * (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <span title="a : C">a</span> := <b>by</b> rw [<span title="h1 : ↑r⁻¹ * ↑r = 1">h1</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L91" title="one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a">one_mul</a>]
    _ = ((<span title="r : ℝ">r</span>⁻¹ : ℝ) : <span title="C : Type u_1">C</span>) * (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <span title="b : C">b</span> := <b>by</b> rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>, <span title="h : ↑r * a = ↑r * b">h</span>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>]
    _ = <span title="b : C">b</span> := <b>by</b> rw [<span title="h1 : ↑r⁻¹ * ↑r = 1">h1</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L91" title="one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a">one_mul</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**Used by:** [`pow_eq_polar_iff`](#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)")</sub>

<a id="decl-pow-eq-polar-iff"></a>

**The $`n`$-th roots** (pp. 15–16). Let $`r > 0`$ and $`n \ge 1`$. Then $`w^n = re^{i\theta}`$
exactly when $`w = r^{1/n}e^{i(\theta/n + 2\pi k/n)}`$ for some $`k \in \{0, \dots, n-1\}`$.

<pre>
<b>theorem</b> <a href="#decl-pow-eq-polar-iff" title="LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 &lt; n) {r : ℝ} (hr : 0 &lt; r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)">pow_eq_polar_iff</a> {<span title="n : ℕ">n</span> : ℕ} (<span title="hn : 0 &lt; n">hn</span> : 0 &lt; <span title="n : ℕ">n</span>) {<span title="r : ℝ">r</span> : ℝ} (<span title="hr : 0 &lt; r">hr</span> : 0 &lt; <span title="r : ℝ">r</span>) (<span title="θ : ℝ">θ</span> : ℝ) (<span title="w : C">w</span> : <span title="C : Type u_1">C</span>) :
    <span title="w : C">w</span> ^ <span title="n : ℕ">n</span> = (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> ↔
      ∃ <span title="k : ℕ">k</span> : ℕ, <span title="k : ℕ">k</span> &lt; <span title="n : ℕ">n</span> ∧ <span title="w : C">w</span> = ((<span title="r : ℝ">r</span> ^ ((<span title="n : ℕ">n</span> : ℝ)⁻¹) : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- hn : 0 &lt; n</i>
  <i>-- r : ℝ</i>
  <i>-- hr : 0 &lt; r</i>
  <i>-- θ : ℝ</i>
  <i>-- w : C</i>
  <i>-- ⊢ w ^ n = ↑r * expi θ ↔ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
  <b>have</b> <span title="hn' : ↑n ≠ 0">hn'</span> : (<span title="n : ℕ">n</span> : ℝ) ≠ 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharZero/Defs.lean#L75" title="Nat.cast_ne_zero {R : Type u_1} [AddMonoidWithOne R] [CharZero R] {n : ℕ} : ↑n ≠ 0 ↔ n ≠ 0">Nat.cast_ne_zero</a>.mpr <span title="hn : 0 &lt; n">hn</span>.ne'
  <i>-- hn' : ↑n ≠ 0</i>
  <i>-- ⊢ w ^ n = ↑r * expi θ ↔ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ w ^ n = ↑r * expi θ → ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ (∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)) → w ^ n = ↑r * expi θ</i>
  · intro <span title="hw : w ^ n = ↑r * expi θ">hw</span>
    <i>-- case mp</i>
    <i>-- hw : w ^ n = ↑r * expi θ</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- write w = t e^{iφ}</i>
    obtain ⟨<span title="φ : ℝ">φ</span>, <span title="hφ : w = ↑(cabs w) * expi φ">hφ</span>⟩ := <a href="S02_PolarForm.md#decl-polar-form" title="LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ">polar_form</a> <span title="w : C">w</span>
    <i>-- case mp</i>
    <i>-- φ : ℝ</i>
    <i>-- hφ : w = ↑(cabs w) * expi φ</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    set <span title="t : ℝ">t</span> := <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>
    <i>-- case mp</i>
    <i>-- t : ℝ := cabs w</i>
    <i>-- hφ : w = ↑t * expi φ</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="ht0 : 0 ≤ t">ht0</span> : 0 ≤ <span title="t : ℝ">t</span> := <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="w : C">w</span>
    <i>-- case mp</i>
    <i>-- ht0 : 0 ≤ t</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    rw [<span title="hφ : w = ↑t * expi φ">hφ</span>, <a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>] <b>at</b> <span title="hw : w ^ n = ↑r * expi θ">hw</span>
    <i>-- after rewriting with `hφ`:</i>
    <i>--   case mp</i>
    <i>--   hw : (↑t * expi φ) ^ n = ↑r * expi θ</i>
    <i>--   ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- after rewriting with `polar_pow`:</i>
    <i>--   case mp</i>
    <i>--   hw : ↑(t ^ n) * expi (↑n * φ) = ↑r * expi θ</i>
    <i>--   ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- comparing absolute values: tⁿ = r, so t = r^{1/n}</i>
    <b>have</b> <span title="htn : t ^ n = r">htn</span> : <span title="t : ℝ">t</span> ^ <span title="n : ℕ">n</span> = <span title="r : ℝ">r</span> := <b>by</b>
      <b>have</b> <span title="this : cabs (↑(t ^ n) * expi (↑n * φ)) = cabs (↑r * expi θ)"></span>:= <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L415" title="congrArg {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂">congrArg</a> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="hw : ↑(t ^ n) * expi (↑n * φ) = ↑r * expi θ">hw</span>
      <i>-- this : cabs (↑(t ^ n) * expi (↑n * φ)) = cabs (↑r * expi θ)</i>
      <i>-- ⊢ t ^ n = r</i>
      rwa [<a href="#decl-cabs-polar" title="LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r">cabs_polar</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L417" title="pow_nonneg {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a : M₀} [ZeroLEOneClass M₀] [PosMulMono M₀] (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n">pow_nonneg</a> <span title="ht0 : 0 ≤ t">ht0</span> <span title="n : ℕ">n</span>), <a href="#decl-cabs-polar" title="LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r">cabs_polar</a> <span title="hr : 0 &lt; r">hr</span>.le] <b>at</b> <span title="this : cabs (↑(t ^ n) * expi (↑n * φ)) = cabs (↑r * expi θ)">this</span>
    <i>-- case mp</i>
    <i>-- htn : t ^ n = r</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="ht : t = r ^ (↑n)⁻¹">ht</span> : <span title="t : ℝ">t</span> = <span title="r : ℝ">r</span> ^ ((<span title="n : ℕ">n</span> : ℝ)⁻¹) := <b>by</b>
      rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L707" title="pow_left_inj₀ {M₀ : Type u_2} [MonoidWithZero M₀] [LinearOrder M₀] [PosMulStrictMono M₀] {a b : M₀} {n : ℕ} [MulPosMono M₀] (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : n ≠ 0) : a ^ n = b ^ n ↔ a = b">pow_left_inj₀</a> <span title="ht0 : 0 ≤ t">ht0</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L163" title="Real.rpow_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y">Real.rpow_nonneg</a> <span title="hr : 0 &lt; r">hr</span>.le _) <span title="hn : 0 &lt; n">hn</span>.ne',
        <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L513" title="Real.rpow_inv_natCast_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ (↑n)⁻¹) ^ n = x">Real.rpow_inv_natCast_pow</a> <span title="hr : 0 &lt; r">hr</span>.le <span title="hn : 0 &lt; n">hn</span>.ne', <span title="htn : t ^ n = r">htn</span>]
    <i>-- case mp</i>
    <i>-- ht : t = r ^ (↑n)⁻¹</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- comparing angles: e^{inφ} = e^{iθ}, so nφ = θ + 2πm</i>
    rw [<span title="htn : t ^ n = r">htn</span>] <b>at</b> <span title="hw : ↑(t ^ n) * expi (↑n * φ) = ↑r * expi θ">hw</span>
    <i>-- case mp</i>
    <i>-- hw : ↑r * expi (↑n * φ) = ↑r * expi θ</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    obtain ⟨<span title="m : ℤ">m</span>, <span title="hm : ↑n * φ = θ + 2 * pi * ↑m">hm</span>⟩ := (<a href="#decl-expi-eq-expi-iff" title="LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k">expi_eq_expi_iff</a> _ _).mp (<a href="#decl-ofreal-mul-left-cancel" title="LangComplex.ofReal_mul_left_cancel {C : Type u_1} [CommRing C] [Algebra ℝ C] {r : ℝ} (hr : r ≠ 0) {a b : C} (h : ↑r * a = ↑r * b) : a = b">ofReal_mul_left_cancel</a> <span title="hr : 0 &lt; r">hr</span>.ne' <span title="hw : ↑r * expi (↑n * φ) = ↑r * expi θ">hw</span>)
    <i>-- case mp</i>
    <i>-- m : ℤ</i>
    <i>-- hm : ↑n * φ = θ + 2 * pi * ↑m</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- only m mod n matters: m = n q + k with 0 ≤ k &lt; n</i>
    set <span title="k : ℤ">k</span> := <span title="m : ℤ">m</span> % <span title="n : ℕ">n</span>
    <i>-- case mp</i>
    <i>-- k : ℤ := m % ↑n</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    set <span title="q : ℤ">q</span> := <span title="m : ℤ">m</span> / <span title="n : ℕ">n</span>
    <i>-- case mp</i>
    <i>-- q : ℤ := m / ↑n</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="hk0 : 0 ≤ k">hk0</span> : 0 ≤ <span title="k : ℤ">k</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Int/DivMod/Bootstrap.lean#L199" title="Int.emod_nonneg (a : ℤ) {b : ℤ} : b ≠ 0 → 0 ≤ a % b">Int.emod_nonneg</a> <span title="m : ℤ">m</span> (<b>by</b> exact_mod_cast <span title="hn : 0 &lt; n">hn</span>.ne')
    <i>-- case mp</i>
    <i>-- hk0 : 0 ≤ k</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="hkn : k &lt; ↑n">hkn</span> : <span title="k : ℤ">k</span> &lt; <span title="n : ℕ">n</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Int/DivMod/Bootstrap.lean#L203" title="Int.emod_lt_of_pos (a : ℤ) {b : ℤ} (H : 0 &lt; b) : a % b &lt; b">Int.emod_lt_of_pos</a> <span title="m : ℤ">m</span> (<b>by</b> exact_mod_cast <span title="hn : 0 &lt; n">hn</span>)
    <i>-- case mp</i>
    <i>-- hkn : k &lt; ↑n</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="hmqk : ↑m = ↑n * ↑q + ↑k">hmqk</span> : (<span title="m : ℤ">m</span> : ℝ) = <span title="n : ℕ">n</span> * <span title="q : ℤ">q</span> + <span title="k : ℤ">k</span> := <b>by</b> exact_mod_cast (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Int/DivMod/Bootstrap.lean#L117" title="Int.mul_ediv_add_emod (a b : ℤ) : b * (a / b) + a % b = a">Int.mul_ediv_add_emod</a> <span title="m : ℤ">m</span> <span title="n : ℕ">n</span>).symm
    <i>-- case mp</i>
    <i>-- hmqk : ↑m = ↑n * ↑q + ↑k</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <b>have</b> <span title="hkcast : ↑k.toNat = ↑k">hkcast</span> : ((<span title="k : ℤ">k</span>.toNat : ℕ) : ℝ) = (<span title="k : ℤ">k</span> : ℝ) := <b>by</b> exact_mod_cast <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Int/Order.lean#L682" title="Int.toNat_of_nonneg {a : ℤ} (h : 0 ≤ a) : ↑a.toNat = a">Int.toNat_of_nonneg</a> <span title="hk0 : 0 ≤ k">hk0</span>
    <i>-- case mp</i>
    <i>-- hkcast : ↑k.toNat = ↑k</i>
    <i>-- ⊢ ∃ k &lt; n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="k : ℤ">k</span>.toNat, <b>by</b> omega, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case mp</i>
    <i>-- ⊢ w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k.toNat / ↑n)</i>
    rw [<span title="hφ : w = ↑t * expi φ">hφ</span>, <span title="ht : t = r ^ (↑n)⁻¹">ht</span>, <span title="hkcast : ↑k.toNat = ↑k">hkcast</span>]
    <i>-- after rewriting with `hφ`:</i>
    <i>--   case mp</i>
    <i>--   ⊢ ↑t * expi φ = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k.toNat / ↑n)</i>
    <i>-- after rewriting with `ht`:</i>
    <i>--   case mp</i>
    <i>--   ⊢ ↑(r ^ (↑n)⁻¹) * expi φ = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k.toNat / ↑n)</i>
    <i>-- after rewriting with `hkcast`:</i>
    <i>--   case mp</i>
    <i>--   ⊢ ↑(r ^ (↑n)⁻¹) * expi φ = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    congr 1
    <i>-- case mp.e_a</i>
    <i>-- ⊢ expi φ = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    rw [← <a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span> / <span title="n : ℕ">n</span>) <span title="q : ℤ">q</span>]
    <i>-- case mp.e_a</i>
    <i>-- ⊢ expi φ = expi (θ / ↑n + 2 * pi * ↑k / ↑n + 2 * pi * ↑q)</i>
    congr 1
    <i>-- case mp.e_a</i>
    <i>-- ⊢ φ = θ / ↑n + 2 * pi * ↑k / ↑n + 2 * pi * ↑q</i>
    field_simp
    <i>-- case mp.e_a</i>
    <i>-- ⊢ φ * ↑n = θ + 2 * pi * ↑k + ↑n * 2 * pi * ↑q</i>
    linear_combination <span title="hm : ↑n * φ = θ + 2 * pi * ↑m">hm</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="hmqk : ↑m = ↑n * ↑q + ↑k">hmqk</span>
    <i>-- ✓ goal closed</i>
  · rintro ⟨<span title="k : ℕ">k</span>, -, <span title="right._@.2352076568._hygCtx._hyg.1540 : w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)">rfl</span>⟩
    <i>-- case mpr</i>
    <i>-- k : ℕ</i>
    <i>-- ⊢ (↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)) ^ n = ↑r * expi θ</i>
    rw [<a href="#decl-polar-pow" title="LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)">polar_pow</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L513" title="Real.rpow_inv_natCast_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ (↑n)⁻¹) ^ n = x">Real.rpow_inv_natCast_pow</a> <span title="hr : 0 &lt; r">hr</span>.le <span title="hn : 0 &lt; n">hn</span>.ne']
    <i>-- after rewriting with `polar_pow`:</i>
    <i>--   case mpr</i>
    <i>--   ⊢ ↑((r ^ (↑n)⁻¹) ^ n) * expi (↑n * (θ / ↑n + 2 * pi * ↑k / ↑n)) = ↑r * expi θ</i>
    <i>-- after rewriting with `Real.rpow_inv_natCast_pow hr.le hn.ne'`:</i>
    <i>--   case mpr</i>
    <i>--   ⊢ ↑r * expi (↑n * (θ / ↑n + 2 * pi * ↑k / ↑n)) = ↑r * expi θ</i>
    congr 1
    <i>-- case mpr.e_a</i>
    <i>-- ⊢ expi (↑n * (θ / ↑n + 2 * pi * ↑k / ↑n)) = expi θ</i>
    <b>have</b> <span title="this : ↑n * (θ / ↑n + 2 * pi * ↑k / ↑n) = θ + 2 * pi * ↑↑k"></span>: (<span title="n : ℕ">n</span> : ℝ) * (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>) = <span title="θ : ℝ">θ</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * (<span title="k : ℕ">k</span> : ℤ) := <b>by</b>
      field_simp
      <i>-- ⊢ θ + 2 * pi * ↑k = θ + 2 * pi * ↑↑k</i>
      push_cast
      <i>-- ⊢ θ + 2 * pi * ↑k = θ + 2 * pi * ↑k</i>
      ring
    <i>-- case mpr.e_a</i>
    <i>-- this : ↑n * (θ / ↑n + 2 * pi * ↑k / ↑n) = θ + 2 * pi * ↑↑k</i>
    <i>-- ⊢ expi (↑n * (θ / ↑n + 2 * pi * ↑k / ↑n)) = expi θ</i>
    rw [<span title="this : ↑n * (θ / ↑n + 2 * pi * ↑k / ↑n) = θ + 2 * pi * ↑↑k">this</span>, <a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a>]
    <i>-- after rewriting with `this`:</i>
    <i>--   case mpr.e_a</i>
    <i>--   ⊢ expi (θ + 2 * pi * ↑↑k) = expi θ</i>
    <i>-- after rewriting with `expi_add_int_mul_two_pi`:</i>
    <i>--   case mpr.e_a</i>
    <i>--   ⊢ expi θ = expi θ</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`polar_pow`](#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)"), [`cabs_polar`](#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`expi_add_int_mul_two_pi`](#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`expi_eq_expi_iff`](#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`ofReal_mul_left_cancel`](#decl-ofreal-mul-left-cancel "LangComplex.ofReal_mul_left_cancel {C : Type u_1} [CommRing C] [Algebra ℝ C] {r : ℝ} (hr : r ≠ 0) {a b : C} (h : ↑r * a = ↑r * b) : a = b")</sub>

<a id="decl-nthroot-injective"></a>

"The numbers $`w_k`$, $`k = 0, 1, \dots, n-1`$, are all distinct": if two of the angles
$`\theta/n + 2\pi k/n`$ differ by a whole number of turns, then $`n`$ divides $`k - j`$, so
$`k = j`$.

<pre>
<b>theorem</b> <a href="#decl-nthroot-injective" title="LangComplex.nthRoot_injective {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 &lt; n) (θ : ℝ) {j k : ℕ} (hj : j &lt; n) (hk : k &lt; n) (h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)) : j = k">nthRoot_injective</a> {<span title="n : ℕ">n</span> : ℕ} (<span title="hn : 0 &lt; n">hn</span> : 0 &lt; <span title="n : ℕ">n</span>) (<span title="θ : ℝ">θ</span> : ℝ) {<span title="j : ℕ">j</span> <span title="k : ℕ">k</span> : ℕ} (<span title="hj : j &lt; n">hj</span> : <span title="j : ℕ">j</span> &lt; <span title="n : ℕ">n</span>) (<span title="hk : k &lt; n">hk</span> : <span title="k : ℕ">k</span> &lt; <span title="n : ℕ">n</span>)
    (<span title="h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)">h</span> : (<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="j : ℕ">j</span> / <span title="n : ℕ">n</span>) : <span title="C : Type u_1">C</span>) = <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>)) : <span title="j : ℕ">j</span> = <span title="k : ℕ">k</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- hn : 0 &lt; n</i>
  <i>-- θ : ℝ</i>
  <i>-- j k : ℕ</i>
  <i>-- hj : j &lt; n</i>
  <i>-- hk : k &lt; n</i>
  <i>-- h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
  <i>-- ⊢ j = k</i>
  <b>have</b> <span title="hn' : ↑n ≠ 0">hn'</span> : (<span title="n : ℕ">n</span> : ℝ) ≠ 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharZero/Defs.lean#L75" title="Nat.cast_ne_zero {R : Type u_1} [AddMonoidWithOne R] [CharZero R] {n : ℕ} : ↑n ≠ 0 ↔ n ≠ 0">Nat.cast_ne_zero</a>.mpr <span title="hn : 0 &lt; n">hn</span>.ne'
  <i>-- hn' : ↑n ≠ 0</i>
  <i>-- ⊢ j = k</i>
  obtain ⟨<span title="m : ℤ">m</span>, <span title="hm : θ / ↑n + 2 * pi * ↑j / ↑n = θ / ↑n + 2 * pi * ↑k / ↑n + 2 * pi * ↑m">hm</span>⟩ := (<a href="#decl-expi-eq-expi-iff" title="LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k">expi_eq_expi_iff</a> _ _).mp <span title="h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)">h</span>
  <i>-- m : ℤ</i>
  <i>-- hm : θ / ↑n + 2 * pi * ↑j / ↑n = θ / ↑n + 2 * pi * ↑k / ↑n + 2 * pi * ↑m</i>
  <i>-- ⊢ j = k</i>
  <b>have</b> <span title="hjk : ↑j = ↑k + ↑n * m">hjk</span> : (<span title="j : ℕ">j</span> : ℤ) = <span title="k : ℕ">k</span> + <span title="n : ℕ">n</span> * <span title="m : ℤ">m</span> := <b>by</b>
    <b>have</b> <span title="this : ↑j = ↑k + ↑n * ↑m"></span>: (<span title="j : ℕ">j</span> : ℝ) = <span title="k : ℕ">k</span> + <span title="n : ℕ">n</span> * <span title="m : ℤ">m</span> := <b>by</b>
      field_simp <b>at</b> <span title="hm : θ / ↑n + 2 * pi * ↑j / ↑n = θ / ↑n + 2 * pi * ↑k / ↑n + 2 * pi * ↑m">hm</span>
      <i>-- hm : θ + 2 * pi * ↑j = θ + 2 * pi * ↑k + ↑n * 2 * pi * ↑m</i>
      <i>-- ⊢ ↑j = ↑k + ↑n * ↑m</i>
      <b>have</b> <span title="hpi : pi ≠ 0">hpi</span> := <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi_pos [self : Calculus] : 0 &lt; pi">pi_pos</a>.ne'
      <i>-- hpi : pi ≠ 0</i>
      <i>-- ⊢ ↑j = ↑k + ↑n * ↑m</i>
      apply <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L56" title="mul_left_cancel₀ {M₀ : Type u_1} [Mul M₀] [Zero M₀] [IsLeftCancelMulZero M₀] {a b c : M₀} (ha : a ≠ 0) (h : a * b = a * c) : b = c">mul_left_cancel₀</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L83" title="mul_ne_zero {M₀ : Type u_1} [Mul M₀] [Zero M₀] [NoZeroDivisors M₀] {a b : M₀} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0">mul_ne_zero</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/NeZero.lean#L37" title="two_ne_zero {α : Type u_2} [Zero α] [OfNat α 2] [NeZero 2] : 2 ≠ 0">two_ne_zero</a> <span title="hpi : pi ≠ 0">hpi</span>)
      <i>-- ⊢ 2 * pi * ↑j = 2 * pi * (↑k + ↑n * ↑m)</i>
      linear_combination <span title="hm : θ + 2 * pi * ↑j = θ + 2 * pi * ↑k + ↑n * 2 * pi * ↑m">hm</span>
    <i>-- this : ↑j = ↑k + ↑n * ↑m</i>
    <i>-- ⊢ ↑j = ↑k + ↑n * m</i>
    exact_mod_cast <span title="this : ↑j = ↑k + ↑n * ↑m">this</span>
  <i>-- hjk : ↑j = ↑k + ↑n * m</i>
  <i>-- ⊢ j = k</i>
  <b>have</b> <span title="this : m = 0"></span>: <span title="m : ℤ">m</span> = 0 := <b>by</b>
    rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L102" title="lt_trichotomy {α : Type u_1} [LinearOrder α] (a b : α) : a &lt; b ∨ a = b ∨ b &lt; a">lt_trichotomy</a> <span title="m : ℤ">m</span> 0 <b>with</b> <span title="h : m &lt; 0">h</span> | <span title="h : m = 0">h</span> | <span title="h : 0 &lt; m">h</span>
    <i>-- case inl</i>
    <i>-- h✝ : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- h : m &lt; 0</i>
    <i>-- ⊢ m = 0</i>
    <i>--</i>
    <i>-- case inr.inl</i>
    <i>-- h✝ : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- h : m = 0</i>
    <i>-- ⊢ m = 0</i>
    <i>--</i>
    <i>-- case inr.inr</i>
    <i>-- h✝ : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
    <i>-- h : 0 &lt; m</i>
    <i>-- ⊢ m = 0</i>
    · nlinarith
      <i>-- ✓ goal closed</i>
    · exact <span title="h : m = 0">h</span>
      <i>-- ✓ goal closed</i>
    · nlinarith
  <i>-- this : m = 0</i>
  <i>-- ⊢ j = k</i>
  rw [<span title="this : m = 0">this</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="hjk : ↑j = ↑k + ↑n * m">hjk</span>
  <i>-- after rewriting with `this`:</i>
  <i>--   hjk : ↑j = ↑k + ↑n * 0</i>
  <i>--   ⊢ j = k</i>
  <i>-- after rewriting with `mul_zero`:</i>
  <i>--   hjk : ↑j = ↑k + 0</i>
  <i>--   ⊢ j = k</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   hjk : ↑j = ↑k</i>
  <i>--   ⊢ j = k</i>
  exact_mod_cast <span title="hjk : ↑j = ↑k">hjk</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`expi_eq_expi_iff`](#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`pi_pos`](../Prerequisites.md#decl-calculus "Calculus.pi_pos [self : Calculus] : 0 < pi")</sub>

**Roots of unity** (p. 16). Each $`\zeta^k = e^{2\pi ik/n}`$ is an $`n`$-th root of
unity: $`(\zeta^k)^n = e^{2\pi ik} = 1`$.

<a id="decl-zeta"></a>

$`\zeta = e^{2\pi i/n}`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-zeta" title="LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C">zeta</a> (<span title="n : ℕ">n</span> : ℕ) : <span title="C : Type u_1">C</span> := <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / <span title="n : ℕ">n</span>)
</pre>

<sub>**Built from:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Unfolded by:** [`zeta_pow`](#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)") · **Results about it:** [`zeta_pow`](#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)"), [`zeta_pow_pow`](#decl-zeta-pow-pow "LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n ^ k) ^ n = 1"), [`nthRoot_eq_mul_zeta_pow`](#decl-nthroot-eq-mul-zeta-pow "LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k")</sub>

<a id="decl-zeta-pow"></a>

$`\zeta^k = e^{2\pi ik/n}`$.

<pre>
<b>theorem</b> <a href="#decl-zeta-pow" title="LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)">zeta_pow</a> (<span title="n : ℕ">n</span> <span title="k : ℕ">k</span> : ℕ) : (<a href="#decl-zeta" title="LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C">zeta</a> <span title="n : ℕ">n</span> : <span title="C : Type u_1">C</span>) ^ <span title="k : ℕ">k</span> = <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n k : ℕ</i>
  <i>-- ⊢ zeta n ^ k = expi (2 * pi * ↑k / ↑n)</i>
  rw [<a href="#decl-zeta" title="LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C">zeta</a>, <a href="S02_PolarForm.md#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a>]
  <i>-- after rewriting with `zeta`:</i>
  <i>--   ⊢ expi (2 * pi / ↑n) ^ k = expi (2 * pi * ↑k / ↑n)</i>
  <i>-- after rewriting with `expi_pow`:</i>
  <i>--   ⊢ expi (↑k * (2 * pi / ↑n)) = expi (2 * pi * ↑k / ↑n)</i>
  congr 1
  <i>-- ⊢ ↑k * (2 * pi / ↑n) = 2 * pi * ↑k / ↑n</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`zeta`](#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`zeta`](#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C") · **Uses:** [`expi_pow`](S02_PolarForm.md#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)")<br>**Used by:** [`zeta_pow_pow`](#decl-zeta-pow-pow "LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n ^ k) ^ n = 1"), [`nthRoot_eq_mul_zeta_pow`](#decl-nthroot-eq-mul-zeta-pow "LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k")</sub>

<a id="decl-zeta-pow-pow"></a>

$`(\zeta^k)^n = 1`$.

<pre>
<b>theorem</b> <a href="#decl-zeta-pow-pow" title="LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 &lt; n) (k : ℕ) : (zeta n ^ k) ^ n = 1">zeta_pow_pow</a> {<span title="n : ℕ">n</span> : ℕ} (<span title="hn : 0 &lt; n">hn</span> : 0 &lt; <span title="n : ℕ">n</span>) (<span title="k : ℕ">k</span> : ℕ) : ((<a href="#decl-zeta" title="LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C">zeta</a> <span title="n : ℕ">n</span> : <span title="C : Type u_1">C</span>) ^ <span title="k : ℕ">k</span>) ^ <span title="n : ℕ">n</span> = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- hn : 0 &lt; n</i>
  <i>-- k : ℕ</i>
  <i>-- ⊢ (zeta n ^ k) ^ n = 1</i>
  <b>have</b> <span title="hn' : ↑n ≠ 0">hn'</span> : (<span title="n : ℕ">n</span> : ℝ) ≠ 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharZero/Defs.lean#L75" title="Nat.cast_ne_zero {R : Type u_1} [AddMonoidWithOne R] [CharZero R] {n : ℕ} : ↑n ≠ 0 ↔ n ≠ 0">Nat.cast_ne_zero</a>.mpr <span title="hn : 0 &lt; n">hn</span>.ne'
  <i>-- hn' : ↑n ≠ 0</i>
  <i>-- ⊢ (zeta n ^ k) ^ n = 1</i>
  rw [<a href="#decl-zeta-pow" title="LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)">zeta_pow</a>, <a href="S02_PolarForm.md#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a>, ← <a href="S02_PolarForm.md#decl-expi-zero" title="LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1">expi_zero</a> (C := <span title="C : Type u_1">C</span>), ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L90" title="zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a">zero_add</a> (<span title="n : ℕ">n</span> * (2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>))]
  <i>-- after rewriting with `zeta_pow`:</i>
  <i>--   ⊢ expi (2 * pi * ↑k / ↑n) ^ n = 1</i>
  <i>-- after rewriting with `expi_pow`:</i>
  <i>--   ⊢ expi (↑n * (2 * pi * ↑k / ↑n)) = 1</i>
  <i>-- after rewriting with `← expi_zero (C := C)`:</i>
  <i>--   ⊢ expi (↑n * (2 * pi * ↑k / ↑n)) = expi 0</i>
  <i>-- after rewriting with `← zero_add (n * (2 * pi * k / n))`:</i>
  <i>--   ⊢ expi (0 + ↑n * (2 * pi * ↑k / ↑n)) = expi 0</i>
  <b>have</b> <span title="this : ↑n * (2 * pi * ↑k / ↑n) = 2 * pi * ↑↑k"></span>: (<span title="n : ℕ">n</span> : ℝ) * (2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>) = 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * (<span title="k : ℕ">k</span> : ℤ) := <b>by</b>
    field_simp
    <i>-- ⊢ pi * ↑k = pi * ↑↑k</i>
    push_cast
    <i>-- ⊢ pi * ↑k = pi * ↑k</i>
    ring
  <i>-- this : ↑n * (2 * pi * ↑k / ↑n) = 2 * pi * ↑↑k</i>
  <i>-- ⊢ expi (0 + ↑n * (2 * pi * ↑k / ↑n)) = expi 0</i>
  rw [<span title="this : ↑n * (2 * pi * ↑k / ↑n) = 2 * pi * ↑↑k">this</span>, <a href="#decl-expi-add-int-mul-two-pi" title="LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ">expi_add_int_mul_two_pi</a>]
  <i>-- after rewriting with `this`:</i>
  <i>--   ⊢ expi (0 + 2 * pi * ↑↑k) = expi 0</i>
  <i>-- after rewriting with `expi_add_int_mul_two_pi`:</i>
  <i>--   ⊢ expi 0 = expi 0</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`zeta`](#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C") · **Uses:** [`expi_zero`](S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`expi_pow`](S02_PolarForm.md#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)"), [`expi_add_int_mul_two_pi`](#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`zeta_pow`](#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)")</sub>

<a id="decl-nthroot-eq-mul-zeta-pow"></a>

"The points $`w_k`$ are just the product of $`e^{i\theta/n}`$ with all the $`n`$-th roots of
unity": $`w_k = e^{i\theta/n}\zeta^k`$.

<pre>
<b>theorem</b> <a href="#decl-nthroot-eq-mul-zeta-pow" title="LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k">nthRoot_eq_mul_zeta_pow</a> (<span title="n : ℕ">n</span> <span title="k : ℕ">k</span> : ℕ) (<span title="θ : ℝ">θ</span> : ℝ) :
    (<a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> / <span title="n : ℕ">n</span>) : <span title="C : Type u_1">C</span>) = <a href="S02_PolarForm.md#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> / <span title="n : ℕ">n</span>) * <a href="#decl-zeta" title="LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C">zeta</a> <span title="n : ℕ">n</span> ^ <span title="k : ℕ">k</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n k : ℕ</i>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k</i>
  rw [<a href="#decl-zeta-pow" title="LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)">zeta_pow</a>, <a href="S02_PolarForm.md#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>]
  <i>-- after rewriting with `zeta_pow`:</i>
  <i>--   ⊢ expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * expi (2 * pi * ↑k / ↑n)</i>
  <i>-- after rewriting with `expi_add`:</i>
  <i>--   ⊢ expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>end</b> LangComplex

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>**About:** [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`zeta`](#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`expi_add`](S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`zeta_pow`](#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)")</sub>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S03_ComplexValuedFunctions.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S03_ComplexValuedFunctions.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
