<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S02_PolarForm.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Chapter I, §2. Polar Form

*Lang, Complex Analysis, pp. 8–11.*

Lang now uses calculus for the first time: the functions $`\cos`$, $`\sin`$ and $`e^x`$, the
number $`\pi`$, and the fact that every point of the plane has polar coordinates. We take
these from the interface `Calculus` in [What Lang assumes from calculus](../Prerequisites.md).
So the results of this section hold in every model of Lang's complex numbers (§1) and for
every implementation of calculus, and their **Uses** links show exactly which calculus
facts each one needs.

The section's idea: write $`e^{i\theta}`$ for the point $`\cos\theta + i\sin\theta`$ on the
unit circle. Then every complex number is $`re^{i\theta}`$, and multiplying complex numbers
**multiplies their absolute values and adds their angles**.

| Lang | here |
|---|---|
| $`e^{i\theta}`$ ($`\theta`$ real) | `expi θ` |
| $`e^{\alpha}`$ ($`\alpha`$ complex) | `cexp α` |
| $`e^{x}`$ ($`x`$ real) | `exp x` (from `Calculus`) |
| $`r = \lvert z\rvert`$ | `cabs z` (from §1) |

<a id="contents"></a>

## Contents

- [The point $`e^{i\theta}`$ on the unit circle (p. 8)](#the-point-on-the-unit-circle-p-8)
  - [`expi`](#decl-expi): $`e^{i\theta} = \cos\theta + i\sin\theta`$.
  - [`re_expi`](#decl-re-expi): $`e^{i\theta}`$ has real part $`\cos\theta`$ and imaginary part $`\sin\theta`$.
  - [`cabs_expi`](#decl-cabs-expi): $`e^{i\theta}`$ lies on the unit circle: $`\lvert e^{i\theta}\rvert = 1`$, because $`\cos^2\theta + \sin^2\theta = 1`$.
  - [`expi_pi`](#decl-expi-pi)
  - [`expi_add_two_pi`](#decl-expi-add-two-pi): $`e^{i(\theta + 2\pi)} = e^{i\theta}`$: by the addition formulas, since $`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$.
- [Polar form (p. 9)](#polar-form-p-9)
  - [`polar_form`](#decl-polar-form): **Polar form.** Every complex number is $`re^{i\theta}`$, where $`r = \lvert z\rvert`$ and $`\theta`$ is some angle.
- [Theorem 2.1 (p. 9)](#theorem-2-1-p-9)
  - [`expi_add`](#decl-expi-add): **Theorem 2.1.** $`e^{i\theta}e^{i\varphi} = e^{i(\theta + \varphi)}`$.
  - [`expi_zero`](#decl-expi-zero): $`e^{i \cdot 0} = 1`$.
- [The complex exponential (p. 10)](#the-complex-exponential-p-10)
  - [`cexp`](#decl-cexp): $`e^{\alpha} = e^{a_1} e^{i a_2}`$, where $`\alpha = a_1 + i a_2`$.
  - [`cexp_add`](#decl-cexp-add): **Theorem 2.2.** $`e^{\alpha + \beta} = e^{\alpha} e^{\beta}`$.
- [Multiplying in polar form (p. 11)](#multiplying-in-polar-form-p-11)
  - [`polar_mul`](#decl-polar-mul): $`r_1e^{i\theta_1} \cdot r_2e^{i\theta_2} = r_1r_2\,e^{i(\theta_1+\theta_2)}`$.
  - [`expi_pow`](#decl-expi-pow): **De Moivre.** $`(e^{i\theta})^n = e^{in\theta}`$, by induction on $`n`$ using Theorem 2.1.
- [Mathlib's view](#mathlib-s-view)
  - [`expi_eq`](#decl-expi-eq)

<pre>
<b>module</b>

<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Ch01.S01_Definition
<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Prerequisites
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

<a id="the-point-on-the-unit-circle-p-8"></a>

## The point $`e^{i\theta}`$ on the unit circle (p. 8)

Lang defines the *expression* $`e^{i\theta}`$. For now it is only notation: nothing yet
connects it to exponentials, and Theorem 2.1 will justify the name.

<a id="decl-expi"></a>

$`e^{i\theta} = \cos\theta + i\sin\theta`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> : ℝ) : <span title="C : Type u_1">C</span> := (<a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) + (<a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
</pre>

<sub>**Built from:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`cos`](../Prerequisites.md#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](../Prerequisites.md#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used to build:** [`cexp`](#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C"), [`sector`](S03_ComplexValuedFunctions.md#decl-sector "LangComplex.sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : Set C"), [`zeta`](S03_ComplexValuedFunctions.md#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C")</sub>

<details><summary><sub><b>Unfolded by</b> (12)</sub></summary>

<sub>[`expi_pi`](#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`expi_two_pi`](#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_pi_div_two`](#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`expi_add_two_pi`](#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`polar_form`](#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`expi_add`](#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_zero`](#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`expi_eq`](#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)"), [`re_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`im_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`expi_add_int_mul_two_pi`](S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ")</sub>

</details>

<details><summary><sub><b>Results about it</b> (24)</sub></summary>

<sub>[`re_expi`](#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`im_expi`](#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`cabs_expi`](#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`expi_pi`](#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`expi_two_pi`](#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_pi_div_two`](#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`expi_add_two_pi`](#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`polar_form`](#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`expi_add`](#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_zero`](#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`polar_mul`](#decl-polar-mul "LangComplex.polar_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r₁ r₂ θ₁ θ₂ : ℝ) : ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * expi (θ₁ + θ₂)"), [`expi_pow`](#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)"), [`expi_eq`](#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)"), [`polar_pow`](S03_ComplexValuedFunctions.md#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)"), [`re_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`im_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`expi_add_int_mul_two_pi`](S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`polar_form_Ico`](S03_ComplexValuedFunctions.md#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ"), [`expi_eq_expi_iff`](S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`pow_eq_polar_iff`](S03_ComplexValuedFunctions.md#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)"), [`nthRoot_injective`](S03_ComplexValuedFunctions.md#decl-nthroot-injective "LangComplex.nthRoot_injective {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (θ : ℝ) {j k : ℕ} (hj : j < n) (hk : k < n) (h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)) : j = k"), [`zeta_pow`](S03_ComplexValuedFunctions.md#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)"), [`nthRoot_eq_mul_zeta_pow`](S03_ComplexValuedFunctions.md#decl-nthroot-eq-mul-zeta-pow "LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k")</sub>

</details>

<a id="decl-re-expi"></a>

$`e^{i\theta}`$ has real part $`\cos\theta`$ and imaginary part $`\sin\theta`$.

<pre>
<b>theorem</b> <a href="#decl-re-expi" title="LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ">re_expi</a> (<span title="θ : ℝ">θ</span> : ℝ) : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) = <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span> := <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a> _ _

<b>theorem</b> <a href="#decl-re-expi" title="LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ">im_expi</a> (<span title="θ : ℝ">θ</span> : ℝ) : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) = <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> := <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a> _ _
</pre>

<sub>`re_expi` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`cos`](../Prerequisites.md#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a")<br>**Used by:** [`cabs_expi`](#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`expi_eq_expi_iff`](S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k")</sub>

<sub>`im_expi` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`sin`](../Prerequisites.md#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ") · **Uses:** [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")<br>**Used by:** [`cabs_expi`](#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1")</sub>

<a id="decl-cabs-expi"></a>

$`e^{i\theta}`$ lies on the unit circle: $`\lvert e^{i\theta}\rvert = 1`$, because
$`\cos^2\theta + \sin^2\theta = 1`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-expi" title="LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1">cabs_expi</a> (<span title="θ : ℝ">θ</span> : ℝ) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ cabs (expi θ) = 1</i>
  rw [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-re-expi" title="LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ">re_expi</a>, <a href="#decl-re-expi" title="LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ">im_expi</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1">cos_sq_add_sin_sq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L194" title="Real.sqrt_one : √1 = 1">Real.sqrt_one</a>]
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (expi θ) ^ 2 + im (expi θ) ^ 2) = 1</i>
  <i>-- after rewriting with `re_expi`:</i>
  <i>--   ⊢ √(cos θ ^ 2 + im (expi θ) ^ 2) = 1</i>
  <i>-- after rewriting with `im_expi`:</i>
  <i>--   ⊢ √(cos θ ^ 2 + sin θ ^ 2) = 1</i>
  <i>-- after rewriting with `cos_sq_add_sin_sq`:</i>
  <i>--   ⊢ √1 = 1</i>
  <i>-- after rewriting with `Real.sqrt_one`:</i>
  <i>--   ⊢ 1 = 1</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_expi`](#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`im_expi`](#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`cos_sq_add_sin_sq`](../Prerequisites.md#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1")</sub>

Lang's examples (p. 9): $`e^{i\pi} = -1`$, $`e^{2\pi i} = 1`$, $`e^{i\pi/2} = i`$. Each
is a value of $`\cos`$ and $`\sin`$ that `Calculus` provides or derives.

<a id="decl-expi-pi"></a>

<pre>
<b>theorem</b> <a href="#decl-expi-pi" title="LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1">expi_pi</a> : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> : <span title="C : Type u_1">C</span>) = -1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ expi pi = -1</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-cos-pi" title="Calculus.cos_pi [Calculus] : cos pi = -1">cos_pi</a>, <a href="../Prerequisites.md#decl-cos-pi" title="Calculus.sin_pi [Calculus] : sin pi = 0">sin_pi</a>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos pi) + ↑(sin pi) * i = -1</i>
  <i>-- after rewriting with `cos_pi`:</i>
  <i>--   ⊢ ↑(-1) + ↑(sin pi) * i = -1</i>
  <i>-- after rewriting with `sin_pi`:</i>
  <i>--   ⊢ ↑(-1) + ↑0 * i = -1</i>
  push_cast
  <i>-- ⊢ -1 + 0 * i = -1</i>
  ring
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-expi-pi" title="LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1">expi_two_pi</a> : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ expi (2 * pi) = 1</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a>, <a href="../Prerequisites.md#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (2 * pi)) + ↑(sin (2 * pi)) * i = 1</i>
  <i>-- after rewriting with `cos_two_pi`:</i>
  <i>--   ⊢ ↑1 + ↑(sin (2 * pi)) * i = 1</i>
  <i>-- after rewriting with `sin_two_pi`:</i>
  <i>--   ⊢ ↑1 + ↑0 * i = 1</i>
  push_cast
  <i>-- ⊢ 1 + 0 * i = 1</i>
  ring
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-expi-pi" title="LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i">expi_pi_div_two</a> : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2) : <span title="C : Type u_1">C</span>) = <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ expi (pi / 2) = i</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0">cos_pi_div_two</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1">sin_pi_div_two</a>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (pi / 2)) + ↑(sin (pi / 2)) * i = i</i>
  <i>-- after rewriting with `cos_pi_div_two`:</i>
  <i>--   ⊢ ↑0 + ↑(sin (pi / 2)) * i = i</i>
  <i>-- after rewriting with `sin_pi_div_two`:</i>
  <i>--   ⊢ ↑0 + ↑1 * i = i</i>
  push_cast
  <i>-- ⊢ 0 + 1 * i = i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>`expi_pi` **About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`cos_pi`](../Prerequisites.md#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](../Prerequisites.md#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")</sub>

<sub>`expi_two_pi` **About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`cos_two_pi`](../Prerequisites.md#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](../Prerequisites.md#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<sub>`expi_pi_div_two` **About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`cos_pi_div_two`](../Prerequisites.md#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](../Prerequisites.md#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1")</sub>

<a id="decl-expi-add-two-pi"></a>

$`e^{i(\theta + 2\pi)} = e^{i\theta}`$: by the addition formulas, since
$`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$.

<pre>
<b>theorem</b> <a href="#decl-expi-add-two-pi" title="LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ">expi_add_two_pi</a> (<span title="θ : ℝ">θ</span> : ℝ) : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> + 2 * <a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) : <span title="C : Type u_1">C</span>) = <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ expi (θ + 2 * pi) = expi θ</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a>, <a href="../Prerequisites.md#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a>, <a href="../Prerequisites.md#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (θ + 2 * pi)) + ↑(sin (θ + 2 * pi)) * i = expi θ</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos (θ + 2 * pi)) + ↑(sin (θ + 2 * pi)) * i = ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `cos_add`:</i>
  <i>--   ⊢ ↑(cos θ * cos (2 * pi) - sin θ * sin (2 * pi)) + ↑(sin (θ + 2 * pi)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `sin_add`:</i>
  <i>--   ⊢ ↑(cos θ * cos (2 * pi) - sin θ * sin (2 * pi)) +</i>
  <i>--         ↑(sin θ * cos (2 * pi) + cos θ * sin (2 * pi)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `cos_two_pi`:</i>
  <i>--   ⊢ ↑(cos θ * 1 - sin θ * sin (2 * pi)) + ↑(sin θ * 1 + cos θ * sin (2 * pi)) * i =</i>
  <i>--       ↑(cos θ) + ↑(sin θ) * i</i>
  <i>-- after rewriting with `sin_two_pi`:</i>
  <i>--   ⊢ ↑(cos θ * 1 - sin θ * 0) + ↑(sin θ * 1 + cos θ * 0) * i = ↑(cos θ) + ↑(sin θ) * i</i>
  ring_nf
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`pi`](../Prerequisites.md#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`cos_add`](../Prerequisites.md#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](../Prerequisites.md#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_two_pi`](../Prerequisites.md#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](../Prerequisites.md#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="polar-form-p-9"></a>

## Polar form (p. 9)

"If $`(r, \theta)`$ are the polar coordinates of the point $`(x, y)`$ in the plane, then
$`x = r\cos\theta`$ and $`y = r\sin\theta`$. Hence $`x + iy = re^{i\theta}`$." Here
$`r = \sqrt{x^2 + y^2}`$ is $`\lvert z\rvert`$, and the existence of $`\theta`$ is the `polar`
fact of `Calculus`.

<a id="decl-polar-form"></a>

**Polar form.** Every complex number is $`re^{i\theta}`$, where $`r = \lvert z\rvert`$
and $`\theta`$ is some angle.

<pre>
<b>theorem</b> <a href="#decl-polar-form" title="LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ">polar_form</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ∃ <span title="θ : ℝ">θ</span> : ℝ, <span title="z : C">z</span> = (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ ∃ θ, z = ↑(cabs z) * expi θ</i>
  obtain ⟨<span title="x : ℝ">x</span>, <span title="y : ℝ">y</span>, <span title="h._@.3014912197._hygCtx._hyg.49 : z = ↑x + ↑y * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- x y : ℝ</i>
  <i>-- ⊢ ∃ θ, ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ</i>
  obtain ⟨<span title="θ : ℝ">θ</span>, <span title="hx : x = √(x ^ 2 + y ^ 2) * cos θ">hx</span>, <span title="hy : y = √(x ^ 2 + y ^ 2) * sin θ">hy</span>⟩ := <a href="../Prerequisites.md#decl-calculus" title="Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ">polar</a> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>
  <i>-- x y θ : ℝ</i>
  <i>-- hx : x = √(x ^ 2 + y ^ 2) * cos θ</i>
  <i>-- hy : y = √(x ^ 2 + y ^ 2) * sin θ</i>
  <i>-- ⊢ ∃ θ, ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="θ : ℝ">θ</span>, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ⊢ ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ</i>
  rw [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>]
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ ↑x + ↑y * i = ↑√(re (↑x + ↑y * i) ^ 2 + im (↑x + ↑y * i) ^ 2) * expi θ</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + im (↑x + ↑y * i) ^ 2) * expi θ</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + y ^ 2) * expi θ</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + y ^ 2) * (↑(cos θ) + ↑(sin θ) * i)</i>
  <b>calc</b> (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
      = ((√(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((√(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) * <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
        rw [← <span title="hx : x = √(x ^ 2 + y ^ 2) * cos θ">hx</span>, ← <span title="hy : y = √(x ^ 2 + y ^ 2) * sin θ">hy</span>]
        <i>-- after rewriting with `← hx`:</i>
        <i>--   ⊢ ↑x + ↑y * i = ↑x + ↑(√(x ^ 2 + y ^ 2) * sin θ) * i</i>
        <i>-- after rewriting with `← hy`:</i>
        <i>--   ⊢ ↑x + ↑y * i = ↑x + ↑y * i</i>
        <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
    _ = (√(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) : <span title="C : Type u_1">C</span>) * ((<a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) + (<a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b>
        push_cast
        <i>-- ⊢ ↑√(x ^ 2 + y ^ 2) * ↑(cos θ) + ↑√(x ^ 2 + y ^ 2) * ↑(sin θ) * i =</i>
        <i>--     ↑√(x ^ 2 + y ^ 2) * (↑(cos θ) + ↑(sin θ) * i)</i>
        ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Unfolds:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`polar`](../Prerequisites.md#decl-calculus "Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ")<br>**Used by:** [`polar_form_Ico`](S03_ComplexValuedFunctions.md#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ"), [`pow_eq_polar_iff`](S03_ComplexValuedFunctions.md#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)")</sub>

Lang calls such a $`\theta`$ "the angle, or argument of $`z`$", written $`\arg z`$. It is
not unique: $`\theta + 2\pi`$ works too (`expi_add_two_pi`), and for $`z = 0`$ every
$`\theta`$ works. So we do not define a function `arg` yet. Lang returns to this when he
studies the logarithm.

<sub>[↑ contents](#contents)</sub>

<a id="theorem-2-1-p-9"></a>

## Theorem 2.1 (p. 9)

<a id="decl-expi-add"></a>

**Theorem 2.1.** $`e^{i\theta}e^{i\varphi} = e^{i(\theta + \varphi)}`$.

*Proof (Lang).* By definition,
```math
e^{i(\theta+\varphi)} = \cos(\theta+\varphi) + i\sin(\theta+\varphi).
```
By the addition formulas this is
```math
\cos\theta\cos\varphi - \sin\theta\sin\varphi
  + i(\sin\theta\cos\varphi + \cos\theta\sin\varphi),
```
which is exactly what we get by multiplying out
$`(\cos\theta + i\sin\theta)(\cos\varphi + i\sin\varphi)`$.

<pre>
<b>theorem</b> <a href="#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a> (<span title="θ : ℝ">θ</span> <span title="φ : ℝ">φ</span> : ℝ) : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="φ : ℝ">φ</span> = <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ : ℝ">θ</span> + <span title="φ : ℝ">φ</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- θ φ : ℝ</i>
  <i>-- ⊢ expi θ * expi φ = expi (θ + φ)</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a>, <a href="../Prerequisites.md#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a>, <a href="S01_Definition.md#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L267" title="add_comm {G : Type u_1} [AddCommMagma G] (a b : G) : a + b = b + a">add_comm</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <span title="θ : ℝ">θ</span> * <a href="../Prerequisites.md#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <span title="φ : ℝ">φ</span>)]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ (↑(cos θ) + ↑(sin θ) * i) * expi φ = expi (θ + φ)</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) = expi (θ + φ)</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =</i>
  <i>--       ↑(cos (θ + φ)) + ↑(sin (θ + φ)) * i</i>
  <i>-- after rewriting with `cos_add`:</i>
  <i>--   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =</i>
  <i>--       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin (θ + φ)) * i</i>
  <i>-- after rewriting with `sin_add`:</i>
  <i>--   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =</i>
  <i>--       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin θ * cos φ + cos θ * sin φ) * i</i>
  <i>-- after rewriting with `mul_repr`:</i>
  <i>--   ⊢ ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i =</i>
  <i>--       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin θ * cos φ + cos θ * sin φ) * i</i>
  <i>-- after rewriting with `add_comm (sin θ * cos φ)`:</i>
  <i>--   ⊢ ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i =</i>
  <i>--       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`mul_repr`](S01_Definition.md#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i"), [`cos_add`](../Prerequisites.md#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](../Prerequisites.md#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y")<br>**Used by:** [`cexp_add`](#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`polar_mul`](#decl-polar-mul "LangComplex.polar_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r₁ r₂ θ₁ θ₂ : ℝ) : ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * expi (θ₁ + θ₂)"), [`expi_pow`](#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)"), [`expi_eq_expi_iff`](S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`nthRoot_eq_mul_zeta_pow`](S03_ComplexValuedFunctions.md#decl-nthroot-eq-mul-zeta-pow "LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k")</sub>

<a id="decl-expi-zero"></a>

$`e^{i \cdot 0} = 1`$.

<pre>
<b>theorem</b> <a href="#decl-expi-zero" title="LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1">expi_zero</a> : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> 0 : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ expi 0 = 1</i>
  rw [<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="../Prerequisites.md#decl-sin-zero" title="Calculus.cos_zero [Calculus] : cos 0 = 1">cos_zero</a>, <a href="../Prerequisites.md#decl-sin-zero" title="Calculus.sin_zero [Calculus] : sin 0 = 0">sin_zero</a>]
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos 0) + ↑(sin 0) * i = 1</i>
  <i>-- after rewriting with `cos_zero`:</i>
  <i>--   ⊢ ↑1 + ↑(sin 0) * i = 1</i>
  <i>-- after rewriting with `sin_zero`:</i>
  <i>--   ⊢ ↑1 + ↑0 * i = 1</i>
  push_cast
  <i>-- ⊢ 1 + 0 * i = 1</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`sin_zero`](../Prerequisites.md#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](../Prerequisites.md#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1")<br>**Used by:** [`expi_pow`](#decl-expi-pow "LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)"), [`expi_eq_expi_iff`](S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`zeta_pow_pow`](S03_ComplexValuedFunctions.md#decl-zeta-pow-pow "LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n ^ k) ^ n = 1")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-complex-exponential-p-10"></a>

## The complex exponential (p. 10)

"Theorem 2.1 justifies our notation, by showing that the exponential of complex numbers
satisfies the same formal rule as the exponential of real numbers." Lang now defines
$`e^\alpha`$ for every complex $`\alpha = a_1 + ia_2`$.

<a id="decl-cexp"></a>

$`e^{\alpha} = e^{a_1} e^{i a_2}`$, where $`\alpha = a_1 + i a_2`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : <span title="C : Type u_1">C</span> := (<a href="../Prerequisites.md#decl-calculus" title="Calculus.exp [self : Calculus] : ℝ → ℝ">exp</a> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span>) : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="α : C">α</span>)
</pre>

<sub>**Built from:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`exp`](../Prerequisites.md#decl-calculus "Calculus.exp [self : Calculus] : ℝ → ℝ")<br>**Unfolded by:** [`cexp_add`](#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`cexp_eq`](#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z") · **Results about it:** [`cexp_add`](#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`cexp_eq`](#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

Lang's example: $`e^{2 + 3i} = e^2 e^{3i}`$.

<pre>
<b>example</b> : <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> ((2 : <span title="C : Type u_1">C</span>) + 3 * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = (<a href="../Prerequisites.md#decl-calculus" title="Calculus.exp [self : Calculus] : ℝ → ℝ">exp</a> 2 : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> 3 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3</i>
  <b>have</b> <span title="h : re (↑2 + ↑3 * i) = 2">h</span> := <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a> (C := <span title="C : Type u_1">C</span>) 2 3
  <i>-- h : re (↑2 + ↑3 * i) = 2</i>
  <i>-- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3</i>
  <b>have</b> <span title="h' : im (↑2 + ↑3 * i) = 3">h'</span> := <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a> (C := <span title="C : Type u_1">C</span>) 2 3
  <i>-- h' : im (↑2 + ↑3 * i) = 3</i>
  <i>-- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3</i>
  push_cast <b>at</b> <span title="h : re (↑2 + ↑3 * i) = 2">h</span> <span title="h' : im (↑2 + ↑3 * i) = 3">h'</span>
  <i>-- h : re (2 + 3 * i) = 2</i>
  <i>-- h' : im (2 + 3 * i) = 3</i>
  <i>-- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3</i>
  rw [<a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a>, <span title="h : re (2 + 3 * i) = 2">h</span>, <span title="h' : im (2 + 3 * i) = 3">h'</span>]
  <i>-- after rewriting with `cexp`:</i>
  <i>--   ⊢ ↑(exp (re (2 + 3 * i))) * expi (im (2 + 3 * i)) = ↑(exp 2) * expi 3</i>
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ ↑(exp 2) * expi (im (2 + 3 * i)) = ↑(exp 2) * expi 3</i>
  <i>-- after rewriting with `h'`:</i>
  <i>--   ⊢ ↑(exp 2) * expi 3 = ↑(exp 2) * expi 3</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<a id="decl-cexp-add"></a>

**Theorem 2.2.** $`e^{\alpha + \beta} = e^{\alpha} e^{\beta}`$.

*Proof (Lang).* Let $`\alpha = a_1 + ia_2`$ and $`\beta = b_1 + ib_2`$. Then
$`e^{\alpha+\beta} = e^{a_1 + b_1} e^{i(a_2 + b_2)} = e^{a_1}e^{b_1}e^{ia_2}e^{ib_2}`$,
using $`e^{x+y} = e^x e^y`$ for real numbers and Theorem 2.1. Rearranged, this is
$`e^\alpha e^\beta`$.

<pre>
<b>theorem</b> <a href="#decl-cexp-add" title="LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β">cexp_add</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) = <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> <span title="α : C">α</span> * <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> <span title="β : C">β</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ cexp (α + β) = cexp α * cexp β</i>
  obtain ⟨<span title="a₁ : ℝ">a₁</span>, <span title="a₂ : ℝ">a₂</span>, <span title="h._@.1546525388._hygCtx._hyg.43 : α = ↑a₁ + ↑a₂ * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="α : C">α</span>
  <i>-- β : C</i>
  <i>-- a₁ a₂ : ℝ</i>
  <i>-- ⊢ cexp (↑a₁ + ↑a₂ * i + β) = cexp (↑a₁ + ↑a₂ * i) * cexp β</i>
  obtain ⟨<span title="b₁ : ℝ">b₁</span>, <span title="b₂ : ℝ">b₂</span>, <span title="h._@.1546525388._hygCtx._hyg.49 : β = ↑b₁ + ↑b₂ * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="β : C">β</span>
  <i>-- a₁ a₂ b₁ b₂ : ℝ</i>
  <i>-- ⊢ cexp (↑a₁ + ↑a₂ * i + (↑b₁ + ↑b₂ * i)) = cexp (↑a₁ + ↑a₂ * i) * cexp (↑b₁ + ↑b₂ * i)</i>
  rw [<a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a>, <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a>, <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a>, <a href="S01_Definition.md#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>,
    <a href="../Prerequisites.md#decl-calculus" title="Calculus.exp_add [self : Calculus] (x y : ℝ) : exp (x + y) = exp x * exp y">exp_add</a>, ← <a href="#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>]
  <i>-- ⊢ ↑(exp a₁ * exp b₁) * (expi a₂ * expi b₂) = ↑(exp a₁) * expi a₂ * (↑(exp b₁) * expi b₂)</i>
  push_cast
  <i>-- ⊢ ↑(exp a₁) * ↑(exp b₁) * (expi a₂ * expi b₂) =</i>
  <i>--     ↑(exp a₁) * expi a₂ * (↑(exp b₁) * expi b₂)</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cexp`](#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C") · **Unfolds:** [`cexp`](#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`add_repr`](S01_Definition.md#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i"), [`expi_add`](#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`exp_add`](../Prerequisites.md#decl-calculus "Calculus.exp_add [self : Calculus] (x y : ℝ) : exp (x + y) = exp x * exp y")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="multiplying-in-polar-form-p-11"></a>

## Multiplying in polar form (p. 11)

"To find the product $`z_1z_2`$, we multiply the absolute values and add the angles."

<a id="decl-polar-mul"></a>

$`r_1e^{i\theta_1} \cdot r_2e^{i\theta_2} = r_1r_2\,e^{i(\theta_1+\theta_2)}`$.

<pre>
<b>theorem</b> <a href="#decl-polar-mul" title="LangComplex.polar_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r₁ r₂ θ₁ θ₂ : ℝ) : ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * expi (θ₁ + θ₂)">polar_mul</a> (<span title="r₁ : ℝ">r₁</span> <span title="r₂ : ℝ">r₂</span> <span title="θ₁ : ℝ">θ₁</span> <span title="θ₂ : ℝ">θ₂</span> : ℝ) :
    ((<span title="r₁ : ℝ">r₁</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ₁ : ℝ">θ₁</span>) * ((<span title="r₂ : ℝ">r₂</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ₂ : ℝ">θ₂</span>) = ((<span title="r₁ : ℝ">r₁</span> * <span title="r₂ : ℝ">r₂</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="θ₁ : ℝ">θ₁</span> + <span title="θ₂ : ℝ">θ₂</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- r₁ r₂ θ₁ θ₂ : ℝ</i>
  <i>-- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * expi (θ₁ + θ₂)</i>
  rw [← <a href="#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>]
  <i>-- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * (expi θ₁ * expi θ₂)</i>
  push_cast
  <i>-- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑r₁ * ↑r₂ * (expi θ₁ * expi θ₂)</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`expi_add`](#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)")</sub>

Lang's two examples use powers, $`(e^{i\theta})^n = e^{in\theta}`$. This is
Theorem 2.1 applied $`n`$ times (de Moivre's formula). Lang uses it without comment.

<a id="decl-expi-pow"></a>

**De Moivre.** $`(e^{i\theta})^n = e^{in\theta}`$, by induction on $`n`$ using
Theorem 2.1.

<pre>
<b>theorem</b> <a href="#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a> (<span title="θ : ℝ">θ</span> : ℝ) (<span title="n : ℕ">n</span> : ℕ) : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : <span title="C : Type u_1">C</span>) ^ <span title="n : ℕ">n</span> = <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<span title="n : ℕ">n</span> * <span title="θ : ℝ">θ</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- θ : ℝ</i>
  <i>-- n : ℕ</i>
  <i>-- ⊢ expi θ ^ n = expi (↑n * θ)</i>
  induction <span title="n : ℕ">n</span> <b>with</b>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt;
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407" title="pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1">pow_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Cast/Defs.lean#L80" title="Nat.cast_zero {R : Type u_1} [AddMonoidWithOne R] : ↑0 = 0">Nat.cast_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L40" title="MulZeroClass.zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0">zero_mul</a>, <a href="#decl-expi-zero" title="LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1">expi_zero</a>]
    <i>-- after rewriting with `pow_zero`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ 1 = expi (↑0 * θ)</i>
    <i>-- after rewriting with `Nat.cast_zero`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ 1 = expi (0 * θ)</i>
    <i>-- after rewriting with `zero_mul`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ 1 = expi 0</i>
    <i>-- after rewriting with `expi_zero`:</i>
    <i>--   case zero</i>
    <i>--   ⊢ 1 = 1</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="n : ℕ">n</span> <span title="ih : expi θ ^ n = expi (↑n * θ)">ih</span> =&gt;
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L411" title="pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a">pow_succ</a>, <span title="ih : expi θ ^ n = expi (↑n * θ)">ih</span>, <a href="#decl-expi-add" title="LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)">expi_add</a>]
    <i>-- after rewriting with `pow_succ`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ expi θ ^ n * expi θ = expi (↑(n + 1) * θ)</i>
    <i>-- after rewriting with `ih`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ expi (↑n * θ) * expi θ = expi (↑(n + 1) * θ)</i>
    <i>-- after rewriting with `expi_add`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ expi (↑n * θ + θ) = expi (↑(n + 1) * θ)</i>
    congr 1
    <i>-- case succ</i>
    <i>-- ⊢ ↑n * θ + θ = ↑(n + 1) * θ</i>
    push_cast
    <i>-- case succ</i>
    <i>-- ⊢ ↑n * θ + θ = (↑n + 1) * θ</i>
    ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`expi_add`](#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_zero`](#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1")<br>**Used by:** [`polar_pow`](S03_ComplexValuedFunctions.md#decl-polar-pow "LangComplex.polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : (↑r * expi θ) ^ n = ↑(r ^ n) * expi (↑n * θ)"), [`zeta_pow`](S03_ComplexValuedFunctions.md#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)"), [`zeta_pow_pow`](S03_ComplexValuedFunctions.md#decl-zeta-pow-pow "LangComplex.zeta_pow_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (k : ℕ) : (zeta n ^ k) ^ n = 1")</sub>

**Example 1.** A complex number whose square is $`4e^{i\pi/2}`$: $`z = 2e^{i\pi/4}`$.

<pre>
<b>example</b> : ((2 : <span title="C : Type u_1">C</span>) * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 4)) ^ 2 = 4 * <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ (2 * expi (pi / 4)) ^ 2 = 4 * expi (pi / 2)</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L228" title="mul_pow {M : Type u_4} [CommMonoid M] (a b : M) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n">mul_pow</a>, <a href="#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a>]
  <i>-- after rewriting with `mul_pow`:</i>
  <i>--   ⊢ 2 ^ 2 * expi (pi / 4) ^ 2 = 4 * expi (pi / 2)</i>
  <i>-- after rewriting with `expi_pow`:</i>
  <i>--   ⊢ 2 ^ 2 * expi (↑2 * (pi / 4)) = 4 * expi (pi / 2)</i>
  norm_num
  <i>-- ⊢ 4 * expi (2 * (pi / 4)) = 4 * expi (pi / 2)</i>
  ring_nf
  <i>-- ✓ goal closed</i>
</pre>

**Example 2.** For a positive integer $`n`$, $`w = e^{i\pi/2n}`$ satisfies
$`w^n = e^{i\pi/2}`$.

<pre>
<b>example</b> (<span title="n : ℕ">n</span> : ℕ) (<span title="hn : 0 &lt; n">hn</span> : 0 &lt; <span title="n : ℕ">n</span>) : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / (2 * <span title="n : ℕ">n</span>)) : <span title="C : Type u_1">C</span>) ^ <span title="n : ℕ">n</span> = <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> (<a href="../Prerequisites.md#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- hn : 0 &lt; n</i>
  <i>-- ⊢ expi (pi / (2 * ↑n)) ^ n = expi (pi / 2)</i>
  rw [<a href="#decl-expi-pow" title="LangComplex.expi_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (n : ℕ) : expi θ ^ n = expi (↑n * θ)">expi_pow</a>]
  <i>-- ⊢ expi (↑n * (pi / (2 * ↑n))) = expi (pi / 2)</i>
  congr 1
  <i>-- ⊢ ↑n * (pi / (2 * ↑n)) = pi / 2</i>
  field_simp
  <i>-- ✓ goal closed</i>
</pre>

**Warning (p. 11).** Lang does not define the logarithm yet. Since
$`e^{2\pi i k} = 1`$ for every integer $`k`$, "$`z = \log w`$" can only be defined up to adding
an integer multiple of $`2\pi i`$. He returns to it in Chapter II §3, Chapter II §5 and
Chapter III §6.

<pre>
<b>end</b> LangComplex
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="mathlib-s-view"></a>

## Mathlib's view

In Mathlib's `ℂ`, with Mathlib's calculus, Lang's $`e^{i\theta}`$ and $`e^\alpha`$ are
Mathlib's `Complex.exp`. Mathlib defines the exponential for all complex numbers at once,
by its power series, and *proves* $`e^{x+iy} = e^x(\cos y + i \sin y)`$. Lang's definition
is that formula.

<a id="decl-expi-eq"></a>

<pre>
<b>namespace</b> LangComplex

<b>theorem</b> <a href="#decl-expi-eq" title="LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)">expi_eq</a> (<span title="θ : ℝ">θ</span> : ℝ) : (<a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a> <span title="θ : ℝ">θ</span> : ℂ) = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L83" title="Complex.ofReal (r : ℝ) : ℂ">Complex.ofReal</a> <span title="θ : ℝ">θ</span> * <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L240" title="Complex.I : ℂ">Complex.I</a>) := <b>by</b>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ expi θ = Complex.exp (↑θ * Complex.I)</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L513" title="Complex.exp_mul_I (x : ℂ) : Complex.exp (x * Complex.I) = Complex.cos x + Complex.sin x * Complex.I">Complex.exp_mul_I</a>, <a href="#decl-expi" title="LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C">expi</a>, <a href="S01_Definition.md#decl-i-eq" title="LangComplex.i_eq : i = Complex.I">i_eq</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L401" title="Complex.ofReal_cos (x : ℝ) : ↑(Real.cos x) = Complex.cos ↑x">Complex.ofReal_cos</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L384" title="Complex.ofReal_sin (x : ℝ) : ↑(Real.sin x) = Complex.sin ↑x">Complex.ofReal_sin</a>]
  <i>-- after rewriting with `Complex.exp_mul_I`:</i>
  <i>--   ⊢ expi θ = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I</i>
  <i>-- after rewriting with `expi`:</i>
  <i>--   ⊢ ↑(cos θ) + ↑(sin θ) * i = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I</i>
  <i>-- after rewriting with `i_eq`:</i>
  <i>--   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I</i>
  <i>-- after rewriting with `← Complex.ofReal_cos`:</i>
  <i>--   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = ↑(Real.cos θ) + Complex.sin ↑θ * Complex.I</i>
  <i>-- after rewriting with `← Complex.ofReal_sin`:</i>
  <i>--   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I</i>
  rfl
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-expi-eq" title="LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z">cexp_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a> <span title="z : ℂ">z</span> = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> <span title="z : ℂ">z</span> := <b>by</b>
  <i>-- z : ℂ</i>
  <i>-- ⊢ cexp z = Complex.exp z</i>
  rw [<a href="#decl-cexp" title="LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C">cexp</a>, <a href="#decl-expi-eq" title="LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)">expi_eq</a>, <a href="S01_Definition.md#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a>, <a href="S01_Definition.md#decl-coe-eq" title="LangComplex.re_eq (z : ℂ) : re z = z.re">re_eq</a>, <a href="S01_Definition.md#decl-coe-eq" title="LangComplex.im_eq (z : ℂ) : im z = z.im">im_eq</a>]
  <i>-- after rewriting with `cexp`:</i>
  <i>--   ⊢ ↑(exp (re z)) * expi (im z) = Complex.exp z</i>
  <i>-- after rewriting with `expi_eq`:</i>
  <i>--   ⊢ ↑(exp (re z)) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z</i>
  <i>-- after rewriting with `coe_eq`:</i>
  <i>--   ⊢ ↑(exp (re z)) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z</i>
  <i>-- after rewriting with `re_eq`:</i>
  <i>--   ⊢ ↑(exp z.re) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z</i>
  <i>-- after rewriting with `im_eq`:</i>
  <i>--   ⊢ ↑(exp z.re) * Complex.exp (↑z.im * Complex.I) = Complex.exp z</i>
  change <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L83" title="Complex.ofReal (r : ℝ) : ℂ">Complex.ofReal</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L82" title="Real.exp (x : ℝ) : ℝ">Real.exp</a> <span title="z : ℂ">z</span>.re) * _ = _
  <i>-- ⊢ ↑(Real.exp z.re) * Complex.exp (↑z.im * Complex.I) = Complex.exp z</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L187" title="Complex.ofReal_exp (x : ℝ) : ↑(Real.exp x) = Complex.exp ↑x">Complex.ofReal_exp</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L110" title="Complex.exp_add (x y : ℂ) : Complex.exp (x + y) = Complex.exp x * Complex.exp y">Complex.exp_add</a>]
  <i>-- after rewriting with `Complex.ofReal_exp`:</i>
  <i>--   ⊢ Complex.exp ↑z.re * Complex.exp (↑z.im * Complex.I) = Complex.exp z</i>
  <i>-- after rewriting with `← Complex.exp_add`:</i>
  <i>--   ⊢ Complex.exp (↑z.re + ↑z.im * Complex.I) = Complex.exp z</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L415" title="congrArg {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂">congrArg</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L264" title="Complex.re_add_im (z : ℂ) : ↑z.re + ↑z.im * Complex.I = z">Complex.re_add_im</a> <span title="z : ℂ">z</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>`expi_eq` **About:** [`mathlibModel`](S01_Definition.md#decl-mathlibmodel), [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`mathlibCalculus`](../Prerequisites.md#decl-mathlibcalculus) · **Unfolds:** [`expi`](#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C") · **Uses:** [`i_eq`](S01_Definition.md#decl-i-eq "LangComplex.i_eq : i = Complex.I")<br>**Used by:** [`cexp_eq`](#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>`cexp_eq` **About:** [`mathlibModel`](S01_Definition.md#decl-mathlibmodel), [`cexp`](#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C"), [`mathlibCalculus`](../Prerequisites.md#decl-mathlibcalculus) · **Unfolds:** [`cexp`](#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C"), [`exp`](../Prerequisites.md#decl-calculus "Calculus.exp [self : Calculus] : ℝ → ℝ"), [`mathlibCalculus`](../Prerequisites.md#decl-mathlibcalculus) · **Uses:** [`coe_eq`](S01_Definition.md#decl-coe-eq "LangComplex.coe_eq (a : ℝ) : ↑a = ↑a"), [`re_eq`](S01_Definition.md#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](S01_Definition.md#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im"), [`expi_eq`](#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)")</sub>

So Theorem 2.2, proved from Lang's axioms and the calculus interface, gives Mathlib's
`Complex.exp_add`.

<pre>
<b>example</b> (<span title="z : ℂ">z</span> <span title="w : ℂ">w</span> : ℂ) : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> (<span title="z : ℂ">z</span> + <span title="w : ℂ">w</span>) = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> <span title="z : ℂ">z</span> * <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62" title="Complex.exp (z : ℂ) : ℂ">Complex.exp</a> <span title="w : ℂ">w</span> := <b>by</b>
  <i>-- z w : ℂ</i>
  <i>-- ⊢ Complex.exp (z + w) = Complex.exp z * Complex.exp w</i>
  simpa only [<a href="#decl-expi-eq" title="LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z">cexp_eq</a>] using <a href="#decl-cexp-add" title="LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β">cexp_add</a> <span title="z : ℂ">z</span> <span title="w : ℂ">w</span>
  <i>-- ✓ goal closed</i>

<b>end</b> LangComplex

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S02_PolarForm.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S02_PolarForm.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
