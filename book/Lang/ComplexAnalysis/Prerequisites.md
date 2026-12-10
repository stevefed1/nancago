<!-- Generated from Nancago/Lang/ComplexAnalysis/Prerequisites.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# What Lang assumes from calculus and real analysis

*Complex Analysis* is written for readers who know calculus. From I §2 onwards Lang uses
the real functions $`\cos`$, $`\sin`$ and $`e^x`$, the number $`\pi`$, and polar coordinates
without comment. We treat that knowledge like an external library. This file is its
**interface**: a list of exactly the facts the book uses, each one a field of the class
`Calculus`.

* The book's chapters prove their results for *any* implementation of this interface, so
  the facts listed here are the only things they can use about $`\cos`$, $`\sin`$, $`\exp`$ and
  $`\pi`$. Each one shows up in the **Uses** links of the results that depend on it.
* Today the implementation is Mathlib's (`mathlibCalculus`, at the end of this file).
  Later we may formalize a calculus book ourselves and supply a second implementation. The
  chapters will not need to change.

We keep the list short: when a fact follows from the others, we derive it rather than
assume it. The list grows as we read further into the book.

| Lang | here | what it is |
|---|---|---|
| $`\cos\theta`$, $`\sin\theta`$ | `cos θ`, `sin θ` | the real functions |
| $`e^x`$ ($`x`$ real) | `exp x` | the real exponential |
| $`\pi`$ | `pi` | half the period of $`\cos`$ and $`\sin`$ |

Interfaces must be pinned down carefully. For instance, $`\pi > 0`$ does not follow from
the other facts: replacing $`\sin`$ by $`-\sin`$ and $`\pi`$ by $`-\pi`$ satisfies all of them.
So `pi_pos` is listed separately.

The second half of the file lists what Lang assumes about the **real numbers** themselves:
three forms of their completeness (from I §4) and the mean value theorem (from I §6).

<a id="contents"></a>

## Contents

  - [`Calculus`](#decl-calculus): **The calculus Lang assumes**, as an interface.
- [Consequences](#consequences)
  - [`sin_zero`](#decl-sin-zero): $`\sin 0 = 0`$ and $`\cos 0 = 1`$.
  - [`cos_pi`](#decl-cos-pi): $`\cos\pi = -1`$ and $`\sin\pi = 0`$: two quarter turns.
  - [`cos_two_pi`](#decl-cos-two-pi): $`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$: two half turns.
  - [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi): $`\cos 2\pi k = 1`$ and $`\sin 2\pi k = 0`$ for every integer $`k`$: by induction, adding or removing one full turn at a time.
  - [`exists_int_angle_mem_Ico`](#decl-exists-int-angle-mem-ico): Every angle can be moved into $`[0, 2\pi)`$ by adding a whole number of turns: take $`k = -\lfloor \theta / 2\pi \rfloor`$.
- [Today's implementation: Mathlib](#today-s-implementation-mathlib)
  - [`mathlibCalculus`](#decl-mathlibcalculus): Mathlib's real analysis implements the interface.
- [The real numbers: completeness](#the-real-numbers-completeness)
  - [`SeqTendsto`](#decl-seqtendsto): $`x_n \to a`$: given $`\varepsilon > 0`$ there is $`N`$ with $`\lvert x_n - a\rvert < \varepsilon`$ for all $`n \ge N`$.
  - [`IsCauchy`](#decl-iscauchy): $`(x_n)`$ is a Cauchy sequence: given $`\varepsilon > 0`$ there is $`N`$ with $`\lvert x_m - x_n\rvert < \varepsilon`$ for all $`m, n \ge N`$.
  - [`cauchy_tendsto`](#decl-cauchy-tendsto): **Completeness 1.** Real Cauchy sequences converge.
  - [`bolzano_weierstrass`](#decl-bolzano-weierstrass): **Completeness 2 (Bolzano–Weierstrass).** A bounded sequence of reals has a convergent subsequence $`x_{\varphi(0)}, x_{\varphi(1)}, \dots`$, where $`\varphi(0) < \varphi(1) < \cdots`$.
  - [`exists_lub`](#decl-exists-lub): **Completeness 3 (least upper bounds).** A nonempty set of reals that is bounded above has a least upper bound $`b`$: an upper bound such that elements of the set come within any $`\varepsilon`$ of it.
- [The real numbers: the mean value theorem](#the-real-numbers-the-mean-value-theorem)
  - [`HasDerivR`](#decl-hasderivr): $`g'(x) = d`$ for a real function $`g`$: given $`\varepsilon > 0`$ there is $`\delta > 0`$ with $`\left\lvert \frac{g(x+h) - g(x)}{h} - d\right\rvert < \varepsilon`$ whenever $`0 < \lvert h\rvert < \delta`$.
  - [`hasDerivR_iff`](#decl-hasderivr-iff): Our real derivative is Mathlib's `HasDerivAt`.
  - [`mean_value`](#decl-mean-value): **The mean value theorem.** If $`g`$ has derivative $`g'(t)`$ at every $`t`$ between $`a`$ and $`b`$, then $`g(b) - g(a) = g'(c)(b - a)`$ for some $`c`$ between $`a`$ and $`b`$.

<pre>
<b>module</b>

<b>public</b> <b>import</b> Mathlib
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<i>-- `Calculus` has no parameters, so results assume `[Calculus]` with no free variables.</i>
<i>-- That is the point (they hold for every implementation), so silence the linter that</i>
<i>-- suggests choosing one global instance instead.</i>
set_option linter.concreteInstances false

<b>namespace</b> Nancago.Lang.ComplexAnalysis
</pre>

<a id="decl-calculus"></a>

**The calculus Lang assumes**, as an interface. Each field is a fact from a first
course in calculus.

<pre>
<b>class</b> Calculus <b>where</b>
  <span title="cos : ℝ → ℝ">cos</span> : ℝ → ℝ
  <span title="sin : ℝ → ℝ">sin</span> : ℝ → ℝ
  <span title="exp : ℝ → ℝ">exp</span> : ℝ → ℝ
  <span title="pi : ℝ">pi</span> : ℝ
  <i>-- the addition formulas</i>
  <span title="cos_add : ∀ (x y : ℝ), cos (x + y) = cos x * cos y - sin x * sin y">cos_add</span> : ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>, <span title="cos : ℝ → ℝ">cos</span> (<span title="x : ℝ">x</span> + <span title="y : ℝ">y</span>) = <span title="cos : ℝ → ℝ">cos</span> <span title="x : ℝ">x</span> * <span title="cos : ℝ → ℝ">cos</span> <span title="y : ℝ">y</span> - <span title="sin : ℝ → ℝ">sin</span> <span title="x : ℝ">x</span> * <span title="sin : ℝ → ℝ">sin</span> <span title="y : ℝ">y</span>
  <span title="sin_add : ∀ (x y : ℝ), sin (x + y) = sin x * cos y + cos x * sin y">sin_add</span> : ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>, <span title="sin : ℝ → ℝ">sin</span> (<span title="x : ℝ">x</span> + <span title="y : ℝ">y</span>) = <span title="sin : ℝ → ℝ">sin</span> <span title="x : ℝ">x</span> * <span title="cos : ℝ → ℝ">cos</span> <span title="y : ℝ">y</span> + <span title="cos : ℝ → ℝ">cos</span> <span title="x : ℝ">x</span> * <span title="sin : ℝ → ℝ">sin</span> <span title="y : ℝ">y</span>
  <i>-- the point (cos θ, sin θ) lies on the unit circle</i>
  <span title="cos_sq_add_sin_sq : ∀ (x : ℝ), cos x ^ 2 + sin x ^ 2 = 1">cos_sq_add_sin_sq</span> : ∀ <span title="x : ℝ">x</span>, <span title="cos : ℝ → ℝ">cos</span> <span title="x : ℝ">x</span> ^ 2 + <span title="sin : ℝ → ℝ">sin</span> <span title="x : ℝ">x</span> ^ 2 = 1
  <i>-- a quarter turn: cos (π/2) = 0, sin (π/2) = 1</i>
  <span title="cos_pi_div_two : cos (pi / 2) = 0">cos_pi_div_two</span> : <span title="cos : ℝ → ℝ">cos</span> (<span title="pi : ℝ">pi</span> / 2) = 0
  <span title="sin_pi_div_two : sin (pi / 2) = 1">sin_pi_div_two</span> : <span title="sin : ℝ → ℝ">sin</span> (<span title="pi : ℝ">pi</span> / 2) = 1
  <i>-- π is positive (§3; the axioms above also hold for cos, -sin and -π)</i>
  <span title="pi_pos : 0 &lt; pi">pi_pos</span> : 0 &lt; <span title="pi : ℝ">pi</span>
  <i>-- cos x = 1 only at the multiples of 2π (§3: the n-th roots of a number)</i>
  <span title="cos_eq_one : ∀ (x : ℝ), cos x = 1 → ∃ k, x = 2 * pi * ↑k">cos_eq_one</span> : ∀ <span title="x : ℝ">x</span>, <span title="cos : ℝ → ℝ">cos</span> <span title="x : ℝ">x</span> = 1 → ∃ <span title="k : ℤ">k</span> : ℤ, <span title="x : ℝ">x</span> = 2 * <span title="pi : ℝ">pi</span> * <span title="k : ℤ">k</span>
  <i>-- e^(x + y) = e^x e^y</i>
  <span title="exp_add : ∀ (x y : ℝ), exp (x + y) = exp x * exp y">exp_add</span> : ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>, <span title="exp : ℝ → ℝ">exp</span> (<span title="x : ℝ">x</span> + <span title="y : ℝ">y</span>) = <span title="exp : ℝ → ℝ">exp</span> <span title="x : ℝ">x</span> * <span title="exp : ℝ → ℝ">exp</span> <span title="y : ℝ">y</span>
  <i>-- polar coordinates: every point (x, y) is (r cos θ, r sin θ) for some angle θ,</i>
  <i>-- where r = √(x² + y²)</i>
  <span title="polar : ∀ (x y : ℝ), ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ">polar</span> : ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ, ∃ <span title="θ : ℝ">θ</span>, <span title="x : ℝ">x</span> = √(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) * <span title="cos : ℝ → ℝ">cos</span> <span title="θ : ℝ">θ</span> ∧ <span title="y : ℝ">y</span> = √(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) * <span title="sin : ℝ → ℝ">sin</span> <span title="θ : ℝ">θ</span>

<b>namespace</b> Calculus

<b>variable</b> [<a href="#decl-calculus" title="Calculus : Type">Calculus</a>]
</pre>

<sub>`Calculus` **Used to build:** [`mathlibCalculus`](#decl-mathlibcalculus)</sub>

<sub>`cos` **Used to build:** [`expi`](Ch01/S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C")</sub>

<details><summary><sub><code>cos</code> <b>Results about it</b> (12)</sub></summary>

<sub>[`re_expi`](Ch01/S02_PolarForm.md#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`re_polar_pow`](Ch01/S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`cos_eq_one`](#decl-calculus "Calculus.cos_eq_one [self : Calculus] (x : ℝ) : cos x = 1 → ∃ k, x = 2 * pi * ↑k"), [`polar`](#decl-calculus "Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

</details>

<sub>`sin` **Used to build:** [`expi`](Ch01/S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`exampleFn`](Ch01/S03_ComplexValuedFunctions.md#decl-examplefn "LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C")</sub>

<details><summary><sub><code>sin</code> <b>Results about it</b> (11)</sub></summary>

<sub>[`im_expi`](Ch01/S02_PolarForm.md#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`im_polar_pow`](Ch01/S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1"), [`polar`](#decl-calculus "Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

</details>

<sub>`exp` **Used to build:** [`cexp`](Ch01/S02_PolarForm.md#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C") · **Unfolded by:** [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z") · **Results about it:** [`exp_add`](#decl-calculus "Calculus.exp_add [self : Calculus] (x y : ℝ) : exp (x + y) = exp x * exp y")</sub>

<sub>`pi` **Used to build:** [`sector`](Ch01/S03_ComplexValuedFunctions.md#decl-sector "LangComplex.sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : Set C"), [`zeta`](Ch01/S03_ComplexValuedFunctions.md#decl-zeta "LangComplex.zeta {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n : ℕ) : C")</sub>

<details><summary><sub><code>pi</code> <b>Results about it</b> (21)</sub></summary>

<sub>[`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`expi_add_int_mul_two_pi`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`polar_form_Ico`](Ch01/S03_ComplexValuedFunctions.md#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ"), [`expi_eq_expi_iff`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`pow_eq_polar_iff`](Ch01/S03_ComplexValuedFunctions.md#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)"), [`nthRoot_injective`](Ch01/S03_ComplexValuedFunctions.md#decl-nthroot-injective "LangComplex.nthRoot_injective {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (θ : ℝ) {j k : ℕ} (hj : j < n) (hk : k < n) (h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)) : j = k"), [`zeta_pow`](Ch01/S03_ComplexValuedFunctions.md#decl-zeta-pow "LangComplex.zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) : zeta n ^ k = expi (2 * pi * ↑k / ↑n)"), [`nthRoot_eq_mul_zeta_pow`](Ch01/S03_ComplexValuedFunctions.md#decl-nthroot-eq-mul-zeta-pow "LangComplex.nthRoot_eq_mul_zeta_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (n k : ℕ) (θ : ℝ) : expi (θ / ↑n + 2 * pi * ↑k / ↑n) = expi (θ / ↑n) * zeta n ^ k"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1"), [`pi_pos`](#decl-calculus "Calculus.pi_pos [self : Calculus] : 0 < pi"), [`cos_eq_one`](#decl-calculus "Calculus.cos_eq_one [self : Calculus] (x : ℝ) : cos x = 1 → ∃ k, x = 2 * pi * ↑k"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0"), [`exists_int_angle_mem_Ico`](#decl-exists-int-angle-mem-ico "Calculus.exists_int_angle_mem_Ico [Calculus] (θ : ℝ) : ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k < 2 * pi")</sub>

</details>

<sub>`cos_add` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")</sub>

<details><summary><sub><code>cos_add</code> <b>Used by</b> (8)</sub></summary>

<sub>[`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_add_int_mul_two_pi`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

</details>

<sub>`sin_add` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")</sub>

<details><summary><sub><code>sin_add</code> <b>Used by</b> (7)</sub></summary>

<sub>[`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`expi_add_int_mul_two_pi`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

</details>

<sub>`cos_sq_add_sin_sq` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`cabs_expi`](Ch01/S02_PolarForm.md#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`cabs_polar`](Ch01/S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1")</sub>

<sub>`cos_pi_div_two` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")</sub>

<sub>`sin_pi_div_two` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")</sub>

<sub>`pi_pos` **About:** [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`nthRoot_injective`](Ch01/S03_ComplexValuedFunctions.md#decl-nthroot-injective "LangComplex.nthRoot_injective {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) (θ : ℝ) {j k : ℕ} (hj : j < n) (hk : k < n) (h : expi (θ / ↑n + 2 * pi * ↑j / ↑n) = expi (θ / ↑n + 2 * pi * ↑k / ↑n)) : j = k"), [`exists_int_angle_mem_Ico`](#decl-exists-int-angle-mem-ico "Calculus.exists_int_angle_mem_Ico [Calculus] (θ : ℝ) : ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k < 2 * pi")</sub>

<sub>`cos_eq_one` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`expi_eq_expi_iff`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k")</sub>

<sub>`exp_add` **About:** [`exp`](#decl-calculus "Calculus.exp [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`cexp_add`](Ch01/S02_PolarForm.md#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β")</sub>

<sub>`polar` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`polar_form`](Ch01/S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="consequences"></a>

## Consequences

Facts that follow from the interface, so need not be assumed.

<a id="decl-sin-zero"></a>

$`\sin 0 = 0`$ and $`\cos 0 = 1`$. From $`\theta = 0 + 0`$ the addition formulas give
$`s = 2sc`$ and $`c = c^2 - s^2`$, where $`c = \cos 0`$, $`s = \sin 0`$, and $`c^2 + s^2 = 1`$.
If $`s \ne 0`$ then $`c = 1/2`$, and then $`c = c^2 - s^2 = 2c^2 - 1 = -1/2`$, which is absurd.
So $`s = 0`$, hence $`c^2 = 1`$ and $`c = c^2 - s^2 = 1`$.

<pre>
<b>theorem</b> <a href="#decl-sin-zero" title="Calculus.sin_zero [Calculus] : sin 0 = 0">sin_zero</a> : <a href="#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> 0 = 0 := <b>by</b>
  <i>-- ⊢ sin 0 = 0</i>
  <b>have</b> <span title="hs : sin (0 + 0) = sin 0 * cos 0 + cos 0 * sin 0">hs</span> := <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a> 0 0
  <i>-- hs : sin (0 + 0) = sin 0 * cos 0 + cos 0 * sin 0</i>
  <i>-- ⊢ sin 0 = 0</i>
  <b>have</b> <span title="hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0">hc</span> := <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a> 0 0
  <i>-- hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0</i>
  <i>-- ⊢ sin 0 = 0</i>
  <b>have</b> <span title="h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1">h1</span> := <a href="#decl-calculus" title="Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1">cos_sq_add_sin_sq</a> 0
  <i>-- h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1</i>
  <i>-- ⊢ sin 0 = 0</i>
  simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="hs : sin (0 + 0) = sin 0 * cos 0 + cos 0 * sin 0">hs</span> <span title="hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0">hc</span>
  <i>-- hs : sin 0 = sin 0 * cos 0 + cos 0 * sin 0</i>
  <i>-- hc : cos 0 = cos 0 * cos 0 - sin 0 * sin 0</i>
  <i>-- ⊢ sin 0 = 0</i>
  by_contra <span title="h : ¬sin 0 = 0">h</span>
  <i>-- h : ¬sin 0 = 0</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="half : cos 0 = 1 / 2">half</span> : <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> 0 = 1 / 2 := <b>by</b>
    <b>have</b> <span title="this : sin 0 * (2 * cos 0 - 1) = 0"></span>: <a href="#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> 0 * (2 * <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> 0 - 1) = 0 := <b>by</b> linear_combination -<span title="hs : sin 0 = sin 0 * cos 0 + cos 0 * sin 0">hs</span>
    <i>-- this : sin 0 * (2 * cos 0 - 1) = 0</i>
    <i>-- ⊢ cos 0 = 1 / 2</i>
    <b>have</b> <span title="this : 2 * cos 0 - 1 = 0"></span>:= (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="this : sin 0 * (2 * cos 0 - 1) = 0">this</span>).resolve_left <span title="h : ¬sin 0 = 0">h</span>
    <i>-- this✝ : sin 0 * (2 * cos 0 - 1) = 0</i>
    <i>-- this : 2 * cos 0 - 1 = 0</i>
    <i>-- ⊢ cos 0 = 1 / 2</i>
    linarith only [<span title="this : 2 * cos 0 - 1 = 0">this</span>]
  <i>-- half : cos 0 = 1 / 2</i>
  <i>-- ⊢ False</i>
  nlinarith [<span title="hc : cos 0 = cos 0 * cos 0 - sin 0 * sin 0">hc</span>, <span title="h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1">h1</span>, <span title="half : cos 0 = 1 / 2">half</span>]
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-sin-zero" title="Calculus.cos_zero [Calculus] : cos 0 = 1">cos_zero</a> : <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> 0 = 1 := <b>by</b>
  <i>-- ⊢ cos 0 = 1</i>
  <b>have</b> <span title="hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0">hc</span> := <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a> 0 0
  <i>-- hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0</i>
  <i>-- ⊢ cos 0 = 1</i>
  <b>have</b> <span title="h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1">h1</span> := <a href="#decl-calculus" title="Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1">cos_sq_add_sin_sq</a> 0
  <i>-- h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1</i>
  <i>-- ⊢ cos 0 = 1</i>
  simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="#decl-sin-zero" title="Calculus.sin_zero [Calculus] : sin 0 = 0">sin_zero</a>] <b>at</b> <span title="hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0">hc</span> <span title="h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1">h1</span>
  <i>-- hc : cos 0 = cos 0 * cos 0 - 0 * 0</i>
  <i>-- h1 : cos 0 ^ 2 + 0 ^ 2 = 1</i>
  <i>-- ⊢ cos 0 = 1</i>
  linear_combination <span title="hc : cos 0 = cos 0 * cos 0 - 0 * 0">hc</span> + <span title="h1 : cos 0 ^ 2 + 0 ^ 2 = 1">h1</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>`sin_zero` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1")<br>**Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

<sub>`cos_zero` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0")<br>**Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

<a id="decl-cos-pi"></a>

$`\cos\pi = -1`$ and $`\sin\pi = 0`$: two quarter turns.

<pre>
<b>theorem</b> <a href="#decl-cos-pi" title="Calculus.cos_pi [Calculus] : cos pi = -1">cos_pi</a> : <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> = -1 := <b>by</b>
  <i>-- ⊢ cos pi = -1</i>
  <b>have</b> <span title="h : cos (pi / 2 + pi / 2) = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)">h</span> := <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a> (<a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2) (<a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2)
  <i>-- h : cos (pi / 2 + pi / 2) = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)</i>
  <i>-- ⊢ cos pi = -1</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L79" title="add_halves {K : Type u_1} [DivisionSemiring K] [NeZero 2] (a : K) : a / 2 + a / 2 = a">add_halves</a>, <a href="#decl-calculus" title="Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0">cos_pi_div_two</a>, <a href="#decl-calculus" title="Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1">sin_pi_div_two</a>] <b>at</b> <span title="h : cos (pi / 2 + pi / 2) = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)">h</span>
  <i>-- after rewriting with `add_halves`:</i>
  <i>--   h : cos pi = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)</i>
  <i>--   ⊢ cos pi = -1</i>
  <i>-- after rewriting with `cos_pi_div_two`:</i>
  <i>--   h : cos pi = 0 * 0 - sin (pi / 2) * sin (pi / 2)</i>
  <i>--   ⊢ cos pi = -1</i>
  <i>-- after rewriting with `sin_pi_div_two`:</i>
  <i>--   h : cos pi = 0 * 0 - 1 * 1</i>
  <i>--   ⊢ cos pi = -1</i>
  linarith only [<span title="h : cos pi = 0 * 0 - 1 * 1">h</span>]
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-cos-pi" title="Calculus.sin_pi [Calculus] : sin pi = 0">sin_pi</a> : <a href="#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> = 0 := <b>by</b>
  <i>-- ⊢ sin pi = 0</i>
  <b>have</b> <span title="h : sin (pi / 2 + pi / 2) = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)">h</span> := <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a> (<a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2) (<a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> / 2)
  <i>-- h : sin (pi / 2 + pi / 2) = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)</i>
  <i>-- ⊢ sin pi = 0</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L79" title="add_halves {K : Type u_1} [DivisionSemiring K] [NeZero 2] (a : K) : a / 2 + a / 2 = a">add_halves</a>, <a href="#decl-calculus" title="Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0">cos_pi_div_two</a>, <a href="#decl-calculus" title="Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1">sin_pi_div_two</a>] <b>at</b> <span title="h : sin (pi / 2 + pi / 2) = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)">h</span>
  <i>-- after rewriting with `add_halves`:</i>
  <i>--   h : sin pi = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)</i>
  <i>--   ⊢ sin pi = 0</i>
  <i>-- after rewriting with `cos_pi_div_two`:</i>
  <i>--   h : sin pi = sin (pi / 2) * 0 + 0 * sin (pi / 2)</i>
  <i>--   ⊢ sin pi = 0</i>
  <i>-- after rewriting with `sin_pi_div_two`:</i>
  <i>--   h : sin pi = 1 * 0 + 0 * 1</i>
  <i>--   ⊢ sin pi = 0</i>
  linarith only [<span title="h : sin pi = 1 * 0 + 0 * 1">h</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>`cos_pi` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1")<br>**Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<sub>`sin_pi` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1")<br>**Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<a id="decl-cos-two-pi"></a>

$`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$: two half turns.

<pre>
<b>theorem</b> <a href="#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a> : <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) = 1 := <b>by</b>
  <i>-- ⊢ cos (2 * pi) = 1</i>
  <b>have</b> <span title="h : cos (pi + pi) = cos pi * cos pi - sin pi * sin pi">h</span> := <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>
  <i>-- h : cos (pi + pi) = cos pi * cos pi - sin pi * sin pi</i>
  <i>-- ⊢ cos (2 * pi) = 1</i>
  rw [<a href="#decl-cos-pi" title="Calculus.cos_pi [Calculus] : cos pi = -1">cos_pi</a>, <a href="#decl-cos-pi" title="Calculus.sin_pi [Calculus] : sin pi = 0">sin_pi</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L180" title="two_mul {α : Type u} [NonAssocSemiring α] (n : α) : 2 * n = n + n">two_mul</a>] <b>at</b> <span title="h : cos (pi + pi) = cos pi * cos pi - sin pi * sin pi">h</span>
  <i>-- after rewriting with `cos_pi`:</i>
  <i>--   h : cos (pi + pi) = -1 * -1 - sin pi * sin pi</i>
  <i>--   ⊢ cos (2 * pi) = 1</i>
  <i>-- after rewriting with `sin_pi`:</i>
  <i>--   h : cos (pi + pi) = -1 * -1 - 0 * 0</i>
  <i>--   ⊢ cos (2 * pi) = 1</i>
  <i>-- after rewriting with `← two_mul`:</i>
  <i>--   h : cos (2 * pi) = -1 * -1 - 0 * 0</i>
  <i>--   ⊢ cos (2 * pi) = 1</i>
  linarith only [<span title="h : cos (2 * pi) = -1 * -1 - 0 * 0">h</span>]
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a> : <a href="#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) = 0 := <b>by</b>
  <i>-- ⊢ sin (2 * pi) = 0</i>
  <b>have</b> <span title="h : sin (pi + pi) = sin pi * cos pi + cos pi * sin pi">h</span> := <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>
  <i>-- h : sin (pi + pi) = sin pi * cos pi + cos pi * sin pi</i>
  <i>-- ⊢ sin (2 * pi) = 0</i>
  rw [<a href="#decl-cos-pi" title="Calculus.cos_pi [Calculus] : cos pi = -1">cos_pi</a>, <a href="#decl-cos-pi" title="Calculus.sin_pi [Calculus] : sin pi = 0">sin_pi</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L180" title="two_mul {α : Type u} [NonAssocSemiring α] (n : α) : 2 * n = n + n">two_mul</a>] <b>at</b> <span title="h : sin (pi + pi) = sin pi * cos pi + cos pi * sin pi">h</span>
  <i>-- after rewriting with `cos_pi`:</i>
  <i>--   h : sin (pi + pi) = sin pi * -1 + -1 * sin pi</i>
  <i>--   ⊢ sin (2 * pi) = 0</i>
  <i>-- after rewriting with `sin_pi`:</i>
  <i>--   h : sin (pi + pi) = 0 * -1 + -1 * 0</i>
  <i>--   ⊢ sin (2 * pi) = 0</i>
  <i>-- after rewriting with `← two_mul`:</i>
  <i>--   h : sin (2 * pi) = 0 * -1 + -1 * 0</i>
  <i>--   ⊢ sin (2 * pi) = 0</i>
  linarith only [<span title="h : sin (2 * pi) = 0 * -1 + -1 * 0">h</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>`cos_two_pi` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")<br>**Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

<sub>`sin_two_pi` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")<br>**Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`cos_sin_int_mul_two_pi`](#decl-cos-sin-int-mul-two-pi "Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0")</sub>

<a id="decl-cos-sin-int-mul-two-pi"></a>

$`\cos 2\pi k = 1`$ and $`\sin 2\pi k = 0`$ for every integer $`k`$: by induction, adding
or removing one full turn at a time. Removing a turn uses $`\cos(-2\pi) = 1`$ and
$`\sin(-2\pi) = 0`$, which come from $`\theta = 2\pi + (-2\pi) = 0`$.

<pre>
<b>theorem</b> <a href="#decl-cos-sin-int-mul-two-pi" title="Calculus.cos_sin_int_mul_two_pi [Calculus] (k : ℤ) : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0">cos_sin_int_mul_two_pi</a> (<span title="k : ℤ">k</span> : ℤ) :
    <a href="#decl-calculus" title="Calculus.cos [self : Calculus] : ℝ → ℝ">cos</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span>) = 1 ∧ <a href="#decl-calculus" title="Calculus.sin [self : Calculus] : ℝ → ℝ">sin</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span>) = 0 := <b>by</b>
  <i>-- k : ℤ</i>
  <i>-- ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <b>have</b> <span title="hc : cos (2 * pi + -(2 * pi)) = cos (2 * pi) * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))">hc</span> := <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) (-(2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>))
  <i>-- hc :</i>
  <i>--   cos (2 * pi + -(2 * pi)) =</i>
  <i>--     cos (2 * pi) * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))</i>
  <i>-- ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <b>have</b> <span title="hs : sin (2 * pi + -(2 * pi)) = sin (2 * pi) * cos (-(2 * pi)) + cos (2 * pi) * sin (-(2 * pi))">hs</span> := <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a> (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) (-(2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>))
  <i>-- hs :</i>
  <i>--   sin (2 * pi + -(2 * pi)) =</i>
  <i>--     sin (2 * pi) * cos (-(2 * pi)) + cos (2 * pi) * sin (-(2 * pi))</i>
  <i>-- ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L61" title="add_neg_cancel {G : Type u_1} [AddGroup G] (a : G) : a + -a = 0">add_neg_cancel</a>, <a href="#decl-sin-zero" title="Calculus.cos_zero [Calculus] : cos 0 = 1">cos_zero</a>, <a href="#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a>, <a href="#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a>] <b>at</b> <span title="hc : cos (2 * pi + -(2 * pi)) = cos (2 * pi) * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))">hc</span>
  <i>-- after rewriting with `add_neg_cancel`:</i>
  <i>--   hc : cos 0 = cos (2 * pi) * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `cos_zero`:</i>
  <i>--   hc : 1 = cos (2 * pi) * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `cos_two_pi`:</i>
  <i>--   hc : 1 = 1 * cos (-(2 * pi)) - sin (2 * pi) * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `sin_two_pi`:</i>
  <i>--   hc : 1 = 1 * cos (-(2 * pi)) - 0 * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L61" title="add_neg_cancel {G : Type u_1} [AddGroup G] (a : G) : a + -a = 0">add_neg_cancel</a>, <a href="#decl-sin-zero" title="Calculus.sin_zero [Calculus] : sin 0 = 0">sin_zero</a>, <a href="#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a>, <a href="#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a>] <b>at</b> <span title="hs : sin (2 * pi + -(2 * pi)) = sin (2 * pi) * cos (-(2 * pi)) + cos (2 * pi) * sin (-(2 * pi))">hs</span>
  <i>-- after rewriting with `add_neg_cancel`:</i>
  <i>--   hs : sin 0 = sin (2 * pi) * cos (-(2 * pi)) + cos (2 * pi) * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `sin_zero`:</i>
  <i>--   hs : 0 = sin (2 * pi) * cos (-(2 * pi)) + cos (2 * pi) * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `cos_two_pi`:</i>
  <i>--   hs : 0 = sin (2 * pi) * cos (-(2 * pi)) + 1 * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  <i>-- after rewriting with `sin_two_pi`:</i>
  <i>--   hs : 0 = 0 * cos (-(2 * pi)) + 1 * sin (-(2 * pi))</i>
  <i>--   ⊢ cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
  induction <span title="k : ℤ">k</span> using <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Init.lean#L75" title="Int.induction_on {motive : ℤ → Prop} (i : ℤ) (zero : motive 0) (succ : ∀ (i : ℕ), motive ↑i → motive (↑i + 1)) (pred : ∀ (i : ℕ), motive (-↑i) → motive (-↑i - 1)) : motive i">Int.induction_on</a> <b>with</b>
  | zero =&gt; simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Cast/Basic.lean#L66" title="Int.cast_zero {R : Type u} [AddGroupWithOne R] : ↑0 = 0">Int.cast_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="#decl-sin-zero" title="Calculus.cos_zero [Calculus] : cos 0 = 1">cos_zero</a>, <a href="#decl-sin-zero" title="Calculus.sin_zero [Calculus] : sin 0 = 0">sin_zero</a>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/SimpLemmas.lean#L273" title="and_self (p : Prop) : (p ∧ p) = p">and_self</a>]
            <i>-- ✓ goal closed</i>
  | <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Init.lean#L38" title="Int.succ (a : ℤ) : ℤ">succ</a> <span title="k : ℕ">k</span> <span title="ih : cos (2 * pi * ↑↑k) = 1 ∧ sin (2 * pi * ↑↑k) = 0">ih</span> =&gt;
    push_cast <b>at</b> <span title="ih : cos (2 * pi * ↑↑k) = 1 ∧ sin (2 * pi * ↑↑k) = 0">ih</span> ⊢
    <i>-- case succ</i>
    <i>-- ih : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0</i>
    <i>-- ⊢ cos (2 * pi * (↑k + 1)) = 1 ∧ sin (2 * pi * (↑k + 1)) = 0</i>
    obtain ⟨<span title="ihc : cos (2 * pi * ↑k) = 1">ihc</span>, <span title="ihs : sin (2 * pi * ↑k) = 0">ihs</span>⟩ := <span title="ih : cos (2 * pi * ↑k) = 1 ∧ sin (2 * pi * ↑k) = 0">ih</span>
    <i>-- case succ</i>
    <i>-- ihc : cos (2 * pi * ↑k) = 1</i>
    <i>-- ihs : sin (2 * pi * ↑k) = 0</i>
    <i>-- ⊢ cos (2 * pi * (↑k + 1)) = 1 ∧ sin (2 * pi * (↑k + 1)) = 0</i>
    <b>have</b> <span title="e : 2 * pi * (↑k + 1) = 2 * pi * ↑k + 2 * pi">e</span> : 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * ((<span title="k : ℕ">k</span> : ℝ) + 1) = 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℕ">k</span> + 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> := <b>by</b> ring
    <i>-- case succ</i>
    <i>-- e : 2 * pi * (↑k + 1) = 2 * pi * ↑k + 2 * pi</i>
    <i>-- ⊢ cos (2 * pi * (↑k + 1)) = 1 ∧ sin (2 * pi * (↑k + 1)) = 0</i>
    rw [<span title="e : 2 * pi * (↑k + 1) = 2 * pi * ↑k + 2 * pi">e</span>, <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a>, <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a>, <span title="ihc : cos (2 * pi * ↑k) = 1">ihc</span>, <span title="ihs : sin (2 * pi * ↑k) = 0">ihs</span>, <a href="#decl-cos-two-pi" title="Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1">cos_two_pi</a>, <a href="#decl-cos-two-pi" title="Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0">sin_two_pi</a>]
    <i>-- after rewriting with `e`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ cos (2 * pi * ↑k + 2 * pi) = 1 ∧ sin (2 * pi * ↑k + 2 * pi) = 0</i>
    <i>-- after rewriting with `cos_add`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ cos (2 * pi * ↑k) * cos (2 * pi) - sin (2 * pi * ↑k) * sin (2 * pi) = 1 ∧</i>
    <i>--       sin (2 * pi * ↑k + 2 * pi) = 0</i>
    <i>-- after rewriting with `sin_add`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ cos (2 * pi * ↑k) * cos (2 * pi) - sin (2 * pi * ↑k) * sin (2 * pi) = 1 ∧</i>
    <i>--       sin (2 * pi * ↑k) * cos (2 * pi) + cos (2 * pi * ↑k) * sin (2 * pi) = 0</i>
    <i>-- after rewriting with `ihc`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ 1 * cos (2 * pi) - sin (2 * pi * ↑k) * sin (2 * pi) = 1 ∧</i>
    <i>--       sin (2 * pi * ↑k) * cos (2 * pi) + 1 * sin (2 * pi) = 0</i>
    <i>-- after rewriting with `ihs`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ 1 * cos (2 * pi) - 0 * sin (2 * pi) = 1 ∧ 0 * cos (2 * pi) + 1 * sin (2 * pi) = 0</i>
    <i>-- after rewriting with `cos_two_pi`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ 1 * 1 - 0 * sin (2 * pi) = 1 ∧ 0 * 1 + 1 * sin (2 * pi) = 0</i>
    <i>-- after rewriting with `sin_two_pi`:</i>
    <i>--   case succ</i>
    <i>--   ⊢ 1 * 1 - 0 * 0 = 1 ∧ 0 * 1 + 1 * 0 = 0</i>
    constructor &lt;;&gt; ring
    <i>-- ✓ goal closed</i>
  | <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Init.lean#L41" title="Int.pred (a : ℤ) : ℤ">pred</a> <span title="k : ℕ">k</span> <span title="ih : cos (2 * pi * ↑(-↑k)) = 1 ∧ sin (2 * pi * ↑(-↑k)) = 0">ih</span> =&gt;
    push_cast <b>at</b> <span title="ih : cos (2 * pi * ↑(-↑k)) = 1 ∧ sin (2 * pi * ↑(-↑k)) = 0">ih</span> ⊢
    <i>-- case pred</i>
    <i>-- ih : cos (2 * pi * -↑k) = 1 ∧ sin (2 * pi * -↑k) = 0</i>
    <i>-- ⊢ cos (2 * pi * (-↑k - 1)) = 1 ∧ sin (2 * pi * (-↑k - 1)) = 0</i>
    obtain ⟨<span title="ihc : cos (2 * pi * -↑k) = 1">ihc</span>, <span title="ihs : sin (2 * pi * -↑k) = 0">ihs</span>⟩ := <span title="ih : cos (2 * pi * -↑k) = 1 ∧ sin (2 * pi * -↑k) = 0">ih</span>
    <i>-- case pred</i>
    <i>-- ihc : cos (2 * pi * -↑k) = 1</i>
    <i>-- ihs : sin (2 * pi * -↑k) = 0</i>
    <i>-- ⊢ cos (2 * pi * (-↑k - 1)) = 1 ∧ sin (2 * pi * (-↑k - 1)) = 0</i>
    <b>have</b> <span title="e : 2 * pi * (-↑k - 1) = 2 * pi * -↑k + -(2 * pi)">e</span> : 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * (-(<span title="k : ℕ">k</span> : ℝ) - 1) = 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * -(<span title="k : ℕ">k</span> : ℝ) + -(2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>) := <b>by</b> ring
    <i>-- case pred</i>
    <i>-- e : 2 * pi * (-↑k - 1) = 2 * pi * -↑k + -(2 * pi)</i>
    <i>-- ⊢ cos (2 * pi * (-↑k - 1)) = 1 ∧ sin (2 * pi * (-↑k - 1)) = 0</i>
    rw [<span title="e : 2 * pi * (-↑k - 1) = 2 * pi * -↑k + -(2 * pi)">e</span>, <a href="#decl-calculus" title="Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y">cos_add</a>, <a href="#decl-calculus" title="Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y">sin_add</a>, <span title="ihc : cos (2 * pi * -↑k) = 1">ihc</span>, <span title="ihs : sin (2 * pi * -↑k) = 0">ihs</span>]
    <i>-- after rewriting with `e`:</i>
    <i>--   case pred</i>
    <i>--   ⊢ cos (2 * pi * -↑k + -(2 * pi)) = 1 ∧ sin (2 * pi * -↑k + -(2 * pi)) = 0</i>
    <i>-- after rewriting with `cos_add`:</i>
    <i>--   case pred</i>
    <i>--   ⊢ cos (2 * pi * -↑k) * cos (-(2 * pi)) - sin (2 * pi * -↑k) * sin (-(2 * pi)) = 1 ∧</i>
    <i>--       sin (2 * pi * -↑k + -(2 * pi)) = 0</i>
    <i>-- after rewriting with `sin_add`:</i>
    <i>--   case pred</i>
    <i>--   ⊢ cos (2 * pi * -↑k) * cos (-(2 * pi)) - sin (2 * pi * -↑k) * sin (-(2 * pi)) = 1 ∧</i>
    <i>--       sin (2 * pi * -↑k) * cos (-(2 * pi)) + cos (2 * pi * -↑k) * sin (-(2 * pi)) = 0</i>
    <i>-- after rewriting with `ihc`:</i>
    <i>--   case pred</i>
    <i>--   ⊢ 1 * cos (-(2 * pi)) - sin (2 * pi * -↑k) * sin (-(2 * pi)) = 1 ∧</i>
    <i>--       sin (2 * pi * -↑k) * cos (-(2 * pi)) + 1 * sin (-(2 * pi)) = 0</i>
    <i>-- after rewriting with `ihs`:</i>
    <i>--   case pred</i>
    <i>--   ⊢ 1 * cos (-(2 * pi)) - 0 * sin (-(2 * pi)) = 1 ∧</i>
    <i>--       0 * cos (-(2 * pi)) + 1 * sin (-(2 * pi)) = 0</i>
    constructor &lt;;&gt; linarith only [<span title="hc : 1 = 1 * cos (-(2 * pi)) - 0 * sin (-(2 * pi))">hc</span>, <span title="hs : 0 = 0 * cos (-(2 * pi)) + 1 * sin (-(2 * pi))">hs</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")<br>**Used by:** [`expi_add_int_mul_two_pi`](Ch01/S03_ComplexValuedFunctions.md#decl-expi-add-int-mul-two-pi "LangComplex.expi_add_int_mul_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) (k : ℤ) : expi (θ + 2 * pi * ↑k) = expi θ")</sub>

<a id="decl-exists-int-angle-mem-ico"></a>

Every angle can be moved into $`[0, 2\pi)`$ by adding a whole number of turns:
take $`k = -\lfloor \theta / 2\pi \rfloor`$.

<pre>
<b>theorem</b> <a href="#decl-exists-int-angle-mem-ico" title="Calculus.exists_int_angle_mem_Ico [Calculus] (θ : ℝ) : ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi">exists_int_angle_mem_Ico</a> (<span title="θ : ℝ">θ</span> : ℝ) :
    ∃ <span title="k : ℤ">k</span> : ℤ, 0 ≤ <span title="θ : ℝ">θ</span> + 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span> ∧ <span title="θ : ℝ">θ</span> + 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * <span title="k : ℤ">k</span> &lt; 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> := <b>by</b>
  <i>-- θ : ℝ</i>
  <i>-- ⊢ ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi</i>
  <b>have</b> <span title="h2pi : 0 &lt; 2 * pi">h2pi</span> : 0 &lt; 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> := <b>by</b> linarith only [<a href="#decl-calculus" title="Calculus.pi_pos [self : Calculus] : 0 &lt; pi">pi_pos</a>]
  <i>-- h2pi : 0 &lt; 2 * pi</i>
  <i>-- ⊢ ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi</i>
  <b>have</b> <span title="hx : 2 * pi * (θ / (2 * pi)) = θ">hx</span> : 2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a> * (<span title="θ : ℝ">θ</span> / (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>)) = <span title="θ : ℝ">θ</span> := <b>by</b>
    <b>have</b> <span title="this : pi ≠ 0"></span>:= <a href="#decl-calculus" title="Calculus.pi_pos [self : Calculus] : 0 &lt; pi">pi_pos</a>.ne'
    <i>-- this : pi ≠ 0</i>
    <i>-- ⊢ 2 * pi * (θ / (2 * pi)) = θ</i>
    field_simp
  <i>-- hx : 2 * pi * (θ / (2 * pi)) = θ</i>
  <i>-- ⊢ ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi</i>
  <b>have</b> <span title="h1 : ↑⌊θ / (2 * pi)⌋ ≤ θ / (2 * pi)">h1</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Defs.lean#L307" title="Int.floor_le {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] (a : α) : ↑⌊a⌋ ≤ a">Int.floor_le</a> (<span title="θ : ℝ">θ</span> / (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>))
  <i>-- h1 : ↑⌊θ / (2 * pi)⌋ ≤ θ / (2 * pi)</i>
  <i>-- ⊢ ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi</i>
  <b>have</b> <span title="h2 : θ / (2 * pi) &lt; ↑⌊θ / (2 * pi)⌋ + 1">h2</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Ring.lean#L127" title="Int.lt_floor_add_one {R : Type u_2} [Ring R] [LinearOrder R] [FloorRing R] (a : R) : a &lt; ↑⌊a⌋ + 1">Int.lt_floor_add_one</a> (<span title="θ : ℝ">θ</span> / (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>))
  <i>-- h2 : θ / (2 * pi) &lt; ↑⌊θ / (2 * pi)⌋ + 1</i>
  <i>-- ⊢ ∃ k, 0 ≤ θ + 2 * pi * ↑k ∧ θ + 2 * pi * ↑k &lt; 2 * pi</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>-⌊<span title="θ : ℝ">θ</span> / (2 * <a href="#decl-calculus" title="Calculus.pi [self : Calculus] : ℝ">pi</a>)⌋, ?_, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- case refine_1</i>
  <i>-- ⊢ 0 ≤ θ + 2 * pi * ↑(-⌊θ / (2 * pi)⌋)</i>
  <i>--</i>
  <i>-- case refine_2</i>
  <i>-- ⊢ θ + 2 * pi * ↑(-⌊θ / (2 * pi)⌋) &lt; 2 * pi</i>
  · push_cast
    <i>-- case refine_1</i>
    <i>-- ⊢ 0 ≤ θ + 2 * pi * -↑⌊θ / (2 * pi)⌋</i>
    nlinarith only [<span title="h1 : ↑⌊θ / (2 * pi)⌋ ≤ θ / (2 * pi)">h1</span>, <span title="h2pi : 0 &lt; 2 * pi">h2pi</span>, <span title="hx : 2 * pi * (θ / (2 * pi)) = θ">hx</span>]
    <i>-- ✓ goal closed</i>
  · push_cast
    <i>-- case refine_2</i>
    <i>-- ⊢ θ + 2 * pi * -↑⌊θ / (2 * pi)⌋ &lt; 2 * pi</i>
    nlinarith only [<span title="h2 : θ / (2 * pi) &lt; ↑⌊θ / (2 * pi)⌋ + 1">h2</span>, <span title="h2pi : 0 &lt; 2 * pi">h2pi</span>, <span title="hx : 2 * pi * (θ / (2 * pi)) = θ">hx</span>]
    <i>-- ✓ goal closed</i>

<b>end</b> Calculus
</pre>

<sub>**About:** [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`pi_pos`](#decl-calculus "Calculus.pi_pos [self : Calculus] : 0 < pi")<br>**Used by:** [`polar_form_Ico`](Ch01/S03_ComplexValuedFunctions.md#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="today-s-implementation-mathlib"></a>

## Today's implementation: Mathlib

Mathlib defines $`\cos`$, $`\sin`$ and $`\exp`$ by power series and $`\pi`$ as twice the first
positive zero of $`\cos`$, and proves every fact above. For polar coordinates we take
$`\theta`$ to be Mathlib's argument of the complex number $`x + iy`$.

<a id="decl-mathlibcalculus"></a>

Mathlib's real analysis implements the interface.

<pre>
<b>noncomputable</b> <b>instance</b> mathlibCalculus : <a href="#decl-calculus" title="Calculus : Type">Calculus</a> <b>where</b>
  cos := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L78" title="Real.cos (x : ℝ) : ℝ">Real.cos</a>
  sin := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L73" title="Real.sin (x : ℝ) : ℝ">Real.sin</a>
  exp := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L82" title="Real.exp (x : ℝ) : ℝ">Real.exp</a>
  pi := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L128" title="Real.pi : ℝ">Real.pi</a>
  cos_add := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L606" title="Real.cos_add (x y : ℝ) : Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y">Real.cos_add</a>
  sin_add := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L593" title="Real.sin_add (x y : ℝ) : Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y">Real.sin_add</a>
  cos_sq_add_sin_sq := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L668" title="Real.cos_sq_add_sin_sq (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1">Real.cos_sq_add_sin_sq</a>
  cos_pi_div_two := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L135" title="Real.cos_pi_div_two : Real.cos (Real.pi / 2) = 0">Real.cos_pi_div_two</a>
  sin_pi_div_two := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L455" title="Real.sin_pi_div_two : Real.sin (Real.pi / 2) = 1">Real.sin_pi_div_two</a>
  pi_pos := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L158" title="Real.pi_pos : 0 &lt; Real.pi">Real.pi_pos</a>
  cos_eq_one <span title="x : ℝ">x</span> <span title="h : Real.cos x = 1">h</span> := <b>by</b>
    <i>-- x : ℝ</i>
    <i>-- h : Real.cos x = 1</i>
    <i>-- ⊢ ∃ k, x = 2 * Real.pi * ↑k</i>
    obtain ⟨<span title="k : ℤ">k</span>, <span title="hk : ↑k * (2 * Real.pi) = x">hk</span>⟩ := (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L545" title="Real.cos_eq_one_iff (x : ℝ) : Real.cos x = 1 ↔ ∃ n, ↑n * (2 * Real.pi) = x">Real.cos_eq_one_iff</a> <span title="x : ℝ">x</span>).mp <span title="h : Real.cos x = 1">h</span>
    <i>-- k : ℤ</i>
    <i>-- hk : ↑k * (2 * Real.pi) = x</i>
    <i>-- ⊢ ∃ k, x = 2 * Real.pi * ↑k</i>
    exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="k : ℤ">k</span>, <b>by</b> rw [← <span title="hk : ↑k * (2 * Real.pi) = x">hk</span>]; ring<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- ✓ goal closed</i>
  exp_add := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L207" title="Real.exp_add (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y">Real.exp_add</a>
  polar <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> := <b>by</b>
    <i>-- x y : ℝ</i>
    <i>-- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ</i>
    <b>have</b> <span title="hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖">hr</span> : √(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) = ‖(<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟨</a><span title="x : ℝ">x</span>, <span title="y : ℝ">y</span><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟩</a> : ℂ)‖ := <b>by</b>
      rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L31" title="Complex.norm_def (z : ℂ) : ‖z‖ = √(Complex.normSq z)">Complex.norm_def</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L538" title="Complex.normSq_mk (x y : ℝ) : Complex.normSq { re := x, im := y } = x * x + y * y">Complex.normSq_mk</a>]
      <i>-- after rewriting with `Complex.norm_def`:</i>
      <i>--   ⊢ √(x ^ 2 + y ^ 2) = √(Complex.normSq { re := x, im := y })</i>
      <i>-- after rewriting with `Complex.normSq_mk`:</i>
      <i>--   ⊢ √(x ^ 2 + y ^ 2) = √(x * x + y * y)</i>
      ring_nf
    <i>-- hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖</i>
    <i>-- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L30" title="Complex.arg (x : ℂ) : ℝ">Complex.arg</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟨</a><span title="x : ℝ">x</span>, <span title="y : ℝ">y</span><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟩</a>, ?_, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case refine_1</i>
    <i>-- ⊢ x = √(x ^ 2 + y ^ 2) * Real.cos { re := x, im := y }.arg</i>
    <i>--</i>
    <i>-- case refine_2</i>
    <i>-- ⊢ y = √(x ^ 2 + y ^ 2) * Real.sin { re := x, im := y }.arg</i>
    · rw [<span title="hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖">hr</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L67" title="Complex.norm_mul_cos_arg (x : ℂ) : ‖x‖ * Real.cos x.arg = x.re">Complex.norm_mul_cos_arg</a>]
      <i>-- after rewriting with `hr`:</i>
      <i>--   case refine_1</i>
      <i>--   ⊢ x = ‖{ re := x, im := y }‖ * Real.cos { re := x, im := y }.arg</i>
      <i>-- after rewriting with `Complex.norm_mul_cos_arg`:</i>
      <i>--   case refine_1</i>
      <i>--   ⊢ x = { re := x, im := y }.re</i>
      <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
    · rw [<span title="hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖">hr</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L71" title="Complex.norm_mul_sin_arg (x : ℂ) : ‖x‖ * Real.sin x.arg = x.im">Complex.norm_mul_sin_arg</a>]
      <i>-- after rewriting with `hr`:</i>
      <i>--   case refine_2</i>
      <i>--   ⊢ y = ‖{ re := x, im := y }‖ * Real.sin { re := x, im := y }.arg</i>
      <i>-- after rewriting with `Complex.norm_mul_sin_arg`:</i>
      <i>--   case refine_2</i>
      <i>--   ⊢ y = { re := x, im := y }.im</i>
      <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**Built from:** [`Calculus`](#decl-calculus "Calculus : Type")<br>**Unfolded by:** [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z") · **Results about it:** [`expi_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)"), [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-real-numbers-completeness"></a>

## The real numbers: completeness

From I §4 on, Lang also uses facts about the real numbers that go beyond algebra and
inequalities. There are exactly three, and each is a form of the **completeness** of
$`\mathbb R`$, the property that distinguishes it from $`\mathbb Q`$:

1. a Cauchy sequence of reals converges (used for complex Cauchy sequences, I §4);
2. **Bolzano–Weierstrass**: a bounded sequence of reals has a convergent subsequence
   (used for Theorem 4.1, compact ⇔ closed and bounded);
3. **least upper bounds**: a nonempty set of reals that is bounded above has a least upper
   bound (used for Theorem 4.4, a continuous function on a compact set has a maximum).

Unlike calculus, we do not make $`\mathbb R`$ an interface. "A complete ordered field" is
categorical: like Lang's axioms for $`\mathbb C`$ (see the coda of I §1), it describes one
structure up to isomorphism. So we use Mathlib's `ℝ` directly. But we state the three
facts here in Lang's own $`\varepsilon`$–$`N`$ language, so that the book's proofs cite them by
name and the **Uses** links show where completeness enters.

Mathlib states these facts with *filters*, its general language for limits
(`Tendsto u atTop (𝓝 a)`). The proofs below translate; the chapters never see filters.

<pre>
<b>namespace</b> Reals
</pre>

<a id="decl-seqtendsto"></a>

$`x_n \to a`$: given $`\varepsilon > 0`$ there is $`N`$ with $`\lvert x_n - a\rvert < \varepsilon`$
for all $`n \ge N`$.

<pre>
<b>def</b> <a href="#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">SeqTendsto</a> (<span title="x : ℕ → ℝ">x</span> : ℕ → ℝ) (<span title="a : ℝ">a</span> : ℝ) : Prop := ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="N : ℕ">N</span>, ∀ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, |<span title="x : ℕ → ℝ">x</span> <span title="n : ℕ">n</span> - <span title="a : ℝ">a</span>| &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Results about it:** [`comp_strictMono`](Ch01/S04_LimitsAndCompactSets.md#decl-reals-seqtendsto-comp-strictmono "LangComplex.Reals.SeqTendsto.comp_strictMono {x : ℕ → ℝ} {a : ℝ} (h : Reals.SeqTendsto x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Reals.SeqTendsto (x ∘ φ) a"), [`seqLim_of_re_im`](Ch01/S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`cauchy_tendsto`](#decl-cauchy-tendsto "Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : Reals.IsCauchy x) : ∃ a, Reals.SeqTendsto x a"), [`bolzano_weierstrass`](#decl-bolzano-weierstrass "Reals.bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ (n : ℕ), |x n| ≤ B) : ∃ a φ, StrictMono φ ∧ Reals.SeqTendsto (x ∘ φ) a")</sub>

<a id="decl-iscauchy"></a>

$`(x_n)`$ is a Cauchy sequence: given $`\varepsilon > 0`$ there is $`N`$ with
$`\lvert x_m - x_n\rvert < \varepsilon`$ for all $`m, n \ge N`$.

<pre>
<b>def</b> <a href="#decl-iscauchy" title="Reals.IsCauchy (x : ℕ → ℝ) : Prop">IsCauchy</a> (<span title="x : ℕ → ℝ">x</span> : ℕ → ℝ) : Prop := ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="N : ℕ">N</span>, ∀ <span title="m : ℕ">m</span> ≥ <span title="N : ℕ">N</span>, ∀ <span title="n : ℕ">n</span> ≥ <span title="N : ℕ">N</span>, |<span title="x : ℕ → ℝ">x</span> <span title="m : ℕ">m</span> - <span title="x : ℕ → ℝ">x</span> <span title="n : ℕ">n</span>| &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Results about it:** [`isCauchySeq_iff`](Ch01/S04_LimitsAndCompactSets.md#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`cauchy_tendsto`](#decl-cauchy-tendsto "Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : Reals.IsCauchy x) : ∃ a, Reals.SeqTendsto x a")</sub>

<a id="decl-cauchy-tendsto"></a>

**Completeness 1.** Real Cauchy sequences converge.

<pre>
<b>theorem</b> <a href="#decl-cauchy-tendsto" title="Reals.cauchy_tendsto {x : ℕ → ℝ} (hx : IsCauchy x) : ∃ a, SeqTendsto x a">cauchy_tendsto</a> {<span title="x : ℕ → ℝ">x</span> : ℕ → ℝ} (<span title="hx : IsCauchy x">hx</span> : <a href="#decl-iscauchy" title="Reals.IsCauchy (x : ℕ → ℝ) : Prop">IsCauchy</a> <span title="x : ℕ → ℝ">x</span>) : ∃ <span title="a : ℝ">a</span>, <a href="#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">SeqTendsto</a> <span title="x : ℕ → ℝ">x</span> <span title="a : ℝ">a</span> := <b>by</b>
  <i>-- x : ℕ → ℝ</i>
  <i>-- hx : IsCauchy x</i>
  <i>-- ⊢ ∃ a, SeqTendsto x a</i>
  <b>have</b> <span title="hc : CauchySeq x">hc</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Cauchy.lean#L185" title="CauchySeq {α : Type u} {β : Type v} [uniformSpace : UniformSpace α] [Preorder β] (u : β → α) : Prop">CauchySeq</a> <span title="x : ℕ → ℝ">x</span> :=
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Cauchy.lean#L59" title="Metric.cauchySeq_iff {α : Type u} {β : Type v} [PseudoMetricSpace α] [Nonempty β] [SemilatticeSup β] {u : β → α} : CauchySeq u ↔ ∀ ε &gt; 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) &lt; ε">Metric.cauchySeq_iff</a>.mpr (<b>by</b> simpa only [<a href="#decl-iscauchy" title="Reals.IsCauchy (x : ℕ → ℝ) : Prop">IsCauchy</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1126" title="Real.dist_eq (x y : ℝ) : dist x y = |x - y|">Real.dist_eq</a>] using <span title="hx : IsCauchy x">hx</span>)
  <i>-- hc : CauchySeq x</i>
  <i>-- ⊢ ∃ a, SeqTendsto x a</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="ha : Filter.Tendsto x Filter.atTop (nhds a)">ha</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Cauchy.lean#L430" title="cauchySeq_tendsto_of_complete {α : Type u} {β : Type v} [uniformSpace : UniformSpace α] [Preorder β] [CompleteSpace α] {u : β → α} (H : CauchySeq u) : ∃ x, Filter.Tendsto u Filter.atTop (nhds x)">cauchySeq_tendsto_of_complete</a> <span title="hc : CauchySeq x">hc</span>
  <i>-- a : ℝ</i>
  <i>-- ha : Filter.Tendsto x Filter.atTop (nhds a)</i>
  <i>-- ⊢ ∃ a, SeqTendsto x a</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="a : ℝ">a</span>, <b>by</b> simpa only [<a href="#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">SeqTendsto</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1126" title="Real.dist_eq (x y : ℝ) : dist x y = |x - y|">Real.dist_eq</a>] using <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L911" title="Metric.tendsto_atTop {α : Type u} {β : Type v} [PseudoMetricSpace α] [Nonempty β] [SemilatticeSup β] {u : β → α} {a : α} : Filter.Tendsto u Filter.atTop (nhds a) ↔ ∀ ε &gt; 0, ∃ N, ∀ n ≥ N, dist (u n) a &lt; ε">Metric.tendsto_atTop</a>.mp <span title="ha : Filter.Tendsto x Filter.atTop (nhds a)">ha</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqTendsto`](#decl-seqtendsto "Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop"), [`IsCauchy`](#decl-iscauchy "Reals.IsCauchy (x : ℕ → ℝ) : Prop")<br>**Used by:** [`exists_seqLim`](Ch01/S04_LimitsAndCompactSets.md#decl-iscauchyseq-exists-seqlim "LangComplex.IsCauchySeq.exists_seqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w")</sub>

<a id="decl-bolzano-weierstrass"></a>

**Completeness 2 (Bolzano–Weierstrass).** A bounded sequence of reals has a
convergent subsequence $`x_{\varphi(0)}, x_{\varphi(1)}, \dots`$, where
$`\varphi(0) < \varphi(1) < \cdots`$.

<pre>
<b>theorem</b> <a href="#decl-bolzano-weierstrass" title="Reals.bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ (n : ℕ), |x n| ≤ B) : ∃ a φ, StrictMono φ ∧ SeqTendsto (x ∘ φ) a">bolzano_weierstrass</a> {<span title="x : ℕ → ℝ">x</span> : ℕ → ℝ} {<span title="B : ℝ">B</span> : ℝ} (<span title="hB : ∀ (n : ℕ), |x n| ≤ B">hB</span> : ∀ <span title="n : ℕ">n</span>, |<span title="x : ℕ → ℝ">x</span> <span title="n : ℕ">n</span>| ≤ <span title="B : ℝ">B</span>) :
    ∃ <span title="a : ℝ">a</span>, ∃ <span title="φ : ℕ → ℕ">φ</span> : ℕ → ℕ, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L86" title="StrictMono {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop">StrictMono</a> <span title="φ : ℕ → ℕ">φ</span> ∧ <a href="#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">SeqTendsto</a> (<span title="x : ℕ → ℝ">x</span> ∘ <span title="φ : ℕ → ℕ">φ</span>) <span title="a : ℝ">a</span> := <b>by</b>
  <i>-- x : ℕ → ℝ</i>
  <i>-- B : ℝ</i>
  <i>-- hB : ∀ (n : ℕ), |x n| ≤ B</i>
  <i>-- ⊢ ∃ a φ, StrictMono φ ∧ SeqTendsto (x ∘ φ) a</i>
  obtain ⟨<span title="a : ℝ">a</span>, -, <span title="φ : ℕ → ℕ">φ</span>, <span title="hφ : StrictMono φ">hφ</span>, <span title="h : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)">h</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Sequences.lean#L39" title="tendsto_subseq_of_bounded {X : Type u_1} [PseudoMetricSpace X] [ProperSpace X] {s : Set X} (hs : Bornology.IsBounded s) {x : ℕ → X} (hx : ∀ (n : ℕ), x n ∈ s) : ∃ a ∈ closure s, ∃ φ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)">tendsto_subseq_of_bounded</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L357" title="Metric.isBounded_Icc {α : Type u} [PseudoMetricSpace α] [Preorder α] [CompactIccSpace α] (a b : α) : Bornology.IsBounded (Set.Icc a b)">Metric.isBounded_Icc</a> (-<span title="B : ℝ">B</span>) <span title="B : ℝ">B</span>)
    (<b>fun</b> <span title="n : ℕ">n</span> =&gt; <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Defs.lean#L84" title="Set.mem_Icc {α : Type u_1} [Preorder α] {a b x : α} : x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b">Set.mem_Icc</a>.mpr (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Abs.lean#L61" title="abs_le {G : Type u_1} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {a b : G} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b">abs_le</a>.mp (<span title="hB : ∀ (n : ℕ), |x n| ≤ B">hB</span> <span title="n : ℕ">n</span>)))
  <i>-- a : ℝ</i>
  <i>-- φ : ℕ → ℕ</i>
  <i>-- hφ : StrictMono φ</i>
  <i>-- h : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)</i>
  <i>-- ⊢ ∃ a φ, StrictMono φ ∧ SeqTendsto (x ∘ φ) a</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="a : ℝ">a</span>, <span title="φ : ℕ → ℕ">φ</span>, <span title="hφ : StrictMono φ">hφ</span>, <b>by</b> simpa only [<a href="#decl-seqtendsto" title="Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop">SeqTendsto</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1126" title="Real.dist_eq (x y : ℝ) : dist x y = |x - y|">Real.dist_eq</a>] using <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L911" title="Metric.tendsto_atTop {α : Type u} {β : Type v} [PseudoMetricSpace α] [Nonempty β] [SemilatticeSup β] {u : β → α} {a : α} : Filter.Tendsto u Filter.atTop (nhds a) ↔ ∀ ε &gt; 0, ∃ N, ∀ n ≥ N, dist (u n) a &lt; ε">Metric.tendsto_atTop</a>.mp <span title="h : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)">h</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`SeqTendsto`](#decl-seqtendsto "Reals.SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop")<br>**Used by:** [`isCompactSet_iff`](Ch01/S04_LimitsAndCompactSets.md#decl-iscompactset-iff "LangComplex.isCompactSet_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S")</sub>

<a id="decl-exists-lub"></a>

**Completeness 3 (least upper bounds).** A nonempty set of reals that is bounded above
has a least upper bound $`b`$: an upper bound such that elements of the set come within any
$`\varepsilon`$ of it.

<pre>
<b>theorem</b> <a href="#decl-exists-lub" title="Reals.exists_lub {S : Set ℝ} (hne : S.Nonempty) (hB : ∃ B, ∀ x ∈ S, x ≤ B) : ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε &gt; 0, ∃ x ∈ S, b - ε &lt; x">exists_lub</a> {<span title="S : Set ℝ">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> ℝ} (<span title="hne : S.Nonempty">hne</span> : <span title="S : Set ℝ">S</span>.Nonempty) (<span title="hB : ∃ B, ∀ x ∈ S, x ≤ B">hB</span> : ∃ <span title="B : ℝ">B</span>, ∀ <span title="x : ℝ">x</span> ∈ <span title="S : Set ℝ">S</span>, <span title="x : ℝ">x</span> ≤ <span title="B : ℝ">B</span>) :
    ∃ <span title="b : ℝ">b</span>, (∀ <span title="x : ℝ">x</span> ∈ <span title="S : Set ℝ">S</span>, <span title="x : ℝ">x</span> ≤ <span title="b : ℝ">b</span>) ∧ ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="x : ℝ">x</span> ∈ <span title="S : Set ℝ">S</span>, <span title="b : ℝ">b</span> - <span title="ε : ℝ">ε</span> &lt; <span title="x : ℝ">x</span> := <b>by</b>
  <i>-- S : Set ℝ</i>
  <i>-- hne : S.Nonempty</i>
  <i>-- hB : ∃ B, ∀ x ∈ S, x ≤ B</i>
  <i>-- ⊢ ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε &gt; 0, ∃ x ∈ S, b - ε &lt; x</i>
  obtain ⟨<span title="B : ℝ">B</span>, <span title="hB : ∀ x ∈ S, x ≤ B">hB</span>⟩ := <span title="hB : ∃ B, ∀ x ∈ S, x ≤ B">hB</span>
  <i>-- B : ℝ</i>
  <i>-- hB : ∀ x ∈ S, x ≤ B</i>
  <i>-- ⊢ ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε &gt; 0, ∃ x ∈ S, b - ε &lt; x</i>
  <b>have</b> <span title="bdd : BddAbove S">bdd</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Defs.lean#L42" title="BddAbove {α : Type u_1} [LE α] (s : Set α) : Prop">BddAbove</a> <span title="S : Set ℝ">S</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="B : ℝ">B</span>, <span title="hB : ∀ x ∈ S, x ≤ B">hB</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- bdd : BddAbove S</i>
  <i>-- ⊢ ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε &gt; 0, ∃ x ∈ S, b - ε &lt; x</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Defs.lean#L71" title="SupSet.sSup {α : Type u_2} [self : SupSet α] : Set α → α">sSup</a> <span title="S : Set ℝ">S</span>, <b>fun</b> <span title="x : ℝ">x</span> <span title="hx : x ∈ S">hx</span> =&gt; <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean#L101" title="le_csSup {α : Type u_1} [ConditionallyCompleteLattice α] {s : Set α} {a : α} (h₁ : BddAbove s) (h₂ : a ∈ s) : a ≤ sSup s">le_csSup</a> <span title="bdd : BddAbove S">bdd</span> <span title="hx : x ∈ S">hx</span>, <b>fun</b> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ x ∈ S, sSup S - ε &lt; x</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean#L265" title="exists_lt_of_lt_csSup {α : Type u_1} [ConditionallyCompleteLinearOrder α] {s : Set α} {b : α} (hs : s.Nonempty) (hb : b &lt; sSup s) : ∃ a ∈ s, b &lt; a">exists_lt_of_lt_csSup</a> <span title="hne : S.Nonempty">hne</span> (<b>by</b> linarith only [<span title="hε : ε &gt; 0">hε</span>])
  <i>-- ✓ goal closed</i>
</pre>

<sub>**Used by:** [`exists_max`](Ch01/S04_LimitsAndCompactSets.md#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-real-numbers-the-mean-value-theorem"></a>

## The real numbers: the mean value theorem

In I §6, for the converse of the Cauchy–Riemann equations, Lang needs one theorem of
one-variable calculus: the **mean value theorem**. It too rests on completeness (its
proof goes through Rolle's theorem and the existence of maxima), but we take it as given,
like the three facts above.

We state it for Lang's derivative of a real function, the limit of the Newton quotient,
written in $`\varepsilon`$–$`\delta`$ form like everything else in the book.

<a id="decl-hasderivr"></a>

$`g'(x) = d`$ for a real function $`g`$: given $`\varepsilon > 0`$ there is $`\delta > 0`$
with $`\left\lvert \frac{g(x+h) - g(x)}{h} - d\right\rvert < \varepsilon`$ whenever
$`0 < \lvert h\rvert < \delta`$.

<pre>
<b>def</b> <a href="#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> (<span title="g : ℝ → ℝ">g</span> : ℝ → ℝ) (<span title="x : ℝ">x</span> <span title="d : ℝ">d</span> : ℝ) : Prop :=
  ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="h : ℝ">h</span> ≠ 0, |<span title="h : ℝ">h</span>| &lt; <span title="δ : ℝ">δ</span> → |(<span title="g : ℝ → ℝ">g</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) - <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span>) / <span title="h : ℝ">h</span> - <span title="d : ℝ">d</span>| &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Used to build:** [`HasPartialX`](Ch01/S06_CauchyRiemann.md#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop"), [`HasPartialY`](Ch01/S06_CauchyRiemann.md#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop") · **Results about it:** [`hasDerivR_unique`](Ch01/S06_CauchyRiemann.md#decl-hasderivr-unique "LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'"), [`hasDerivR_iff`](#decl-hasderivr-iff "Reals.hasDerivR_iff (g : ℝ → ℝ) (x d : ℝ) : HasDerivR g x d ↔ HasDerivAt g d x"), [`mean_value`](#decl-mean-value "Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)")</sub>

<a id="decl-hasderivr-iff"></a>

Our real derivative is Mathlib's `HasDerivAt`.

<pre>
<b>theorem</b> <a href="#decl-hasderivr-iff" title="Reals.hasDerivR_iff (g : ℝ → ℝ) (x d : ℝ) : HasDerivR g x d ↔ HasDerivAt g d x">hasDerivR_iff</a> (<span title="g : ℝ → ℝ">g</span> : ℝ → ℝ) (<span title="x : ℝ">x</span> <span title="d : ℝ">d</span> : ℝ) : <a href="#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span> <span title="d : ℝ">d</span> ↔ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="g : ℝ → ℝ">g</span> <span title="d : ℝ">d</span> <span title="x : ℝ">x</span> := <b>by</b>
  <i>-- g : ℝ → ℝ</i>
  <i>-- x d : ℝ</i>
  <i>-- ⊢ HasDerivR g x d ↔ HasDerivAt g d x</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L82" title="hasDerivAt_iff_tendsto_slope_zero {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} : HasDerivAt f f' x ↔ Filter.Tendsto (fun t =&gt; t⁻¹ • (f (x + t) - f x)) (nhdsWithin 0 {0}ᶜ) (nhds f')">hasDerivAt_iff_tendsto_slope_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L864" title="Metric.tendsto_nhdsWithin_nhds {α : Type u} {β : Type v} [PseudoMetricSpace α] {s : Set α} [PseudoMetricSpace β] {f : α → β} {a : α} {b : β} : Filter.Tendsto f (nhdsWithin a s) (nhds b) ↔ ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ ⦃x : α⦄, x ∈ s → dist x a &lt; δ → dist (f x) b &lt; ε">Metric.tendsto_nhdsWithin_nhds</a>]
  <i>-- after rewriting with `hasDerivAt_iff_tendsto_slope_zero`:</i>
  <i>--   ⊢ HasDerivR g x d ↔</i>
  <i>--       Filter.Tendsto (fun t =&gt; t⁻¹ • (g (x + t) - g x)) (nhdsWithin 0 {0}ᶜ) (nhds d)</i>
  <i>-- after rewriting with `Metric.tendsto_nhdsWithin_nhds`:</i>
  <i>--   ⊢ HasDerivR g x d ↔</i>
  <i>--       ∀ ε &gt; 0,</i>
  <i>--         ∃ δ &gt; 0,</i>
  <i>--           ∀ ⦃x_1 : ℝ⦄,</i>
  <i>--             x_1 ∈ {0}ᶜ → dist x_1 0 &lt; δ → dist (x_1⁻¹ • (g (x + x_1) - g x)) d &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L291" title="forall₂_congr {α : Sort u_1} {β : α → Sort u_2} {p q : (a : α) → β a → Prop} (h : ∀ (a : α) (b : β a), p a b ↔ q a b) : (∀ (a : α) (b : β a), p a b) ↔ ∀ (a : α) (b : β a), q a b">forall₂_congr</a> <b>fun</b> <span title="ε : ℝ">ε</span> _ =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L286" title="exists_congr {α : Sort u_1} {p q : α → Prop} (h : ∀ (a : α), p a ↔ q a) : (∃ a, p a) ↔ ∃ a, q a">exists_congr</a> <b>fun</b> <span title="δ : ℝ">δ</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/SimpLemmas.lean#L306" title="and_congr_right {a b c : Prop} (h : a → (b ↔ c)) : a ∧ b ↔ a ∧ c">and_congr_right</a> <b>fun</b> _ =&gt; ?_
  <i>-- x d ε : ℝ</i>
  <i>-- x✝¹ : ε &gt; 0</i>
  <i>-- δ : ℝ</i>
  <i>-- x✝ : δ &gt; 0</i>
  <i>-- ⊢ (∀ (h : ℝ), h ≠ 0 → |h| &lt; δ → |(g (x + h) - g x) / h - d| &lt; ε) ↔</i>
  <i>--     ∀ ⦃x_1 : ℝ⦄, x_1 ∈ {0}ᶜ → dist x_1 0 &lt; δ → dist (x_1⁻¹ • (g (x + x_1) - g x)) d &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L283" title="forall_congr' {α : Sort u_1} {p q : α → Prop} (h : ∀ (a : α), p a ↔ q a) : (∀ (a : α), p a) ↔ ∀ (a : α), q a">forall_congr'</a> <b>fun</b> <span title="h : ℝ">h</span> =&gt; ?_
  <i>-- h : ℝ</i>
  <i>-- ⊢ h ≠ 0 → |h| &lt; δ → |(g (x + h) - g x) / h - d| &lt; ε ↔</i>
  <i>--     h ∈ {0}ᶜ → dist h 0 &lt; δ → dist (h⁻¹ • (g (x + h) - g x)) d &lt; ε</i>
  simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L112" title="Set.mem_compl_iff {α : Type u} (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s">Set.mem_compl_iff</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Insert.lean#L159" title="Set.mem_singleton_iff {α : Type u_1} {a b : α} : a ∈ {b} ↔ a = b">Set.mem_singleton_iff</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1126" title="Real.dist_eq (x y : ℝ) : dist x y = |x - y|">Real.dist_eq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L72" title="smul_eq_mul {α : Type u_9} [Mul α] (a b : α) : a • b = a * b">smul_eq_mul</a>,
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L529" title="div_eq_inv_mul {α : Type u_1} [DivisionCommMonoid α] (a b : α) : a / b = b⁻¹ * a">div_eq_inv_mul</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDerivR`](#decl-hasderivr "Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop")<br>**Used by:** [`mean_value`](#decl-mean-value "Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)")</sub>

<a id="decl-mean-value"></a>

**The mean value theorem.** If $`g`$ has derivative $`g'(t)`$ at every $`t`$ between $`a`$
and $`b`$, then $`g(b) - g(a) = g'(c)(b - a)`$ for some $`c`$ between $`a`$ and $`b`$. (We allow
$`b < a`$; `Set.uIcc a b` is the closed interval between them in either order.)

<pre>
<b>theorem</b> <a href="#decl-mean-value" title="Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)">mean_value</a> {<span title="g : ℝ → ℝ">g</span> <span title="g' : ℝ → ℝ">g'</span> : ℝ → ℝ} {<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ} (<span title="hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)">hg</span> : ∀ <span title="t : ℝ">t</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L59" title="Set.uIcc {α : Type u_1} [Lattice α] (a b : α) : Set α">Set.uIcc</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>, <a href="#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> <span title="g : ℝ → ℝ">g</span> <span title="t : ℝ">t</span> (<span title="g' : ℝ → ℝ">g'</span> <span title="t : ℝ">t</span>)) :
    ∃ <span title="c : ℝ">c</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L59" title="Set.uIcc {α : Type u_1} [Lattice α] (a b : α) : Set α">Set.uIcc</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>, <span title="g : ℝ → ℝ">g</span> <span title="b : ℝ">b</span> - <span title="g : ℝ → ℝ">g</span> <span title="a : ℝ">a</span> = <span title="g' : ℝ → ℝ">g'</span> <span title="c : ℝ">c</span> * (<span title="b : ℝ">b</span> - <span title="a : ℝ">a</span>) := <b>by</b>
  <i>-- g g' : ℝ → ℝ</i>
  <i>-- a b : ℝ</i>
  <i>-- hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)</i>
  <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
  <b>have</b> <span title="hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t">hd</span> : ∀ <span title="t : ℝ">t</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L59" title="Set.uIcc {α : Type u_1} [Lattice α] (a b : α) : Set α">Set.uIcc</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="g : ℝ → ℝ">g</span> (<span title="g' : ℝ → ℝ">g'</span> <span title="t : ℝ">t</span>) <span title="t : ℝ">t</span> :=
    <b>fun</b> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.uIcc a b">ht</span> =&gt; (<a href="#decl-hasderivr-iff" title="Reals.hasDerivR_iff (g : ℝ → ℝ) (x d : ℝ) : HasDerivR g x d ↔ HasDerivAt g d x">hasDerivR_iff</a> <span title="g : ℝ → ℝ">g</span> <span title="t : ℝ">t</span> (<span title="g' : ℝ → ℝ">g'</span> <span title="t : ℝ">t</span>)).mp (<span title="hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)">hg</span> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.uIcc a b">ht</span>)
  <i>-- hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t</i>
  <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
  rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L102" title="lt_trichotomy {α : Type u_1} [LinearOrder α] (a b : α) : a &lt; b ∨ a = b ∨ b &lt; a">lt_trichotomy</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span> <b>with</b> <span title="hab : a &lt; b">hab</span> | <span title="h._@.1766539651._hygCtx._hyg.168 : a = b">rfl</span> | <span title="hba : b &lt; a">hba</span>
  <i>-- case inl</i>
  <i>-- hab : a &lt; b</i>
  <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
  <i>--</i>
  <i>-- case inr.inl</i>
  <i>-- a : ℝ</i>
  <i>-- hg : ∀ t ∈ Set.uIcc a a, HasDerivR g t (g' t)</i>
  <i>-- hd : ∀ t ∈ Set.uIcc a a, HasDerivAt g (g' t) t</i>
  <i>-- ⊢ ∃ c ∈ Set.uIcc a a, g a - g a = g' c * (a - a)</i>
  <i>--</i>
  <i>-- case inr.inr</i>
  <i>-- hba : b &lt; a</i>
  <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
  · <b>have</b> <span title="hcont : ContinuousOn g (Set.Icc a b)">hcont</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L194" title="ContinuousOn {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (s : Set X) : Prop">ContinuousOn</a> <span title="g : ℝ → ℝ">g</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Defs.lean#L80" title="Set.Icc {α : Type u_1} [Preorder α] (a b : α) : Set α">Set.Icc</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>) := <b>fun</b> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.Icc a b">ht</span> =&gt;
      (<span title="hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t">hd</span> <span title="t : ℝ">t</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L90" title="Set.Icc_subset_uIcc {α : Type u_1} [Lattice α] {a b : α} : Set.Icc a b ⊆ Set.uIcc a b">Set.Icc_subset_uIcc</a> <span title="ht : t ∈ Set.Icc a b">ht</span>)).continuousAt.continuousWithinAt
    <i>-- case inl</i>
    <i>-- hcont : ContinuousOn g (Set.Icc a b)</i>
    <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
    obtain ⟨<span title="c : ℝ">c</span>, <span title="hc : c ∈ Set.Ioo a b">hc</span>, <span title="hc' : g' c = (g b - g a) / (b - a)">hc'</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L124" title="exists_hasDerivAt_eq_slope (f f' : ℝ → ℝ) {a b : ℝ} (hab : a &lt; b) (hfc : ContinuousOn f (Set.Icc a b)) (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) : ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a)">exists_hasDerivAt_eq_slope</a> <span title="g : ℝ → ℝ">g</span> <span title="g' : ℝ → ℝ">g'</span> <span title="hab : a &lt; b">hab</span> <span title="hcont : ContinuousOn g (Set.Icc a b)">hcont</span>
      (<b>fun</b> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.Ioo a b">ht</span> =&gt; <span title="hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t">hd</span> <span title="t : ℝ">t</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L90" title="Set.Icc_subset_uIcc {α : Type u_1} [Lattice α] {a b : α} : Set.Icc a b ⊆ Set.uIcc a b">Set.Icc_subset_uIcc</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Basic.lean#L333" title="Set.Ioo_subset_Icc_self {α : Type u_1} [Preorder α] {a b : α} : Set.Ioo a b ⊆ Set.Icc a b">Set.Ioo_subset_Icc_self</a> <span title="ht : t ∈ Set.Ioo a b">ht</span>)))
    <i>-- case inl</i>
    <i>-- c : ℝ</i>
    <i>-- hc : c ∈ Set.Ioo a b</i>
    <i>-- hc' : g' c = (g b - g a) / (b - a)</i>
    <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="c : ℝ">c</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L90" title="Set.Icc_subset_uIcc {α : Type u_1} [Lattice α] {a b : α} : Set.Icc a b ⊆ Set.uIcc a b">Set.Icc_subset_uIcc</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Basic.lean#L333" title="Set.Ioo_subset_Icc_self {α : Type u_1} [Preorder α] {a b : α} : Set.Ioo a b ⊆ Set.Icc a b">Set.Ioo_subset_Icc_self</a> <span title="hc : c ∈ Set.Ioo a b">hc</span>), ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case inl</i>
    <i>-- ⊢ g b - g a = g' c * (b - a)</i>
    rw [<span title="hc' : g' c = (g b - g a) / (b - a)">hc'</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L339" title="div_mul_cancel₀ {G₀ : Type u_3} [GroupWithZero G₀] {b : G₀} (a : G₀) (h : b ≠ 0) : a / b * b = a">div_mul_cancel₀</a> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L762" title="sub_ne_zero {G : Type u_3} [AddGroup G] {a b : G} : a - b ≠ 0 ↔ a ≠ b">sub_ne_zero</a>.mpr <span title="hab : a &lt; b">hab</span>.ne')]
    <i>-- after rewriting with `hc'`:</i>
    <i>--   case inl</i>
    <i>--   ⊢ g b - g a = (g b - g a) / (b - a) * (b - a)</i>
    <i>-- after rewriting with `div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')`:</i>
    <i>--   case inl</i>
    <i>--   ⊢ g b - g a = g b - g a</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="a : ℝ">a</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L93" title="Set.left_mem_uIcc {α : Type u_1} [Lattice α] {a b : α} : a ∈ Set.uIcc a b">Set.left_mem_uIcc</a>, <b>by</b> ring<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- ✓ goal closed</i>
  · <b>have</b> <span title="hcont : ContinuousOn g (Set.Icc b a)">hcont</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L194" title="ContinuousOn {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (s : Set X) : Prop">ContinuousOn</a> <span title="g : ℝ → ℝ">g</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Defs.lean#L80" title="Set.Icc {α : Type u_1} [Preorder α] (a b : α) : Set α">Set.Icc</a> <span title="b : ℝ">b</span> <span title="a : ℝ">a</span>) := <b>fun</b> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.Icc b a">ht</span> =&gt;
      (<span title="hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t">hd</span> <span title="t : ℝ">t</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L91" title="Set.Icc_subset_uIcc' {α : Type u_1} [Lattice α] {a b : α} : Set.Icc b a ⊆ Set.uIcc a b">Set.Icc_subset_uIcc'</a> <span title="ht : t ∈ Set.Icc b a">ht</span>)).continuousAt.continuousWithinAt
    <i>-- case inr.inr</i>
    <i>-- hcont : ContinuousOn g (Set.Icc b a)</i>
    <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
    obtain ⟨<span title="c : ℝ">c</span>, <span title="hc : c ∈ Set.Ioo b a">hc</span>, <span title="hc' : g' c = (g a - g b) / (a - b)">hc'</span>⟩ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L124" title="exists_hasDerivAt_eq_slope (f f' : ℝ → ℝ) {a b : ℝ} (hab : a &lt; b) (hfc : ContinuousOn f (Set.Icc a b)) (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) : ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a)">exists_hasDerivAt_eq_slope</a> <span title="g : ℝ → ℝ">g</span> <span title="g' : ℝ → ℝ">g'</span> <span title="hba : b &lt; a">hba</span> <span title="hcont : ContinuousOn g (Set.Icc b a)">hcont</span>
      (<b>fun</b> <span title="t : ℝ">t</span> <span title="ht : t ∈ Set.Ioo b a">ht</span> =&gt; <span title="hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t">hd</span> <span title="t : ℝ">t</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L91" title="Set.Icc_subset_uIcc' {α : Type u_1} [Lattice α] {a b : α} : Set.Icc b a ⊆ Set.uIcc a b">Set.Icc_subset_uIcc'</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Basic.lean#L333" title="Set.Ioo_subset_Icc_self {α : Type u_1} [Preorder α] {a b : α} : Set.Ioo a b ⊆ Set.Icc a b">Set.Ioo_subset_Icc_self</a> <span title="ht : t ∈ Set.Ioo b a">ht</span>)))
    <i>-- case inr.inr</i>
    <i>-- c : ℝ</i>
    <i>-- hc : c ∈ Set.Ioo b a</i>
    <i>-- hc' : g' c = (g a - g b) / (a - b)</i>
    <i>-- ⊢ ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="c : ℝ">c</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/UnorderedInterval.lean#L91" title="Set.Icc_subset_uIcc' {α : Type u_1} [Lattice α] {a b : α} : Set.Icc b a ⊆ Set.uIcc a b">Set.Icc_subset_uIcc'</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Basic.lean#L333" title="Set.Ioo_subset_Icc_self {α : Type u_1} [Preorder α] {a b : α} : Set.Ioo a b ⊆ Set.Icc a b">Set.Ioo_subset_Icc_self</a> <span title="hc : c ∈ Set.Ioo b a">hc</span>), ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case inr.inr</i>
    <i>-- ⊢ g b - g a = g' c * (b - a)</i>
    rw [<span title="hc' : g' c = (g a - g b) / (a - b)">hc'</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L567" title="div_mul_eq_mul_div {α : Type u_1} [DivisionCommMonoid α] (a b c : α) : a / b * c = a * c / b">div_mul_eq_mul_div</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L352" title="eq_div_iff {G₀ : Type u_3} [GroupWithZero G₀] {a b c : G₀} (hb : b ≠ 0) : c = a / b ↔ c * b = a">eq_div_iff</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L762" title="sub_ne_zero {G : Type u_3} [AddGroup G] {a b : G} : a - b ≠ 0 ↔ a ≠ b">sub_ne_zero</a>.mpr <span title="hba : b &lt; a">hba</span>.ne')]
    <i>-- after rewriting with `hc'`:</i>
    <i>--   case inr.inr</i>
    <i>--   ⊢ g b - g a = (g a - g b) / (a - b) * (b - a)</i>
    <i>-- after rewriting with `div_mul_eq_mul_div`:</i>
    <i>--   case inr.inr</i>
    <i>--   ⊢ g b - g a = (g a - g b) * (b - a) / (a - b)</i>
    <i>-- after rewriting with `eq_div_iff (sub_ne_zero.mpr hba.ne')`:</i>
    <i>--   case inr.inr</i>
    <i>--   ⊢ (g b - g a) * (a - b) = (g a - g b) * (b - a)</i>
    ring
    <i>-- ✓ goal closed</i>

<b>end</b> Reals

<b>end</b> Nancago.Lang.ComplexAnalysis

<b>end</b>
</pre>

<sub>**About:** [`HasDerivR`](#decl-hasderivr "Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop") · **Uses:** [`hasDerivR_iff`](#decl-hasderivr-iff "Reals.hasDerivR_iff (g : ℝ → ℝ) (x d : ℝ) : HasDerivR g x d ↔ HasDerivAt g d x")<br>**Used by:** [`hasRealDiff_of_continuous_partials`](Ch01/S06_CauchyRiemann.md#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Prerequisites.lean`](../../../Nancago/Lang/ComplexAnalysis/Prerequisites.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
