<!-- Generated from Nancago/Lang/ComplexAnalysis/Prerequisites.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# What Lang assumes from calculus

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

<a id="contents"></a>

## Contents

  - [`Calculus`](#decl-calculus): **The calculus Lang assumes**, as an interface.
- [Consequences](#consequences)
  - [`sin_zero`](#decl-sin-zero): $`\sin 0 = 0`$ and $`\cos 0 = 1`$.
  - [`cos_pi`](#decl-cos-pi): $`\cos\pi = -1`$ and $`\sin\pi = 0`$: two quarter turns.
  - [`cos_two_pi`](#decl-cos-two-pi): $`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$: two half turns.
- [Today's implementation: Mathlib](#today-s-implementation-mathlib)
  - [`mathlibCalculus`](#decl-mathlibcalculus): Mathlib's real analysis implements the interface.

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

<details><summary><sub><code>cos</code> <b>Results about it</b> (9)</sub></summary>

<sub>[`re_expi`](Ch01/S02_PolarForm.md#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`polar`](#decl-calculus "Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1")</sub>

</details>

<sub>`sin` **Used to build:** [`expi`](Ch01/S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C")</sub>

<details><summary><sub><code>sin</code> <b>Results about it</b> (9)</sub></summary>

<sub>[`im_expi`](Ch01/S02_PolarForm.md#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1"), [`polar`](#decl-calculus "Calculus.polar [self : Calculus] (x y : ℝ) : ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

</details>

<sub>`exp` **Used to build:** [`cexp`](Ch01/S02_PolarForm.md#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C") · **Unfolded by:** [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z") · **Results about it:** [`exp_add`](#decl-calculus "Calculus.exp_add [self : Calculus] (x y : ℝ) : exp (x + y) = exp x * exp y")</sub>

<details><summary><sub><code>pi</code> <b>Results about it</b> (10)</sub></summary>

<sub>[`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

</details>

<sub>`cos_add` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1")</sub>

<sub>`sin_add` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ"), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<sub>`cos_sq_add_sin_sq` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ")<br>**Used by:** [`cabs_expi`](Ch01/S02_PolarForm.md#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1")</sub>

<sub>`cos_pi_div_two` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")</sub>

<sub>`sin_pi_div_two` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ")<br>**Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0")</sub>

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

<sub>`sin_zero` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1") · **Uses from Mathlib:** [`add_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94 "add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a"), [`mul_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293 "mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0")<br>**Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1"), [`cos_zero`](#decl-sin-zero "Calculus.cos_zero [Calculus] : cos 0 = 1")</sub>

<sub>`cos_zero` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_sq_add_sin_sq`](#decl-calculus "Calculus.cos_sq_add_sin_sq [self : Calculus] (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1"), [`sin_zero`](#decl-sin-zero "Calculus.sin_zero [Calculus] : sin 0 = 0") · **Uses from Mathlib:** [`add_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94 "add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a")<br>**Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero "LangComplex.expi_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi 0 = 1")</sub>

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

<sub>`cos_pi` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1") · **Uses from Mathlib:** [`add_halves`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L79 "add_halves {K : Type u_1} [DivisionSemiring K] [NeZero 2] (a : K) : a / 2 + a / 2 = a")<br>**Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

<sub>`sin_pi` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_pi_div_two`](#decl-calculus "Calculus.cos_pi_div_two [self : Calculus] : cos (pi / 2) = 0"), [`sin_pi_div_two`](#decl-calculus "Calculus.sin_pi_div_two [self : Calculus] : sin (pi / 2) = 1") · **Uses from Mathlib:** [`add_halves`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L79 "add_halves {K : Type u_1} [DivisionSemiring K] [NeZero 2] (a : K) : a / 2 + a / 2 = a")<br>**Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi pi = -1"), [`cos_two_pi`](#decl-cos-two-pi "Calculus.cos_two_pi [Calculus] : cos (2 * pi) = 1"), [`sin_two_pi`](#decl-cos-two-pi "Calculus.sin_two_pi [Calculus] : sin (2 * pi) = 0")</sub>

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

<b>end</b> Calculus
</pre>

<sub>`cos_two_pi` **About:** [`cos`](#decl-calculus "Calculus.cos [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`cos_add`](#decl-calculus "Calculus.cos_add [self : Calculus] (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0") · **Uses from Mathlib:** [`two_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L180 "two_mul {α : Type u} [NonAssocSemiring α] (n : α) : 2 * n = n + n")<br>**Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ")</sub>

<sub>`sin_two_pi` **About:** [`sin`](#decl-calculus "Calculus.sin [self : Calculus] : ℝ → ℝ"), [`pi`](#decl-calculus "Calculus.pi [self : Calculus] : ℝ") · **Uses:** [`sin_add`](#decl-calculus "Calculus.sin_add [self : Calculus] (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y"), [`cos_pi`](#decl-cos-pi "Calculus.cos_pi [Calculus] : cos pi = -1"), [`sin_pi`](#decl-cos-pi "Calculus.sin_pi [Calculus] : sin pi = 0") · **Uses from Mathlib:** [`two_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L180 "two_mul {α : Type u} [NonAssocSemiring α] (n : α) : 2 * n = n + n")<br>**Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi "LangComplex.expi_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (2 * pi) = 1"), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi "LangComplex.expi_add_two_pi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : expi (θ + 2 * pi) = expi θ")</sub>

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
  exp_add := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L207" title="Real.exp_add (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y">Real.exp_add</a>
  polar <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> := <b>by</b>
    <i>-- x y : ℝ</i>
    <i>-- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ</i>
    <b>have</b> <span title="hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖">hr</span> : √(<span title="x : ℝ">x</span> ^ 2 + <span title="y : ℝ">y</span> ^ 2) = ‖(<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟨x, y⟩</a> : ℂ)‖ := <b>by</b>
      rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L31" title="Complex.norm_def (z : ℂ) : ‖z‖ = √(Complex.normSq z)">Complex.norm_def</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L538" title="Complex.normSq_mk (x y : ℝ) : Complex.normSq { re := x, im := y } = x * x + y * y">Complex.normSq_mk</a>]
      <i>-- after rewriting with `Complex.norm_def`:</i>
      <i>--   ⊢ √(x ^ 2 + y ^ 2) = √(Complex.normSq { re := x, im := y })</i>
      <i>-- after rewriting with `Complex.normSq_mk`:</i>
      <i>--   ⊢ √(x ^ 2 + y ^ 2) = √(x * x + y * y)</i>
      ring_nf
    <i>-- hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖</i>
    <i>-- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩</a>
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

<b>end</b> Nancago.Lang.ComplexAnalysis

<b>end</b>
</pre>

<sub>**Built from:** [`Calculus`](#decl-calculus "Calculus : Type") · **Uses from Mathlib:** [`Real.cos_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L606 "Real.cos_add (x y : ℝ) : Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y"), [`Real.sin_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L593 "Real.sin_add (x y : ℝ) : Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y"), [`Real.cos_sq_add_sin_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L668 "Real.cos_sq_add_sin_sq (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1"), [`Real.cos_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L135 "Real.cos_pi_div_two : Real.cos (Real.pi / 2) = 0"), [`Real.sin_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L455 "Real.sin_pi_div_two : Real.sin (Real.pi / 2) = 1"), [`Real.exp_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L207 "Real.exp_add (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y"), [`Complex.norm_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L31 "Complex.norm_def (z : ℂ) : ‖z‖ = √(Complex.normSq z)"), [`Complex.normSq_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L538 "Complex.normSq_mk (x y : ℝ) : Complex.normSq { re := x, im := y } = x * x + y * y"), [`Exists.intro`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339 "Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p"), [`Complex.norm_mul_cos_arg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L67 "Complex.norm_mul_cos_arg (x : ℂ) : ‖x‖ * Real.cos x.arg = x.re"), [`Complex.norm_mul_sin_arg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L71 "Complex.norm_mul_sin_arg (x : ℂ) : ‖x‖ * Real.sin x.arg = x.im")<br>**Unfolded by:** [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z") · **Results about it:** [`expi_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)"), [`cexp_eq`](Ch01/S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Prerequisites.lean`](../../../Nancago/Lang/ComplexAnalysis/Prerequisites.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
