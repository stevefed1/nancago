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

```lean
module

public import Nancago.Lang.ComplexAnalysis.Ch01.S01_Definition
public import Nancago.Lang.ComplexAnalysis.Prerequisites
```

```lean
@[expose] public section

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Calculus

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus]
```

<sub>[↑ contents](#contents)</sub>

<a id="the-point-on-the-unit-circle-p-8"></a>

## The point $`e^{i\theta}`$ on the unit circle (p. 8)

Lang defines the *expression* $`e^{i\theta}`$. For now it is only notation: nothing yet
connects it to exponentials, and Theorem 2.1 will justify the name.

<a id="decl-expi"></a>

$`e^{i\theta} = \cos\theta + i\sin\theta`$.

```lean
noncomputable def expi (θ : ℝ) : C := (cos θ : C) + (sin θ : C) * i
```

<sub>**Uses:** [`i`](S01_Definition.md#decl-langcomplex), [`cos`](../Prerequisites.md#decl-calculus), [`sin`](../Prerequisites.md#decl-calculus) · **Used by:** [`cexp`](#decl-cexp)</sub>

<a id="decl-re-expi"></a>

$`e^{i\theta}`$ has real part $`\cos\theta`$ and imaginary part $`\sin\theta`$.

```lean
theorem re_expi (θ : ℝ) : re (expi θ : C) = cos θ := re_repr _ _

theorem im_expi (θ : ℝ) : im (expi θ : C) = sin θ := im_repr _ _
```

<sub>`re_expi` **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr) · **Used by:** [`cabs_expi`](#decl-cabs-expi)<br>`im_expi` **Uses:** [`im_repr`](S01_Definition.md#decl-eq-of-repr) · **Used by:** [`cabs_expi`](#decl-cabs-expi)</sub>

<a id="decl-cabs-expi"></a>

$`e^{i\theta}`$ lies on the unit circle: $`\lvert e^{i\theta}\rvert = 1`$, because
$`\cos^2\theta + \sin^2\theta = 1`$.

```lean
theorem cabs_expi (θ : ℝ) : cabs (expi θ : C) = 1 := by
  -- C : Type u_1
  -- θ : ℝ
  -- ⊢ cabs (expi θ) = 1
  rw [cabs, re_expi, im_expi, cos_sq_add_sin_sq, Real.sqrt_one]
  -- after rewriting with `cabs`:
  --   ⊢ √(re (expi θ) ^ 2 + im (expi θ) ^ 2) = 1
  -- after rewriting with `re_expi`:
  --   ⊢ √(cos θ ^ 2 + im (expi θ) ^ 2) = 1
  -- after rewriting with `im_expi`:
  --   ⊢ √(cos θ ^ 2 + sin θ ^ 2) = 1
  -- after rewriting with `cos_sq_add_sin_sq`:
  --   ⊢ √1 = 1
  -- after rewriting with `Real.sqrt_one`:
  --   ⊢ 1 = 1
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`re_expi`](#decl-re-expi), [`im_expi`](#decl-re-expi), [`cos_sq_add_sin_sq`](../Prerequisites.md#decl-calculus)</sub>

Lang's examples (p. 9): $`e^{i\pi} = -1`$, $`e^{2\pi i} = 1`$, $`e^{i\pi/2} = i`$. Each
is a value of $`\cos`$ and $`\sin`$ that `Calculus` provides or derives.

<a id="decl-expi-pi"></a>

```lean
theorem expi_pi : (expi pi : C) = -1 := by
  -- C : Type u_1
  -- ⊢ expi pi = -1
  rw [expi, cos_pi, sin_pi]
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos pi) + ↑(sin pi) * i = -1
  -- after rewriting with `cos_pi`:
  --   ⊢ ↑(-1) + ↑(sin pi) * i = -1
  -- after rewriting with `sin_pi`:
  --   ⊢ ↑(-1) + ↑0 * i = -1
  push_cast
  -- ⊢ -1 + 0 * i = -1
  ring
  -- ✓ goal closed

theorem expi_two_pi : (expi (2 * pi) : C) = 1 := by
  -- C : Type u_1
  -- ⊢ expi (2 * pi) = 1
  rw [expi, cos_two_pi, sin_two_pi]
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos (2 * pi)) + ↑(sin (2 * pi)) * i = 1
  -- after rewriting with `cos_two_pi`:
  --   ⊢ ↑1 + ↑(sin (2 * pi)) * i = 1
  -- after rewriting with `sin_two_pi`:
  --   ⊢ ↑1 + ↑0 * i = 1
  push_cast
  -- ⊢ 1 + 0 * i = 1
  ring
  -- ✓ goal closed

theorem expi_pi_div_two : (expi (pi / 2) : C) = i := by
  -- C : Type u_1
  -- ⊢ expi (pi / 2) = i
  rw [expi, cos_pi_div_two, sin_pi_div_two]
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos (pi / 2)) + ↑(sin (pi / 2)) * i = i
  -- after rewriting with `cos_pi_div_two`:
  --   ⊢ ↑0 + ↑(sin (pi / 2)) * i = i
  -- after rewriting with `sin_pi_div_two`:
  --   ⊢ ↑0 + ↑1 * i = i
  push_cast
  -- ⊢ 0 + 1 * i = i
  ring
  -- ✓ goal closed
```

<sub>`expi_pi` **Uses:** [`cos_pi`](../Prerequisites.md#decl-cos-pi), [`sin_pi`](../Prerequisites.md#decl-cos-pi)<br>`expi_two_pi` **Uses:** [`cos_two_pi`](../Prerequisites.md#decl-cos-two-pi), [`sin_two_pi`](../Prerequisites.md#decl-cos-two-pi)<br>`expi_pi_div_two` **Uses:** [`cos_pi_div_two`](../Prerequisites.md#decl-calculus), [`sin_pi_div_two`](../Prerequisites.md#decl-calculus)</sub>

<a id="decl-expi-add-two-pi"></a>

$`e^{i(\theta + 2\pi)} = e^{i\theta}`$: by the addition formulas, since
$`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$.

```lean
theorem expi_add_two_pi (θ : ℝ) : (expi (θ + 2 * pi) : C) = expi θ := by
  -- C : Type u_1
  -- θ : ℝ
  -- ⊢ expi (θ + 2 * pi) = expi θ
  rw [expi, expi, cos_add, sin_add, cos_two_pi, sin_two_pi]
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos (θ + 2 * pi)) + ↑(sin (θ + 2 * pi)) * i = expi θ
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos (θ + 2 * pi)) + ↑(sin (θ + 2 * pi)) * i = ↑(cos θ) + ↑(sin θ) * i
  -- after rewriting with `cos_add`:
  --   ⊢ ↑(cos θ * cos (2 * pi) - sin θ * sin (2 * pi)) + ↑(sin (θ + 2 * pi)) * i =
  --       ↑(cos θ) + ↑(sin θ) * i
  -- after rewriting with `sin_add`:
  --   ⊢ ↑(cos θ * cos (2 * pi) - sin θ * sin (2 * pi)) +
  --         ↑(sin θ * cos (2 * pi) + cos θ * sin (2 * pi)) * i =
  --       ↑(cos θ) + ↑(sin θ) * i
  -- after rewriting with `cos_two_pi`:
  --   ⊢ ↑(cos θ * 1 - sin θ * sin (2 * pi)) + ↑(sin θ * 1 + cos θ * sin (2 * pi)) * i =
  --       ↑(cos θ) + ↑(sin θ) * i
  -- after rewriting with `sin_two_pi`:
  --   ⊢ ↑(cos θ * 1 - sin θ * 0) + ↑(sin θ * 1 + cos θ * 0) * i = ↑(cos θ) + ↑(sin θ) * i
  ring_nf
  -- ✓ goal closed
```

<sub>**Uses:** [`cos_add`](../Prerequisites.md#decl-calculus), [`sin_add`](../Prerequisites.md#decl-calculus), [`cos_two_pi`](../Prerequisites.md#decl-cos-two-pi), [`sin_two_pi`](../Prerequisites.md#decl-cos-two-pi)</sub>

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

```lean
theorem polar_form (z : C) : ∃ θ : ℝ, z = (cabs z : C) * expi θ := by
  -- C : Type u_1
  -- z : C
  -- ⊢ ∃ θ, z = ↑(cabs z) * expi θ
  obtain ⟨x, y, rfl⟩ := exists_repr z
  -- x y : ℝ
  -- ⊢ ∃ θ, ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ
  obtain ⟨θ, hx, hy⟩ := polar x y
  -- x y θ : ℝ
  -- hx : x = √(x ^ 2 + y ^ 2) * cos θ
  -- hy : y = √(x ^ 2 + y ^ 2) * sin θ
  -- ⊢ ∃ θ, ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ
  refine ⟨θ, ?_⟩
  -- ⊢ ↑x + ↑y * i = ↑(cabs (↑x + ↑y * i)) * expi θ
  rw [cabs, re_repr, im_repr, expi]
  -- after rewriting with `cabs`:
  --   ⊢ ↑x + ↑y * i = ↑√(re (↑x + ↑y * i) ^ 2 + im (↑x + ↑y * i) ^ 2) * expi θ
  -- after rewriting with `re_repr`:
  --   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + im (↑x + ↑y * i) ^ 2) * expi θ
  -- after rewriting with `im_repr`:
  --   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + y ^ 2) * expi θ
  -- after rewriting with `expi`:
  --   ⊢ ↑x + ↑y * i = ↑√(x ^ 2 + y ^ 2) * (↑(cos θ) + ↑(sin θ) * i)
  calc (x : C) + (y : C) * i
      = ((√(x ^ 2 + y ^ 2) * cos θ : ℝ) : C) + ((√(x ^ 2 + y ^ 2) * sin θ : ℝ) : C) * i := by
        rw [← hx, ← hy]
        -- after rewriting with `← hx`:
        --   ⊢ ↑x + ↑y * i = ↑x + ↑(√(x ^ 2 + y ^ 2) * sin θ) * i
        -- after rewriting with `← hy`:
        --   ⊢ ↑x + ↑y * i = ↑x + ↑y * i
        -- ✓ goal closed (`rw` finishes by trying `rfl`)
    _ = (√(x ^ 2 + y ^ 2) : C) * ((cos θ : C) + (sin θ : C) * i) := by
        push_cast
        -- ⊢ ↑√(x ^ 2 + y ^ 2) * ↑(cos θ) + ↑√(x ^ 2 + y ^ 2) * ↑(sin θ) * i =
        --     ↑√(x ^ 2 + y ^ 2) * (↑(cos θ) + ↑(sin θ) * i)
        ring
  -- ✓ goal closed
```

<sub>**Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr), [`re_repr`](S01_Definition.md#decl-eq-of-repr), [`im_repr`](S01_Definition.md#decl-eq-of-repr), [`polar`](../Prerequisites.md#decl-calculus)</sub>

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

```lean
theorem expi_add (θ φ : ℝ) : (expi θ : C) * expi φ = expi (θ + φ) := by
  -- C : Type u_1
  -- θ φ : ℝ
  -- ⊢ expi θ * expi φ = expi (θ + φ)
  rw [expi, expi, expi, cos_add, sin_add, mul_repr, add_comm (sin θ * cos φ)]
  -- after rewriting with `expi`:
  --   ⊢ (↑(cos θ) + ↑(sin θ) * i) * expi φ = expi (θ + φ)
  -- after rewriting with `expi`:
  --   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) = expi (θ + φ)
  -- after rewriting with `expi`:
  --   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =
  --       ↑(cos (θ + φ)) + ↑(sin (θ + φ)) * i
  -- after rewriting with `cos_add`:
  --   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =
  --       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin (θ + φ)) * i
  -- after rewriting with `sin_add`:
  --   ⊢ (↑(cos θ) + ↑(sin θ) * i) * (↑(cos φ) + ↑(sin φ) * i) =
  --       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin θ * cos φ + cos θ * sin φ) * i
  -- after rewriting with `mul_repr`:
  --   ⊢ ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i =
  --       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(sin θ * cos φ + cos θ * sin φ) * i
  -- after rewriting with `add_comm (sin θ * cos φ)`:
  --   ⊢ ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i =
  --       ↑(cos θ * cos φ - sin θ * sin φ) + ↑(cos θ * sin φ + sin θ * cos φ) * i
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`mul_repr`](S01_Definition.md#decl-mul-repr), [`cos_add`](../Prerequisites.md#decl-calculus), [`sin_add`](../Prerequisites.md#decl-calculus) · **Used by:** [`cexp_add`](#decl-cexp-add), [`polar_mul`](#decl-polar-mul), [`expi_pow`](#decl-expi-pow)</sub>

<a id="decl-expi-zero"></a>

$`e^{i \cdot 0} = 1`$.

```lean
theorem expi_zero : (expi 0 : C) = 1 := by
  -- C : Type u_1
  -- ⊢ expi 0 = 1
  rw [expi, cos_zero, sin_zero]
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos 0) + ↑(sin 0) * i = 1
  -- after rewriting with `cos_zero`:
  --   ⊢ ↑1 + ↑(sin 0) * i = 1
  -- after rewriting with `sin_zero`:
  --   ⊢ ↑1 + ↑0 * i = 1
  push_cast
  -- ⊢ 1 + 0 * i = 1
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`sin_zero`](../Prerequisites.md#decl-sin-zero), [`cos_zero`](../Prerequisites.md#decl-sin-zero) · **Used by:** [`expi_pow`](#decl-expi-pow)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-complex-exponential-p-10"></a>

## The complex exponential (p. 10)

"Theorem 2.1 justifies our notation, by showing that the exponential of complex numbers
satisfies the same formal rule as the exponential of real numbers." Lang now defines
$`e^\alpha`$ for every complex $`\alpha = a_1 + ia_2`$.

<a id="decl-cexp"></a>

$`e^{\alpha} = e^{a_1} e^{i a_2}`$, where $`\alpha = a_1 + i a_2`$.

```lean
noncomputable def cexp (α : C) : C := (exp (re α) : C) * expi (im α)
```

<sub>**Uses:** [`re`](S01_Definition.md#decl-re), [`im`](S01_Definition.md#decl-im), [`expi`](#decl-expi), [`exp`](../Prerequisites.md#decl-calculus)</sub>

Lang's example: $`e^{2 + 3i} = e^2 e^{3i}`$.

```lean
example : cexp ((2 : C) + 3 * i) = (exp 2 : C) * expi 3 := by
  -- C : Type u_1
  -- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3
  have h := re_repr (C := C) 2 3
  -- h : re (↑2 + ↑3 * i) = 2
  -- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3
  have h' := im_repr (C := C) 2 3
  -- h' : im (↑2 + ↑3 * i) = 3
  -- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3
  push_cast at h h'
  -- h : re (2 + 3 * i) = 2
  -- h' : im (2 + 3 * i) = 3
  -- ⊢ cexp (2 + 3 * i) = ↑(exp 2) * expi 3
  rw [cexp, h, h']
  -- after rewriting with `cexp`:
  --   ⊢ ↑(exp (re (2 + 3 * i))) * expi (im (2 + 3 * i)) = ↑(exp 2) * expi 3
  -- after rewriting with `h`:
  --   ⊢ ↑(exp 2) * expi (im (2 + 3 * i)) = ↑(exp 2) * expi 3
  -- after rewriting with `h'`:
  --   ⊢ ↑(exp 2) * expi 3 = ↑(exp 2) * expi 3
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<a id="decl-cexp-add"></a>

**Theorem 2.2.** $`e^{\alpha + \beta} = e^{\alpha} e^{\beta}`$.

*Proof (Lang).* Let $`\alpha = a_1 + ia_2`$ and $`\beta = b_1 + ib_2`$. Then
$`e^{\alpha+\beta} = e^{a_1 + b_1} e^{i(a_2 + b_2)} = e^{a_1}e^{b_1}e^{ia_2}e^{ib_2}`$,
using $`e^{x+y} = e^x e^y`$ for real numbers and Theorem 2.1. Rearranged, this is
$`e^\alpha e^\beta`$.

```lean
theorem cexp_add (α β : C) : cexp (α + β) = cexp α * cexp β := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ cexp (α + β) = cexp α * cexp β
  obtain ⟨a₁, a₂, rfl⟩ := exists_repr α
  -- β : C
  -- a₁ a₂ : ℝ
  -- ⊢ cexp (↑a₁ + ↑a₂ * i + β) = cexp (↑a₁ + ↑a₂ * i) * cexp β
  obtain ⟨b₁, b₂, rfl⟩ := exists_repr β
  -- a₁ a₂ b₁ b₂ : ℝ
  -- ⊢ cexp (↑a₁ + ↑a₂ * i + (↑b₁ + ↑b₂ * i)) = cexp (↑a₁ + ↑a₂ * i) * cexp (↑b₁ + ↑b₂ * i)
  rw [cexp, cexp, cexp, add_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr,
    exp_add, ← expi_add]
  -- ⊢ ↑(exp a₁ * exp b₁) * (expi a₂ * expi b₂) = ↑(exp a₁) * expi a₂ * (↑(exp b₁) * expi b₂)
  push_cast
  -- ⊢ ↑(exp a₁) * ↑(exp b₁) * (expi a₂ * expi b₂) =
  --     ↑(exp a₁) * expi a₂ * (↑(exp b₁) * expi b₂)
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr), [`re_repr`](S01_Definition.md#decl-eq-of-repr), [`im_repr`](S01_Definition.md#decl-eq-of-repr), [`add_repr`](S01_Definition.md#decl-add-repr), [`expi_add`](#decl-expi-add), [`exp_add`](../Prerequisites.md#decl-calculus)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="multiplying-in-polar-form-p-11"></a>

## Multiplying in polar form (p. 11)

"To find the product $`z_1z_2`$, we multiply the absolute values and add the angles."

<a id="decl-polar-mul"></a>

$`r_1e^{i\theta_1} \cdot r_2e^{i\theta_2} = r_1r_2\,e^{i(\theta_1+\theta_2)}`$.

```lean
theorem polar_mul (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : C) * expi θ₁) * ((r₂ : C) * expi θ₂) = ((r₁ * r₂ : ℝ) : C) * expi (θ₁ + θ₂) := by
  -- C : Type u_1
  -- r₁ r₂ θ₁ θ₂ : ℝ
  -- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * expi (θ₁ + θ₂)
  rw [← expi_add]
  -- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑(r₁ * r₂) * (expi θ₁ * expi θ₂)
  push_cast
  -- ⊢ ↑r₁ * expi θ₁ * (↑r₂ * expi θ₂) = ↑r₁ * ↑r₂ * (expi θ₁ * expi θ₂)
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`expi_add`](#decl-expi-add)</sub>

Lang's two examples use powers, $`(e^{i\theta})^n = e^{in\theta}`$. This is
Theorem 2.1 applied $`n`$ times (de Moivre's formula). Lang uses it without comment.

<a id="decl-expi-pow"></a>

**De Moivre.** $`(e^{i\theta})^n = e^{in\theta}`$, by induction on $`n`$ using
Theorem 2.1.

```lean
theorem expi_pow (θ : ℝ) (n : ℕ) : (expi θ : C) ^ n = expi (n * θ) := by
  -- C : Type u_1
  -- θ : ℝ
  -- n : ℕ
  -- ⊢ expi θ ^ n = expi (↑n * θ)
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, expi_zero]
    -- after rewriting with `pow_zero`:
    --   case zero
    --   ⊢ 1 = expi (↑0 * θ)
    -- after rewriting with `Nat.cast_zero`:
    --   case zero
    --   ⊢ 1 = expi (0 * θ)
    -- after rewriting with `zero_mul`:
    --   case zero
    --   ⊢ 1 = expi 0
    -- after rewriting with `expi_zero`:
    --   case zero
    --   ⊢ 1 = 1
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  | succ n ih =>
    rw [pow_succ, ih, expi_add]
    -- after rewriting with `pow_succ`:
    --   case succ
    --   ⊢ expi θ ^ n * expi θ = expi (↑(n + 1) * θ)
    -- after rewriting with `ih`:
    --   case succ
    --   ⊢ expi (↑n * θ) * expi θ = expi (↑(n + 1) * θ)
    -- after rewriting with `expi_add`:
    --   case succ
    --   ⊢ expi (↑n * θ + θ) = expi (↑(n + 1) * θ)
    congr 1
    -- case succ
    -- ⊢ ↑n * θ + θ = ↑(n + 1) * θ
    push_cast
    -- case succ
    -- ⊢ ↑n * θ + θ = (↑n + 1) * θ
    ring
  -- ✓ goal closed
```

<sub>**Uses:** [`expi_add`](#decl-expi-add), [`expi_zero`](#decl-expi-zero)</sub>

**Example 1.** A complex number whose square is $`4e^{i\pi/2}`$: $`z = 2e^{i\pi/4}`$.

```lean
example : ((2 : C) * expi (pi / 4)) ^ 2 = 4 * expi (pi / 2) := by
  -- C : Type u_1
  -- ⊢ (2 * expi (pi / 4)) ^ 2 = 4 * expi (pi / 2)
  rw [mul_pow, expi_pow]
  -- after rewriting with `mul_pow`:
  --   ⊢ 2 ^ 2 * expi (pi / 4) ^ 2 = 4 * expi (pi / 2)
  -- after rewriting with `expi_pow`:
  --   ⊢ 2 ^ 2 * expi (↑2 * (pi / 4)) = 4 * expi (pi / 2)
  norm_num
  -- ⊢ 4 * expi (2 * (pi / 4)) = 4 * expi (pi / 2)
  ring_nf
  -- ✓ goal closed
```

**Example 2.** For a positive integer $`n`$, $`w = e^{i\pi/2n}`$ satisfies
$`w^n = e^{i\pi/2}`$.

```lean
example (n : ℕ) (hn : 0 < n) : (expi (pi / (2 * n)) : C) ^ n = expi (pi / 2) := by
  -- C : Type u_1
  -- n : ℕ
  -- hn : 0 < n
  -- ⊢ expi (pi / (2 * ↑n)) ^ n = expi (pi / 2)
  rw [expi_pow]
  -- ⊢ expi (↑n * (pi / (2 * ↑n))) = expi (pi / 2)
  congr 1
  -- ⊢ ↑n * (pi / (2 * ↑n)) = pi / 2
  field_simp
  -- ✓ goal closed
```

**Warning (p. 11).** Lang does not define the logarithm yet. Since
$`e^{2\pi i k} = 1`$ for every integer $`k`$, "$`z = \log w`$" can only be defined up to adding
an integer multiple of $`2\pi i`$. He returns to it in Chapter II §3, Chapter II §5 and
Chapter III §6.

```lean
end LangComplex
```

<sub>[↑ contents](#contents)</sub>

<a id="mathlib-s-view"></a>

## Mathlib's view

In Mathlib's `ℂ`, with Mathlib's calculus, Lang's $`e^{i\theta}`$ and $`e^\alpha`$ are
Mathlib's `Complex.exp`. Mathlib defines the exponential for all complex numbers at once,
by its power series, and *proves* $`e^{x+iy} = e^x(\cos y + i \sin y)`$. Lang's definition
is that formula.

<a id="decl-expi-eq"></a>

```lean
namespace LangComplex

theorem expi_eq (θ : ℝ) : (expi θ : ℂ) = Complex.exp (Complex.ofReal θ * Complex.I) := by
  -- θ : ℝ
  -- ⊢ expi θ = Complex.exp (↑θ * Complex.I)
  rw [Complex.exp_mul_I, expi, i_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  -- after rewriting with `Complex.exp_mul_I`:
  --   ⊢ expi θ = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I
  -- after rewriting with `expi`:
  --   ⊢ ↑(cos θ) + ↑(sin θ) * i = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I
  -- after rewriting with `i_eq`:
  --   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = Complex.cos ↑θ + Complex.sin ↑θ * Complex.I
  -- after rewriting with `← Complex.ofReal_cos`:
  --   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = ↑(Real.cos θ) + Complex.sin ↑θ * Complex.I
  -- after rewriting with `← Complex.ofReal_sin`:
  --   ⊢ ↑(cos θ) + ↑(sin θ) * Complex.I = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I
  rfl
  -- ✓ goal closed

theorem cexp_eq (z : ℂ) : cexp z = Complex.exp z := by
  -- z : ℂ
  -- ⊢ cexp z = Complex.exp z
  rw [cexp, expi_eq, coe_eq, re_eq, im_eq]
  -- after rewriting with `cexp`:
  --   ⊢ ↑(exp (re z)) * expi (im z) = Complex.exp z
  -- after rewriting with `expi_eq`:
  --   ⊢ ↑(exp (re z)) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z
  -- after rewriting with `coe_eq`:
  --   ⊢ ↑(exp (re z)) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z
  -- after rewriting with `re_eq`:
  --   ⊢ ↑(exp z.re) * Complex.exp (↑(im z) * Complex.I) = Complex.exp z
  -- after rewriting with `im_eq`:
  --   ⊢ ↑(exp z.re) * Complex.exp (↑z.im * Complex.I) = Complex.exp z
  change Complex.ofReal (Real.exp z.re) * _ = _
  -- ⊢ ↑(Real.exp z.re) * Complex.exp (↑z.im * Complex.I) = Complex.exp z
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  -- after rewriting with `Complex.ofReal_exp`:
  --   ⊢ Complex.exp ↑z.re * Complex.exp (↑z.im * Complex.I) = Complex.exp z
  -- after rewriting with `← Complex.exp_add`:
  --   ⊢ Complex.exp (↑z.re + ↑z.im * Complex.I) = Complex.exp z
  exact congrArg Complex.exp (Complex.re_add_im z)
  -- ✓ goal closed
```

<sub>`expi_eq` **Uses:** [`i_eq`](S01_Definition.md#decl-i-eq) · **Used by:** [`cexp_eq`](#decl-expi-eq)<br>`cexp_eq` **Uses:** [`coe_eq`](S01_Definition.md#decl-coe-eq), [`re_eq`](S01_Definition.md#decl-coe-eq), [`im_eq`](S01_Definition.md#decl-coe-eq), [`expi_eq`](#decl-expi-eq)</sub>

So Theorem 2.2, proved from Lang's axioms and the calculus interface, gives Mathlib's
`Complex.exp_add`.

```lean
example (z w : ℂ) : Complex.exp (z + w) = Complex.exp z * Complex.exp w := by
  -- z w : ℂ
  -- ⊢ Complex.exp (z + w) = Complex.exp z * Complex.exp w
  simpa only [cexp_eq] using cexp_add z w
  -- ✓ goal closed

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
```

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S02_PolarForm.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S02_PolarForm.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
