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

```lean
module

public import Mathlib
```

```lean
@[expose] public section

-- `Calculus` has no parameters, so results assume `[Calculus]` with no free variables.
-- That is the point (they hold for every implementation), so silence the linter that
-- suggests choosing one global instance instead.
set_option linter.concreteInstances false

namespace Nancago.Lang.ComplexAnalysis
```

<a id="decl-calculus"></a>

**The calculus Lang assumes**, as an interface. Each field is a fact from a first
course in calculus.

```lean
class Calculus where
  cos : ℝ → ℝ
  sin : ℝ → ℝ
  exp : ℝ → ℝ
  pi : ℝ
  -- the addition formulas
  cos_add : ∀ x y, cos (x + y) = cos x * cos y - sin x * sin y
  sin_add : ∀ x y, sin (x + y) = sin x * cos y + cos x * sin y
  -- the point (cos θ, sin θ) lies on the unit circle
  cos_sq_add_sin_sq : ∀ x, cos x ^ 2 + sin x ^ 2 = 1
  -- a quarter turn: cos (π/2) = 0, sin (π/2) = 1
  cos_pi_div_two : cos (pi / 2) = 0
  sin_pi_div_two : sin (pi / 2) = 1
  -- e^(x + y) = e^x e^y
  exp_add : ∀ x y, exp (x + y) = exp x * exp y
  -- polar coordinates: every point (x, y) is (r cos θ, r sin θ) for some angle θ,
  -- where r = √(x² + y²)
  polar : ∀ x y : ℝ, ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ

namespace Calculus

variable [Calculus]
```

<sub>`Calculus` **Used by:** [`mathlibCalculus`](#decl-mathlibcalculus)<br>`cos` **Used by:** [`expi`](Ch01/S02_PolarForm.md#decl-expi)<br>`sin` **Used by:** [`expi`](Ch01/S02_PolarForm.md#decl-expi)<br>`exp` **Used by:** [`cexp`](Ch01/S02_PolarForm.md#decl-cexp)<br>`cos_add` **Used by:** [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add), [`sin_zero`](#decl-sin-zero), [`cos_zero`](#decl-sin-zero), [`cos_pi`](#decl-cos-pi), [`cos_two_pi`](#decl-cos-two-pi)<br>`sin_add` **Used by:** [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi), [`expi_add`](Ch01/S02_PolarForm.md#decl-expi-add), [`sin_zero`](#decl-sin-zero), [`sin_pi`](#decl-cos-pi), [`sin_two_pi`](#decl-cos-two-pi)<br>`cos_sq_add_sin_sq` **Used by:** [`cabs_expi`](Ch01/S02_PolarForm.md#decl-cabs-expi), [`sin_zero`](#decl-sin-zero), [`cos_zero`](#decl-sin-zero)<br>`cos_pi_div_two` **Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi), [`cos_pi`](#decl-cos-pi), [`sin_pi`](#decl-cos-pi)<br>`sin_pi_div_two` **Used by:** [`expi_pi_div_two`](Ch01/S02_PolarForm.md#decl-expi-pi), [`cos_pi`](#decl-cos-pi), [`sin_pi`](#decl-cos-pi)<br>`exp_add` **Used by:** [`cexp_add`](Ch01/S02_PolarForm.md#decl-cexp-add)<br>`polar` **Used by:** [`polar_form`](Ch01/S02_PolarForm.md#decl-polar-form)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="consequences"></a>

## Consequences

Facts that follow from the interface, so need not be assumed.

<a id="decl-sin-zero"></a>

$`\sin 0 = 0`$ and $`\cos 0 = 1`$. From $`\theta = 0 + 0`$ the addition formulas give
$`s = 2sc`$ and $`c = c^2 - s^2`$, where $`c = \cos 0`$, $`s = \sin 0`$, and $`c^2 + s^2 = 1`$.
If $`s \ne 0`$ then $`c = 1/2`$, and then $`c = c^2 - s^2 = 2c^2 - 1 = -1/2`$, which is absurd.
So $`s = 0`$, hence $`c^2 = 1`$ and $`c = c^2 - s^2 = 1`$.

```lean
theorem sin_zero : sin 0 = 0 := by
  -- ⊢ sin 0 = 0
  have hs := sin_add 0 0
  -- hs : sin (0 + 0) = sin 0 * cos 0 + cos 0 * sin 0
  -- ⊢ sin 0 = 0
  have hc := cos_add 0 0
  -- hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0
  -- ⊢ sin 0 = 0
  have h1 := cos_sq_add_sin_sq 0
  -- h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1
  -- ⊢ sin 0 = 0
  simp only [add_zero] at hs hc
  -- hs : sin 0 = sin 0 * cos 0 + cos 0 * sin 0
  -- hc : cos 0 = cos 0 * cos 0 - sin 0 * sin 0
  -- ⊢ sin 0 = 0
  by_contra h
  -- h : ¬sin 0 = 0
  -- ⊢ False
  have half : cos 0 = 1 / 2 := by
    have : sin 0 * (2 * cos 0 - 1) = 0 := by linear_combination -hs
    -- this : sin 0 * (2 * cos 0 - 1) = 0
    -- ⊢ cos 0 = 1 / 2
    have := (mul_eq_zero.mp this).resolve_left h
    -- this✝ : sin 0 * (2 * cos 0 - 1) = 0
    -- this : 2 * cos 0 - 1 = 0
    -- ⊢ cos 0 = 1 / 2
    linarith only [this]
  -- half : cos 0 = 1 / 2
  -- ⊢ False
  nlinarith [hc, h1, half]
  -- ✓ goal closed

theorem cos_zero : cos 0 = 1 := by
  -- ⊢ cos 0 = 1
  have hc := cos_add 0 0
  -- hc : cos (0 + 0) = cos 0 * cos 0 - sin 0 * sin 0
  -- ⊢ cos 0 = 1
  have h1 := cos_sq_add_sin_sq 0
  -- h1 : cos 0 ^ 2 + sin 0 ^ 2 = 1
  -- ⊢ cos 0 = 1
  simp only [add_zero, sin_zero] at hc h1
  -- hc : cos 0 = cos 0 * cos 0 - 0 * 0
  -- h1 : cos 0 ^ 2 + 0 ^ 2 = 1
  -- ⊢ cos 0 = 1
  linear_combination hc + h1
  -- ✓ goal closed
```

<sub>`sin_zero` **Uses:** [`cos_add`](#decl-calculus), [`sin_add`](#decl-calculus), [`cos_sq_add_sin_sq`](#decl-calculus) · **Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero), [`cos_zero`](#decl-sin-zero)<br>`cos_zero` **Uses:** [`cos_add`](#decl-calculus), [`cos_sq_add_sin_sq`](#decl-calculus), [`sin_zero`](#decl-sin-zero) · **Used by:** [`expi_zero`](Ch01/S02_PolarForm.md#decl-expi-zero)</sub>

<a id="decl-cos-pi"></a>

$`\cos\pi = -1`$ and $`\sin\pi = 0`$: two quarter turns.

```lean
theorem cos_pi : cos pi = -1 := by
  -- ⊢ cos pi = -1
  have h := cos_add (pi / 2) (pi / 2)
  -- h : cos (pi / 2 + pi / 2) = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)
  -- ⊢ cos pi = -1
  rw [add_halves, cos_pi_div_two, sin_pi_div_two] at h
  -- after rewriting with `add_halves`:
  --   h : cos pi = cos (pi / 2) * cos (pi / 2) - sin (pi / 2) * sin (pi / 2)
  --   ⊢ cos pi = -1
  -- after rewriting with `cos_pi_div_two`:
  --   h : cos pi = 0 * 0 - sin (pi / 2) * sin (pi / 2)
  --   ⊢ cos pi = -1
  -- after rewriting with `sin_pi_div_two`:
  --   h : cos pi = 0 * 0 - 1 * 1
  --   ⊢ cos pi = -1
  linarith only [h]
  -- ✓ goal closed

theorem sin_pi : sin pi = 0 := by
  -- ⊢ sin pi = 0
  have h := sin_add (pi / 2) (pi / 2)
  -- h : sin (pi / 2 + pi / 2) = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)
  -- ⊢ sin pi = 0
  rw [add_halves, cos_pi_div_two, sin_pi_div_two] at h
  -- after rewriting with `add_halves`:
  --   h : sin pi = sin (pi / 2) * cos (pi / 2) + cos (pi / 2) * sin (pi / 2)
  --   ⊢ sin pi = 0
  -- after rewriting with `cos_pi_div_two`:
  --   h : sin pi = sin (pi / 2) * 0 + 0 * sin (pi / 2)
  --   ⊢ sin pi = 0
  -- after rewriting with `sin_pi_div_two`:
  --   h : sin pi = 1 * 0 + 0 * 1
  --   ⊢ sin pi = 0
  linarith only [h]
  -- ✓ goal closed
```

<sub>`cos_pi` **Uses:** [`cos_add`](#decl-calculus), [`cos_pi_div_two`](#decl-calculus), [`sin_pi_div_two`](#decl-calculus) · **Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi), [`cos_two_pi`](#decl-cos-two-pi), [`sin_two_pi`](#decl-cos-two-pi)<br>`sin_pi` **Uses:** [`sin_add`](#decl-calculus), [`cos_pi_div_two`](#decl-calculus), [`sin_pi_div_two`](#decl-calculus) · **Used by:** [`expi_pi`](Ch01/S02_PolarForm.md#decl-expi-pi), [`cos_two_pi`](#decl-cos-two-pi), [`sin_two_pi`](#decl-cos-two-pi)</sub>

<a id="decl-cos-two-pi"></a>

$`\cos 2\pi = 1`$ and $`\sin 2\pi = 0`$: two half turns.

```lean
theorem cos_two_pi : cos (2 * pi) = 1 := by
  -- ⊢ cos (2 * pi) = 1
  have h := cos_add pi pi
  -- h : cos (pi + pi) = cos pi * cos pi - sin pi * sin pi
  -- ⊢ cos (2 * pi) = 1
  rw [cos_pi, sin_pi, ← two_mul] at h
  -- after rewriting with `cos_pi`:
  --   h : cos (pi + pi) = -1 * -1 - sin pi * sin pi
  --   ⊢ cos (2 * pi) = 1
  -- after rewriting with `sin_pi`:
  --   h : cos (pi + pi) = -1 * -1 - 0 * 0
  --   ⊢ cos (2 * pi) = 1
  -- after rewriting with `← two_mul`:
  --   h : cos (2 * pi) = -1 * -1 - 0 * 0
  --   ⊢ cos (2 * pi) = 1
  linarith only [h]
  -- ✓ goal closed

theorem sin_two_pi : sin (2 * pi) = 0 := by
  -- ⊢ sin (2 * pi) = 0
  have h := sin_add pi pi
  -- h : sin (pi + pi) = sin pi * cos pi + cos pi * sin pi
  -- ⊢ sin (2 * pi) = 0
  rw [cos_pi, sin_pi, ← two_mul] at h
  -- after rewriting with `cos_pi`:
  --   h : sin (pi + pi) = sin pi * -1 + -1 * sin pi
  --   ⊢ sin (2 * pi) = 0
  -- after rewriting with `sin_pi`:
  --   h : sin (pi + pi) = 0 * -1 + -1 * 0
  --   ⊢ sin (2 * pi) = 0
  -- after rewriting with `← two_mul`:
  --   h : sin (2 * pi) = 0 * -1 + -1 * 0
  --   ⊢ sin (2 * pi) = 0
  linarith only [h]
  -- ✓ goal closed

end Calculus
```

<sub>`cos_two_pi` **Uses:** [`cos_add`](#decl-calculus), [`cos_pi`](#decl-cos-pi), [`sin_pi`](#decl-cos-pi) · **Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi)<br>`sin_two_pi` **Uses:** [`sin_add`](#decl-calculus), [`cos_pi`](#decl-cos-pi), [`sin_pi`](#decl-cos-pi) · **Used by:** [`expi_two_pi`](Ch01/S02_PolarForm.md#decl-expi-pi), [`expi_add_two_pi`](Ch01/S02_PolarForm.md#decl-expi-add-two-pi)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="today-s-implementation-mathlib"></a>

## Today's implementation: Mathlib

Mathlib defines $`\cos`$, $`\sin`$ and $`\exp`$ by power series and $`\pi`$ as twice the first
positive zero of $`\cos`$, and proves every fact above. For polar coordinates we take
$`\theta`$ to be Mathlib's argument of the complex number $`x + iy`$.

<a id="decl-mathlibcalculus"></a>

Mathlib's real analysis implements the interface.

```lean
noncomputable instance mathlibCalculus : Calculus where
  cos := Real.cos
  sin := Real.sin
  exp := Real.exp
  pi := Real.pi
  cos_add := Real.cos_add
  sin_add := Real.sin_add
  cos_sq_add_sin_sq := Real.cos_sq_add_sin_sq
  cos_pi_div_two := Real.cos_pi_div_two
  sin_pi_div_two := Real.sin_pi_div_two
  exp_add := Real.exp_add
  polar x y := by
    -- x y : ℝ
    -- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ
    have hr : √(x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
      rw [Complex.norm_def, Complex.normSq_mk]
      -- after rewriting with `Complex.norm_def`:
      --   ⊢ √(x ^ 2 + y ^ 2) = √(Complex.normSq { re := x, im := y })
      -- after rewriting with `Complex.normSq_mk`:
      --   ⊢ √(x ^ 2 + y ^ 2) = √(x * x + y * y)
      ring_nf
    -- hr : √(x ^ 2 + y ^ 2) = ‖{ re := x, im := y }‖
    -- ⊢ ∃ θ, x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ
    refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
    -- case refine_1
    -- ⊢ x = √(x ^ 2 + y ^ 2) * Real.cos { re := x, im := y }.arg
    --
    -- case refine_2
    -- ⊢ y = √(x ^ 2 + y ^ 2) * Real.sin { re := x, im := y }.arg
    · rw [hr, Complex.norm_mul_cos_arg]
      -- after rewriting with `hr`:
      --   case refine_1
      --   ⊢ x = ‖{ re := x, im := y }‖ * Real.cos { re := x, im := y }.arg
      -- after rewriting with `Complex.norm_mul_cos_arg`:
      --   case refine_1
      --   ⊢ x = { re := x, im := y }.re
      -- ✓ goal closed (`rw` finishes by trying `rfl`)
    · rw [hr, Complex.norm_mul_sin_arg]
      -- after rewriting with `hr`:
      --   case refine_2
      --   ⊢ y = ‖{ re := x, im := y }‖ * Real.sin { re := x, im := y }.arg
      -- after rewriting with `Complex.norm_mul_sin_arg`:
      --   case refine_2
      --   ⊢ y = { re := x, im := y }.im
      -- ✓ goal closed (`rw` finishes by trying `rfl`)

end Nancago.Lang.ComplexAnalysis

end
```

<sub>**Uses:** [`Calculus`](#decl-calculus)</sub>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Prerequisites.lean`](../../../Nancago/Lang/ComplexAnalysis/Prerequisites.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
