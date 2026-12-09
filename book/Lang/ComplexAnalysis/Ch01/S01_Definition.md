<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Lang, *Complex Analysis*, Chapter I, §1: Definition

Lang opens by defining $`\mathbb C`$ as $`\mathbb R^2`$ with the multiplication
$$(a, b)(a', b') = (aa' - bb',\; ab' + a'b),$$
then develops the conjugate $`\bar z`$ and the absolute value $`\lvert z\rvert = \sqrt{z \bar z}`$.

## How this file is organised

Every file in `Nancago/Lang` follows the same three-part pattern:

1. **Lang's statement**: quoted or paraphrased, with a section reference.
2. **Mathlib's version**: the name Mathlib uses (so you can `#check` it and jump to the
   source), plus any notational gap between Lang and Mathlib.
3. **A proof for humans**: either our own proof, mirroring Lang's argument step by step,
   or an explanation of how Mathlib's proof works.

## Notation bridge (Lang → Mathlib)

| Lang | Mathlib | Notes |
|---|---|---|
| $`\lvert z\rvert`$ | `‖z‖` | Mathlib uses the general *norm* on `ℂ`. |
| $`\lvert z\rvert^2 = z\bar z`$ | `Complex.normSq z` | a polynomial in `re`, `im`: no square root. |
| $`\bar z`$ | `conj z` | needs `open ComplexConjugate`; displays as `(starRingEnd ℂ) z`. |
| $`\operatorname{Re} z`$, $`\operatorname{Im} z`$ | `z.re`, `z.im` | |
| $`i`$ | `Complex.I` | |

```lean
import Mathlib
```

```lean
namespace Nancago.Lang.ComplexAnalysis.Ch01

open Complex ComplexConjugate
```

## $`\mathbb C`$ really is $`\mathbb R^2`$ with Lang's multiplication

In Mathlib, `ℂ` is a structure with two real fields `re` and `im`, so `⟨a, b⟩ : ℂ` is
$`a + bi`$. Lang's formula for multiplication is then a theorem about components.

Lang's multiplication rule. `Complex.ext` reduces an equation in `ℂ` to equations of
real and imaginary parts; `simp` computes those parts, and `ring` finishes.

```lean
theorem mul_def (a b a' b' : ℝ) :
    (⟨a, b⟩ : ℂ) * ⟨a', b'⟩ = ⟨a * a' - b * b', a * b' + a' * b⟩ := by
  -- a b a' b' : ℝ
  -- ⊢ { re := a, im := b } * { re := a', im := b' } =
  --     { re := a * a' - b * b', im := a * b' + a' * b }
  apply Complex.ext
  -- case a
  -- ⊢ ({ re := a, im := b } * { re := a', im := b' }).re =
  --     { re := a * a' - b * b', im := a * b' + a' * b }.re
  --
  -- case a
  -- ⊢ ({ re := a, im := b } * { re := a', im := b' }).im =
  --     { re := a * a' - b * b', im := a * b' + a' * b }.im
  all_goals simp
  -- case a
  -- ⊢ b * a' = a' * b
  ring
  -- ✓ goal closed
```

$`i^2 = -1`$.

```lean
example : I ^ 2 = -1 := I_sq
```

## The absolute value

$`\lvert zw\rvert = \lvert z\rvert\,\lvert w\rvert`$. Mathlib: `Complex.norm_mul`.

```lean
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := Complex.norm_mul z w
```

$`z\bar z = \lvert z\rvert^2`$. Mathlib: `Complex.mul_conj`, which states it with the
coercion of `normSq z : ℝ` into `ℂ`.

```lean
example (z : ℂ) : z * conj z = (‖z‖ ^ 2 : ℝ) := by
  -- z : ℂ
  -- ⊢ z * (starRingEnd ℂ) z = ↑(‖z‖ ^ 2)
  rw [mul_conj, normSq_eq_norm_sq]
  -- after rewriting with `mul_conj`:
  --   ⊢ ↑(normSq z) = ↑(‖z‖ ^ 2)
  -- after rewriting with `normSq_eq_norm_sq`:
  --   ⊢ ↑(‖z‖ ^ 2) = ↑(‖z‖ ^ 2)
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

The key identity behind the triangle inequality:
$$\lvert z + w\rvert^2 = \lvert z\rvert^2 + 2\operatorname{Re}(z\bar w) + \lvert w\rvert^2.$$

*Proof idea (Lang):* expand $`(z + w)(\bar z + \bar w)`$ and note that
$`z\bar w + \bar z w = z\bar w + \overline{z\bar w} = 2\operatorname{Re}(z\bar w)`$.

*In Lean:* `normSq` is the polynomial $`\operatorname{re}^2 + \operatorname{im}^2`$, so once
every complex number is split into real and imaginary parts the identity is a polynomial
identity over $`\mathbb R`$, which `ring` proves.

```lean
theorem normSq_add' (z w : ℂ) :
    normSq (z + w) = normSq z + 2 * (z * conj w).re + normSq w := by
  -- z w : ℂ
  -- ⊢ normSq (z + w) = normSq z + 2 * (z * (starRingEnd ℂ) w).re + normSq w
  simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
  -- ⊢ (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) =
  --     z.re * z.re + z.im * z.im + 2 * (z.re * w.re - z.im * -w.im) +
  --       (w.re * w.re + w.im * w.im)
  ring
  -- ✓ goal closed
```

$`\operatorname{Re} z \le \lvert z\rvert`$.

```lean
theorem re_le_norm' (z : ℂ) : z.re ≤ ‖z‖ := Complex.re_le_norm z
```

**The triangle inequality** $`\lvert z + w\rvert \le \lvert z\rvert + \lvert w\rvert`$,
proved the way Lang does it rather than by citing Mathlib's `norm_add_le`.

1. By `normSq_add'`,
   $`\lvert z + w\rvert^2 = \lvert z\rvert^2 + 2\operatorname{Re}(z\bar w) + \lvert w\rvert^2`$.
2. $`\operatorname{Re}(z\bar w) \le \lvert z\bar w\rvert = \lvert z\rvert\,\lvert w\rvert`$.
3. Hence $`\lvert z + w\rvert^2 \le (\lvert z\rvert + \lvert w\rvert)^2`$. Both sides are
   nonnegative, so take square roots.

```lean
theorem triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  -- z w : ℂ
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have step2 : (z * conj w).re ≤ ‖z‖ * ‖w‖ := by
    calc (z * conj w).re ≤ ‖z * conj w‖ := re_le_norm' _
      _ = ‖z‖ * ‖w‖ := by rw [Complex.norm_mul, Complex.norm_conj]
  -- step2 : (z * (starRingEnd ℂ) w).re ≤ ‖z‖ * ‖w‖
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have step3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add', normSq_eq_norm_sq, normSq_eq_norm_sq]
    -- after rewriting with `← normSq_eq_norm_sq`:
    --   ⊢ normSq (z + w) ≤ (‖z‖ + ‖w‖) ^ 2
    -- after rewriting with `normSq_add'`:
    --   ⊢ normSq z + 2 * (z * (starRingEnd ℂ) w).re + normSq w ≤ (‖z‖ + ‖w‖) ^ 2
    -- after rewriting with `normSq_eq_norm_sq`:
    --   ⊢ ‖z‖ ^ 2 + 2 * (z * (starRingEnd ℂ) w).re + normSq w ≤ (‖z‖ + ‖w‖) ^ 2
    -- after rewriting with `normSq_eq_norm_sq`:
    --   ⊢ ‖z‖ ^ 2 + 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2
    nlinarith
  -- step3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp step3
  -- ✓ goal closed
```

## A preview of where we are heading

Lang proves the following later in the book, as consequences of Cauchy's integral
formula. We record the Mathlib names here so the reader can see them working already.
The [Primer](../../../Primer.md#10-reading-real-mathlib-the-fundamental-theorem-of-algebra)
unrolls the proof of the second one step by step.

**Liouville's theorem.** A bounded entire function is constant.

```lean
example (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hb : Bornology.IsBounded (Set.range f)) :
    ∃ c, ∀ z, f z = c :=
  hf.exists_const_forall_eq_of_bounded hb
```

**Fundamental Theorem of Algebra**, proved in Mathlib from Liouville exactly as Lang
does: if $`p`$ had no root, $`1/p`$ would be entire and bounded, hence constant.

```lean
example (p : Polynomial ℂ) (hp : 0 < p.degree) : ∃ z, p.IsRoot z :=
  Complex.exists_root hp

end Nancago.Lang.ComplexAnalysis.Ch01
```

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
