<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Lang, *Complex Analysis*, Chapter I, §1: Definition

This section sets up the arithmetic of complex numbers. Lang's path is:

1. $`\mathbb C`$ is $`\mathbb R^2`$, with componentwise addition and a special multiplication;
2. the conjugate $`\bar z`$, and $`z\bar z = a^2 + b^2`$;
3. a worked example: the inverse of $`1 + i`$;
4. real part, imaginary part, absolute value;
5. **Theorem 1.1**: conjugation respects sums and products, and $`\bar{\bar z} = z`$.

We follow that order. Throughout, $`z = a + bi`$ and $`w = c + di`$ with $`a, b, c, d`$ real.

## Notation bridge (Lang → Mathlib)

| Lang | Mathlib | Notes |
|---|---|---|
| $`i`$ | `I` (full name `Complex.I`) | engineers' $`j`$, Python's `1j` |
| $`(a, b)`$, or $`a + bi`$ | `⟨a, b⟩ : ℂ`, or `a + b * I` | |
| $`\operatorname{Re} z`$, $`\operatorname{Im} z`$ | `z.re`, `z.im` | |
| $`\bar z`$ | `conj z` | displays as `(starRingEnd ℂ) z`, see §2 below |
| $`a^2 + b^2 = z\bar z`$ | `normSq z` | "norm squared": no square root |
| $`\lvert z\rvert`$ | `‖z‖` | Mathlib uses the general *norm* notation |

```lean
import Mathlib
```

```lean
namespace Nancago.Lang.ComplexAnalysis.Ch01

open Complex ComplexConjugate
```

## 1. Complex numbers as pairs of reals

Lang defines a complex number to be a pair $`(a, b)`$ of real numbers. Mathlib does exactly
the same. Its source (`Mathlib/Data/Complex/Basic.lean`) reads

```lean
structure Complex : Type where
  re : ℝ
  im : ℝ
```

so `⟨a, b⟩ : ℂ` is Lang's $`(a, b)`$. Addition, multiplication and $`i`$ are defined by
Lang's formulas, and the proofs below are all `rfl`: the two sides are *the same by
definition*, so Lean only has to unfold and compare.

Addition is componentwise: $`(a, b) + (c, d) = (a + c, b + d)`$.

```lean
theorem add_def (a b c d : ℝ) : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
```

Lang's multiplication: $`(a, b)(c, d) = (ac - bd, ad + bc)`$.

```lean
theorem mul_def (a b c d : ℝ) : (⟨a, b⟩ * ⟨c, d⟩ : ℂ) = ⟨a * c - b * d, a * d + b * c⟩ := rfl
```

$`i`$ is the pair $`(0, 1)`$.

```lean
theorem I_def : I = ⟨0, 1⟩ := rfl
```

$`i^2 = -1`$. By `mul_def`, $(0,1)(0,1) = (0 \cdot 0 - 1 \cdot 1, 0 \cdot 1 + 1 \cdot 0)
= (-1, 0)$.

```lean
example : I * I = -1 := by
  -- ⊢ I * I = -1
  apply Complex.ext <;> simp
  -- ✓ goal closed
```

Every pair $`(a, b)`$ can be written $`a + bi`$, where the real number $`a`$ is identified
with $`(a, 0)`$. From here on Lang writes complex numbers this way.

`Complex.ext` reduces an equation between complex numbers to two real equations, one
for the real parts and one for the imaginary parts. `simp` then evaluates both.

```lean
theorem pair_eq (a b : ℝ) : (⟨a, b⟩ : ℂ) = a + b * I := by
  -- a b : ℝ
  -- ⊢ { re := a, im := b } = ↑a + ↑b * I
  apply Complex.ext <;> simp
  -- ✓ goal closed
```

## 2. The conjugate

For $`z = a + bi`$, Lang defines $`\bar z = a - bi`$. This is again Mathlib's definition.

$`\overline{(a, b)} = (a, -b)`$.

```lean
theorem conj_def (a b : ℝ) : conj (⟨a, b⟩ : ℂ) = ⟨a, -b⟩ := rfl
```

$`z \bar z = a^2 + b^2`$. In particular $`z\bar z`$ is real and $`\ge 0`$.

*Proof (Lang).* $`(a + bi)(a - bi) = a^2 - (bi)^2 = a^2 + b^2`$.

*In Lean:* compare real and imaginary parts. The real part is
$`a \cdot a - b \cdot (-b) = a^2 + b^2`$, and the imaginary part is
$`a \cdot (-b) + b \cdot a = 0`$.

```lean
theorem mul_conj_eq (a b : ℝ) : (⟨a, b⟩ : ℂ) * conj ⟨a, b⟩ = ⟨a ^ 2 + b ^ 2, 0⟩ := by
  -- a b : ℝ
  -- ⊢ { re := a, im := b } * (starRingEnd ℂ) { re := a, im := b } =
  --     { re := a ^ 2 + b ^ 2, im := 0 }
  apply Complex.ext
  -- case a
  -- ⊢ ({ re := a, im := b } * (starRingEnd ℂ) { re := a, im := b }).re =
  --     { re := a ^ 2 + b ^ 2, im := 0 }.re
  --
  -- case a
  -- ⊢ ({ re := a, im := b } * (starRingEnd ℂ) { re := a, im := b }).im =
  --     { re := a ^ 2 + b ^ 2, im := 0 }.im
  · simp; ring
    -- case a
    -- ⊢ a * a + b * b = a ^ 2 + b ^ 2
  · simp; ring
    -- case a
    -- ⊢ -(a * b) + b * a = 0
```

Mathlib names $`a^2 + b^2`$ `normSq z` ("norm squared"), and states the same fact for an
arbitrary `z` as `Complex.mul_conj : z * conj z = normSq z`.

```lean
example (a b : ℝ) : normSq ⟨a, b⟩ = a * a + b * b := rfl
```

**Why `starRingEnd ℂ`?** When Lean prints `conj z`, it shows `(starRingEnd ℂ) z`.
Conjugation is one instance of a general structure. A *star ring* is a ring with an
involution $`x \mapsto x^*`$ that reverses products: complex conjugation, the transpose of
a real matrix, the adjoint of an operator. `starRingEnd ℂ` is "the star operation of ℂ,
packaged as a ring homomorphism". This is the first appearance of a recurring theme:
Mathlib states a fact once for the general structure, and Lang's fact is an instance.

## 3. Example: the inverse of $`1 + i`$

If $`z \ne 0`$ then $`z\bar z = a^2 + b^2`$ is a nonzero real number. Then
$`z \cdot \bar z/(a^2+b^2) = 1`$, so
$$z^{-1} = \frac{\bar z}{a^2 + b^2}.$$
Mathlib defines the inverse by exactly this formula (`Complex.inv_def`). Lang's example
applies it to $`z = 1 + i`$: the conjugate is $`1 - i`$ and $`a^2 + b^2 = 2`$, so
$`(1+i)^{-1} = (1-i)/2`$.

$`(1 + i)^{-1} = \dfrac{1 - i}{2}`$, computed the way Lang does.

```lean
theorem inv_one_add_I : (1 + I)⁻¹ = (1 - I) / 2 := by
  -- ⊢ (1 + I)⁻¹ = (1 - I) / 2
  have conj_eq : conj (1 + I) = 1 - I := by
    simp [sub_eq_add_neg]
  -- conj_eq : (starRingEnd ℂ) (1 + I) = 1 - I
  -- ⊢ (1 + I)⁻¹ = (1 - I) / 2
  have normSq_eq : normSq (1 + I) = 2 := by
    simp [normSq_apply]
    -- ⊢ 1 + 1 = 2
    norm_num
  -- normSq_eq : normSq (1 + I) = 2
  -- ⊢ (1 + I)⁻¹ = (1 - I) / 2
  rw [inv_def, conj_eq, normSq_eq]
  -- after rewriting with `inv_def`:
  --   ⊢ (starRingEnd ℂ) (1 + I) * ↑(normSq (1 + I))⁻¹ = (1 - I) / 2
  -- after rewriting with `conj_eq`:
  --   ⊢ (1 - I) * ↑(normSq (1 + I))⁻¹ = (1 - I) / 2
  -- after rewriting with `normSq_eq`:
  --   ⊢ (1 - I) * ↑2⁻¹ = (1 - I) / 2
  push_cast
  -- ⊢ (1 - I) * 2⁻¹ = (1 - I) / 2
  ring
  -- ✓ goal closed
```

A check in the other direction: $`(1 + i) \cdot \dfrac{1 - i}{2} = 1`$.

```lean
example : (1 + I) * ((1 - I) / 2) = 1 := by
  -- ⊢ (1 + I) * ((1 - I) / 2) = 1
  ring_nf
  -- ⊢ 1 / 2 + I ^ 2 * (-1 / 2) = 1
  simp
  -- ⊢ 2⁻¹ + -(-1 / 2) = 1
  norm_num
  -- ✓ goal closed
```

## 4. Real part, imaginary part, absolute value

For $`z = a + bi`$: $`\operatorname{Re} z = a`$, $`\operatorname{Im} z = b`$, and
$$\lvert z\rvert = \sqrt{a^2 + b^2} = \sqrt{z \bar z}.$$
Geometrically, $`\lvert z\rvert`$ is the length of the vector $`(a, b)`$.

```lean
example (a b : ℝ) : (⟨a, b⟩ : ℂ).re = a := rfl
example (a b : ℝ) : (⟨a, b⟩ : ℂ).im = b := rfl
```

$`\lvert a + bi\rvert = \sqrt{a^2 + b^2}`$. Mathlib defines `‖z‖` as `√(normSq z)`
(`Complex.norm_def`), and `normSq ⟨a, b⟩` is `a * a + b * b` by definition.

```lean
theorem norm_eq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  -- a b : ℝ
  -- ⊢ ‖{ re := a, im := b }‖ = √(a ^ 2 + b ^ 2)
  rw [Complex.norm_def, normSq_mk]
  -- after rewriting with `Complex.norm_def`:
  --   ⊢ √(normSq { re := a, im := b }) = √(a ^ 2 + b ^ 2)
  -- after rewriting with `normSq_mk`:
  --   ⊢ √(a * a + b * b) = √(a ^ 2 + b ^ 2)
  ring_nf
  -- ✓ goal closed
```

$`z\bar z = \lvert z\rvert^2`$. Mathlib states it with `normSq`, which is
`‖z‖ ^ 2` by `Complex.normSq_eq_norm_sq`. The cast `((… : ℝ) : ℂ)`, displayed `↑`, is the
inclusion $`\mathbb R \subset \mathbb C`$ (Primer §5).

```lean
theorem mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  -- z : ℂ
  -- ⊢ z * (starRingEnd ℂ) z = ↑(‖z‖ ^ 2)
  rw [mul_conj, normSq_eq_norm_sq]
  -- after rewriting with `mul_conj`:
  --   ⊢ ↑(normSq z) = ↑(‖z‖ ^ 2)
  -- after rewriting with `normSq_eq_norm_sq`:
  --   ⊢ ↑(‖z‖ ^ 2) = ↑(‖z‖ ^ 2)
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

## 5. Theorem 1.1: properties of the conjugate

> **Theorem 1.1.** For complex numbers $`z, w`$:
> $`\overline{z + w} = \bar z + \bar w`$, $`\overline{zw} = \bar z\,\bar w`$, and $`\bar{\bar z} = z`$.

*Proof (Lang).* Write $`z = a + bi`$ and $`w = c + di`$, and compute both sides.

In Lean we do the same: name the components, reduce to real and imaginary parts with
`Complex.ext`, and let `simp` and `ring` do the arithmetic.

$`\overline{z + w} = \bar z + \bar w`$.

```lean
theorem conj_add' (z w : ℂ) : conj (z + w) = conj z + conj w := by
  -- z w : ℂ
  -- ⊢ (starRingEnd ℂ) (z + w) = (starRingEnd ℂ) z + (starRingEnd ℂ) w
  apply Complex.ext
  -- case a
  -- ⊢ ((starRingEnd ℂ) (z + w)).re = ((starRingEnd ℂ) z + (starRingEnd ℂ) w).re
  --
  -- case a
  -- ⊢ ((starRingEnd ℂ) (z + w)).im = ((starRingEnd ℂ) z + (starRingEnd ℂ) w).im
  · simp            -- real parts:      a + c = a + c
    -- ✓ goal closed
  · simp            -- imaginary parts: -(b + d) = -b + -d
    -- ✓ goal closed
```

$`\overline{zw} = \bar z\,\bar w`$. The real parts are $`ac - bd`$ on both sides. The
imaginary parts are $`-(ad + bc)`$ and $`a(-d) + (-b)c`$.

```lean
theorem conj_mul' (z w : ℂ) : conj (z * w) = conj z * conj w := by
  -- z w : ℂ
  -- ⊢ (starRingEnd ℂ) (z * w) = (starRingEnd ℂ) z * (starRingEnd ℂ) w
  apply Complex.ext
  -- case a
  -- ⊢ ((starRingEnd ℂ) (z * w)).re = ((starRingEnd ℂ) z * (starRingEnd ℂ) w).re
  --
  -- case a
  -- ⊢ ((starRingEnd ℂ) (z * w)).im = ((starRingEnd ℂ) z * (starRingEnd ℂ) w).im
  · simp
    -- ✓ goal closed
  · simp
    -- ✓ goal closed
```

$`\bar{\bar z} = z`$: negating the imaginary part twice gives it back.

```lean
theorem conj_conj' (z : ℂ) : conj (conj z) = z := by
  -- z : ℂ
  -- ⊢ (starRingEnd ℂ) ((starRingEnd ℂ) z) = z
  apply Complex.ext <;> simp
  -- ✓ goal closed
```

**How Mathlib says it.** Mathlib has no separate Theorem 1.1. The first two identities
say that conjugation is a **ring homomorphism** $`\mathbb C \to \mathbb C`$, which is
built into its type, so they are instances of the general lemmas `map_add` and `map_mul`
for any ring homomorphism. The third says it is an **involution**, `conj_conj`, which
holds in any star ring.

```lean
example (z w : ℂ) : conj (z + w) = conj z + conj w := map_add conj z w
example (z w : ℂ) : conj (z * w) = conj z * conj w := map_mul conj z w
example (z : ℂ) : conj (conj z) = z := conj_conj z
```

**The commonality.** Together these say: *conjugation is a field automorphism of
$`\mathbb C`$ of order 2 that fixes $`\mathbb R`$.* In the language of Lang's *Algebra*, it
is the nontrivial element of the Galois group $`\operatorname{Gal}(\mathbb C/\mathbb R)`$,
which has order 2 because $`[\mathbb C : \mathbb R] = 2`$. Theorem 1.1 is the first glimpse
of Galois theory, and we will meet it again there.

## Further properties of the absolute value

*Provisional: not yet aligned with Lang's text.* The results below are from §1, but
their numbering and order are still to be checked against the book.

$`\lvert zw\rvert = \lvert z\rvert\,\lvert w\rvert`$. Mathlib: `Complex.norm_mul`.

```lean
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := Complex.norm_mul z w
```

The key identity behind the triangle inequality:
$$\lvert z + w\rvert^2 = \lvert z\rvert^2 + 2\operatorname{Re}(z\bar w) + \lvert w\rvert^2.$$

*Proof idea.* Expand $`(z + w)(\bar z + \bar w)`$ and note that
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
proved by squaring rather than by citing Mathlib's `norm_add_le`.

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
