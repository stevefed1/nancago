<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Lang, *Complex Analysis*, Chapter I, §1: Definition

This section sets up the arithmetic of complex numbers. Lang's path is:

1. $`\mathbb C`$ is $`\mathbb R^2`$, with componentwise addition and a special multiplication;
2. the conjugate $`\bar z`$, and $`z\bar z = a^2 + b^2`$;
3. a worked example: the inverse of $`1 + i`$;
4. real part, imaginary part, absolute value;
5. **Theorem 1.1**: conjugation respects sums and products, and $`\bar{\bar z} = z`$;
6. **Theorem 1.2**: the absolute value is multiplicative and satisfies the triangle inequality;
7. an exercise: $`\lvert -z\rvert = \lvert z\rvert`$.

Throughout, $`z = a + bi`$ and $`w = c + di`$ with $`a, b, c, d`$ real.


<a id="contents"></a>

## Contents

- [Ground rules: proofs from the definitions](#ground-rules-proofs-from-the-definitions)
- [The recipe](#the-recipe)
- [Notation bridge (Lang → Mathlib)](#notation-bridge-lang-mathlib)
- [1. Complex numbers as pairs of reals](#1-complex-numbers-as-pairs-of-reals)
  - [`add_def`](#decl-add-def): Addition is componentwise: $`(a, b) + (c, d) = (a + c, b + d)`$.
  - [`mul_def`](#decl-mul-def): Lang's multiplication: $`(a, b)(c, d) = (ac - bd, ad + bc)`$.
  - [`I_def`](#decl-i-def): $`i`$ is the pair $`(0, 1)`$.
  - [`I_mul_I`](#decl-i-mul-i): $`i^2 = -1`$.
  - [`pair_eq`](#decl-pair-eq): Every pair $`(a, b)`$ can be written $`a + bi`$, where the real number $`a`$ is identified with $`(a, 0)`$.
- [2. The conjugate](#2-the-conjugate)
  - [`conj_def`](#decl-conj-def): $`\overline{(a, b)} = (a, -b)`$.
  - [`mul_conj_eq`](#decl-mul-conj-eq): $`z \bar z = a^2 + b^2`$.
- [3. Example: the inverse of $`1 + i`$](#3-example-the-inverse-of)
  - [`inv_one_add_I`](#decl-inv-one-add-i): $`(1 + i)^{-1} = (\tfrac12, -\tfrac12)`$, computed the way Lang does.
- [4. Real part, imaginary part, absolute value](#4-real-part-imaginary-part-absolute-value)
  - [`norm_def'`](#decl-norm-def): $`\lvert a + bi\rvert = \sqrt{a^2 + b^2}`$, by definition.
  - [`sum_sq_nonneg`](#decl-sum-sq-nonneg): $`a^2 + b^2 \ge 0`$, so the square root makes sense.
  - [`norm_nonneg'`](#decl-norm-nonneg): $`\lvert z\rvert \ge 0`$: square roots are nonnegative.
- [5. Theorem 1.1: properties of the conjugate](#5-theorem-1-1-properties-of-the-conjugate)
  - [`conj_add'`](#decl-conj-add): $`\overline{z + w} = \bar z + \bar w`$.
  - [`conj_mul'`](#decl-conj-mul): $`\overline{zw} = \bar z\,\bar w`$.
  - [`conj_conj'`](#decl-conj-conj): $`\bar{\bar z} = z`$: negating the imaginary part twice gives it back.
- [6. Theorem 1.2: absolute value, products and sums](#6-theorem-1-2-absolute-value-products-and-sums)
  - [`re_le_norm'`](#decl-re-le-norm): $`\mathrm{Re} z \le \lvert z\rvert`$, because $`a \le \lvert a\rvert = \sqrt{a^2} \le \sqrt{a^2 + b^2}`$.
  - [`norm_conj'`](#decl-norm-conj): $`\lvert \bar z\rvert = \lvert z\rvert`$: $`a^2 + (-b)^2 = a^2 + b^2`$.
  - [`norm_mul'`](#decl-norm-mul): **Theorem 1.2, first part:** $`\lvert zw\rvert = \lvert z\rvert\,\lvert w\rvert`$.
  - [`norm_add_sq`](#decl-norm-add-sq): The key identity for the triangle inequality:
  - [`triangle`](#decl-triangle): **Theorem 1.2, second part: the triangle inequality** $`\lvert z + w\rvert \le \lvert z\rvert + \lvert w\rvert`$.
- [7. Exercise: $`\lvert -z\rvert = \lvert z\rvert`$](#7-exercise)
  - [`norm_neg'`](#decl-norm-neg)
- [A preview of where we are heading](#a-preview-of-where-we-are-heading)

<a id="ground-rules-proofs-from-the-definitions"></a>

## Ground rules: proofs from the definitions

Lang says these results "follow immediately from the definitions", and leaves them to the
reader. Our main proofs take him at his word. They use only:

1. **the definitions** of the operations on $`\mathbb C`$, unfolded with `change` (below);
2. **algebra and inequalities of real numbers**, which Lang takes as known: `ring`,
   `nlinarith`, and basic facts about $`\sqrt{\ }`$;
3. **earlier results** in this book.

Mathlib's own theorems about $`\mathbb C`$ appear only in asides headed **Mathlib's view**.
Those usually derive the result from a general structure, such as ring homomorphisms or
normed fields. That is good to know, but it is not what Lang's reader is asked to do.

<a id="the-recipe"></a>

## The recipe

Nearly every proof in this section has the same four moves:

```lean
  obtain ⟨a, b⟩ := z      -- "write z = a + bi": take z apart into its two real components
  change ⟨…, …⟩ = ⟨…, …⟩  -- unfold the definitions: restate the goal as explicit pairs
  congr 1                 -- two pairs are equal if their components are
  ring                    -- what is left is algebra of real numbers
```

The **`change`** line is the key. It replaces the goal with the same goal, every
definition unfolded, and Lean accepts it only if the new statement is *the same by
definition*, checked by computation. So the `change` line is Lang's phrase "by the
definitions", made precise and checked by Lean. Everything after it is about real
numbers.

In the goal comments, Lean prints the pair `⟨a, b⟩` in record notation, as
`{ re := a, im := b }`. The two mean the same thing.

<a id="notation-bridge-lang-mathlib"></a>

## Notation bridge (Lang → Mathlib)

| Lang | Mathlib | Notes |
|---|---|---|
| $`i`$ | `I` (full name `Complex.I`) | engineers' $`j`$, Python's `1j` |
| $`(a, b)`$, or $`a + bi`$ | `⟨a, b⟩ : ℂ`, or `a + b * I` | |
| $`\mathrm{Re} z`$, $`\mathrm{Im} z`$ | `z.re`, `z.im` | |
| $`\bar z`$ | `conj z` | displays as `(starRingEnd ℂ) z`, see §2 below |
| $`a^2 + b^2`$ | `normSq z` | "norm squared": no square root |
| $`\lvert z\rvert`$ | `‖z‖` | Mathlib uses the general *norm* notation |

```lean
import Mathlib
```

```lean
namespace Nancago.Lang.ComplexAnalysis.Ch01

open Complex ComplexConjugate
```

<sub>[↑ contents](#contents)</sub>

<a id="1-complex-numbers-as-pairs-of-reals"></a>

## 1. Complex numbers as pairs of reals

Lang defines a complex number to be a pair $`(a, b)`$ of real numbers. Mathlib does exactly
the same. Its source (`Mathlib/Data/Complex/Basic.lean`) reads

```lean
structure Complex : Type where
  re : ℝ
  im : ℝ
```

so `⟨a, b⟩ : ℂ` is Lang's $`(a, b)`$. Addition, multiplication and $`i`$ are defined by
Lang's formulas, so the next three facts are proved by `rfl`: Lean only has to unfold
the definitions and compare.

<a id="decl-add-def"></a>

Addition is componentwise: $`(a, b) + (c, d) = (a + c, b + d)`$.

```lean
theorem add_def (a b c d : ℝ) : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
```

<a id="decl-mul-def"></a>

Lang's multiplication: $`(a, b)(c, d) = (ac - bd, ad + bc)`$.

```lean
theorem mul_def (a b c d : ℝ) : (⟨a, b⟩ * ⟨c, d⟩ : ℂ) = ⟨a * c - b * d, a * d + b * c⟩ := rfl
```

<a id="decl-i-def"></a>

$`i`$ is the pair $`(0, 1)`$.

```lean
theorem I_def : I = ⟨0, 1⟩ := rfl
```

<a id="decl-i-mul-i"></a>

$`i^2 = -1`$. By the multiplication rule,
$`(0,1)(0,1) = (0 \cdot 0 - 1 \cdot 1,\ 0 \cdot 1 + 1 \cdot 0)`$, which is $`(-1, 0)`$.

```lean
theorem I_mul_I : I * I = -1 := by
  -- ⊢ I * I = -1
  change (⟨0 * 0 - 1 * 1, 0 * 1 + 1 * 0⟩ : ℂ) = ⟨-1, -0⟩
  -- ⊢ { re := 0 * 0 - 1 * 1, im := 0 * 1 + 1 * 0 } = { re := -1, im := -0 }
  congr 1 <;> ring
  -- ✓ goal closed
```

<a id="decl-pair-eq"></a>

Every pair $`(a, b)`$ can be written $`a + bi`$, where the real number $`a`$ is identified
with $`(a, 0)`$. From here on Lang writes complex numbers this way.

```lean
theorem pair_eq (a b : ℝ) : (⟨a, b⟩ : ℂ) = a + b * I := by
  -- a b : ℝ
  -- ⊢ { re := a, im := b } = ↑a + ↑b * I
  change (⟨a, b⟩ : ℂ) = ⟨a + (b * 0 - 0 * 1), 0 + (b * 1 + 0 * 0)⟩
  -- ⊢ { re := a, im := b } = { re := a + (b * 0 - 0 * 1), im := 0 + (b * 1 + 0 * 0) }
  congr 1 <;> ring
  -- ✓ goal closed
```

<sub>[↑ contents](#contents)</sub>

<a id="2-the-conjugate"></a>

## 2. The conjugate

For $`z = a + bi`$, Lang defines $`\bar z = a - bi`$. This is again Mathlib's definition.

<a id="decl-conj-def"></a>

$`\overline{(a, b)} = (a, -b)`$.

```lean
theorem conj_def (a b : ℝ) : conj (⟨a, b⟩ : ℂ) = ⟨a, -b⟩ := rfl
```

<a id="decl-mul-conj-eq"></a>

$`z \bar z = a^2 + b^2`$. In particular $`z\bar z`$ is a real number.

*Proof.* $`(a, b)(a, -b) = (a \cdot a - b \cdot (-b),\ a \cdot (-b) + b \cdot a)`$,
and the components simplify to $`a^2 + b^2`$ and $`0`$.

```lean
theorem mul_conj_eq (a b : ℝ) : (⟨a, b⟩ : ℂ) * conj ⟨a, b⟩ = ⟨a * a + b * b, 0⟩ := by
  -- a b : ℝ
  -- ⊢ { re := a, im := b } * (starRingEnd ℂ) { re := a, im := b } =
  --     { re := a * a + b * b, im := 0 }
  change (⟨a * a - b * -b, a * -b + b * a⟩ : ℂ) = ⟨a * a + b * b, 0⟩
  -- ⊢ { re := a * a - b * -b, im := a * -b + b * a } = { re := a * a + b * b, im := 0 }
  congr 1 <;> ring
  -- ✓ goal closed
```

**Mathlib's view.** Mathlib calls $`a^2 + b^2`$ `normSq z` ("norm squared"), and
states the fact above for arbitrary `z` as `Complex.mul_conj : z * conj z = normSq z`.

**Why does Lean print `starRingEnd ℂ`?** When Lean prints `conj z`, it shows
`(starRingEnd ℂ) z`. Conjugation is one instance of a general structure. A *star ring* is
a ring with an involution $`x \mapsto x^*`$ that reverses products: complex conjugation, the
transpose of a real matrix, the adjoint of an operator. `starRingEnd ℂ` is "the star
operation of ℂ, packaged as a ring homomorphism". You can ignore this for now and read it
as $`\bar z`$.

```lean
example (a b : ℝ) : normSq ⟨a, b⟩ = a * a + b * b := rfl
example (z : ℂ) : z * conj z = normSq z := mul_conj z
```

<sub>[↑ contents](#contents)</sub>

<a id="3-example-the-inverse-of"></a>

## 3. Example: the inverse of $`1 + i`$

If $`z \ne 0`$ then $`z\bar z = a^2 + b^2`$ is a nonzero real number. Then
$`z \cdot \bar z/(a^2+b^2) = 1`$, so
$$z^{-1} = \bar z \cdot \frac{1}{a^2 + b^2}.$$
Mathlib *defines* the inverse by exactly this formula. Lang's example: for $`z = 1 + i`$ the
conjugate is $`1 - i`$ and $`a^2 + b^2 = 2`$, so $`(1+i)^{-1} = (1-i)/2`$, which is
the pair $`(\tfrac12, -\tfrac12)`$.

We state the answer as a pair. Writing it as $`(1 - i)/2`$ also requires knowing that the
real number $`\tfrac12`$, viewed as the complex number $`(\tfrac12, 0)`$, is the complex
inverse of $`2`$. Lang uses that silently, but it is a theorem, not a definition (see
Mathlib's view below).

<a id="decl-inv-one-add-i"></a>

$`(1 + i)^{-1} = (\tfrac12, -\tfrac12)`$, computed the way Lang does.

```lean
theorem inv_one_add_I : (1 + I)⁻¹ = ⟨1 / 2, -1 / 2⟩ := by
  -- ⊢ (1 + I)⁻¹ = { re := 1 / 2, im := -1 / 2 }
  -- The definition of the inverse: z⁻¹ = z̄ · (a² + b²)⁻¹, with (a² + b²)⁻¹ as a pair (r, 0).
  change conj (1 + I) * ⟨(normSq (1 + I))⁻¹, 0⟩ = ⟨1 / 2, -1 / 2⟩
  -- ⊢ (starRingEnd ℂ) (1 + I) * { re := (normSq (1 + I))⁻¹, im := 0 } =
  --     { re := 1 / 2, im := -1 / 2 }
  -- The conjugate of 1 + i is 1 - i, the pair (1, -1).
  have conj_eq : conj (1 + I) = ⟨1, -1⟩ := by
    change (⟨1 + 0, -(0 + 1)⟩ : ℂ) = ⟨1, -1⟩
    -- ⊢ { re := 1 + 0, im := -(0 + 1) } = { re := 1, im := -1 }
    congr 1 <;> ring
  -- conj_eq : (starRingEnd ℂ) (1 + I) = { re := 1, im := -1 }
  -- ⊢ (starRingEnd ℂ) (1 + I) * { re := (normSq (1 + I))⁻¹, im := 0 } =
  --     { re := 1 / 2, im := -1 / 2 }
  -- a² + b² = 1 + 1 = 2.
  have normSq_eq : normSq (1 + I) = 2 := by
    change (1 + 0) * (1 + 0) + (0 + 1) * (0 + 1) = (2 : ℝ)
    -- ⊢ (1 + 0) * (1 + 0) + (0 + 1) * (0 + 1) = 2
    norm_num
  -- normSq_eq : normSq (1 + I) = 2
  -- ⊢ (starRingEnd ℂ) (1 + I) * { re := (normSq (1 + I))⁻¹, im := 0 } =
  --     { re := 1 / 2, im := -1 / 2 }
  rw [conj_eq, normSq_eq]
  -- after rewriting with `conj_eq`:
  --   ⊢ { re := 1, im := -1 } * { re := (normSq (1 + I))⁻¹, im := 0 } =
  --       { re := 1 / 2, im := -1 / 2 }
  -- after rewriting with `normSq_eq`:
  --   ⊢ { re := 1, im := -1 } * { re := 2⁻¹, im := 0 } = { re := 1 / 2, im := -1 / 2 }
  -- Multiply out (1, -1) · (1/2, 0) with Lang's multiplication rule.
  change (⟨1 * 2⁻¹ - -1 * 0, 1 * 0 + -1 * 2⁻¹⟩ : ℂ) = ⟨1 / 2, -1 / 2⟩
  -- ⊢ { re := 1 * 2⁻¹ - -1 * 0, im := 1 * 0 + -1 * 2⁻¹ } = { re := 1 / 2, im := -1 / 2 }
  congr 1 <;> norm_num
  -- ✓ goal closed
```

**Mathlib's view.** Mathlib's form, $`(1 + i)^{-1} = (1 - i)/2`$, comes from the
formula `Complex.inv_def` together with the cast lemma `Complex.ofReal_inv`
("the real $`r^{-1}`$, viewed in $`\mathbb C`$, is the complex $`r^{-1}`$").

```lean
example : (1 + I)⁻¹ = (1 - I) / 2 := by
  -- ⊢ (1 + I)⁻¹ = (1 - I) / 2
  rw [inv_def, normSq_apply]
  -- after rewriting with `inv_def`:
  --   ⊢ (starRingEnd ℂ) (1 + I) * ↑(normSq (1 + I))⁻¹ = (1 - I) / 2
  -- after rewriting with `normSq_apply`:
  --   ⊢ (starRingEnd ℂ) (1 + I) * ↑((1 + I).re * (1 + I).re + (1 + I).im * (1 + I).im)⁻¹ =
  --       (1 - I) / 2
  simp [sub_eq_add_neg]
  -- ⊢ (1 + -I) * (1 + 1)⁻¹ = (1 + -I) / 2
  norm_num
  -- ⊢ (1 + -I) * (1 / 2) = (1 + -I) / 2
  ring
  -- ✓ goal closed
```

<sub>[↑ contents](#contents)</sub>

<a id="4-real-part-imaginary-part-absolute-value"></a>

## 4. Real part, imaginary part, absolute value

For $`z = a + bi`$: $`\mathrm{Re} z = a`$, $`\mathrm{Im} z = b`$, and
$$\lvert z\rvert = \sqrt{a^2 + b^2} = \sqrt{z \bar z}.$$
Geometrically, $`\lvert z\rvert`$ is the length of the vector $`(a, b)`$. In Mathlib all three
are again the definitions.

```lean
example (a b : ℝ) : (⟨a, b⟩ : ℂ).re = a := rfl
example (a b : ℝ) : (⟨a, b⟩ : ℂ).im = b := rfl
```

<a id="decl-norm-def"></a>

$`\lvert a + bi\rvert = \sqrt{a^2 + b^2}`$, by definition.

```lean
theorem norm_def' (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a * a + b * b) := rfl
```

<a id="decl-sum-sq-nonneg"></a>

$`a^2 + b^2 \ge 0`$, so the square root makes sense.

```lean
theorem sum_sq_nonneg (a b : ℝ) : 0 ≤ a * a + b * b :=
  add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)
```

<a id="decl-norm-nonneg"></a>

$`\lvert z\rvert \ge 0`$: square roots are nonnegative.

```lean
theorem norm_nonneg' (z : ℂ) : 0 ≤ ‖z‖ := Real.sqrt_nonneg _
```

<sub>[↑ contents](#contents)</sub>

<a id="5-theorem-1-1-properties-of-the-conjugate"></a>

## 5. Theorem 1.1: properties of the conjugate

> **Theorem 1.1.** For complex numbers $`z, w`$:
> $`\overline{z + w} = \bar z + \bar w`$, $`\overline{zw} = \bar z\,\bar w`$, and $`\bar{\bar z} = z`$.

Lang: "the proofs follow immediately from the definitions". Here they are, by the recipe.
The `change` lines display the unfolded definitions, and the rest is real algebra.

<a id="decl-conj-add"></a>

$`\overline{z + w} = \bar z + \bar w`$.

Unfolded: the left side is $`\overline{(a + c, b + d)} = (a + c, -(b + d))`$, and the right
side is $`(a, -b) + (c, -d) = (a + c, -b + -d)`$.

```lean
theorem conj_add' (z w : ℂ) : conj (z + w) = conj z + conj w := by
  -- z w : ℂ
  -- ⊢ (starRingEnd ℂ) (z + w) = (starRingEnd ℂ) z + (starRingEnd ℂ) w
  obtain ⟨a, b⟩ := z
  -- w : ℂ
  -- a b : ℝ
  -- ⊢ (starRingEnd ℂ) ({ re := a, im := b } + w) =
  --     (starRingEnd ℂ) { re := a, im := b } + (starRingEnd ℂ) w
  obtain ⟨c, d⟩ := w
  -- a b c d : ℝ
  -- ⊢ (starRingEnd ℂ) ({ re := a, im := b } + { re := c, im := d }) =
  --     (starRingEnd ℂ) { re := a, im := b } + (starRingEnd ℂ) { re := c, im := d }
  change (⟨a + c, -(b + d)⟩ : ℂ) = ⟨a + c, -b + -d⟩
  -- ⊢ { re := a + c, im := -(b + d) } = { re := a + c, im := -b + -d }
  congr 1
  -- case e_im
  -- ⊢ -(b + d) = -b + -d
  ring
  -- ✓ goal closed
```

<a id="decl-conj-mul"></a>

$`\overline{zw} = \bar z\,\bar w`$.

Unfolded: the left side is $`\overline{(ac - bd, ad + bc)} = (ac - bd, -(ad + bc))`$, and the
right side is $`(a, -b)(c, -d) = (ac - (-b)(-d),\ a(-d) + (-b)c)`$.

```lean
theorem conj_mul' (z w : ℂ) : conj (z * w) = conj z * conj w := by
  -- z w : ℂ
  -- ⊢ (starRingEnd ℂ) (z * w) = (starRingEnd ℂ) z * (starRingEnd ℂ) w
  obtain ⟨a, b⟩ := z
  -- w : ℂ
  -- a b : ℝ
  -- ⊢ (starRingEnd ℂ) ({ re := a, im := b } * w) =
  --     (starRingEnd ℂ) { re := a, im := b } * (starRingEnd ℂ) w
  obtain ⟨c, d⟩ := w
  -- a b c d : ℝ
  -- ⊢ (starRingEnd ℂ) ({ re := a, im := b } * { re := c, im := d }) =
  --     (starRingEnd ℂ) { re := a, im := b } * (starRingEnd ℂ) { re := c, im := d }
  change (⟨a * c - b * d, -(a * d + b * c)⟩ : ℂ) = ⟨a * c - -b * -d, a * -d + -b * c⟩
  -- ⊢ { re := a * c - b * d, im := -(a * d + b * c) } =
  --     { re := a * c - -b * -d, im := a * -d + -b * c }
  congr 1 <;> ring
  -- ✓ goal closed
```

<a id="decl-conj-conj"></a>

$`\bar{\bar z} = z`$: negating the imaginary part twice gives it back.

```lean
theorem conj_conj' (z : ℂ) : conj (conj z) = z := by
  -- z : ℂ
  -- ⊢ (starRingEnd ℂ) ((starRingEnd ℂ) z) = z
  obtain ⟨a, b⟩ := z
  -- a b : ℝ
  -- ⊢ (starRingEnd ℂ) ((starRingEnd ℂ) { re := a, im := b }) = { re := a, im := b }
  change (⟨a, - -b⟩ : ℂ) = ⟨a, b⟩
  -- ⊢ { re := a, im := - -b } = { re := a, im := b }
  congr 1
  -- case e_im
  -- ⊢ - -b = b
  ring
  -- ✓ goal closed
```

**Mathlib's view.** Mathlib has no separate Theorem 1.1. Conjugation has the type of a
**ring homomorphism** $`\mathbb C \to \mathbb C`$, so the first two identities are instances
of the general lemmas `map_add` and `map_mul`. The third says it is an **involution**,
`conj_conj`, which holds in any star ring.

So be careful: if you prove Theorem 1.1 with `simp`, `simp` uses `map_add` and `map_mul`.
That is the general fact, not a proof from the definitions.

```lean
example (z w : ℂ) : conj (z + w) = conj z + conj w := map_add conj z w
example (z w : ℂ) : conj (z * w) = conj z * conj w := map_mul conj z w
example (z : ℂ) : conj (conj z) = z := conj_conj z
```

**Looking ahead.** Together these say that *conjugation is a field automorphism of
$`\mathbb C`$ of order 2 that fixes $`\mathbb R`$*. In the language of Lang's *Algebra*, it is
the non-trivial element of the Galois group $`\mathrm{Gal}(\mathbb C/\mathbb R)`$. We
will meet it again there.

<sub>[↑ contents](#contents)</sub>

<a id="6-theorem-1-2-absolute-value-products-and-sums"></a>

## 6. Theorem 1.2: absolute value, products and sums

> **Theorem 1.2.** For complex numbers $`z, w`$:
> $`\lvert zw\rvert = \lvert z\rvert\,\lvert w\rvert`$ and
> $`\lvert z + w\rvert \le \lvert z\rvert + \lvert w\rvert`$.

*Provisional: this statement is to be checked against Lang's exact wording.*

We need two small facts first, both straight from the definitions.

<a id="decl-re-le-norm"></a>

$`\mathrm{Re} z \le \lvert z\rvert`$, because
$`a \le \lvert a\rvert = \sqrt{a^2} \le \sqrt{a^2 + b^2}`$.

```lean
theorem re_le_norm' (z : ℂ) : z.re ≤ ‖z‖ := by
  -- z : ℂ
  -- ⊢ z.re ≤ ‖z‖
  obtain ⟨a, b⟩ := z
  -- a b : ℝ
  -- ⊢ { re := a, im := b }.re ≤ ‖{ re := a, im := b }‖
  change a ≤ Real.sqrt (a * a + b * b)
  -- ⊢ a ≤ √(a * a + b * b)
  calc a ≤ |a| := le_abs_self a
    _ = Real.sqrt (a * a) := (Real.sqrt_mul_self_eq_abs a).symm
    _ ≤ Real.sqrt (a * a + b * b) := Real.sqrt_le_sqrt (by nlinarith)
  -- ✓ goal closed
```

<a id="decl-norm-conj"></a>

$`\lvert \bar z\rvert = \lvert z\rvert`$: $`a^2 + (-b)^2 = a^2 + b^2`$.

```lean
theorem norm_conj' (z : ℂ) : ‖conj z‖ = ‖z‖ := by
  -- z : ℂ
  -- ⊢ ‖(starRingEnd ℂ) z‖ = ‖z‖
  obtain ⟨a, b⟩ := z
  -- a b : ℝ
  -- ⊢ ‖(starRingEnd ℂ) { re := a, im := b }‖ = ‖{ re := a, im := b }‖
  change Real.sqrt (a * a + -b * -b) = Real.sqrt (a * a + b * b)
  -- ⊢ √(a * a + -b * -b) = √(a * a + b * b)
  congr 1
  -- ⊢ a * a + -b * -b = a * a + b * b
  ring
  -- ✓ goal closed
```

<a id="decl-norm-mul"></a>

**Theorem 1.2, first part:** $`\lvert zw\rvert = \lvert z\rvert\,\lvert w\rvert`$.

*Proof.* Unfolding, we need
$$\sqrt{(ac - bd)^2 + (ad + bc)^2} = \sqrt{a^2 + b^2}\,\sqrt{c^2 + d^2}.$$
Since $`\sqrt{x}\sqrt{y} = \sqrt{xy}`$ for $`x \ge 0`$, it suffices that
$`(ac - bd)^2 + (ad + bc)^2 = (a^2 + b^2)(c^2 + d^2)`$. That is a polynomial identity,
the *Brahmagupta–Fibonacci identity*: a product of two sums of two squares is again a sum
of two squares. Complex multiplication is what makes it true.

```lean
theorem norm_mul' (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := by
  -- z w : ℂ
  -- ⊢ ‖z * w‖ = ‖z‖ * ‖w‖
  obtain ⟨a, b⟩ := z
  -- w : ℂ
  -- a b : ℝ
  -- ⊢ ‖{ re := a, im := b } * w‖ = ‖{ re := a, im := b }‖ * ‖w‖
  obtain ⟨c, d⟩ := w
  -- a b c d : ℝ
  -- ⊢ ‖{ re := a, im := b } * { re := c, im := d }‖ =
  --     ‖{ re := a, im := b }‖ * ‖{ re := c, im := d }‖
  change Real.sqrt ((a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c))
    = Real.sqrt (a * a + b * b) * Real.sqrt (c * c + d * d)
  -- ⊢ √((a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)) =
  --     √(a * a + b * b) * √(c * c + d * d)
  rw [← Real.sqrt_mul (sum_sq_nonneg a b)]
  -- ⊢ √((a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)) =
  --     √((a * a + b * b) * (c * c + d * d))
  congr 1
  -- ⊢ (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
  --     (a * a + b * b) * (c * c + d * d)
  ring
  -- ✓ goal closed
```

<a id="decl-norm-add-sq"></a>

The key identity for the triangle inequality:
$$\lvert z + w\rvert^2 = \lvert z\rvert^2 + 2\mathrm{Re}(z\bar w) + \lvert w\rvert^2.$$
Unfolded, after squaring the square roots, it is the polynomial identity
$`(a+c)^2 + (b+d)^2 = (a^2 + b^2) + 2(ac + bd) + (c^2 + d^2)`$.

```lean
theorem norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * conj w).re + ‖w‖ ^ 2 := by
  -- z w : ℂ
  -- ⊢ ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2
  obtain ⟨a, b⟩ := z
  -- w : ℂ
  -- a b : ℝ
  -- ⊢ ‖{ re := a, im := b } + w‖ ^ 2 =
  --     ‖{ re := a, im := b }‖ ^ 2 + 2 * ({ re := a, im := b } * (starRingEnd ℂ) w).re +
  --       ‖w‖ ^ 2
  obtain ⟨c, d⟩ := w
  -- a b c d : ℝ
  -- ⊢ ‖{ re := a, im := b } + { re := c, im := d }‖ ^ 2 =
  --     ‖{ re := a, im := b }‖ ^ 2 +
  --         2 * ({ re := a, im := b } * (starRingEnd ℂ) { re := c, im := d }).re +
  --       ‖{ re := c, im := d }‖ ^ 2
  change Real.sqrt ((a + c) * (a + c) + (b + d) * (b + d)) ^ 2
    = Real.sqrt (a * a + b * b) ^ 2 + 2 * (a * c - b * -d) + Real.sqrt (c * c + d * d) ^ 2
  -- ⊢ √((a + c) * (a + c) + (b + d) * (b + d)) ^ 2 =
  --     √(a * a + b * b) ^ 2 + 2 * (a * c - b * -d) + √(c * c + d * d) ^ 2
  rw [Real.sq_sqrt (sum_sq_nonneg _ _), Real.sq_sqrt (sum_sq_nonneg a b),
    Real.sq_sqrt (sum_sq_nonneg c d)]
  -- ⊢ (a + c) * (a + c) + (b + d) * (b + d) =
  --     a * a + b * b + 2 * (a * c - b * -d) + (c * c + d * d)
  ring
  -- ✓ goal closed
```

<a id="decl-triangle"></a>

**Theorem 1.2, second part: the triangle inequality**
$`\lvert z + w\rvert \le \lvert z\rvert + \lvert w\rvert`$.

1. $`\lvert z + w\rvert^2 = \lvert z\rvert^2 + 2\mathrm{Re}(z\bar w) + \lvert w\rvert^2`$
   (`norm_add_sq`).
2. $`\mathrm{Re}(z\bar w) \le \lvert z\bar w\rvert = \lvert z\rvert\,\lvert w\rvert`$, using the
   first part and `norm_conj'`.
3. Hence
   $$\lvert z + w\rvert^2 \le \lvert z\rvert^2 + 2\lvert z\rvert\lvert w\rvert + \lvert w\rvert^2
   = (\lvert z\rvert + \lvert w\rvert)^2.$$
4. Both sides are $`\ge 0`$, so we can take square roots.

```lean
theorem triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  -- z w : ℂ
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have step1 := norm_add_sq z w
  -- step1 : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have step2 : (z * conj w).re ≤ ‖z‖ * ‖w‖ := by
    calc (z * conj w).re ≤ ‖z * conj w‖ := re_le_norm' _
      _ = ‖z‖ * ‖conj w‖ := norm_mul' z (conj w)
      _ = ‖z‖ * ‖w‖ := by rw [norm_conj']
  -- step2 : (z * (starRingEnd ℂ) w).re ≤ ‖z‖ * ‖w‖
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have step3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
    nlinarith only [step1, step2]
  -- step3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  have rhs_nonneg : 0 ≤ ‖z‖ + ‖w‖ := add_nonneg (norm_nonneg' z) (norm_nonneg' w)
  -- rhs_nonneg : 0 ≤ ‖z‖ + ‖w‖
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  exact (sq_le_sq₀ (norm_nonneg' _) rhs_nonneg).mp step3
  -- ✓ goal closed
```

**Mathlib's view.** These are `Complex.norm_mul` and `norm_add_le`. The second holds
in every normed group, and the axioms of a normed group *include* the triangle
inequality. So for Mathlib, Theorem 1.2 is exactly the statement that $`\mathbb C`$, with
$`\lvert\cdot\rvert`$, is a **normed field**. Proving that is the real work, and the proofs
above do that work.

```lean
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := Complex.norm_mul z w
example (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
```

<sub>[↑ contents](#contents)</sub>

<a id="7-exercise"></a>

## 7. Exercise: $`\lvert -z\rvert = \lvert z\rvert`$

Lang states this and writes only "Proof?". Try it before opening the solution. Write
$`z = (a, b)`$, so $`-z = (-a, -b)`$; the recipe does the rest. You can check an attempt by
saving it in a scratch file that starts with `import Mathlib` and running
`lake env lean <file>`.

<details>
<summary>Solution</summary>

<a id="decl-norm-neg"></a>

```lean
theorem norm_neg' (z : ℂ) : ‖-z‖ = ‖z‖ := by
  -- z : ℂ
  -- ⊢ ‖-z‖ = ‖z‖
  obtain ⟨a, b⟩ := z
  -- a b : ℝ
  -- ⊢ ‖-{ re := a, im := b }‖ = ‖{ re := a, im := b }‖
  change Real.sqrt (-a * -a + -b * -b) = Real.sqrt (a * a + b * b)
  -- ⊢ √(-a * -a + -b * -b) = √(a * a + b * b)
  congr 1
  -- ⊢ -a * -a + -b * -b = a * a + b * b
  ring
  -- ✓ goal closed
```

</details>

<sub>[↑ contents](#contents)</sub>

<a id="a-preview-of-where-we-are-heading"></a>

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

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
