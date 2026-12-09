<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Lang, *Complex Analysis*, Chapter I, §1: Definition

*Lang, pp. 3–7.*

Lang opens with solvability. The equation $`x^2 = 2`$ has no rational solution but has a
real one, while $`x^2 = -1`$ has no real solution at all. So he introduces new numbers in
which it does: the complex numbers.


<a id="contents"></a>

## Contents

- [Lang's definition is an interface](#lang-s-definition-is-an-interface)
- [Notation bridge (Lang → this file)](#notation-bridge-lang-this-file)
- [The definition](#the-definition)
  - [`LangComplex`](#decl-langcomplex): **Lang's definition of the complex numbers** (p.
  - [`no_real_sqrt_neg_one`](#decl-no-real-sqrt-neg-one): Lang's motivation: $`x^2 = -1`$ has no real solution, because a square is never negative.
  - [`ofReal_ofNat`](#decl-ofreal-ofnat): Real numerals stay numerals: the real number $`2`$, viewed as complex, is the complex number $`2`$.
- [Real and imaginary parts, from uniqueness](#real-and-imaginary-parts-from-uniqueness)
  - [`re`](#decl-re): The real part: the $`a`$ in $`z = a + bi`$.
  - [`im`](#decl-im): The imaginary part: the $`b`$ in $`z = a + bi`$.
  - [`re_add_im`](#decl-re-add-im): Every complex number is $`\mathrm{Re}(z) + \mathrm{Im}(z)\, i`$.
  - [`exists_repr`](#decl-exists-repr): "Write $`z = a + bi`$." Proofs begin with `obtain ⟨a, b, rfl⟩ := exists_repr z`, which replaces `z` by `a + b * i` everywhere.
  - [`eq_of_repr`](#decl-eq-of-repr): Uniqueness: if $`z = a + bi`$ then $`\mathrm{Re}(z) = a`$ and $`\mathrm{Im}(z) = b`$.
  - [`ofReal_inj`](#decl-ofreal-inj): Different reals stay different in $`\mathbb C`$: $`a = a + 0i`$, and representations are unique.
  - [`zero_ne_one'`](#decl-zero-ne-one): $`0 \ne 1`$ in $`\mathbb C`$, because $`0 \ne 1`$ in $`\mathbb R`$.
- [Addition and multiplication (p. 4)](#addition-and-multiplication-p-4)
  - [`add_repr`](#decl-add-repr): $`(a + bi) + (c + di) = (a + c) + (b + d)i`$.
  - [`mul_repr`](#decl-mul-repr): The general rule: $`(a + bi)(c + di) = (ac - bd) + (ad + bc)i`$.
- [The conjugate (pp. 4–5)](#the-conjugate-pp-4-5)
  - [`conj`](#decl-conj): The conjugate $`\bar z = a - bi`$, where $`z = a + bi`$.
  - [`conj_repr`](#decl-conj-repr): $`\overline{a + bi} = a - bi`$.
  - [`mul_conj`](#decl-mul-conj): "We see at once that $`\alpha\bar\alpha = a^2 + b^2`$" (p.
- [Division (p. 5)](#division-p-5)
  - [`normSq_ne_zero`](#decl-normsq-ne-zero): If $`\alpha \ne 0`$ then $`a^2 + b^2 \ne 0`$: otherwise $`a = b = 0`$ and $`\alpha = 0`$.
  - [`inv`](#decl-inv): The inverse $`\lambda = \bar\alpha \cdot \dfrac{1}{a^2 + b^2}`$.
  - [`mul_inv`](#decl-mul-inv): $`\alpha\lambda = 1`$, because
  - [`inv_mul`](#decl-inv-mul): $`\lambda\alpha = 1`$ too, by commutativity.
  - [`eq_inv`](#decl-eq-inv): An inverse is unique: if $`\alpha\mu = 1`$, then $`\mu = \lambda`$.
  - [`inv_one_add_I`](#decl-inv-one-add-i): **Example** (p.
- [Theorem 1.1 (p. 5)](#theorem-1-1-p-5)
  - [`conj_mul`](#decl-conj-mul): $`\overline{\alpha\beta} = \bar\alpha\bar\beta`$.
  - [`conj_add`](#decl-conj-add): $`\overline{\alpha + \beta} = \bar\alpha + \bar\beta`$.
  - [`conj_conj`](#decl-conj-conj): $`\bar{\bar\alpha} = \alpha`$: $`\overline{a - bi} = \overline{a + (-b)i} = a + bi`$.
- [Real part, imaginary part, absolute value (pp. 5–6)](#real-part-imaginary-part-absolute-value-pp-5-6)
  - [`add_conj`](#decl-add-conj): $`\alpha + \bar\alpha = 2a = 2\,\mathrm{Re}(\alpha)`$.
  - [`cabs`](#decl-cabs): The absolute value $`\lvert\alpha\rvert = \sqrt{a_1^2 + a_2^2}`$ (p.
  - [`cabs_sq`](#decl-cabs-sq): $`\lvert\alpha\rvert^2 = a_1^2 + a_2^2`$.
  - [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj): "We observe that $`\lvert\alpha\rvert^2 = \alpha\bar\alpha`$."
  - [`inv_eq`](#decl-inv-eq): "In terms of the absolute value, we can write $`\alpha^{-1} = \bar\alpha/\lvert\alpha\rvert^2`$."
  - [`cabs_conj`](#decl-cabs-conj): $`\lvert\alpha\rvert = \lvert\bar\alpha\rvert`$, "because $`(-a_2)^2 = a_2^2`$" (p.
  - [`re_le_cabs`](#decl-re-le-cabs): The real part is at most the absolute value:
- [Theorem 1.2 (pp. 6–7)](#theorem-1-2-pp-6-7)
  - [`cabs_mul`](#decl-cabs-mul): **Theorem 1.2, first part:** $`\lvert\alpha\beta\rvert = \lvert\alpha\rvert\lvert\beta\rvert`$.
  - [`cabs_add_sq`](#decl-cabs-add-sq): The identity at the heart of the triangle inequality (p.
  - [`triangle`](#decl-triangle): **Theorem 1.2, second part: the triangle inequality** $`\lvert\alpha + \beta\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert`$.
  - [`triangle_sum`](#decl-triangle-sum): "It also applies to a sum of several terms": $`\lvert z_1 + \cdots + z_n\rvert \le \lvert z_1\rvert + \cdots + \lvert z_n\rvert`$.
- [Exercise: $`\lvert -z\rvert = \lvert z\rvert`$ (p. 7)](#exercise-p-7)
  - [`cabs_neg`](#decl-cabs-neg)
- [Mathlib's ℂ is a model of Lang's definition](#mathlib-s-is-a-model-of-lang-s-definition)
  - [`mathlibModel`](#decl-mathlibmodel): Mathlib's complex numbers satisfy Lang's definition.
  - [`i_eq`](#decl-i-eq): In the model, Lang's $`i`$ is Mathlib's `Complex.I`.
  - [`coe_eq`](#decl-coe-eq): In the model, the coercion from ℝ is Mathlib's `Complex.ofReal`.
- [Coda: there is only one ℂ](#coda-there-is-only-one)
  - [`repr_inj`](#decl-repr-inj): Comparing coefficients: if $`a + bi = c + di`$ then $`a = c`$ and $`b = d`$.
  - [`sqrt_neg_one`](#decl-sqrt-neg-one): **Step 1.** The only square roots of $`-1`$ are $`i`$ and $`-i`$.
  - [`algHom_apply`](#decl-alghom-apply): **Step 2.** A homomorphism of models is determined by where it sends $`i`$: $`\varphi(a + bi) = \varphi(a) + \varphi(b)\,\varphi(i) = a + b\,\varphi(i)`$.
  - [`iso`](#decl-iso): **Step 3.** The isomorphism $`a + bi \mapsto a + bi`$ between any two models.
  - [`algHom_cases`](#decl-alghom-cases): **The two isomorphisms.** Every homomorphism of models is `iso`, or `iso` followed by conjugation: $`\varphi(i)`$ is a square root of $`-1`$, so it is $`i`$ or $`-i`$ (step 1), and that decides everything (step 2).
  - [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso): …and they really are two: `iso` sends $`i`$ to $`i`$, the other sends it to $`-i`$, and $`i \ne -i`$ (otherwise $`2 = -2i^2 = 0`$).

<a id="lang-s-definition-is-an-interface"></a>

## Lang's definition is an interface

Lang does not *construct* the complex numbers in this book. He says what they are by
listing the properties they must have. The complex numbers are a set of objects which
can be added and multiplied, such that:

1. every real number is a complex number, and real numbers add and multiply the same way
   whether viewed as real or as complex;
2. there is a complex number $`i`$ with $`i^2 = -1`$;
3. every complex number can be written **uniquely** as $`a + bi`$ with $`a, b`$ real;
4. the ordinary laws of arithmetic hold: associativity, commutativity, distributivity,
   $`1\alpha = \alpha`$, $`0\alpha = 0`$, $`\alpha + (-1)\alpha = 0`$.

A programmer would call this an **interface**. In Lean it is a **class**, Lean's version
of a Haskell typeclass. Every result in this file is proved for an *arbitrary* type `C`
that satisfies the class, so the proofs can use Lang's four conditions and nothing else
about `C`. In the last section we prove that Mathlib's `ℂ` *implements* the interface.
That supplies the existence of complex numbers, which Lang takes for granted here (his
*Algebra* constructs them).

This choice also enforces our ground rules automatically. Since `C` is abstract,
Mathlib's theorems about `ℂ` do not apply to it, so no proof here can use them, not even
by accident. What remains is exactly what Lang assumes:
* his four conditions;
* general algebra, meaning the laws of a commutative ring, applied by the tactics `ring`
  and `linear_combination`;
* facts about the real numbers.

<a id="notation-bridge-lang-this-file"></a>

## Notation bridge (Lang → this file)

| Lang | here | notes |
|---|---|---|
| a real number $`a`$, viewed as complex | `(a : C)`, printed `↑a` | condition 1 |
| $`i`$ | `i` | condition 2 |
| $`\bar\alpha`$ | `conj α` | |
| $`\mathrm{Re}(\alpha)`$, $`\mathrm{Im}(\alpha)`$ | `re α`, `im α` | |
| $`\lvert\alpha\rvert`$ | `cabs α` | "complex absolute value" |
| $`\alpha^{-1}`$ | `inv α` | a plain function, so it cannot clash with Mathlib's `⁻¹` on `ℂ` |

```lean
module

public import Mathlib
```

```lean
@[expose] public section

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01
```

<sub>[↑ contents](#contents)</sub>

<a id="the-definition"></a>

## The definition

In Lean, condition 4 says `C` is a **commutative ring** (`CommRing C`). Condition 1 says
`C` is an **ℝ-algebra** (`Algebra ℝ C`): there is a map $`\mathbb R \to \mathbb C`$
respecting $`+`$ and $`\times`$, written as a coercion `(a : C)`. Conditions 2 and 3 are the
two fields of the class. Lang does *not* assume division: he derives it below.

<a id="decl-langcomplex"></a>

**Lang's definition of the complex numbers** (p. 3).

```lean
class LangComplex (C : Type*) [CommRing C] [Algebra ℝ C] where
  -- condition 2: a number `i` with `i² = -1`
  i : C
  i_mul_i : i * i = -1
  -- condition 3: every `z` is `a + bi` for exactly one pair of reals `(a, b)`
  repr : ∀ z : C, ∃! p : ℝ × ℝ, z = (p.1 : C) + (p.2 : C) * i
```

<sub>`LangComplex` **Used by:** [`mathlibModel`](#decl-mathlibmodel)<br>`i` **Used by:** [`re`](#decl-re), [`im`](#decl-im), [`conj`](#decl-conj), [`iso`](#decl-iso), [`expi`](S02_PolarForm.md#decl-expi)<br>`i_mul_i` **Used by:** [`mul_repr`](#decl-mul-repr), [`mul_conj`](#decl-mul-conj), [`inv_one_add_I`](#decl-inv-one-add-i), [`conj_mul`](#decl-conj-mul), [`algHom_cases`](#decl-alghom-cases), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso)<br>`repr` **Used by:** [`re`](#decl-re), [`im`](#decl-im), [`re_add_im`](#decl-re-add-im), [`eq_of_repr`](#decl-eq-of-repr)</sub>

<a id="decl-no-real-sqrt-neg-one"></a>

Lang's motivation: $`x^2 = -1`$ has no real solution, because a square is never
negative.

```lean
theorem no_real_sqrt_neg_one : ¬ ∃ x : ℝ, x ^ 2 = -1 := by
  -- ⊢ ¬∃ x, x ^ 2 = -1
  rintro ⟨x, hx⟩
  -- x : ℝ
  -- hx : x ^ 2 = -1
  -- ⊢ False
  nlinarith [sq_nonneg x]
  -- ✓ goal closed

namespace LangComplex
```

<sub>**Used by:** [`sqrt_neg_one`](#decl-sqrt-neg-one)</sub>

<a id="decl-ofreal-ofnat"></a>

Real numerals stay numerals: the real number $`2`$, viewed as complex, is the complex
number $`2`$. This is condition 1 applied to $`2 = 1 + 1`$.

```lean
@[simp, norm_cast]
theorem ofReal_ofNat {C : Type*} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : ℝ) : C) = OfNat.ofNat n :=
  map_ofNat (algebraMap ℝ C) n

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]
```

<sub>**Used by:** [`inv_one_add_I`](#decl-inv-one-add-i), [`cabs_add_sq`](#decl-cabs-add-sq), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="real-and-imaginary-parts-from-uniqueness"></a>

## Real and imaginary parts, from uniqueness

Condition 3 lets us *name* the $`a`$ and $`b`$ in $`z = a + bi`$. These are Lang's
$`\mathrm{Re}(z)`$ and $`\mathrm{Im}(z)`$ (p. 5), which he introduces a little later. We need
them now, because Lean needs a definition for the conjugate.

<a id="decl-re"></a>

The real part: the $`a`$ in $`z = a + bi`$.

```lean
noncomputable def re (z : C) : ℝ := (repr z).exists.choose.1
```

<sub>**Uses:** [`i`](#decl-langcomplex), [`repr`](#decl-langcomplex) · **Used by:** [`conj`](#decl-conj), [`inv`](#decl-inv), [`cabs`](#decl-cabs), [`iso`](#decl-iso), [`cexp`](S02_PolarForm.md#decl-cexp)</sub>

<a id="decl-im"></a>

The imaginary part: the $`b`$ in $`z = a + bi`$.

```lean
noncomputable def im (z : C) : ℝ := (repr z).exists.choose.2
```

<sub>**Uses:** [`i`](#decl-langcomplex), [`repr`](#decl-langcomplex) · **Used by:** [`conj`](#decl-conj), [`inv`](#decl-inv), [`cabs`](#decl-cabs), [`iso`](#decl-iso), [`cexp`](S02_PolarForm.md#decl-cexp)</sub>

<a id="decl-re-add-im"></a>

Every complex number is $`\mathrm{Re}(z) + \mathrm{Im}(z)\, i`$.

```lean
theorem re_add_im (z : C) : z = (re z : C) + (im z : C) * i :=
  (repr z).exists.choose_spec
```

<sub>**Uses:** [`repr`](#decl-langcomplex) · **Used by:** [`exists_repr`](#decl-exists-repr), [`eq_of_repr`](#decl-eq-of-repr), [`normSq_ne_zero`](#decl-normsq-ne-zero), [`algHom_apply`](#decl-alghom-apply), [`iso`](#decl-iso)</sub>

<a id="decl-exists-repr"></a>

"Write $`z = a + bi`$." Proofs begin with `obtain ⟨a, b, rfl⟩ := exists_repr z`, which
replaces `z` by `a + b * i` everywhere.

```lean
theorem exists_repr (z : C) : ∃ a b : ℝ, z = (a : C) + (b : C) * i :=
  ⟨_, _, re_add_im z⟩
```

<sub>**Uses:** [`re_add_im`](#decl-re-add-im) · **Used by:** [`mul_conj`](#decl-mul-conj), [`conj_mul`](#decl-conj-mul), [`conj_add`](#decl-conj-add), [`conj_conj`](#decl-conj-conj), [`add_conj`](#decl-add-conj), [`cabs_conj`](#decl-cabs-conj), [`cabs_neg`](#decl-cabs-neg), [`sqrt_neg_one`](#decl-sqrt-neg-one), [`iso`](#decl-iso), [`polar_form`](S02_PolarForm.md#decl-polar-form), [`cexp_add`](S02_PolarForm.md#decl-cexp-add)</sub>

<a id="decl-eq-of-repr"></a>

Uniqueness: if $`z = a + bi`$ then $`\mathrm{Re}(z) = a`$ and $`\mathrm{Im}(z) = b`$.

```lean
theorem eq_of_repr {z : C} {a b : ℝ} (h : z = (a : C) + (b : C) * i) :
    re z = a ∧ im z = b :=
  Prod.ext_iff.mp ((repr z).unique (y₁ := (re z, im z)) (y₂ := (a, b)) (re_add_im z) h)

theorem re_repr (a b : ℝ) : re ((a : C) + (b : C) * i) = a := (eq_of_repr rfl).1

theorem im_repr (a b : ℝ) : im ((a : C) + (b : C) * i) = b := (eq_of_repr rfl).2
```

<sub>`eq_of_repr` **Uses:** [`repr`](#decl-langcomplex), [`re_add_im`](#decl-re-add-im) · **Used by:** [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`ofReal_inj`](#decl-ofreal-inj), [`re_eq`](#decl-coe-eq), [`im_eq`](#decl-coe-eq), [`repr_inj`](#decl-repr-inj)<br>`re_repr` **Uses:** [`eq_of_repr`](#decl-eq-of-repr) · **Used by:** [`conj_repr`](#decl-conj-repr), [`mul_conj`](#decl-mul-conj), [`add_conj`](#decl-add-conj), [`cabs_conj`](#decl-cabs-conj), [`triangle_sum`](#decl-triangle-sum), [`cabs_neg`](#decl-cabs-neg), [`repr_inj`](#decl-repr-inj), [`iso`](#decl-iso), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso), [`re_expi`](S02_PolarForm.md#decl-re-expi), [`polar_form`](S02_PolarForm.md#decl-polar-form), [`cexp_add`](S02_PolarForm.md#decl-cexp-add)<br>`im_repr` **Uses:** [`eq_of_repr`](#decl-eq-of-repr) · **Used by:** [`conj_repr`](#decl-conj-repr), [`mul_conj`](#decl-mul-conj), [`cabs_conj`](#decl-cabs-conj), [`triangle_sum`](#decl-triangle-sum), [`cabs_neg`](#decl-cabs-neg), [`repr_inj`](#decl-repr-inj), [`iso`](#decl-iso), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso), [`im_expi`](S02_PolarForm.md#decl-re-expi), [`polar_form`](S02_PolarForm.md#decl-polar-form), [`cexp_add`](S02_PolarForm.md#decl-cexp-add)</sub>

<a id="decl-ofreal-inj"></a>

Different reals stay different in $`\mathbb C`$: $`a = a + 0i`$, and representations are
unique.

```lean
theorem ofReal_inj {a b : ℝ} : (a : C) = b ↔ a = b := by
  -- C : Type u_1
  -- a b : ℝ
  -- ⊢ ↑a = ↑b ↔ a = b
  constructor
  -- case mp
  -- ⊢ ↑a = ↑b → a = b
  --
  -- case mpr
  -- ⊢ a = b → ↑a = ↑b
  · intro h
    -- case mp
    -- h : ↑a = ↑b
    -- ⊢ a = b
    have h1 : (a : C) = (a : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    -- case mp
    -- h1 : ↑a = ↑a + ↑0 * i
    -- ⊢ a = b
    have h2 : (a : C) = (b : C) + ((0 : ℝ) : C) * i := by rw [h]; push_cast; ring
    -- case mp
    -- h2 : ↑a = ↑b + ↑0 * i
    -- ⊢ a = b
    exact (eq_of_repr h1).1.symm.trans (eq_of_repr h2).1
    -- ✓ goal closed
  · rintro rfl
    -- case mpr
    -- a : ℝ
    -- ⊢ ↑a = ↑a
    rfl
    -- ✓ goal closed
```

<sub>**Uses:** [`eq_of_repr`](#decl-eq-of-repr) · **Used by:** [`zero_ne_one'`](#decl-zero-ne-one), [`cabs_mul`](#decl-cabs-mul), [`cabs_add_sq`](#decl-cabs-add-sq), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso)</sub>

<a id="decl-zero-ne-one"></a>

$`0 \ne 1`$ in $`\mathbb C`$, because $`0 \ne 1`$ in $`\mathbb R`$.

```lean
theorem zero_ne_one' : (0 : C) ≠ 1 := by
  -- C : Type u_1
  -- ⊢ 0 ≠ 1
  intro h
  -- h : 0 = 1
  -- ⊢ False
  have : ((0 : ℝ) : C) = ((1 : ℝ) : C) := by push_cast; exact h
  -- this : ↑0 = ↑1
  -- ⊢ False
  exact zero_ne_one (ofReal_inj.mp this)
  -- ✓ goal closed
```

<sub>**Uses:** [`ofReal_inj`](#decl-ofreal-inj) · **Used by:** [`eq_inv`](#decl-eq-inv)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="addition-and-multiplication-p-4"></a>

## Addition and multiplication (p. 4)

"Addition of complex numbers is carried out componentwise." In multiplying, "we use the
rule $`i^2 = -1`$ to simplify a product and to put it in the form $`a + bi`$". In Lean that
rule is the tactic `linear_combination e * i_mul_i`: it checks that the two sides differ
by $`e \cdot (i^2 + 1)`$, which is $`0`$.

<a id="decl-add-repr"></a>

$`(a + bi) + (c + di) = (a + c) + (b + d)i`$.

```lean
theorem add_repr (a b c d : ℝ) :
    ((a : C) + (b : C) * i) + ((c : C) + (d : C) * i)
      = ((a + c : ℝ) : C) + ((b + d : ℝ) : C) * i := by
  -- C : Type u_1
  -- a b c d : ℝ
  -- ⊢ ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i
  push_cast
  -- ⊢ ↑a + ↑b * i + (↑c + ↑d * i) = ↑a + ↑c + (↑b + ↑d) * i
  ring
  -- ✓ goal closed
```

<sub>**Used by:** [`conj_add`](#decl-conj-add), [`iso`](#decl-iso), [`cexp_add`](S02_PolarForm.md#decl-cexp-add)</sub>

Lang's example: $`(2 + 3i) + (-1 + 5i) = 1 + 8i`$.

```lean
example : ((2 : C) + 3 * i) + (-1 + 5 * i) = 1 + 8 * i := by
  -- C : Type u_1
  -- ⊢ 2 + 3 * i + (-1 + 5 * i) = 1 + 8 * i
  ring
  -- ✓ goal closed
```

Lang's example, line by line: $`(2 + 3i)(1 - i) = 5 + i`$.

```lean
example : ((2 : C) + 3 * i) * (1 - i) = 5 + i := by
  -- C : Type u_1
  -- ⊢ (2 + 3 * i) * (1 - i) = 5 + i
  calc ((2 : C) + 3 * i) * (1 - i) = 2 * (1 - i) + 3 * i * (1 - i) := by ring
    _ = 2 - 2 * i + 3 * i - 3 * (i * i) := by ring
    _ = 2 + i - 3 * (-1) := by rw [i_mul_i (C := C)]; ring
                               -- ⊢ 2 - 2 * i + 3 * i - 3 * -1 = 2 + i - 3 * -1
    _ = 2 + 3 + i := by ring
    _ = 5 + i := by norm_num
  -- ✓ goal closed
```

<a id="decl-mul-repr"></a>

The general rule: $`(a + bi)(c + di) = (ac - bd) + (ad + bc)i`$.

```lean
theorem mul_repr (a b c d : ℝ) :
    ((a : C) + (b : C) * i) * ((c : C) + (d : C) * i)
      = ((a * c - b * d : ℝ) : C) + ((a * d + b * c : ℝ) : C) * i := by
  -- C : Type u_1
  -- a b c d : ℝ
  -- ⊢ (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i
  push_cast
  -- ⊢ (↑a + ↑b * i) * (↑c + ↑d * i) = ↑a * ↑c - ↑b * ↑d + (↑a * ↑d + ↑b * ↑c) * i
  linear_combination (b : C) * d * i_mul_i (C := C)
  -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex) · **Used by:** [`conj_mul`](#decl-conj-mul), [`sqrt_neg_one`](#decl-sqrt-neg-one), [`iso`](#decl-iso), [`expi_add`](S02_PolarForm.md#decl-expi-add)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-conjugate-pp-4-5"></a>

## The conjugate (pp. 4–5)

"Let $`\alpha = a + bi`$. We define $`\bar\alpha`$ to be $`a - bi`$."

<a id="decl-conj"></a>

The conjugate $`\bar z = a - bi`$, where $`z = a + bi`$.

```lean
noncomputable def conj (z : C) : C := (re z : C) - (im z : C) * i
```

<sub>**Uses:** [`i`](#decl-langcomplex), [`re`](#decl-re), [`im`](#decl-im) · **Used by:** [`inv`](#decl-inv)</sub>

<a id="decl-conj-repr"></a>

$`\overline{a + bi} = a - bi`$.

```lean
theorem conj_repr (a b : ℝ) : conj ((a : C) + (b : C) * i) = (a : C) - (b : C) * i := by
  -- C : Type u_1
  -- a b : ℝ
  -- ⊢ conj (↑a + ↑b * i) = ↑a - ↑b * i
  rw [conj, re_repr, im_repr]
  -- after rewriting with `conj`:
  --   ⊢ ↑(re (↑a + ↑b * i)) - ↑(im (↑a + ↑b * i)) * i = ↑a - ↑b * i
  -- after rewriting with `re_repr`:
  --   ⊢ ↑a - ↑(im (↑a + ↑b * i)) * i = ↑a - ↑b * i
  -- after rewriting with `im_repr`:
  --   ⊢ ↑a - ↑b * i = ↑a - ↑b * i
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr) · **Used by:** [`mul_conj`](#decl-mul-conj), [`conj_mul`](#decl-conj-mul), [`conj_add`](#decl-conj-add), [`conj_conj`](#decl-conj-conj), [`add_conj`](#decl-add-conj), [`cabs_conj`](#decl-cabs-conj), [`algHom_cases`](#decl-alghom-cases), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso)</sub>

Lang's example: $`\overline{2 + 3i} = 2 - 3i`$.

```lean
example : conj ((2 : C) + 3 * i) = 2 - 3 * i := by
  -- C : Type u_1
  -- ⊢ conj (2 + 3 * i) = 2 - 3 * i
  have := conj_repr (C := C) 2 3
  -- this : conj (↑2 + ↑3 * i) = ↑2 - ↑3 * i
  -- ⊢ conj (2 + 3 * i) = 2 - 3 * i
  push_cast at this
  -- this : conj (2 + 3 * i) = 2 - 3 * i
  -- ⊢ conj (2 + 3 * i) = 2 - 3 * i
  exact this
  -- ✓ goal closed
```

<a id="decl-mul-conj"></a>

"We see at once that $`\alpha\bar\alpha = a^2 + b^2`$" (p. 5):
$`(a + bi)(a - bi) = a^2 - b^2 i^2 = a^2 + b^2`$.

```lean
theorem mul_conj (z : C) : z * conj z = ((re z ^ 2 + im z ^ 2 : ℝ) : C) := by
  -- C : Type u_1
  -- z : C
  -- ⊢ z * conj z = ↑(re z ^ 2 + im z ^ 2)
  obtain ⟨a, b, rfl⟩ := exists_repr z
  -- a b : ℝ
  -- ⊢ (↑a + ↑b * i) * conj (↑a + ↑b * i) = ↑(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  rw [conj_repr, re_repr, im_repr]
  -- after rewriting with `conj_repr`:
  --   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `re_repr`:
  --   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(a ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `im_repr`:
  --   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(a ^ 2 + b ^ 2)
  push_cast
  -- ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑a ^ 2 + ↑b ^ 2
  linear_combination (-(b : C) ^ 2) * i_mul_i (C := C)
  -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex), [`exists_repr`](#decl-exists-repr), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`mul_inv`](#decl-mul-inv), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="division-p-5"></a>

## Division (p. 5)

Division is not one of Lang's conditions. He derives it. If $`\alpha = a + bi \ne 0`$, let
$`\lambda = \bar\alpha / (a^2 + b^2)`$. Then $`\alpha\lambda = \alpha\bar\alpha/(a^2+b^2) = 1`$.
The division by $`a^2 + b^2`$ is division of *real* numbers.

<a id="decl-normsq-ne-zero"></a>

If $`\alpha \ne 0`$ then $`a^2 + b^2 \ne 0`$: otherwise $`a = b = 0`$ and $`\alpha = 0`$.

```lean
theorem normSq_ne_zero {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0 := by
  -- C : Type u_1
  -- z : C
  -- hz : z ≠ 0
  -- ⊢ re z ^ 2 + im z ^ 2 ≠ 0
  intro h
  -- h : re z ^ 2 + im z ^ 2 = 0
  -- ⊢ False
  have ha : re z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  -- ha : re z = 0
  -- ⊢ False
  have hb : im z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  -- hb : im z = 0
  -- ⊢ False
  apply hz
  -- ⊢ z = 0
  rw [re_add_im z, ha, hb]
  -- after rewriting with `re_add_im z`:
  --   ⊢ ↑(re z) + ↑(im z) * i = 0
  -- after rewriting with `ha`:
  --   ⊢ ↑0 + ↑(im z) * i = 0
  -- after rewriting with `hb`:
  --   ⊢ ↑0 + ↑0 * i = 0
  push_cast
  -- ⊢ 0 + 0 * i = 0
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`re_add_im`](#decl-re-add-im) · **Used by:** [`mul_inv`](#decl-mul-inv)</sub>

<a id="decl-inv"></a>

The inverse $`\lambda = \bar\alpha \cdot \dfrac{1}{a^2 + b^2}`$.

```lean
noncomputable def inv (z : C) : C := (((re z ^ 2 + im z ^ 2)⁻¹ : ℝ) : C) * conj z
```

<sub>**Uses:** [`re`](#decl-re), [`im`](#decl-im), [`conj`](#decl-conj)</sub>

<a id="decl-mul-inv"></a>

$`\alpha\lambda = 1`$, because
```math
\alpha \cdot \dfrac{\bar\alpha}{a^2+b^2} = \dfrac{\alpha\bar\alpha}{a^2+b^2} = 1.
```

```lean
theorem mul_inv {z : C} (hz : z ≠ 0) : z * inv z = 1 := by
  -- C : Type u_1
  -- z : C
  -- hz : z ≠ 0
  -- ⊢ z * inv z = 1
  rw [inv, mul_left_comm, mul_conj, ← algebraMap.coe_mul, inv_mul_cancel₀ (normSq_ne_zero hz),
    algebraMap.coe_one]
  -- ✓ goal closed
```

<sub>**Uses:** [`mul_conj`](#decl-mul-conj), [`normSq_ne_zero`](#decl-normsq-ne-zero) · **Used by:** [`inv_mul`](#decl-inv-mul)</sub>

<a id="decl-inv-mul"></a>

$`\lambda\alpha = 1`$ too, by commutativity.

```lean
theorem inv_mul {z : C} (hz : z ≠ 0) : inv z * z = 1 := by
  -- C : Type u_1
  -- z : C
  -- hz : z ≠ 0
  -- ⊢ inv z * z = 1
  rw [mul_comm, mul_inv hz]
  -- after rewriting with `mul_comm`:
  --   ⊢ z * inv z = 1
  -- after rewriting with `mul_inv hz`:
  --   ⊢ 1 = 1
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`mul_inv`](#decl-mul-inv) · **Used by:** [`eq_inv`](#decl-eq-inv)</sub>

<a id="decl-eq-inv"></a>

An inverse is unique: if $`\alpha\mu = 1`$, then $`\mu = \lambda`$. This justifies
calling $`\lambda`$ *the* inverse.

```lean
theorem eq_inv {z w : C} (h : z * w = 1) : w = inv z := by
  -- C : Type u_1
  -- z w : C
  -- h : z * w = 1
  -- ⊢ w = inv z
  have hz : z ≠ 0 := by
    rintro rfl
    -- w : C
    -- h : 0 * w = 1
    -- ⊢ False
    exact zero_ne_one' (by simpa using h)
  -- hz : z ≠ 0
  -- ⊢ w = inv z
  calc w = (inv z * z) * w := by rw [inv_mul hz, one_mul]
    _ = inv z * (z * w) := by ring
    _ = inv z := by rw [h, mul_one]
  -- ✓ goal closed
```

<sub>**Uses:** [`zero_ne_one'`](#decl-zero-ne-one), [`inv_mul`](#decl-inv-mul) · **Used by:** [`inv_one_add_I`](#decl-inv-one-add-i)</sub>

<a id="decl-inv-one-add-i"></a>

**Example** (p. 5): "the conjugate of $`1 + i`$ is $`1 - i`$ and $`(1 + i)(1 - i) = 2`$.
Hence $`(1 + i)^{-1} = \dfrac{1 - i}{2}`$."

```lean
theorem inv_one_add_I : inv (1 + i : C) = ((1 / 2 : ℝ) : C) * (1 - i) := by
  -- C : Type u_1
  -- ⊢ inv (1 + i) = ↑(1 / 2) * (1 - i)
  have h2 : (1 + i : C) * (1 - i) = 2 := by
    linear_combination (-1 : C) * i_mul_i (C := C)
  -- h2 : (1 + i) * (1 - i) = 2
  -- ⊢ inv (1 + i) = ↑(1 / 2) * (1 - i)
  symm
  -- ⊢ ↑(1 / 2) * (1 - i) = inv (1 + i)
  apply eq_inv
  -- ⊢ (1 + i) * (↑(1 / 2) * (1 - i)) = 1
  calc (1 + i : C) * (((1 / 2 : ℝ) : C) * (1 - i))
        = ((1 / 2 : ℝ) : C) * ((1 + i) * (1 - i)) := by ring
    _ = ((1 / 2 : ℝ) : C) * 2 := by rw [h2]
    _ = ((1 / 2 * 2 : ℝ) : C) := by rw [algebraMap.coe_mul, ofReal_ofNat]
    _ = 1 := by norm_num
  -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex), [`ofReal_ofNat`](#decl-ofreal-ofnat), [`eq_inv`](#decl-eq-inv)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="theorem-1-1-p-5"></a>

## Theorem 1.1 (p. 5)

> **Theorem 1.1.** Let $`\alpha, \beta`$ be complex numbers. Then
> $`\overline{\alpha\beta} = \bar\alpha\bar\beta`$,
> $`\overline{\alpha + \beta} = \bar\alpha + \bar\beta`$, and $`\bar{\bar\alpha} = \alpha`$.

Lang: "The proofs follow immediately from the definitions of addition, multiplication,
and the complex conjugate. We leave them as exercises (Exercises 3 and 4)." Here are the
exercises done. Write $`\alpha = a + bi`$ and $`\beta = c + di`$, multiply out, and compare.

<a id="decl-conj-mul"></a>

$`\overline{\alpha\beta} = \bar\alpha\bar\beta`$. Both sides equal
$`(ac - bd) - (ad + bc)i`$.

```lean
theorem conj_mul (α β : C) : conj (α * β) = conj α * conj β := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ conj (α * β) = conj α * conj β
  obtain ⟨a, b, rfl⟩ := exists_repr α
  -- β : C
  -- a b : ℝ
  -- ⊢ conj ((↑a + ↑b * i) * β) = conj (↑a + ↑b * i) * conj β
  obtain ⟨c, d, rfl⟩ := exists_repr β
  -- a b c d : ℝ
  -- ⊢ conj ((↑a + ↑b * i) * (↑c + ↑d * i)) = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)
  rw [mul_repr, conj_repr, conj_repr, conj_repr]
  -- after rewriting with `mul_repr`:
  --   ⊢ conj (↑(a * c - b * d) + ↑(a * d + b * c) * i) = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = (↑a - ↑b * i) * conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = (↑a - ↑b * i) * (↑c - ↑d * i)
  push_cast
  -- ⊢ ↑a * ↑c - ↑b * ↑d - (↑a * ↑d + ↑b * ↑c) * i = (↑a - ↑b * i) * (↑c - ↑d * i)
  linear_combination (-(b : C) * d) * i_mul_i (C := C)
  -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex), [`exists_repr`](#decl-exists-repr), [`mul_repr`](#decl-mul-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`cabs_mul`](#decl-cabs-mul), [`cabs_add_sq`](#decl-cabs-add-sq)</sub>

<a id="decl-conj-add"></a>

$`\overline{\alpha + \beta} = \bar\alpha + \bar\beta`$. Both sides equal
$`(a + c) - (b + d)i`$.

```lean
theorem conj_add (α β : C) : conj (α + β) = conj α + conj β := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ conj (α + β) = conj α + conj β
  obtain ⟨a, b, rfl⟩ := exists_repr α
  -- β : C
  -- a b : ℝ
  -- ⊢ conj (↑a + ↑b * i + β) = conj (↑a + ↑b * i) + conj β
  obtain ⟨c, d, rfl⟩ := exists_repr β
  -- a b c d : ℝ
  -- ⊢ conj (↑a + ↑b * i + (↑c + ↑d * i)) = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)
  rw [add_repr, conj_repr, conj_repr, conj_repr]
  -- after rewriting with `add_repr`:
  --   ⊢ conj (↑(a + c) + ↑(b + d) * i) = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a + c) - ↑(b + d) * i = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a + c) - ↑(b + d) * i = ↑a - ↑b * i + conj (↑c + ↑d * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑(a + c) - ↑(b + d) * i = ↑a - ↑b * i + (↑c - ↑d * i)
  push_cast
  -- ⊢ ↑a + ↑c - (↑b + ↑d) * i = ↑a - ↑b * i + (↑c - ↑d * i)
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`exists_repr`](#decl-exists-repr), [`add_repr`](#decl-add-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`cabs_add_sq`](#decl-cabs-add-sq)</sub>

<a id="decl-conj-conj"></a>

$`\bar{\bar\alpha} = \alpha`$: $`\overline{a - bi} = \overline{a + (-b)i} = a + bi`$.

```lean
theorem conj_conj (α : C) : conj (conj α) = α := by
  -- C : Type u_1
  -- α : C
  -- ⊢ conj (conj α) = α
  obtain ⟨a, b, rfl⟩ := exists_repr α
  -- a b : ℝ
  -- ⊢ conj (conj (↑a + ↑b * i)) = ↑a + ↑b * i
  have h : (a : C) - (b : C) * i = (a : C) + ((-b : ℝ) : C) * i := by push_cast; ring
  -- h : ↑a - ↑b * i = ↑a + ↑(-b) * i
  -- ⊢ conj (conj (↑a + ↑b * i)) = ↑a + ↑b * i
  rw [conj_repr, h, conj_repr]
  -- after rewriting with `conj_repr`:
  --   ⊢ conj (↑a - ↑b * i) = ↑a + ↑b * i
  -- after rewriting with `h`:
  --   ⊢ conj (↑a + ↑(-b) * i) = ↑a + ↑b * i
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑a - ↑(-b) * i = ↑a + ↑b * i
  push_cast
  -- ⊢ ↑a - -↑b * i = ↑a + ↑b * i
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`exists_repr`](#decl-exists-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`cabs_add_sq`](#decl-cabs-add-sq)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="real-part-imaginary-part-absolute-value-pp-5-6"></a>

## Real part, imaginary part, absolute value (pp. 5–6)

<a id="decl-add-conj"></a>

$`\alpha + \bar\alpha = 2a = 2\,\mathrm{Re}(\alpha)`$.

```lean
theorem add_conj (α : C) : α + conj α = 2 * (re α : C) := by
  -- C : Type u_1
  -- α : C
  -- ⊢ α + conj α = 2 * ↑(re α)
  obtain ⟨a, b, rfl⟩ := exists_repr α
  -- a b : ℝ
  -- ⊢ ↑a + ↑b * i + conj (↑a + ↑b * i) = 2 * ↑(re (↑a + ↑b * i))
  rw [conj_repr, re_repr]
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑a + ↑b * i + (↑a - ↑b * i) = 2 * ↑(re (↑a + ↑b * i))
  -- after rewriting with `re_repr`:
  --   ⊢ ↑a + ↑b * i + (↑a - ↑b * i) = 2 * ↑a
  ring
  -- ✓ goal closed
```

<sub>**Uses:** [`exists_repr`](#decl-exists-repr), [`re_repr`](#decl-eq-of-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`cabs_add_sq`](#decl-cabs-add-sq)</sub>

<a id="decl-cabs"></a>

The absolute value $`\lvert\alpha\rvert = \sqrt{a_1^2 + a_2^2}`$ (p. 6).

```lean
noncomputable def cabs (z : C) : ℝ := Real.sqrt (re z ^ 2 + im z ^ 2)

theorem cabs_nonneg (z : C) : 0 ≤ cabs z := Real.sqrt_nonneg _
```

<sub>`cabs` **Uses:** [`re`](#decl-re), [`im`](#decl-im)<br>`cabs_nonneg` **Used by:** [`cabs_mul`](#decl-cabs-mul), [`triangle`](#decl-triangle)</sub>

<a id="decl-cabs-sq"></a>

$`\lvert\alpha\rvert^2 = a_1^2 + a_2^2`$.

```lean
theorem cabs_sq (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2 :=
  Real.sq_sqrt (by positivity)
```

<sub>**Used by:** [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj), [`inv_eq`](#decl-inv-eq)</sub>

<a id="decl-cabs-sq-eq-mul-conj"></a>

"We observe that $`\lvert\alpha\rvert^2 = \alpha\bar\alpha`$."

```lean
theorem cabs_sq_eq_mul_conj (z : C) : ((cabs z ^ 2 : ℝ) : C) = z * conj z := by
  -- C : Type u_1
  -- z : C
  -- ⊢ ↑(cabs z ^ 2) = z * conj z
  rw [cabs_sq, mul_conj]
  -- after rewriting with `cabs_sq`:
  --   ⊢ ↑(re z ^ 2 + im z ^ 2) = z * conj z
  -- after rewriting with `mul_conj`:
  --   ⊢ ↑(re z ^ 2 + im z ^ 2) = ↑(re z ^ 2 + im z ^ 2)
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`mul_conj`](#decl-mul-conj), [`cabs_sq`](#decl-cabs-sq) · **Used by:** [`cabs_mul`](#decl-cabs-mul), [`cabs_add_sq`](#decl-cabs-add-sq)</sub>

<a id="decl-inv-eq"></a>

"In terms of the absolute value, we can write
$`\alpha^{-1} = \bar\alpha/\lvert\alpha\rvert^2`$."

```lean
theorem inv_eq (z : C) : inv z = (((cabs z ^ 2)⁻¹ : ℝ) : C) * conj z := by
  -- C : Type u_1
  -- z : C
  -- ⊢ inv z = ↑(cabs z ^ 2)⁻¹ * conj z
  rw [inv, cabs_sq]
  -- after rewriting with `inv`:
  --   ⊢ ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z = ↑(cabs z ^ 2)⁻¹ * conj z
  -- after rewriting with `cabs_sq`:
  --   ⊢ ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z = ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`cabs_sq`](#decl-cabs-sq)</sub>

<a id="decl-cabs-conj"></a>

$`\lvert\alpha\rvert = \lvert\bar\alpha\rvert`$, "because $`(-a_2)^2 = a_2^2`$" (p. 6).

```lean
theorem cabs_conj (z : C) : cabs (conj z) = cabs z := by
  -- C : Type u_1
  -- z : C
  -- ⊢ cabs (conj z) = cabs z
  obtain ⟨a, b, rfl⟩ := exists_repr z
  -- a b : ℝ
  -- ⊢ cabs (conj (↑a + ↑b * i)) = cabs (↑a + ↑b * i)
  have h : (a : C) - (b : C) * i = (a : C) + ((-b : ℝ) : C) * i := by push_cast; ring
  -- h : ↑a - ↑b * i = ↑a + ↑(-b) * i
  -- ⊢ cabs (conj (↑a + ↑b * i)) = cabs (↑a + ↑b * i)
  rw [conj_repr, h, cabs, cabs, re_repr, im_repr, re_repr, im_repr, neg_sq]
  -- after rewriting with `conj_repr`:
  --   ⊢ cabs (↑a - ↑b * i) = cabs (↑a + ↑b * i)
  -- after rewriting with `h`:
  --   ⊢ cabs (↑a + ↑(-b) * i) = cabs (↑a + ↑b * i)
  -- after rewriting with `cabs`:
  --   ⊢ √(re (↑a + ↑(-b) * i) ^ 2 + im (↑a + ↑(-b) * i) ^ 2) = cabs (↑a + ↑b * i)
  -- after rewriting with `cabs`:
  --   ⊢ √(re (↑a + ↑(-b) * i) ^ 2 + im (↑a + ↑(-b) * i) ^ 2) =
  --       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `re_repr`:
  --   ⊢ √(a ^ 2 + im (↑a + ↑(-b) * i) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `im_repr`:
  --   ⊢ √(a ^ 2 + (-b) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `re_repr`:
  --   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `im_repr`:
  --   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)
  -- after rewriting with `neg_sq`:
  --   ⊢ √(a ^ 2 + b ^ 2) = √(a ^ 2 + b ^ 2)
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`exists_repr`](#decl-exists-repr), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`conj_repr`](#decl-conj-repr) · **Used by:** [`triangle`](#decl-triangle)</sub>

<a id="decl-re-le-cabs"></a>

The real part is at most the absolute value:
```math
a \le \lvert a\rvert = \sqrt{a^2} \le \sqrt{a^2 + b^2}.
```
Lang uses this in the proof of Theorem 1.2 and asks for a justification in Exercise 5.

```lean
theorem re_le_cabs (z : C) : re z ≤ cabs z := by
  -- C : Type u_1
  -- z : C
  -- ⊢ re z ≤ cabs z
  calc re z ≤ |re z| := le_abs_self _
    _ = Real.sqrt (re z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (re z ^ 2 + im z ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (im z)])
  -- ✓ goal closed
```

<sub>**Used by:** [`triangle`](#decl-triangle)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="theorem-1-2-pp-6-7"></a>

## Theorem 1.2 (pp. 6–7)

> **Theorem 1.2.** If $`\alpha, \beta`$ are complex numbers, then
> $`\lvert\alpha\beta\rvert = \lvert\alpha\rvert\lvert\beta\rvert`$ and
> $`\lvert\alpha + \beta\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert`$.

Lang proves both by computing with conjugates *inside* $`\mathbb C`$, then reading off an
equation between real numbers. In Lean that last step is `ofReal_inj`: two real numbers
that are equal as complex numbers are equal.

<a id="decl-cabs-mul"></a>

**Theorem 1.2, first part:** $`\lvert\alpha\beta\rvert = \lvert\alpha\rvert\lvert\beta\rvert`$.

*Proof (Lang).*
```math
\lvert\alpha\beta\rvert^2 = \alpha\beta\overline{\alpha\beta} = \alpha\bar\alpha\beta\bar\beta
= \lvert\alpha\rvert^2\lvert\beta\rvert^2.
```
Take the square root.

```lean
theorem cabs_mul (α β : C) : cabs (α * β) = cabs α * cabs β := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ cabs (α * β) = cabs α * cabs β
  have in_C : ((cabs (α * β) ^ 2 : ℝ) : C) = ((cabs α ^ 2 * cabs β ^ 2 : ℝ) : C) := by
    calc ((cabs (α * β) ^ 2 : ℝ) : C)
          = α * β * conj (α * β) := cabs_sq_eq_mul_conj _
      _ = α * β * (conj α * conj β) := by rw [conj_mul]
      _ = (α * conj α) * (β * conj β) := by ring
      _ = ((cabs α ^ 2 : ℝ) : C) * ((cabs β ^ 2 : ℝ) : C) := by
          rw [cabs_sq_eq_mul_conj, cabs_sq_eq_mul_conj]
          -- after rewriting with `cabs_sq_eq_mul_conj`:
          --   ⊢ α * conj α * (β * conj β) = α * conj α * ↑(cabs β ^ 2)
          -- after rewriting with `cabs_sq_eq_mul_conj`:
          --   ⊢ α * conj α * (β * conj β) = α * conj α * (β * conj β)
          -- ✓ goal closed (`rw` finishes by trying `rfl`)
      _ = ((cabs α ^ 2 * cabs β ^ 2 : ℝ) : C) := by push_cast; ring
  -- in_C : ↑(cabs (α * β) ^ 2) = ↑(cabs α ^ 2 * cabs β ^ 2)
  -- ⊢ cabs (α * β) = cabs α * cabs β
  have in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2 := by
    rw [ofReal_inj.mp in_C]
    -- ⊢ cabs α ^ 2 * cabs β ^ 2 = (cabs α * cabs β) ^ 2
    ring
  -- in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2
  -- ⊢ cabs (α * β) = cabs α * cabs β
  -- "Taking the square root": both sides are ≥ 0.
  exact (sq_eq_sq₀ (cabs_nonneg _) (mul_nonneg (cabs_nonneg _) (cabs_nonneg _))).mp in_R
  -- ✓ goal closed
```

<sub>**Uses:** [`ofReal_inj`](#decl-ofreal-inj), [`conj_mul`](#decl-conj-mul), [`cabs_nonneg`](#decl-cabs), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj) · **Used by:** [`triangle`](#decl-triangle)</sub>

<a id="decl-cabs-add-sq"></a>

The identity at the heart of the triangle inequality (p. 7):
```math
\lvert\alpha + \beta\rvert^2
= \lvert\alpha\rvert^2 + 2\,\mathrm{Re}(\beta\bar\alpha) + \lvert\beta\rvert^2.
```

*Proof (Lang).* Expand $`(\alpha + \beta)(\bar\alpha + \bar\beta)`$. The two middle terms
are $`\beta\bar\alpha + \alpha\bar\beta`$, and $`\alpha\bar\beta = \overline{\beta\bar\alpha}`$,
so they add up to $`2\,\mathrm{Re}(\beta\bar\alpha)`$.

```lean
theorem cabs_add_sq (α β : C) :
    cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2
  have in_C : ((cabs (α + β) ^ 2 : ℝ) : C)
      = ((cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 : ℝ) : C) := by
    calc ((cabs (α + β) ^ 2 : ℝ) : C)
          = (α + β) * conj (α + β) := cabs_sq_eq_mul_conj _
      _ = (α + β) * (conj α + conj β) := by rw [conj_add]
      _ = α * conj α + β * conj α + α * conj β + β * conj β := by ring
      _ = α * conj α + (β * conj α + conj (β * conj α)) + β * conj β := by
          rw [conj_mul, conj_conj]
          -- after rewriting with `conj_mul`:
          --   ⊢ α * conj α + β * conj α + α * conj β + β * conj β =
          --       α * conj α + (β * conj α + conj β * conj (conj α)) + β * conj β
          -- after rewriting with `conj_conj`:
          --   ⊢ α * conj α + β * conj α + α * conj β + β * conj β =
          --       α * conj α + (β * conj α + conj β * α) + β * conj β
          ring
          -- ✓ goal closed
      _ = ((cabs α ^ 2 : ℝ) : C) + 2 * (re (β * conj α) : C)
            + ((cabs β ^ 2 : ℝ) : C) := by
          rw [add_conj, cabs_sq_eq_mul_conj, cabs_sq_eq_mul_conj]
          -- after rewriting with `add_conj`:
          --   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =
          --       ↑(cabs α ^ 2) + 2 * ↑(re (β * conj α)) + ↑(cabs β ^ 2)
          -- after rewriting with `cabs_sq_eq_mul_conj`:
          --   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =
          --       α * conj α + 2 * ↑(re (β * conj α)) + ↑(cabs β ^ 2)
          -- after rewriting with `cabs_sq_eq_mul_conj`:
          --   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =
          --       α * conj α + 2 * ↑(re (β * conj α)) + β * conj β
          -- ✓ goal closed (`rw` finishes by trying `rfl`)
      _ = ((cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 : ℝ) : C) := by push_cast; ring
  -- in_C : ↑(cabs (α + β) ^ 2) = ↑(cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2)
  -- ⊢ cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2
  exact ofReal_inj.mp in_C
  -- ✓ goal closed
```

<sub>**Uses:** [`ofReal_ofNat`](#decl-ofreal-ofnat), [`ofReal_inj`](#decl-ofreal-inj), [`conj_mul`](#decl-conj-mul), [`conj_add`](#decl-conj-add), [`conj_conj`](#decl-conj-conj), [`add_conj`](#decl-add-conj), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj) · **Used by:** [`triangle`](#decl-triangle)</sub>

<a id="decl-triangle"></a>

**Theorem 1.2, second part: the triangle inequality**
$`\lvert\alpha + \beta\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert`$.

*Proof (Lang).* Since the real part is at most the absolute value,
```math
2\,\mathrm{Re}(\beta\bar\alpha) \le 2\lvert\beta\bar\alpha\rvert
= 2\lvert\beta\rvert\lvert\alpha\rvert,
```
and so
```math
\lvert\alpha + \beta\rvert^2 \le \lvert\alpha\rvert^2 + 2\lvert\beta\rvert\lvert\alpha\rvert
+ \lvert\beta\rvert^2 = (\lvert\alpha\rvert + \lvert\beta\rvert)^2.
```
Taking the square root gives the result.

```lean
theorem triangle (α β : C) : cabs (α + β) ≤ cabs α + cabs β := by
  -- C : Type u_1
  -- α β : C
  -- ⊢ cabs (α + β) ≤ cabs α + cabs β
  have re_le : re (β * conj α) ≤ cabs β * cabs α := by
    calc re (β * conj α) ≤ cabs (β * conj α) := re_le_cabs _
      _ = cabs β * cabs (conj α) := cabs_mul _ _
      _ = cabs β * cabs α := by rw [cabs_conj]
  -- re_le : re (β * conj α) ≤ cabs β * cabs α
  -- ⊢ cabs (α + β) ≤ cabs α + cabs β
  have squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2 := by
    rw [cabs_add_sq]
    -- ⊢ cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 ≤ (cabs α + cabs β) ^ 2
    nlinarith only [re_le]
  -- squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2
  -- ⊢ cabs (α + β) ≤ cabs α + cabs β
  exact (sq_le_sq₀ (cabs_nonneg _) (add_nonneg (cabs_nonneg _) (cabs_nonneg _))).mp squared
  -- ✓ goal closed
```

<sub>**Uses:** [`cabs_nonneg`](#decl-cabs), [`cabs_conj`](#decl-cabs-conj), [`re_le_cabs`](#decl-re-le-cabs), [`cabs_mul`](#decl-cabs-mul), [`cabs_add_sq`](#decl-cabs-add-sq) · **Used by:** [`triangle_sum`](#decl-triangle-sum)</sub>

<a id="decl-triangle-sum"></a>

"It also applies to a sum of several terms":
$`\lvert z_1 + \cdots + z_n\rvert \le \lvert z_1\rvert + \cdots + \lvert z_n\rvert`$.
Lang leaves the proof implicit. It is induction on the number of terms, using the
triangle inequality at each step.

```lean
theorem triangle_sum {ι : Type*} (s : Finset ι) (z : ι → C) :
    cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k) := by
  -- C : Type u_1
  -- ι : Type u_2
  -- s : Finset ι
  -- z : ι → C
  -- ⊢ cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : C) = ((0 : ℝ) : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    -- case empty
    -- h0 : 0 = ↑0 + ↑0 * i
    -- ⊢ cabs (∑ k ∈ ∅, z k) ≤ ∑ k ∈ ∅, cabs (z k)
    simp only [Finset.sum_empty, cabs, h0, re_repr, im_repr]
    -- case empty
    -- ⊢ √(0 ^ 2 + 0 ^ 2) ≤ 0
    norm_num
    -- ✓ goal closed
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    -- after rewriting with `Finset.sum_insert hk`:
    --   case insert
    --   ⊢ cabs (z k + ∑ x ∈ s, z x) ≤ ∑ k ∈ insert k s, cabs (z k)
    -- after rewriting with `Finset.sum_insert hk`:
    --   case insert
    --   ⊢ cabs (z k + ∑ x ∈ s, z x) ≤ cabs (z k) + ∑ x ∈ s, cabs (z x)
    calc cabs (z k + ∑ j ∈ s, z j) ≤ cabs (z k) + cabs (∑ j ∈ s, z j) := triangle _ _
      _ ≤ cabs (z k) + ∑ j ∈ s, cabs (z j) := by linarith
  -- ✓ goal closed
```

<sub>**Uses:** [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`triangle`](#decl-triangle)</sub>

<sub>[↑ contents](#contents)</sub>

<a id="exercise-p-7"></a>

## Exercise: $`\lvert -z\rvert = \lvert z\rvert`$ (p. 7)

Lang states this and writes only "Proof?". Try it before opening the solution. Hint:
if $`z = a + bi`$ then $`-z = (-a) + (-b)i`$, and $`(-a)^2 = a^2`$.

<details>
<summary>Solution</summary>

<a id="decl-cabs-neg"></a>

```lean
theorem cabs_neg (z : C) : cabs (-z) = cabs z := by
  -- C : Type u_1
  -- z : C
  -- ⊢ cabs (-z) = cabs z
  obtain ⟨a, b, rfl⟩ := exists_repr z
  -- a b : ℝ
  -- ⊢ cabs (-(↑a + ↑b * i)) = cabs (↑a + ↑b * i)
  have h : -((a : C) + (b : C) * i) = ((-a : ℝ) : C) + ((-b : ℝ) : C) * i := by
    push_cast
    -- ⊢ -(↑a + ↑b * i) = -↑a + -↑b * i
    ring
  -- h : -(↑a + ↑b * i) = ↑(-a) + ↑(-b) * i
  -- ⊢ cabs (-(↑a + ↑b * i)) = cabs (↑a + ↑b * i)
  rw [h, cabs, cabs, re_repr, im_repr, re_repr, im_repr, neg_sq, neg_sq]
  -- after rewriting with `h`:
  --   ⊢ cabs (↑(-a) + ↑(-b) * i) = cabs (↑a + ↑b * i)
  -- after rewriting with `cabs`:
  --   ⊢ √(re (↑(-a) + ↑(-b) * i) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) = cabs (↑a + ↑b * i)
  -- after rewriting with `cabs`:
  --   ⊢ √(re (↑(-a) + ↑(-b) * i) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) =
  --       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `re_repr`:
  --   ⊢ √((-a) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) =
  --       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `im_repr`:
  --   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `re_repr`:
  --   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(a ^ 2 + im (↑a + ↑b * i) ^ 2)
  -- after rewriting with `im_repr`:
  --   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)
  -- after rewriting with `neg_sq`:
  --   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)
  -- after rewriting with `neg_sq`:
  --   ⊢ √(a ^ 2 + b ^ 2) = √(a ^ 2 + b ^ 2)
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<sub>**Uses:** [`exists_repr`](#decl-exists-repr), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr)</sub>

</details>

```lean
end LangComplex
```

<sub>[↑ contents](#contents)</sub>

<a id="mathlib-s-is-a-model-of-lang-s-definition"></a>

## Mathlib's ℂ is a model of Lang's definition

Everything above holds for *any* `C` satisfying Lang's conditions. Lang never shows that
such a `C` exists. We show it here: Mathlib's `ℂ`, built as pairs of reals, satisfies all
four conditions. Conditions 1 and 4 hold because Mathlib already provides `CommRing ℂ`
and `Algebra ℝ ℂ`. Conditions 2 and 3 are checked below.

This is the one place in the file where Mathlib's theorems about `ℂ` may appear: we are
checking Mathlib's construction, not proving Lang's theorems.

<a id="decl-mathlibmodel"></a>

Mathlib's complex numbers satisfy Lang's definition.

```lean
noncomputable instance mathlibModel : LangComplex ℂ where
  i := Complex.I
  i_mul_i := Complex.I_mul_I
  repr z := ⟨(z.re, z.im), by simp [Complex.re_add_im], fun p hp => by
    -- z : ℂ
    -- p : ℝ × ℝ
    -- hp : (fun p => z = ↑p.1 + ↑p.2 * Complex.I) p
    -- ⊢ p = (z.re, z.im)
    have h1 := congrArg Complex.re hp
    -- h1 : z.re = (↑p.1 + ↑p.2 * Complex.I).re
    -- ⊢ p = (z.re, z.im)
    have h2 := congrArg Complex.im hp
    -- h2 : z.im = (↑p.1 + ↑p.2 * Complex.I).im
    -- ⊢ p = (z.re, z.im)
    simp at h1 h2
    -- h1 : z.re = p.1
    -- h2 : z.im = p.2
    -- ⊢ p = (z.re, z.im)
    ext <;> simp [h1, h2]⟩
    -- ✓ goal closed

namespace LangComplex
```

<sub>**Uses:** [`LangComplex`](#decl-langcomplex)</sub>

**The bridge.** On `ℂ`, Lang's notions agree with Mathlib's. Each proof uses
uniqueness of representation: both sides are "the $`a`$ of $`z = a + bi`$".

<a id="decl-i-eq"></a>

In the model, Lang's $`i`$ is Mathlib's `Complex.I`.

```lean
theorem i_eq : (i : ℂ) = Complex.I := rfl
```

<sub>**Used by:** [`repr_eq`](#decl-coe-eq), [`conj_eq`](#decl-coe-eq), [`expi_eq`](S02_PolarForm.md#decl-expi-eq)</sub>

<a id="decl-coe-eq"></a>

In the model, the coercion from ℝ is Mathlib's `Complex.ofReal`.

```lean
theorem coe_eq (a : ℝ) : ((a : ℝ) : ℂ) = Complex.ofReal a := rfl

theorem repr_eq (z : ℂ) : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * i := by
  -- z : ℂ
  -- ⊢ z = ↑z.re + ↑z.im * i
  rw [i_eq, coe_eq, coe_eq, Complex.re_add_im]
  -- after rewriting with `i_eq`:
  --   ⊢ z = ↑z.re + ↑z.im * Complex.I
  -- after rewriting with `coe_eq`:
  --   ⊢ z = ↑z.re + ↑z.im * Complex.I
  -- after rewriting with `coe_eq`:
  --   ⊢ z = ↑z.re + ↑z.im * Complex.I
  -- after rewriting with `Complex.re_add_im`:
  --   ⊢ z = z
  -- ✓ goal closed (`rw` finishes by trying `rfl`)

theorem re_eq (z : ℂ) : re z = z.re := (eq_of_repr (repr_eq z)).1

theorem im_eq (z : ℂ) : im z = z.im := (eq_of_repr (repr_eq z)).2

theorem conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z := by
  -- z : ℂ
  -- ⊢ conj z = (starRingEnd ℂ) z
  rw [conj, re_eq, im_eq, i_eq, coe_eq, coe_eq]
  -- after rewriting with `conj`:
  --   ⊢ ↑(re z) - ↑(im z) * i = (starRingEnd ℂ) z
  -- after rewriting with `re_eq`:
  --   ⊢ ↑z.re - ↑(im z) * i = (starRingEnd ℂ) z
  -- after rewriting with `im_eq`:
  --   ⊢ ↑z.re - ↑z.im * i = (starRingEnd ℂ) z
  -- after rewriting with `i_eq`:
  --   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z
  -- after rewriting with `coe_eq`:
  --   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z
  -- after rewriting with `coe_eq`:
  --   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z
  apply Complex.ext <;> simp
  -- ✓ goal closed

theorem cabs_eq (z : ℂ) : cabs z = ‖z‖ := by
  -- z : ℂ
  -- ⊢ cabs z = ‖z‖
  rw [cabs, re_eq, im_eq, Complex.norm_def, Complex.normSq_apply]
  -- after rewriting with `cabs`:
  --   ⊢ √(re z ^ 2 + im z ^ 2) = ‖z‖
  -- after rewriting with `re_eq`:
  --   ⊢ √(z.re ^ 2 + im z ^ 2) = ‖z‖
  -- after rewriting with `im_eq`:
  --   ⊢ √(z.re ^ 2 + z.im ^ 2) = ‖z‖
  -- after rewriting with `Complex.norm_def`:
  --   ⊢ √(z.re ^ 2 + z.im ^ 2) = √(Complex.normSq z)
  -- after rewriting with `Complex.normSq_apply`:
  --   ⊢ √(z.re ^ 2 + z.im ^ 2) = √(z.re * z.re + z.im * z.im)
  ring_nf
  -- ✓ goal closed
```

<sub>`coe_eq` **Used by:** [`repr_eq`](#decl-coe-eq), [`conj_eq`](#decl-coe-eq), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq)<br>`repr_eq` **Uses:** [`i_eq`](#decl-i-eq), [`coe_eq`](#decl-coe-eq) · **Used by:** [`re_eq`](#decl-coe-eq), [`im_eq`](#decl-coe-eq)<br>`re_eq` **Uses:** [`eq_of_repr`](#decl-eq-of-repr), [`repr_eq`](#decl-coe-eq) · **Used by:** [`conj_eq`](#decl-coe-eq), [`cabs_eq`](#decl-coe-eq), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq)<br>`im_eq` **Uses:** [`eq_of_repr`](#decl-eq-of-repr), [`repr_eq`](#decl-coe-eq) · **Used by:** [`conj_eq`](#decl-coe-eq), [`cabs_eq`](#decl-coe-eq), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq)<br>`conj_eq` **Uses:** [`i_eq`](#decl-i-eq), [`coe_eq`](#decl-coe-eq), [`re_eq`](#decl-coe-eq), [`im_eq`](#decl-coe-eq)<br>`cabs_eq` **Uses:** [`re_eq`](#decl-coe-eq), [`im_eq`](#decl-coe-eq)</sub>

So Lang's Theorem 1.2, proved above from his axioms alone, gives Mathlib's
`norm_mul` and `norm_add_le` for `ℂ`.

```lean
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := by
  -- z w : ℂ
  -- ⊢ ‖z * w‖ = ‖z‖ * ‖w‖
  simpa only [cabs_eq] using cabs_mul z w
  -- ✓ goal closed

example (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  -- z w : ℂ
  -- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖
  simpa only [cabs_eq] using triangle z w
  -- ✓ goal closed

end LangComplex
```

<sub>[↑ contents](#contents)</sub>

<a id="coda-there-is-only-one"></a>

## Coda: there is only one ℂ

This section is not in Lang. Lang's definition describes the complex numbers by
properties, so we may ask: could two different structures both satisfy them? No. Any two
models are isomorphic, and in exactly two ways. Logicians call an axiom system with this
property *categorical*. ("Complete ordered field" is another: it describes ℝ alone.)

The argument uses nothing but Lang's conditions:

1. In any model, the only square roots of $`-1`$ are $`i`$ and $`-i`$.
2. A map between models that respects $`+`$, $`\times`$ and the reals is determined by where
   it sends $`i`$, because $`a + bi \mapsto a + b\,\varphi(i)`$. By step 1, there are two
   choices: $`i \mapsto i`$ and $`i \mapsto -i`$.
3. The first choice is the isomorphism $`a + bi \mapsto a + bi`$. The second is that
   isomorphism followed by conjugation, and the two differ.

So the axioms cannot tell $`i`$ from $`-i`$. That is why conjugation preserves $`+`$ and $`\times`$
(Theorem 1.1). The two-element group $`\{\mathrm{id}, \text{conjugation}\}`$ is the Galois
group of $`\mathbb C`$ over $`\mathbb R`$, the first example in Galois theory.

```lean
namespace LangComplex

variable {C D : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D]
```

<a id="decl-repr-inj"></a>

Comparing coefficients: if $`a + bi = c + di`$ then $`a = c`$ and $`b = d`$. This is
condition 3, uniqueness, in its most usable form.

```lean
theorem repr_inj {a b c d : ℝ} (h : (a : C) + (b : C) * i = (c : C) + (d : C) * i) :
    a = c ∧ b = d :=
  ⟨(re_repr a b).symm.trans (eq_of_repr h).1, (im_repr a b).symm.trans (eq_of_repr h).2⟩
```

<sub>**Uses:** [`eq_of_repr`](#decl-eq-of-repr), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr) · **Used by:** [`sqrt_neg_one`](#decl-sqrt-neg-one)</sub>

<a id="decl-sqrt-neg-one"></a>

**Step 1.** The only square roots of $`-1`$ are $`i`$ and $`-i`$. Write $`w = a + bi`$. Then
$`w^2 = (a^2 - b^2) + 2abi = -1 + 0i`$, so $`a^2 - b^2 = -1`$ and $`ab = 0`$. If $`b = 0`$ then
$`a^2 = -1`$, which no real number satisfies. So $`a = 0`$ and $`b^2 = 1`$, so $`b = \pm 1`$.

```lean
theorem sqrt_neg_one {w : C} (h : w * w = -1) : w = i ∨ w = -i := by
  -- C : Type u_1
  -- w : C
  -- h : w * w = -1
  -- ⊢ w = i ∨ w = -i
  obtain ⟨a, b, rfl⟩ := exists_repr w
  -- a b : ℝ
  -- h : (↑a + ↑b * i) * (↑a + ↑b * i) = -1
  -- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i
  have h' : ((a * a - b * b : ℝ) : C) + ((a * b + b * a : ℝ) : C) * i
      = ((-1 : ℝ) : C) + ((0 : ℝ) : C) * i := by
    rw [← mul_repr, h]
    -- after rewriting with `← mul_repr`:
    --   ⊢ (↑a + ↑b * i) * (↑a + ↑b * i) = ↑(-1) + ↑0 * i
    -- after rewriting with `h`:
    --   ⊢ -1 = ↑(-1) + ↑0 * i
    push_cast
    -- ⊢ -1 = -1 + 0 * i
    ring
  -- h' : ↑(a * a - b * b) + ↑(a * b + b * a) * i = ↑(-1) + ↑0 * i
  -- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i
  obtain ⟨h1, h2⟩ := repr_inj h'
  -- h1 : a * a - b * b = -1
  -- h2 : a * b + b * a = 0
  -- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i
  have ha : a = 0 := by
    by_contra ha
    -- ha : ¬a = 0
    -- ⊢ False
    have hb : b = 0 := by
      have hab : a * b = 0 := by linarith only [h2]
      -- hab : a * b = 0
      -- ⊢ b = 0
      exact (mul_eq_zero.mp hab).resolve_left ha
    -- hb : b = 0
    -- ⊢ False
    exact no_real_sqrt_neg_one ⟨a, by rw [hb] at h1; linear_combination h1⟩
  -- ha : a = 0
  -- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i
  subst ha
  -- b : ℝ
  -- h : (↑0 + ↑b * i) * (↑0 + ↑b * i) = -1
  -- h' : ↑(0 * 0 - b * b) + ↑(0 * b + b * 0) * i = ↑(-1) + ↑0 * i
  -- h1 : 0 * 0 - b * b = -1
  -- h2 : 0 * b + b * 0 = 0
  -- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i
  have hb : (b - 1) * (b + 1) = 0 := by linear_combination -h1
  -- hb : (b - 1) * (b + 1) = 0
  -- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i
  rcases mul_eq_zero.mp hb with hb | hb
  -- case inl
  -- hb✝ : (b - 1) * (b + 1) = 0
  -- hb : b - 1 = 0
  -- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i
  --
  -- case inr
  -- hb✝ : (b - 1) * (b + 1) = 0
  -- hb : b + 1 = 0
  -- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i
  · left
    -- case inl
    -- ⊢ ↑0 + ↑b * i = i
    rw [show b = 1 by linarith only [hb]]
    -- case inl
    -- ⊢ ↑0 + ↑1 * i = i
    push_cast
    -- case inl
    -- ⊢ 0 + 1 * i = i
    ring
    -- ✓ goal closed
  · right
    -- case inr
    -- ⊢ ↑0 + ↑b * i = -i
    rw [show b = -1 by linarith only [hb]]
    -- case inr
    -- ⊢ ↑0 + ↑(-1) * i = -i
    push_cast
    -- case inr
    -- ⊢ 0 + -1 * i = -i
    ring
    -- ✓ goal closed
```

<sub>**Uses:** [`no_real_sqrt_neg_one`](#decl-no-real-sqrt-neg-one), [`exists_repr`](#decl-exists-repr), [`mul_repr`](#decl-mul-repr), [`repr_inj`](#decl-repr-inj) · **Used by:** [`algHom_cases`](#decl-alghom-cases)</sub>

<a id="decl-alghom-apply"></a>

**Step 2.** A homomorphism of models is determined by where it sends $`i`$:
$`\varphi(a + bi) = \varphi(a) + \varphi(b)\,\varphi(i) = a + b\,\varphi(i)`$. Here
`C →ₐ[ℝ] D` is Mathlib's type of maps respecting $`+`$, $`\times`$ and the reals
("ℝ-algebra homomorphisms"); `map_add`, `map_mul` and `commutes` are those three
properties. Only the source `C` needs to be a model here.

```lean
theorem algHom_apply (φ : C →ₐ[ℝ] D) (z : C) : φ z = (re z : D) + (im z : D) * φ i := by
  -- C : Type u_1
  -- D : Type u_2
  -- φ : C →ₐ[ℝ] D
  -- z : C
  -- ⊢ φ z = ↑(re z) + ↑(im z) * φ i
  conv_lhs => rw [re_add_im z]
  -- ⊢ φ (↑(re z) + ↑(im z) * i) = ↑(re z) + ↑(im z) * φ i
  rw [map_add, map_mul]
  -- after rewriting with `map_add`:
  --   ⊢ φ ↑(re z) + φ (↑(im z) * i) = ↑(re z) + ↑(im z) * φ i
  -- after rewriting with `map_mul`:
  --   ⊢ φ ↑(re z) + φ ↑(im z) * φ i = ↑(re z) + ↑(im z) * φ i
  -- `erw`: the coercion `(a : C)` is `algebraMap ℝ C a` only after unfolding a definition
  erw [φ.commutes, φ.commutes]
  -- ✓ goal closed

variable [LangComplex D]
```

<sub>**Uses:** [`re_add_im`](#decl-re-add-im) · **Used by:** [`algHom_cases`](#decl-alghom-cases)</sub>

<a id="decl-iso"></a>

**Step 3.** The isomorphism $`a + bi \mapsto a + bi`$ between any two models. Its
inverse is the same recipe in the other direction, and it respects $`+`$ and $`\times`$
because both models add and multiply by the same rules (`add_repr`, `mul_repr`).

```lean
noncomputable def iso : C ≃ₐ[ℝ] D where
  toFun z := (re z : D) + (im z : D) * i
  invFun w := (re w : C) + (im w : C) * i
  left_inv z := by
    -- C : Type u_1
    -- D : Type u_2
    -- z : C
    -- ⊢ (fun w => ↑(re w) + ↑(im w) * i) ((fun z => ↑(re z) + ↑(im z) * i) z) = z
    dsimp only
    -- ⊢ ↑(re (↑(re z) + ↑(im z) * i)) + ↑(im (↑(re z) + ↑(im z) * i)) * i = z
    rw [re_repr, im_repr, ← re_add_im z]
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(re z) + ↑(im (↑(re z) + ↑(im z) * i)) * i = z
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(re z) + ↑(im z) * i = z
    -- after rewriting with `← re_add_im z`:
    --   ⊢ z = z
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  right_inv w := by
    -- C : Type u_1
    -- D : Type u_2
    -- w : D
    -- ⊢ (fun z => ↑(re z) + ↑(im z) * i) ((fun w => ↑(re w) + ↑(im w) * i) w) = w
    dsimp only
    -- ⊢ ↑(re (↑(re w) + ↑(im w) * i)) + ↑(im (↑(re w) + ↑(im w) * i)) * i = w
    rw [re_repr, im_repr, ← re_add_im w]
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(re w) + ↑(im (↑(re w) + ↑(im w) * i)) * i = w
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(re w) + ↑(im w) * i = w
    -- after rewriting with `← re_add_im w`:
    --   ⊢ w = w
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  map_mul' x y := by
    -- C : Type u_1
    -- D : Type u_2
    -- x y : C
    -- ⊢ ↑(re (x * y)) + ↑(im (x * y)) * i = (↑(re x) + ↑(im x) * i) * (↑(re y) + ↑(im y) * i)
    obtain ⟨a, b, rfl⟩ := exists_repr x
    -- y : C
    -- a b : ℝ
    -- ⊢ ↑(re ((↑a + ↑b * i) * y)) + ↑(im ((↑a + ↑b * i) * y)) * i =
    --     (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) * (↑(re y) + ↑(im y) * i)
    obtain ⟨c, d, rfl⟩ := exists_repr y
    -- a b c d : ℝ
    -- ⊢ ↑(re ((↑a + ↑b * i) * (↑c + ↑d * i))) + ↑(im ((↑a + ↑b * i) * (↑c + ↑d * i))) * i =
    --     (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *
    --       (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    rw [mul_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr, mul_repr]
    -- after rewriting with `mul_repr`:
    --   ⊢ ↑(re (↑(a * c - b * d) + ↑(a * d + b * c) * i)) +
    --         ↑(im (↑(a * c - b * d) + ↑(a * d + b * c) * i)) * i =
    --       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(im (↑(a * c - b * d) + ↑(a * d + b * c) * i)) * i =
    --       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =
    --       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =
    --       (↑a + ↑(im (↑a + ↑b * i)) * i) * (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =
    --       (↑a + ↑b * i) * (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = (↑a + ↑b * i) * (↑c + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = (↑a + ↑b * i) * (↑c + ↑d * i)
    -- after rewriting with `mul_repr`:
    --   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = ↑(a * c - b * d) + ↑(a * d + b * c) * i
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  map_add' x y := by
    -- C : Type u_1
    -- D : Type u_2
    -- x y : C
    -- ⊢ ↑(re (x + y)) + ↑(im (x + y)) * i = ↑(re x) + ↑(im x) * i + (↑(re y) + ↑(im y) * i)
    obtain ⟨a, b, rfl⟩ := exists_repr x
    -- y : C
    -- a b : ℝ
    -- ⊢ ↑(re (↑a + ↑b * i + y)) + ↑(im (↑a + ↑b * i + y)) * i =
    --     ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i + (↑(re y) + ↑(im y) * i)
    obtain ⟨c, d, rfl⟩ := exists_repr y
    -- a b c d : ℝ
    -- ⊢ ↑(re (↑a + ↑b * i + (↑c + ↑d * i))) + ↑(im (↑a + ↑b * i + (↑c + ↑d * i))) * i =
    --     ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +
    --       (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    rw [add_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr, add_repr]
    -- after rewriting with `add_repr`:
    --   ⊢ ↑(re (↑(a + c) + ↑(b + d) * i)) + ↑(im (↑(a + c) + ↑(b + d) * i)) * i =
    --       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a + c) + ↑(im (↑(a + c) + ↑(b + d) * i)) * i =
    --       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i =
    --       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +
    --         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i =
    --       ↑a + ↑(im (↑a + ↑b * i)) * i + (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `re_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑c + ↑(im (↑c + ↑d * i)) * i)
    -- after rewriting with `im_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑c + ↑d * i)
    -- after rewriting with `add_repr`:
    --   ⊢ ↑(a + c) + ↑(b + d) * i = ↑(a + c) + ↑(b + d) * i
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  commutes' r := by
    -- C : Type u_1
    -- D : Type u_2
    -- r : ℝ
    -- ⊢ ↑(re ((algebraMap ℝ C) r)) + ↑(im ((algebraMap ℝ C) r)) * i = (algebraMap ℝ D) r
    have h : ((r : ℝ) : C) = (r : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    -- h : ↑r = ↑r + ↑0 * i
    -- ⊢ ↑(re ((algebraMap ℝ C) r)) + ↑(im ((algebraMap ℝ C) r)) * i = (algebraMap ℝ D) r
    change ((re ((r : ℝ) : C) : ℝ) : D) + ((im ((r : ℝ) : C) : ℝ) : D) * i = ((r : ℝ) : D)
    -- ⊢ ↑(re ↑r) + ↑(im ↑r) * i = ↑r
    rw [h, re_repr, im_repr]
    -- after rewriting with `h`:
    --   ⊢ ↑(re (↑r + ↑0 * i)) + ↑(im (↑r + ↑0 * i)) * i = ↑r
    -- after rewriting with `re_repr`:
    --   ⊢ ↑r + ↑(im (↑r + ↑0 * i)) * i = ↑r
    -- after rewriting with `im_repr`:
    --   ⊢ ↑r + ↑0 * i = ↑r
    push_cast
    -- ⊢ ↑r + 0 * i = ↑r
    ring
    -- ✓ goal closed

theorem iso_apply (z : C) : (iso z : D) = (re z : D) + (im z : D) * i := rfl
```

<sub>`iso` **Uses:** [`i`](#decl-langcomplex), [`re`](#decl-re), [`im`](#decl-im), [`re_add_im`](#decl-re-add-im), [`exists_repr`](#decl-exists-repr), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`add_repr`](#decl-add-repr), [`mul_repr`](#decl-mul-repr)<br>`iso_apply` **Used by:** [`algHom_cases`](#decl-alghom-cases), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso)</sub>

<a id="decl-alghom-cases"></a>

**The two isomorphisms.** Every homomorphism of models is `iso`, or `iso` followed by
conjugation: $`\varphi(i)`$ is a square root of $`-1`$, so it is $`i`$ or $`-i`$ (step 1), and
that decides everything (step 2).

```lean
theorem algHom_cases (φ : C →ₐ[ℝ] D) :
    (∀ z, φ z = iso z) ∨ (∀ z, φ z = conj (iso z)) := by
  -- C : Type u_1
  -- D : Type u_2
  -- φ : C →ₐ[ℝ] D
  -- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)
  have hsq : φ i * φ i = -1 := by rw [← map_mul, i_mul_i, map_neg, map_one]
  -- hsq : φ i * φ i = -1
  -- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)
  rcases sqrt_neg_one hsq with h | h
  -- case inl
  -- h : φ i = i
  -- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)
  --
  -- case inr
  -- h : φ i = -i
  -- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)
  · left
    -- case inl
    -- ⊢ ∀ (z : C), φ z = iso z
    intro z
    -- case inl
    -- z : C
    -- ⊢ φ z = iso z
    rw [algHom_apply, h, iso_apply]
    -- after rewriting with `algHom_apply`:
    --   case inl
    --   ⊢ ↑(re z) + ↑(im z) * φ i = iso z
    -- after rewriting with `h`:
    --   case inl
    --   ⊢ ↑(re z) + ↑(im z) * i = iso z
    -- after rewriting with `iso_apply`:
    --   case inl
    --   ⊢ ↑(re z) + ↑(im z) * i = ↑(re z) + ↑(im z) * i
    -- ✓ goal closed (`rw` finishes by trying `rfl`)
  · right
    -- case inr
    -- ⊢ ∀ (z : C), φ z = conj (iso z)
    intro z
    -- case inr
    -- z : C
    -- ⊢ φ z = conj (iso z)
    rw [algHom_apply, h, iso_apply, conj_repr]
    -- after rewriting with `algHom_apply`:
    --   case inr
    --   ⊢ ↑(re z) + ↑(im z) * φ i = conj (iso z)
    -- after rewriting with `h`:
    --   case inr
    --   ⊢ ↑(re z) + ↑(im z) * -i = conj (iso z)
    -- after rewriting with `iso_apply`:
    --   case inr
    --   ⊢ ↑(re z) + ↑(im z) * -i = conj (↑(re z) + ↑(im z) * i)
    -- after rewriting with `conj_repr`:
    --   case inr
    --   ⊢ ↑(re z) + ↑(im z) * -i = ↑(re z) - ↑(im z) * i
    ring
    -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex), [`conj_repr`](#decl-conj-repr), [`sqrt_neg_one`](#decl-sqrt-neg-one), [`algHom_apply`](#decl-alghom-apply), [`iso_apply`](#decl-iso)</sub>

<a id="decl-iso-ne-conj-iso"></a>

…and they really are two: `iso` sends $`i`$ to $`i`$, the other sends it to $`-i`$, and
$`i \ne -i`$ (otherwise $`2 = -2i^2 = 0`$).

```lean
theorem iso_ne_conj_iso : (iso (i : C) : D) ≠ conj (iso (i : C)) := by
  -- C : Type u_1
  -- D : Type u_2
  -- ⊢ iso i ≠ conj (iso i)
  have hi : (i : C) = ((0 : ℝ) : C) + ((1 : ℝ) : C) * i := by push_cast; ring
  -- hi : i = ↑0 + ↑1 * i
  -- ⊢ iso i ≠ conj (iso i)
  rw [iso_apply, hi, re_repr, im_repr, conj_repr]
  -- after rewriting with `iso_apply`:
  --   ⊢ ↑(re i) + ↑(im i) * i ≠ conj (↑(re i) + ↑(im i) * i)
  -- after rewriting with `hi`:
  --   ⊢ ↑(re (↑0 + ↑1 * i)) + ↑(im (↑0 + ↑1 * i)) * i ≠
  --       conj (↑(re (↑0 + ↑1 * i)) + ↑(im (↑0 + ↑1 * i)) * i)
  -- after rewriting with `re_repr`:
  --   ⊢ ↑0 + ↑(im (↑0 + ↑1 * i)) * i ≠ conj (↑0 + ↑(im (↑0 + ↑1 * i)) * i)
  -- after rewriting with `im_repr`:
  --   ⊢ ↑0 + ↑1 * i ≠ conj (↑0 + ↑1 * i)
  -- after rewriting with `conj_repr`:
  --   ⊢ ↑0 + ↑1 * i ≠ ↑0 - ↑1 * i
  intro h
  -- h : ↑0 + ↑1 * i = ↑0 - ↑1 * i
  -- ⊢ False
  have h2 : ((2 : ℝ) : D) = ((0 : ℝ) : D) := by
    push_cast at h ⊢
    -- h : 0 + 1 * i = 0 - 1 * i
    -- ⊢ 2 = 0
    linear_combination (-(i : D)) * h + 2 * i_mul_i (C := D)
  -- h2 : ↑2 = ↑0
  -- ⊢ False
  exact two_ne_zero (ofReal_inj.mp h2)
  -- ✓ goal closed
```

<sub>**Uses:** [`i_mul_i`](#decl-langcomplex), [`ofReal_ofNat`](#decl-ofreal-ofnat), [`re_repr`](#decl-eq-of-repr), [`im_repr`](#decl-eq-of-repr), [`ofReal_inj`](#decl-ofreal-inj), [`conj_repr`](#decl-conj-repr), [`iso_apply`](#decl-iso)</sub>

In particular, every model of Lang's axioms is a copy of Mathlib's `ℂ`:

```lean
noncomputable example : C ≃ₐ[ℝ] ℂ := iso
```

**Mathlib's view.** Mathlib packages steps 2 and 3 as `Complex.lift`: in *any*
ℝ-algebra $`A`$ (commutative or not, even infinite-dimensional), each element $`j`$ with
$`j^2 = -1`$ gives exactly one homomorphism $`\mathbb C \to A`$ sending $`I \mapsto j`$. And it
names conjugation `Complex.conjAe`, an element of `Gal(ℂ/ℝ)`.

```lean
example {A : Type*} [Ring A] [Algebra ℝ A] :
    {j : A // j * j = -1} ≃ (ℂ →ₐ[ℝ] A) :=
  Complex.lift

example : Gal(ℂ/ℝ) := Complex.conjAe

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
```

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
