module

public import Mathlib

/-!
# Chapter I, §1. Definition

*Lang, pp. 3–7.*

Lang opens with solvability. The equation $x^2 = 2$ has no rational solution but has a
real one, while $x^2 = -1$ has no real solution at all. So he introduces new numbers in
which it does: the complex numbers.

## Lang's definition is an interface

Lang does not *construct* the complex numbers in this book. He says what they are by
listing the properties they must have. The complex numbers are a set of objects which
can be added and multiplied, such that:

1. every real number is a complex number, and real numbers add and multiply the same way
   whether viewed as real or as complex;
2. there is a complex number $i$ with $i^2 = -1$;
3. every complex number can be written **uniquely** as $a + bi$ with $a, b$ real;
4. the ordinary laws of arithmetic hold: associativity, commutativity, distributivity,
   $1\alpha = \alpha$, $0\alpha = 0$, $\alpha + (-1)\alpha = 0$.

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

## Notation bridge (Lang → this file)

| Lang | here | notes |
|---|---|---|
| a real number $a$, viewed as complex | `(a : C)`, printed `↑a` | condition 1 |
| $i$ | `i` | condition 2 |
| $\bar\alpha$ | `conj α` | |
| $\mathrm{Re}(\alpha)$, $\mathrm{Im}(\alpha)$ | `re α`, `im α` | |
| $\lvert\alpha\rvert$ | `cabs α` | "complex absolute value" |
| $\alpha^{-1}$ | `inv α` | a plain function, so it cannot clash with Mathlib's `⁻¹` on `ℂ` |
-/

@[expose] public section

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

/-! ## The definition

In Lean, condition 4 says `C` is a **commutative ring** (`CommRing C`). Condition 1 says
`C` is an **ℝ-algebra** (`Algebra ℝ C`): there is a map $\mathbb R \to \mathbb C$
respecting $+$ and $\times$, written as a coercion `(a : C)`. Conditions 2 and 3 are the
two fields of the class. Lang does *not* assume division: he derives it below. -/

/-- **Lang's definition of the complex numbers** (p. 3). -/
class LangComplex (C : Type*) [CommRing C] [Algebra ℝ C] where
  -- condition 2: a number `i` with `i² = -1`
  i : C
  i_mul_i : i * i = -1
  -- condition 3: every `z` is `a + bi` for exactly one pair of reals `(a, b)`
  repr : ∀ z : C, ∃! p : ℝ × ℝ, z = (p.1 : C) + (p.2 : C) * i

/-- Lang's motivation: $x^2 = -1$ has no real solution, because a square is never
negative. -/
theorem no_real_sqrt_neg_one : ¬ ∃ x : ℝ, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

namespace LangComplex

/-- Real numerals stay numerals: the real number $2$, viewed as complex, is the complex
number $2$. This is condition 1 applied to $2 = 1 + 1$. -/
@[simp, norm_cast]
theorem ofReal_ofNat {C : Type*} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : ℝ) : C) = OfNat.ofNat n :=
  map_ofNat (algebraMap ℝ C) n

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Real and imaginary parts, from uniqueness

Condition 3 lets us *name* the $a$ and $b$ in $z = a + bi$. These are Lang's
$\mathrm{Re}(z)$ and $\mathrm{Im}(z)$ (p. 5), which he introduces a little later. We need
them now, because Lean needs a definition for the conjugate. -/

/-- The real part: the $a$ in $z = a + bi$. -/
noncomputable def re (z : C) : ℝ := (repr z).exists.choose.1

/-- The imaginary part: the $b$ in $z = a + bi$. -/
noncomputable def im (z : C) : ℝ := (repr z).exists.choose.2

/-- Every complex number is $\mathrm{Re}(z) + \mathrm{Im}(z)\, i$. -/
theorem re_add_im (z : C) : z = (re z : C) + (im z : C) * i :=
  (repr z).exists.choose_spec

/-- "Write $z = a + bi$." Proofs begin with `obtain ⟨a, b, rfl⟩ := exists_repr z`, which
replaces `z` by `a + b * i` everywhere. -/
theorem exists_repr (z : C) : ∃ a b : ℝ, z = (a : C) + (b : C) * i :=
  ⟨_, _, re_add_im z⟩

/-- Uniqueness: if $z = a + bi$ then $\mathrm{Re}(z) = a$ and $\mathrm{Im}(z) = b$. -/
theorem eq_of_repr {z : C} {a b : ℝ} (h : z = (a : C) + (b : C) * i) :
    re z = a ∧ im z = b :=
  Prod.ext_iff.mp ((repr z).unique (y₁ := (re z, im z)) (y₂ := (a, b)) (re_add_im z) h)

theorem re_repr (a b : ℝ) : re ((a : C) + (b : C) * i) = a := (eq_of_repr rfl).1

theorem im_repr (a b : ℝ) : im ((a : C) + (b : C) * i) = b := (eq_of_repr rfl).2

/-- Different reals stay different in $\mathbb C$: $a = a + 0i$, and representations are
unique. -/
theorem ofReal_inj {a b : ℝ} : (a : C) = b ↔ a = b := by
  constructor
  · intro h
    have h1 : (a : C) = (a : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    have h2 : (a : C) = (b : C) + ((0 : ℝ) : C) * i := by rw [h]; push_cast; ring
    exact (eq_of_repr h1).1.symm.trans (eq_of_repr h2).1
  · rintro rfl
    rfl

/-- $0 \ne 1$ in $\mathbb C$, because $0 \ne 1$ in $\mathbb R$. -/
theorem zero_ne_one' : (0 : C) ≠ 1 := by
  intro h
  have : ((0 : ℝ) : C) = ((1 : ℝ) : C) := by push_cast; exact h
  exact zero_ne_one (ofReal_inj.mp this)

/-! ## Addition and multiplication (p. 4)

"Addition of complex numbers is carried out componentwise." In multiplying, "we use the
rule $i^2 = -1$ to simplify a product and to put it in the form $a + bi$". In Lean that
rule is the tactic `linear_combination e * i_mul_i`: it checks that the two sides differ
by $e \cdot (i^2 + 1)$, which is $0$. -/

/-- $(a + bi) + (c + di) = (a + c) + (b + d)i$. -/
theorem add_repr (a b c d : ℝ) :
    ((a : C) + (b : C) * i) + ((c : C) + (d : C) * i)
      = ((a + c : ℝ) : C) + ((b + d : ℝ) : C) * i := by
  push_cast
  ring

/-- Lang's example: $(2 + 3i) + (-1 + 5i) = 1 + 8i$. -/
example : ((2 : C) + 3 * i) + (-1 + 5 * i) = 1 + 8 * i := by
  ring

/-- Lang's example, line by line: $(2 + 3i)(1 - i) = 5 + i$. -/
example : ((2 : C) + 3 * i) * (1 - i) = 5 + i := by
  calc ((2 : C) + 3 * i) * (1 - i) = 2 * (1 - i) + 3 * i * (1 - i) := by ring
    _ = 2 - 2 * i + 3 * i - 3 * (i * i) := by ring
    _ = 2 + i - 3 * (-1) := by rw [i_mul_i (C := C)]; ring
    _ = 2 + 3 + i := by ring
    _ = 5 + i := by norm_num

/-- The general rule: $(a + bi)(c + di) = (ac - bd) + (ad + bc)i$. -/
theorem mul_repr (a b c d : ℝ) :
    ((a : C) + (b : C) * i) * ((c : C) + (d : C) * i)
      = ((a * c - b * d : ℝ) : C) + ((a * d + b * c : ℝ) : C) * i := by
  push_cast
  linear_combination (b : C) * d * i_mul_i (C := C)

/-! ## The conjugate (pp. 4–5)

"Let $\alpha = a + bi$. We define $\bar\alpha$ to be $a - bi$." -/

/-- The conjugate $\bar z = a - bi$, where $z = a + bi$. -/
noncomputable def conj (z : C) : C := (re z : C) - (im z : C) * i

/-- $\overline{a + bi} = a - bi$. -/
theorem conj_repr (a b : ℝ) : conj ((a : C) + (b : C) * i) = (a : C) - (b : C) * i := by
  rw [conj, re_repr, im_repr]

/-- Lang's example: $\overline{2 + 3i} = 2 - 3i$. -/
example : conj ((2 : C) + 3 * i) = 2 - 3 * i := by
  have := conj_repr (C := C) 2 3
  push_cast at this
  exact this

/-- "We see at once that $\alpha\bar\alpha = a^2 + b^2$" (p. 5):
$(a + bi)(a - bi) = a^2 - b^2 i^2 = a^2 + b^2$. -/
theorem mul_conj (z : C) : z * conj z = ((re z ^ 2 + im z ^ 2 : ℝ) : C) := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  rw [conj_repr, re_repr, im_repr]
  push_cast
  linear_combination (-(b : C) ^ 2) * i_mul_i (C := C)

/-! ## Division (p. 5)

Division is not one of Lang's conditions. He derives it. If $\alpha = a + bi \ne 0$, let
$\lambda = \bar\alpha / (a^2 + b^2)$. Then $\alpha\lambda = \alpha\bar\alpha/(a^2+b^2) = 1$.
The division by $a^2 + b^2$ is division of *real* numbers. -/

/-- If $\alpha \ne 0$ then $a^2 + b^2 \ne 0$: otherwise $a = b = 0$ and $\alpha = 0$. -/
theorem normSq_ne_zero {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0 := by
  intro h
  have ha : re z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  have hb : im z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  apply hz
  rw [re_add_im z, ha, hb]
  push_cast
  ring

/-- The inverse $\lambda = \bar\alpha \cdot \dfrac{1}{a^2 + b^2}$. -/
noncomputable def inv (z : C) : C := (((re z ^ 2 + im z ^ 2)⁻¹ : ℝ) : C) * conj z

/-- $\alpha\lambda = 1$, because
$$\alpha \cdot \dfrac{\bar\alpha}{a^2+b^2} = \dfrac{\alpha\bar\alpha}{a^2+b^2} = 1.$$ -/
theorem mul_inv {z : C} (hz : z ≠ 0) : z * inv z = 1 := by
  rw [inv, mul_left_comm, mul_conj, ← algebraMap.coe_mul, inv_mul_cancel₀ (normSq_ne_zero hz),
    algebraMap.coe_one]

/-- $\lambda\alpha = 1$ too, by commutativity. -/
theorem inv_mul {z : C} (hz : z ≠ 0) : inv z * z = 1 := by
  rw [mul_comm, mul_inv hz]

/-- An inverse is unique: if $\alpha\mu = 1$, then $\mu = \lambda$. This justifies
calling $\lambda$ *the* inverse. -/
theorem eq_inv {z w : C} (h : z * w = 1) : w = inv z := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one' (by simpa using h)
  calc w = (inv z * z) * w := by rw [inv_mul hz, one_mul]
    _ = inv z * (z * w) := by ring
    _ = inv z := by rw [h, mul_one]

/-- **Example** (p. 5): "the conjugate of $1 + i$ is $1 - i$ and $(1 + i)(1 - i) = 2$.
Hence $(1 + i)^{-1} = \dfrac{1 - i}{2}$." -/
theorem inv_one_add_I : inv (1 + i : C) = ((1 / 2 : ℝ) : C) * (1 - i) := by
  have h2 : (1 + i : C) * (1 - i) = 2 := by
    linear_combination (-1 : C) * i_mul_i (C := C)
  symm
  apply eq_inv
  calc (1 + i : C) * (((1 / 2 : ℝ) : C) * (1 - i))
        = ((1 / 2 : ℝ) : C) * ((1 + i) * (1 - i)) := by ring
    _ = ((1 / 2 : ℝ) : C) * 2 := by rw [h2]
    _ = ((1 / 2 * 2 : ℝ) : C) := by rw [algebraMap.coe_mul, ofReal_ofNat]
    _ = 1 := by norm_num

/-! ## Theorem 1.1 (p. 5)

> **Theorem 1.1.** Let $\alpha, \beta$ be complex numbers. Then
> $\overline{\alpha\beta} = \bar\alpha\bar\beta$,
> $\overline{\alpha + \beta} = \bar\alpha + \bar\beta$, and $\bar{\bar\alpha} = \alpha$.

Lang: "The proofs follow immediately from the definitions of addition, multiplication,
and the complex conjugate. We leave them as exercises (Exercises 3 and 4)." Here are the
exercises done. Write $\alpha = a + bi$ and $\beta = c + di$, multiply out, and compare. -/

/-- **Theorem 1.1, products:** $\overline{\alpha\beta} = \bar\alpha\bar\beta$. Both sides equal
$(ac - bd) - (ad + bc)i$. -/
theorem conj_mul (α β : C) : conj (α * β) = conj α * conj β := by
  obtain ⟨a, b, rfl⟩ := exists_repr α
  obtain ⟨c, d, rfl⟩ := exists_repr β
  rw [mul_repr, conj_repr, conj_repr, conj_repr]
  push_cast
  linear_combination (-(b : C) * d) * i_mul_i (C := C)

/-- **Theorem 1.1, sums:** $\overline{\alpha + \beta} = \bar\alpha + \bar\beta$. Both sides equal
$(a + c) - (b + d)i$. -/
theorem conj_add (α β : C) : conj (α + β) = conj α + conj β := by
  obtain ⟨a, b, rfl⟩ := exists_repr α
  obtain ⟨c, d, rfl⟩ := exists_repr β
  rw [add_repr, conj_repr, conj_repr, conj_repr]
  push_cast
  ring

/-- **Theorem 1.1, conjugating twice:** $\bar{\bar\alpha} = \alpha$:
$\overline{a - bi} = \overline{a + (-b)i} = a + bi$. -/
theorem conj_conj (α : C) : conj (conj α) = α := by
  obtain ⟨a, b, rfl⟩ := exists_repr α
  have h : (a : C) - (b : C) * i = (a : C) + ((-b : ℝ) : C) * i := by push_cast; ring
  rw [conj_repr, h, conj_repr]
  push_cast
  ring

/-! ## Real part, imaginary part, absolute value (pp. 5–6) -/

/-- $\alpha + \bar\alpha = 2a = 2\,\mathrm{Re}(\alpha)$. -/
theorem add_conj (α : C) : α + conj α = 2 * (re α : C) := by
  obtain ⟨a, b, rfl⟩ := exists_repr α
  rw [conj_repr, re_repr]
  ring

/-- The absolute value $\lvert\alpha\rvert = \sqrt{a_1^2 + a_2^2}$ (p. 6). -/
noncomputable def cabs (z : C) : ℝ := Real.sqrt (re z ^ 2 + im z ^ 2)

theorem cabs_nonneg (z : C) : 0 ≤ cabs z := Real.sqrt_nonneg _

/-- $\lvert\alpha\rvert^2 = a_1^2 + a_2^2$. -/
theorem cabs_sq (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- "We observe that $\lvert\alpha\rvert^2 = \alpha\bar\alpha$." -/
theorem cabs_sq_eq_mul_conj (z : C) : ((cabs z ^ 2 : ℝ) : C) = z * conj z := by
  rw [cabs_sq, mul_conj]

/-- "In terms of the absolute value, we can write
$\alpha^{-1} = \bar\alpha/\lvert\alpha\rvert^2$." -/
theorem inv_eq (z : C) : inv z = (((cabs z ^ 2)⁻¹ : ℝ) : C) * conj z := by
  rw [inv, cabs_sq]

/-- $\lvert\alpha\rvert = \lvert\bar\alpha\rvert$, "because $(-a_2)^2 = a_2^2$" (p. 6). -/
theorem cabs_conj (z : C) : cabs (conj z) = cabs z := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  have h : (a : C) - (b : C) * i = (a : C) + ((-b : ℝ) : C) * i := by push_cast; ring
  rw [conj_repr, h, cabs, cabs, re_repr, im_repr, re_repr, im_repr, neg_sq]

/-- The real part is at most the absolute value:
$$a \le \lvert a\rvert = \sqrt{a^2} \le \sqrt{a^2 + b^2}.$$
Lang uses this in the proof of Theorem 1.2 and asks for a justification in Exercise 5. -/
theorem re_le_cabs (z : C) : re z ≤ cabs z := by
  calc re z ≤ |re z| := le_abs_self _
    _ = Real.sqrt (re z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (re z ^ 2 + im z ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (im z)])

/-! ## Theorem 1.2 (pp. 6–7)

> **Theorem 1.2.** If $\alpha, \beta$ are complex numbers, then
> $\lvert\alpha\beta\rvert = \lvert\alpha\rvert\lvert\beta\rvert$ and
> $\lvert\alpha + \beta\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert$.

Lang proves both by computing with conjugates *inside* $\mathbb C$, then reading off an
equation between real numbers. In Lean that last step is `ofReal_inj`: two real numbers
that are equal as complex numbers are equal. -/

/-- **Theorem 1.2, first part:** $\lvert\alpha\beta\rvert = \lvert\alpha\rvert\lvert\beta\rvert$.

*Proof (Lang).*
$$\lvert\alpha\beta\rvert^2 = \alpha\beta\overline{\alpha\beta} = \alpha\bar\alpha\beta\bar\beta
= \lvert\alpha\rvert^2\lvert\beta\rvert^2.$$
Take the square root. -/
theorem cabs_mul (α β : C) : cabs (α * β) = cabs α * cabs β := by
  have in_C : ((cabs (α * β) ^ 2 : ℝ) : C) = ((cabs α ^ 2 * cabs β ^ 2 : ℝ) : C) := by
    calc ((cabs (α * β) ^ 2 : ℝ) : C)
          = α * β * conj (α * β) := cabs_sq_eq_mul_conj _
      _ = α * β * (conj α * conj β) := by rw [conj_mul]
      _ = (α * conj α) * (β * conj β) := by ring
      _ = ((cabs α ^ 2 : ℝ) : C) * ((cabs β ^ 2 : ℝ) : C) := by
          rw [cabs_sq_eq_mul_conj, cabs_sq_eq_mul_conj]
      _ = ((cabs α ^ 2 * cabs β ^ 2 : ℝ) : C) := by push_cast; ring
  have in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2 := by
    rw [ofReal_inj.mp in_C]
    ring
  -- "Taking the square root": both sides are ≥ 0.
  exact (sq_eq_sq₀ (cabs_nonneg _) (mul_nonneg (cabs_nonneg _) (cabs_nonneg _))).mp in_R

/-- The identity at the heart of the triangle inequality (p. 7):
$$\lvert\alpha + \beta\rvert^2
= \lvert\alpha\rvert^2 + 2\,\mathrm{Re}(\beta\bar\alpha) + \lvert\beta\rvert^2.$$

*Proof (Lang).* Expand $(\alpha + \beta)(\bar\alpha + \bar\beta)$. The two middle terms
are $\beta\bar\alpha + \alpha\bar\beta$, and $\alpha\bar\beta = \overline{\beta\bar\alpha}$,
so they add up to $2\,\mathrm{Re}(\beta\bar\alpha)$. -/
theorem cabs_add_sq (α β : C) :
    cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 := by
  have in_C : ((cabs (α + β) ^ 2 : ℝ) : C)
      = ((cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 : ℝ) : C) := by
    calc ((cabs (α + β) ^ 2 : ℝ) : C)
          = (α + β) * conj (α + β) := cabs_sq_eq_mul_conj _
      _ = (α + β) * (conj α + conj β) := by rw [conj_add]
      _ = α * conj α + β * conj α + α * conj β + β * conj β := by ring
      _ = α * conj α + (β * conj α + conj (β * conj α)) + β * conj β := by
          rw [conj_mul, conj_conj]
          ring
      _ = ((cabs α ^ 2 : ℝ) : C) + 2 * (re (β * conj α) : C)
            + ((cabs β ^ 2 : ℝ) : C) := by
          rw [add_conj, cabs_sq_eq_mul_conj, cabs_sq_eq_mul_conj]
      _ = ((cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 : ℝ) : C) := by push_cast; ring
  exact ofReal_inj.mp in_C

/-- **Theorem 1.2, second part: the triangle inequality**
$\lvert\alpha + \beta\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert$.

*Proof (Lang).* Since the real part is at most the absolute value,
$$2\,\mathrm{Re}(\beta\bar\alpha) \le 2\lvert\beta\bar\alpha\rvert
= 2\lvert\beta\rvert\lvert\alpha\rvert,$$
and so
$$\lvert\alpha + \beta\rvert^2 \le \lvert\alpha\rvert^2 + 2\lvert\beta\rvert\lvert\alpha\rvert
+ \lvert\beta\rvert^2 = (\lvert\alpha\rvert + \lvert\beta\rvert)^2.$$
Taking the square root gives the result. -/
theorem triangle (α β : C) : cabs (α + β) ≤ cabs α + cabs β := by
  have re_le : re (β * conj α) ≤ cabs β * cabs α := by
    calc re (β * conj α) ≤ cabs (β * conj α) := re_le_cabs _
      _ = cabs β * cabs (conj α) := cabs_mul _ _
      _ = cabs β * cabs α := by rw [cabs_conj]
  have squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2 := by
    rw [cabs_add_sq]
    nlinarith only [re_le]
  exact (sq_le_sq₀ (cabs_nonneg _) (add_nonneg (cabs_nonneg _) (cabs_nonneg _))).mp squared

/-- "It also applies to a sum of several terms":
$\lvert z_1 + \cdots + z_n\rvert \le \lvert z_1\rvert + \cdots + \lvert z_n\rvert$.
Lang leaves the proof implicit. It is induction on the number of terms, using the
triangle inequality at each step. -/
theorem triangle_sum {ι : Type*} (s : Finset ι) (z : ι → C) :
    cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : C) = ((0 : ℝ) : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    simp only [Finset.sum_empty, cabs, h0, re_repr, im_repr]
    norm_num
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    calc cabs (z k + ∑ j ∈ s, z j) ≤ cabs (z k) + cabs (∑ j ∈ s, z j) := triangle _ _
      _ ≤ cabs (z k) + ∑ j ∈ s, cabs (z j) := by linarith

/-! ## Exercise: $\lvert -z\rvert = \lvert z\rvert$ (p. 7)

Lang states this and writes only "Proof?". Try it before opening the solution. Hint:
if $z = a + bi$ then $-z = (-a) + (-b)i$, and $(-a)^2 = a^2$.

<details>
<summary>Solution</summary>
-/

theorem cabs_neg (z : C) : cabs (-z) = cabs z := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  have h : -((a : C) + (b : C) * i) = ((-a : ℝ) : C) + ((-b : ℝ) : C) * i := by
    push_cast
    ring
  rw [h, cabs, cabs, re_repr, im_repr, re_repr, im_repr, neg_sq, neg_sq]

/-!
</details>
-/

end LangComplex

/-! ## Mathlib's ℂ is a model of Lang's definition

Everything above holds for *any* `C` satisfying Lang's conditions. Lang never shows that
such a `C` exists. We show it here: Mathlib's `ℂ`, built as pairs of reals, satisfies all
four conditions. Conditions 1 and 4 hold because Mathlib already provides `CommRing ℂ`
and `Algebra ℝ ℂ`. Conditions 2 and 3 are checked below.

This is the one place in the file where Mathlib's theorems about `ℂ` may appear: we are
checking Mathlib's construction, not proving Lang's theorems. -/

/-- Mathlib's complex numbers satisfy Lang's definition. -/
noncomputable instance mathlibModel : LangComplex ℂ where
  i := Complex.I
  i_mul_i := Complex.I_mul_I
  repr z := ⟨(z.re, z.im), by simp [Complex.re_add_im], fun p hp => by
    have h1 := congrArg Complex.re hp
    have h2 := congrArg Complex.im hp
    simp at h1 h2
    ext <;> simp [h1, h2]⟩

namespace LangComplex

/-! **The bridge.** On `ℂ`, Lang's notions agree with Mathlib's. Each proof uses
uniqueness of representation: both sides are "the $a$ of $z = a + bi$". -/

/-- In the model, Lang's $i$ is Mathlib's `Complex.I`. -/
theorem i_eq : (i : ℂ) = Complex.I := rfl

/-- In the model, the coercion from ℝ is Mathlib's `Complex.ofReal`. -/
theorem coe_eq (a : ℝ) : ((a : ℝ) : ℂ) = Complex.ofReal a := rfl

theorem repr_eq (z : ℂ) : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * i := by
  rw [i_eq, coe_eq, coe_eq, Complex.re_add_im]

theorem re_eq (z : ℂ) : re z = z.re := (eq_of_repr (repr_eq z)).1

theorem im_eq (z : ℂ) : im z = z.im := (eq_of_repr (repr_eq z)).2

theorem conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z := by
  rw [conj, re_eq, im_eq, i_eq, coe_eq, coe_eq]
  apply Complex.ext <;> simp

theorem cabs_eq (z : ℂ) : cabs z = ‖z‖ := by
  rw [cabs, re_eq, im_eq, Complex.norm_def, Complex.normSq_apply]
  ring_nf

/-- So Lang's Theorem 1.2, proved above from his axioms alone, gives Mathlib's
`norm_mul` and `norm_add_le` for `ℂ`. -/
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := by
  simpa only [cabs_eq] using cabs_mul z w

example (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  simpa only [cabs_eq] using triangle z w

end LangComplex

/-! ## Coda: there is only one ℂ

This section is not in Lang. Lang's definition describes the complex numbers by
properties, so we may ask: could two different structures both satisfy them? No. Any two
models are isomorphic, and in exactly two ways. Logicians call an axiom system with this
property *categorical*. ("Complete ordered field" is another: it describes ℝ alone.)

The argument uses nothing but Lang's conditions:

1. In any model, the only square roots of $-1$ are $i$ and $-i$.
2. A map between models that respects $+$, $\times$ and the reals is determined by where
   it sends $i$, because $a + bi \mapsto a + b\,\varphi(i)$. By step 1, there are two
   choices: $i \mapsto i$ and $i \mapsto -i$.
3. The first choice is the isomorphism $a + bi \mapsto a + bi$. The second is that
   isomorphism followed by conjugation, and the two differ.

So the axioms cannot tell $i$ from $-i$. That is why conjugation preserves $+$ and $\times$
(Theorem 1.1). The two-element group $\{\mathrm{id}, \text{conjugation}\}$ is the Galois
group of $\mathbb C$ over $\mathbb R$, the first example in Galois theory. -/

namespace LangComplex

variable {C D : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D]

/-- Comparing coefficients: if $a + bi = c + di$ then $a = c$ and $b = d$. This is
condition 3, uniqueness, in its most usable form. -/
theorem repr_inj {a b c d : ℝ} (h : (a : C) + (b : C) * i = (c : C) + (d : C) * i) :
    a = c ∧ b = d :=
  ⟨(re_repr a b).symm.trans (eq_of_repr h).1, (im_repr a b).symm.trans (eq_of_repr h).2⟩

/-- **Step 1.** The only square roots of $-1$ are $i$ and $-i$. Write $w = a + bi$. Then
$w^2 = (a^2 - b^2) + 2abi = -1 + 0i$, so $a^2 - b^2 = -1$ and $ab = 0$. If $b = 0$ then
$a^2 = -1$, which no real number satisfies. So $a = 0$ and $b^2 = 1$, so $b = \pm 1$. -/
theorem sqrt_neg_one {w : C} (h : w * w = -1) : w = i ∨ w = -i := by
  obtain ⟨a, b, rfl⟩ := exists_repr w
  have h' : ((a * a - b * b : ℝ) : C) + ((a * b + b * a : ℝ) : C) * i
      = ((-1 : ℝ) : C) + ((0 : ℝ) : C) * i := by
    rw [← mul_repr, h]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := repr_inj h'
  have ha : a = 0 := by
    by_contra ha
    have hb : b = 0 := by
      have hab : a * b = 0 := by linarith only [h2]
      exact (mul_eq_zero.mp hab).resolve_left ha
    exact no_real_sqrt_neg_one ⟨a, by rw [hb] at h1; linear_combination h1⟩
  subst ha
  have hb : (b - 1) * (b + 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp hb with hb | hb
  · left
    rw [show b = 1 by linarith only [hb]]
    push_cast
    ring
  · right
    rw [show b = -1 by linarith only [hb]]
    push_cast
    ring

/-- **Step 2.** A homomorphism of models is determined by where it sends $i$:
$\varphi(a + bi) = \varphi(a) + \varphi(b)\,\varphi(i) = a + b\,\varphi(i)$. Here
`C →ₐ[ℝ] D` is Mathlib's type of maps respecting $+$, $\times$ and the reals
("ℝ-algebra homomorphisms"); `map_add`, `map_mul` and `commutes` are those three
properties. Only the source `C` needs to be a model here. -/
theorem algHom_apply (φ : C →ₐ[ℝ] D) (z : C) : φ z = (re z : D) + (im z : D) * φ i := by
  conv_lhs => rw [re_add_im z]
  rw [map_add, map_mul]
  -- `erw`: the coercion `(a : C)` is `algebraMap ℝ C a` only after unfolding a definition
  erw [φ.commutes, φ.commutes]

variable [LangComplex D]

/-- **Step 3.** The isomorphism $a + bi \mapsto a + bi$ between any two models. Its
inverse is the same recipe in the other direction, and it respects $+$ and $\times$
because both models add and multiply by the same rules (`add_repr`, `mul_repr`). -/
noncomputable def iso : C ≃ₐ[ℝ] D where
  toFun z := (re z : D) + (im z : D) * i
  invFun w := (re w : C) + (im w : C) * i
  left_inv z := by
    dsimp only
    rw [re_repr, im_repr, ← re_add_im z]
  right_inv w := by
    dsimp only
    rw [re_repr, im_repr, ← re_add_im w]
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := exists_repr x
    obtain ⟨c, d, rfl⟩ := exists_repr y
    rw [mul_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr, mul_repr]
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := exists_repr x
    obtain ⟨c, d, rfl⟩ := exists_repr y
    rw [add_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr, add_repr]
  commutes' r := by
    have h : ((r : ℝ) : C) = (r : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    change ((re ((r : ℝ) : C) : ℝ) : D) + ((im ((r : ℝ) : C) : ℝ) : D) * i = ((r : ℝ) : D)
    rw [h, re_repr, im_repr]
    push_cast
    ring

theorem iso_apply (z : C) : (iso z : D) = (re z : D) + (im z : D) * i := rfl

/-- **The two isomorphisms.** Every homomorphism of models is `iso`, or `iso` followed by
conjugation: $\varphi(i)$ is a square root of $-1$, so it is $i$ or $-i$ (step 1), and
that decides everything (step 2). -/
theorem algHom_cases (φ : C →ₐ[ℝ] D) :
    (∀ z, φ z = iso z) ∨ (∀ z, φ z = conj (iso z)) := by
  have hsq : φ i * φ i = -1 := by rw [← map_mul, i_mul_i, map_neg, map_one]
  rcases sqrt_neg_one hsq with h | h
  · left
    intro z
    rw [algHom_apply, h, iso_apply]
  · right
    intro z
    rw [algHom_apply, h, iso_apply, conj_repr]
    ring

/-- …and they really are two: `iso` sends $i$ to $i$, the other sends it to $-i$, and
$i \ne -i$ (otherwise $2 = -2i^2 = 0$). -/
theorem iso_ne_conj_iso : (iso (i : C) : D) ≠ conj (iso (i : C)) := by
  have hi : (i : C) = ((0 : ℝ) : C) + ((1 : ℝ) : C) * i := by push_cast; ring
  rw [iso_apply, hi, re_repr, im_repr, conj_repr]
  intro h
  have h2 : ((2 : ℝ) : D) = ((0 : ℝ) : D) := by
    push_cast at h ⊢
    linear_combination (-(i : D)) * h + 2 * i_mul_i (C := D)
  exact two_ne_zero (ofReal_inj.mp h2)

/-! In particular, every model of Lang's axioms is a copy of Mathlib's `ℂ`: -/

noncomputable example : C ≃ₐ[ℝ] ℂ := iso

/-! **Mathlib's view.** Mathlib packages steps 2 and 3 as `Complex.lift`: in *any*
ℝ-algebra $A$ (commutative or not, even infinite-dimensional), each element $j$ with
$j^2 = -1$ gives exactly one homomorphism $\mathbb C \to A$ sending $I \mapsto j$. And it
names conjugation `Complex.conjAe`, an element of `Gal(ℂ/ℝ)`. -/

example {A : Type*} [Ring A] [Algebra ℝ A] :
    {j : A // j * j = -1} ≃ (ℂ →ₐ[ℝ] A) :=
  Complex.lift

example : Gal(ℂ/ℝ) := Complex.conjAe

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
