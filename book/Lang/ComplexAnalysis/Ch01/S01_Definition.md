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

<pre>
<b>module</b>

<b>public</b> <b>import</b> Mathlib
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>open</b> <b>scoped</b> algebraMap

<b>namespace</b> Nancago.Lang.ComplexAnalysis.Ch01
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="the-definition"></a>

## The definition

In Lean, condition 4 says `C` is a **commutative ring** (`CommRing C`). Condition 1 says
`C` is an **ℝ-algebra** (`Algebra ℝ C`): there is a map $`\mathbb R \to \mathbb C`$
respecting $`+`$ and $`\times`$, written as a coercion `(a : C)`. Conditions 2 and 3 are the
two fields of the class. Lang does *not* assume division: he derives it below.

<a id="decl-langcomplex"></a>

**Lang's definition of the complex numbers** (p. 3).

<pre>
<b>class</b> LangComplex (<span title="C : Type u_1">C</span> : Type*) [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] <b>where</b>
  <i>-- condition 2: a number `i` with `i² = -1`</i>
  <span title="i : C">i</span> : <span title="C : Type u_1">C</span>
  <span title="i_mul_i : i * i = -1">i_mul_i</span> : <span title="i : C">i</span> * <span title="i : C">i</span> = -1
  <i>-- condition 3: every `z` is `a + bi` for exactly one pair of reals `(a, b)`</i>
  <span title="repr : ∀ (z : C), ∃! p, z = ↑p.1 + ↑p.2 * i">repr</span> : ∀ <span title="z : C">z</span> : <span title="C : Type u_1">C</span>, ∃! <span title="p : ℝ × ℝ">p</span> : ℝ × ℝ, <span title="z : C">z</span> = (<span title="p : ℝ × ℝ">p</span>.1 : <span title="C : Type u_1">C</span>) + (<span title="p : ℝ × ℝ">p</span>.2 : <span title="C : Type u_1">C</span>) * <span title="i : C">i</span>
</pre>

<sub>`LangComplex` **Used to build:** [`mathlibModel`](#decl-mathlibmodel)</sub>

<details><summary><sub><code>i</code> <b>Used to build</b> (9)</sub></summary>

<sub>[`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`expi`](S02_PolarForm.md#decl-expi "LangComplex.expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : C"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`exampleFn`](S03_ComplexValuedFunctions.md#decl-examplefn "LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C"), [`IsC1On`](S06_CauchyRiemann.md#decl-isc1on "LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop")</sub>

</details>

<details><summary><sub><code>i</code> <b>Results about it</b> (27)</sub></summary>

<sub>[`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`repr`](#decl-langcomplex "LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * LangComplex.i"), [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`add_repr`](#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i"), [`mul_repr`](#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`inv_one_add_I`](#decl-inv-one-add-i "LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)"), [`i_eq`](#decl-i-eq "LangComplex.i_eq : i = Complex.I"), [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i"), [`repr_inj`](#decl-repr-inj "LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d"), [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i"), [`algHom_apply`](#decl-alghom-apply "LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i"), [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)"), [`expi_pi_div_two`](S02_PolarForm.md#decl-expi-pi "LangComplex.expi_pi_div_two {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] : expi (pi / 2) = i"), [`realPart_add_imagPart`](S03_ComplexValuedFunctions.md#decl-realpart-add-imagpart "LangComplex.realPart_add_imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) (z : X) : f z = ↑(realPart f z) + ↑(imagPart f z) * i"), [`seqLim_of_re_im`](S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`add_shift`](S06_CauchyRiemann.md#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<sub>`i_mul_i` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C")<br>**Used by:** [`mul_repr`](#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`inv_one_add_I`](#decl-inv-one-add-i "LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

<sub>`repr` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C")<br>**Used by:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b")</sub>

<a id="decl-no-real-sqrt-neg-one"></a>

Lang's motivation: $`x^2 = -1`$ has no real solution, because a square is never
negative.

<pre>
<b>theorem</b> <a href="#decl-no-real-sqrt-neg-one" title="no_real_sqrt_neg_one : ¬∃ x, x ^ 2 = -1">no_real_sqrt_neg_one</a> : ¬ ∃ <span title="x : ℝ">x</span> : ℝ, <span title="x : ℝ">x</span> ^ 2 = -1 := <b>by</b>
  <i>-- ⊢ ¬∃ x, x ^ 2 = -1</i>
  rintro ⟨<span title="x : ℝ">x</span>, <span title="hx : x ^ 2 = -1">hx</span>⟩
  <i>-- x : ℝ</i>
  <i>-- hx : x ^ 2 = -1</i>
  <i>-- ⊢ False</i>
  nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> <span title="x : ℝ">x</span>]
  <i>-- ✓ goal closed</i>

<b>namespace</b> LangComplex
</pre>

<sub>**Used by:** [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i")</sub>

<a id="decl-ofreal-ofnat"></a>

Real numerals stay numerals: the real number $`2`$, viewed as complex, is the complex
number $`2`$. This is condition 1 applied to $`2 = 1 + 1`$.

<pre>
@[simp, norm_cast]
<b>theorem</b> <a href="#decl-ofreal-ofnat" title="LangComplex.ofReal_ofNat {C : Type u_1} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] : ↑(OfNat.ofNat n) = OfNat.ofNat n">ofReal_ofNat</a> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] (<span title="n : ℕ">n</span> : ℕ) [<span title="n : ℕ">n</span>.AtLeastTwo] :
    ((no_index (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1401" title="OfNat.ofNat {α : Type u} (x✝ : ℕ) [self : OfNat α x✝] : α">OfNat.ofNat</a> <span title="n : ℕ">n</span>) : ℝ) : <span title="C : Type u_1">C</span>) = <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1401" title="OfNat.ofNat {α : Type u} (x✝ : ℕ) [self : OfNat α x✝] : α">OfNat.ofNat</a> <span title="n : ℕ">n</span> :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Cast/Basic.lean#L147" title="map_ofNat {R : Type u_3} {S : Type u_4} {F : Type u_5} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S] (f : F) (n : ℕ) [n.AtLeastTwo] : f (OfNat.ofNat n) = OfNat.ofNat n">map_ofNat</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L96" title="Algebra.algebraMap (R : Type u) (A : Type v) {inst✝ : CommSemiring R} {inst✝¹ : Semiring A} [self : Algebra R A] : R →+* A">algebraMap</a> ℝ <span title="C : Type u_1">C</span>) <span title="n : ℕ">n</span>

<b>variable</b> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>]
</pre>

<sub>**Used by:** [`inv_one_add_I`](#decl-inv-one-add-i "LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="real-and-imaginary-parts-from-uniqueness"></a>

## Real and imaginary parts, from uniqueness

Condition 3 lets us *name* the $`a`$ and $`b`$ in $`z = a + bi`$. These are Lang's
$`\mathrm{Re}(z)`$ and $`\mathrm{Im}(z)`$ (p. 5), which he introduces a little later. We need
them now, because Lean needs a definition for the conjugate.

<a id="decl-re"></a>

The real part: the $`a`$ in $`z = a + bi`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ℝ := (<a href="#decl-langcomplex" title="LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * i">repr</a> <span title="z : C">z</span>).exists.choose.1
</pre>

<sub>**Built from:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`repr`](#decl-langcomplex "LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * LangComplex.i")</sub>

<details><summary><sub><b>Used to build</b> (8)</sub></summary>

<sub>[`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`cexp`](S02_PolarForm.md#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C"), [`realPart`](S03_ComplexValuedFunctions.md#decl-realpart "LangComplex.realPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`exampleFn`](S03_ComplexValuedFunctions.md#decl-examplefn "LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C")</sub>

</details>

<details><summary><sub><b>Results about it</b> (27)</sub></summary>

<sub>[`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`normSq_ne_zero`](#decl-normsq-ne-zero "LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_sq`](#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2"), [`re_le_cabs`](#decl-re-le-cabs "LangComplex.re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : re z ≤ cabs z"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2"), [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`algHom_apply`](#decl-alghom-apply "LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i"), [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i"), [`re_expi`](S02_PolarForm.md#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`re_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`re_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t"), [`re_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`abs_re_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`isOpenSet_firstQuadrant`](S04_LimitsAndCompactSets.md#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`not_isOpenSet_closedQuadrant`](S04_LimitsAndCompactSets.md#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}"), [`isCauchySeq_iff`](S04_LimitsAndCompactSets.md#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`re_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.re_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z + w) = re z + re w"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`add_shift`](S06_CauchyRiemann.md#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

</details>

<a id="decl-im"></a>

The imaginary part: the $`b`$ in $`z = a + bi`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ℝ := (<a href="#decl-langcomplex" title="LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * i">repr</a> <span title="z : C">z</span>).exists.choose.2
</pre>

<sub>**Built from:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`repr`](#decl-langcomplex "LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * LangComplex.i")</sub>

<details><summary><sub><b>Used to build</b> (8)</sub></summary>

<sub>[`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`cexp`](S02_PolarForm.md#decl-cexp "LangComplex.cexp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α : C) : C"), [`imagPart`](S03_ComplexValuedFunctions.md#decl-imagpart "LangComplex.imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) : X → ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`exampleFn`](S03_ComplexValuedFunctions.md#decl-examplefn "LangComplex.exampleFn {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : C")</sub>

</details>

<details><summary><sub><b>Results about it</b> (25)</sub></summary>

<sub>[`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`normSq_ne_zero`](#decl-normsq-ne-zero "LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0"), [`cabs_sq`](#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im"), [`algHom_apply`](#decl-alghom-apply "LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i"), [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i"), [`im_expi`](S02_PolarForm.md#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`im_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`im_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0"), [`im_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_im_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`isOpenSet_upperHalfPlane`](S04_LimitsAndCompactSets.md#decl-isopenset-upperhalfplane "LangComplex.isOpenSet_upperHalfPlane {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < im z}"), [`isOpenSet_firstQuadrant`](S04_LimitsAndCompactSets.md#decl-isopenset-firstquadrant "LangComplex.isOpenSet_firstQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | 0 < re z ∧ 0 < im z}"), [`not_isOpenSet_closedQuadrant`](S04_LimitsAndCompactSets.md#decl-not-isopenset-closedquadrant "LangComplex.not_isOpenSet_closedQuadrant {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : ¬IsOpenSet {z | 0 ≤ re z ∧ 0 ≤ im z}"), [`isCauchySeq_iff`](S04_LimitsAndCompactSets.md#decl-iscauchyseq-iff "LangComplex.isCauchySeq_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : IsCauchySeq z ↔ (Reals.IsCauchy fun n => re (z n)) ∧ Reals.IsCauchy fun n => im (z n)"), [`seqLim_of_re_im`](S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`im_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.im_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z + w) = im z + im w"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`add_shift`](S06_CauchyRiemann.md#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

</details>

<a id="decl-re-add-im"></a>

Every complex number is $`\mathrm{Re}(z) + \mathrm{Im}(z)\, i`$.

<pre>
<b>theorem</b> <a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="z : C">z</span> = (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) + (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> :=
  (<a href="#decl-langcomplex" title="LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * i">repr</a> <span title="z : C">z</span>).exists.choose_spec
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`repr`](#decl-langcomplex "LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * LangComplex.i")</sub>

<details><summary><sub><b>Used by</b> (9)</sub></summary>

<sub>[`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`normSq_ne_zero`](#decl-normsq-ne-zero "LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0"), [`algHom_apply`](#decl-alghom-apply "LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`realPart_add_imagPart`](S03_ComplexValuedFunctions.md#decl-realpart-add-imagpart "LangComplex.realPart_add_imagPart {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {X : Type u_2} (f : X → C) (z : X) : f z = ↑(realPart f z) + ↑(imagPart f z) * i"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`add_shift`](S06_CauchyRiemann.md#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…")</sub>

</details>

<a id="decl-exists-repr"></a>

"Write $`z = a + bi`$." Proofs begin with `obtain ⟨a, b, rfl⟩ := exists_repr z`, which
replaces `z` by `a + b * i` everywhere.

<pre>
<b>theorem</b> <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ∃ <span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ, <span title="z : C">z</span> = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> :=
  <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, _, <a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")</sub>

<details><summary><sub><b>Used by</b> (18)</sub></summary>

<sub>[`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`conj_add`](#decl-conj-add "LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β"), [`conj_conj`](#decl-conj-conj "LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`cabs_neg`](#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`cexp_add`](S02_PolarForm.md#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`re_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`re_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.re_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z + w) = re z + re w"), [`im_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.im_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z + w) = im z + im w"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<a id="decl-eq-of-repr"></a>

Uniqueness: if $`z = a + bi`$ then $`\mathrm{Re}(z) = a`$ and $`\mathrm{Im}(z) = b`$.

<pre>
<b>theorem</b> <a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} {<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ} (<span title="h : z = ↑a + ↑b * i">h</span> : <span title="z : C">z</span> = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) :
    <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> = <span title="a : ℝ">a</span> ∧ <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> = <span title="b : ℝ">b</span> :=
  <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Ext.lean#L82" title="Prod.ext_iff {α : Type u} {β : Type v} {x y : α × β} : x = y ↔ x.1 = y.1 ∧ x.2 = y.2">Prod.ext_iff</a>.mp ((<a href="#decl-langcomplex" title="LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * i">repr</a> <span title="z : C">z</span>).unique (y₁ := (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>, <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)) (y₂ := (<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>)) (<a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span>) <span title="h : z = ↑a + ↑b * i">h</span>)

<b>theorem</b> <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = <span title="a : ℝ">a</span> := (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>).1

<b>theorem</b> <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) : <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = <span title="b : ℝ">b</span> := (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>).2
</pre>

<sub>`eq_of_repr` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`repr`](#decl-langcomplex "LangComplex.repr {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] (z : C) : ∃! p, z = ↑p.1 + ↑p.2 * LangComplex.i"), [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")<br>**Used by:** [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`ofReal_inj`](#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im"), [`repr_inj`](#decl-repr-inj "LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d")</sub>

<sub>`re_repr` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b")</sub>

<details><summary><sub><code>re_repr</code> <b>Used by</b> (26)</sub></summary>

<sub>[`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`triangle_sum`](#decl-triangle-sum "LangComplex.triangle_sum {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {ι : Type u_2} (s : Finset ι) (z : ι → C) : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)"), [`cabs_neg`](#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`repr_inj`](#decl-repr-inj "LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)"), [`re_expi`](S02_PolarForm.md#decl-re-expi "LangComplex.re_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : re (expi θ) = cos θ"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`cexp_add`](S02_PolarForm.md#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`re_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.re_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : re ((↑r * expi θ) ^ n) = r ^ n * cos (↑n * θ)"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`cabs_pow`](S03_ComplexValuedFunctions.md#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n"), [`expi_eq_expi_iff`](S03_ComplexValuedFunctions.md#decl-expi-eq-expi-iff "LangComplex.expi_eq_expi_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (a b : ℝ) : expi a = expi b ↔ ∃ k, a = b + 2 * pi * ↑k"), [`re_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.re_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : re ↑t = t"), [`re_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`seqLim_of_re_im`](S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`re_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.re_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z + w) = re z + re w"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<sub>`im_repr` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b")</sub>

<details><summary><sub><code>im_repr</code> <b>Used by</b> (24)</sub></summary>

<sub>[`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`triangle_sum`](#decl-triangle-sum "LangComplex.triangle_sum {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {ι : Type u_2} (s : Finset ι) (z : ι → C) : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)"), [`cabs_neg`](#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`repr_inj`](#decl-repr-inj "LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)"), [`im_expi`](S02_PolarForm.md#decl-re-expi "LangComplex.im_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : im (expi θ) = sin θ"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`cexp_add`](S02_PolarForm.md#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`im_polar_pow`](S03_ComplexValuedFunctions.md#decl-re-polar-pow "LangComplex.im_polar_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (r θ : ℝ) (n : ℕ) : im ((↑r * expi θ) ^ n) = r ^ n * sin (↑n * θ)"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`cabs_pow`](S03_ComplexValuedFunctions.md#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n"), [`im_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.im_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : im ↑t = 0"), [`im_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`seqLim_of_re_im`](S04_LimitsAndCompactSets.md#decl-seqlim-of-re-im "LangComplex.seqLim_of_re_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a) (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z (↑a + ↑b * i)"), [`im_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.im_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z + w) = im z + im w"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

</details>

<a id="decl-ofreal-inj"></a>

Different reals stay different in $`\mathbb C`$: $`a = a + 0i`$, and representations are
unique.

<pre>
<b>theorem</b> <a href="#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a> {<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ} : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) = <span title="b : ℝ">b</span> ↔ <span title="a : ℝ">a</span> = <span title="b : ℝ">b</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ ↑a = ↑b ↔ a = b</i>
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ ↑a = ↑b → a = b</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ a = b → ↑a = ↑b</i>
  · intro <span title="h : ↑a = ↑b">h</span>
    <i>-- case mp</i>
    <i>-- h : ↑a = ↑b</i>
    <i>-- ⊢ a = b</i>
    <b>have</b> <span title="h1 : ↑a = ↑a + ↑0 * i">h1</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
    <i>-- case mp</i>
    <i>-- h1 : ↑a = ↑a + ↑0 * i</i>
    <i>-- ⊢ a = b</i>
    <b>have</b> <span title="h2 : ↑a = ↑b + ↑0 * i">h2</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) = (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> rw [<span title="h : ↑a = ↑b">h</span>]; push_cast; ring
    <i>-- case mp</i>
    <i>-- h2 : ↑a = ↑b + ↑0 * i</i>
    <i>-- ⊢ a = b</i>
    exact (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <span title="h1 : ↑a = ↑a + ↑0 * i">h1</span>).1.symm.trans (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <span title="h2 : ↑a = ↑b + ↑0 * i">h2</span>).1
    <i>-- ✓ goal closed</i>
  · rintro <span title="a._@._internal.0.3550591170._hygCtx._hyg.191 : a = b">rfl</span>
    <i>-- case mpr</i>
    <i>-- a : ℝ</i>
    <i>-- ⊢ ↑a = ↑a</i>
    rfl
    <i>-- ✓ goal closed</i>
</pre>

<sub>**Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b")<br>**Used by:** [`zero_ne_one'`](#decl-zero-ne-one "LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1"), [`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)"), [`exists_max`](S04_LimitsAndCompactSets.md#decl-iscompactset-exists-max "LangComplex.IsCompactSet.exists_max {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty) {f : C → ℝ} (hf : ContinuousOn' (fun z => ↑(f z)) S) : ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v"), [`isAdherent_ne_zero`](S05_ComplexDifferentiability.md#decl-isadherent-ne-zero "LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0")</sub>

<a id="decl-zero-ne-one"></a>

$`0 \ne 1`$ in $`\mathbb C`$, because $`0 \ne 1`$ in $`\mathbb R`$.

<pre>
<b>theorem</b> <a href="#decl-zero-ne-one" title="LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1">zero_ne_one'</a> : (0 : <span title="C : Type u_1">C</span>) ≠ 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ 0 ≠ 1</i>
  intro <span title="h : 0 = 1">h</span>
  <i>-- h : 0 = 1</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : ↑0 = ↑1"></span>: ((0 : ℝ) : <span title="C : Type u_1">C</span>) = ((1 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b> push_cast; exact <span title="h : 0 = 1">h</span>
  <i>-- this : ↑0 = ↑1</i>
  <i>-- ⊢ False</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/NeZero.lean#L31" title="zero_ne_one {α : Type u_2} [Zero α] [One α] [NeZero 1] : 0 ≠ 1">zero_ne_one</a> (<a href="#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp <span title="this : ↑0 = ↑1">this</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**Uses:** [`ofReal_inj`](#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b")<br>**Used by:** [`eq_inv`](#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`pow_ne_zero'`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0"), [`inv_ne_zero`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="addition-and-multiplication-p-4"></a>

## Addition and multiplication (p. 4)

"Addition of complex numbers is carried out componentwise." In multiplying, "we use the
rule $`i^2 = -1`$ to simplify a product and to put it in the form $`a + bi`$". In Lean that
rule is the tactic `linear_combination e * i_mul_i`: it checks that the two sides differ
by $`e \cdot (i^2 + 1)`$, which is $`0`$.

<a id="decl-add-repr"></a>

$`(a + bi) + (c + di) = (a + c) + (b + d)i`$.

<pre>
<b>theorem</b> <a href="#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> <span title="c : ℝ">c</span> <span title="d : ℝ">d</span> : ℝ) :
    ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) + ((<span title="c : ℝ">c</span> : <span title="C : Type u_1">C</span>) + (<span title="d : ℝ">d</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)
      = ((<span title="a : ℝ">a</span> + <span title="c : ℝ">c</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="b : ℝ">b</span> + <span title="d : ℝ">d</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i</i>
  push_cast
  <i>-- ⊢ ↑a + ↑b * i + (↑c + ↑d * i) = ↑a + ↑c + (↑b + ↑d) * i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C")<br>**Used by:** [`conj_add`](#decl-conj-add "LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`cexp_add`](S02_PolarForm.md#decl-cexp-add "LangComplex.cexp_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (α β : C) : cexp (α + β) = cexp α * cexp β"), [`re_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.re_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z + w) = re z + re w"), [`im_add`](S06_CauchyRiemann.md#decl-re-add "LangComplex.im_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z + w) = im z + im w")</sub>

Lang's example: $`(2 + 3i) + (-1 + 5i) = 1 + 8i`$.

<pre>
<b>example</b> : ((2 : <span title="C : Type u_1">C</span>) + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) + (-1 + 5 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = 1 + 8 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ 2 + 3 * i + (-1 + 5 * i) = 1 + 8 * i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

Lang's example, line by line: $`(2 + 3i)(1 - i) = 5 + i`$.

<pre>
<b>example</b> : ((2 : <span title="C : Type u_1">C</span>) + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = 5 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ (2 + 3 * i) * (1 - i) = 5 + i</i>
  <b>calc</b> ((2 : <span title="C : Type u_1">C</span>) + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = 2 * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b> ring
    _ = 2 - 2 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> - 3 * (<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b> ring
    _ = 2 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> - 3 * (-1) := <b>by</b> rw [<a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="C : Type u_1">C</span>)]; ring
                               <i>-- ⊢ 2 - 2 * i + 3 * i - 3 * -1 = 2 + i - 3 * -1</i>
    _ = 2 + 3 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> ring
    _ = 5 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> norm_num
  <i>-- ✓ goal closed</i>
</pre>

<a id="decl-mul-repr"></a>

The general rule: $`(a + bi)(c + di) = (ac - bd) + (ad + bc)i`$.

<pre>
<b>theorem</b> <a href="#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> <span title="c : ℝ">c</span> <span title="d : ℝ">d</span> : ℝ) :
    ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) * ((<span title="c : ℝ">c</span> : <span title="C : Type u_1">C</span>) + (<span title="d : ℝ">d</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)
      = ((<span title="a : ℝ">a</span> * <span title="c : ℝ">c</span> - <span title="b : ℝ">b</span> * <span title="d : ℝ">d</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="a : ℝ">a</span> * <span title="d : ℝ">d</span> + <span title="b : ℝ">b</span> * <span title="c : ℝ">c</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i</i>
  push_cast
  <i>-- ⊢ (↑a + ↑b * i) * (↑c + ↑d * i) = ↑a * ↑c - ↑b * ↑d + (↑a * ↑d + ↑b * ↑c) * i</i>
  linear_combination (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <span title="d : ℝ">d</span> * <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="C : Type u_1">C</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1")<br>**Used by:** [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D"), [`expi_add`](S02_PolarForm.md#decl-expi-add "LangComplex.expi_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ φ : ℝ) : expi θ * expi φ = expi (θ + φ)"), [`re_mul`](S06_CauchyRiemann.md#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](S06_CauchyRiemann.md#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-conjugate-pp-4-5"></a>

## The conjugate (pp. 4–5)

"Let $`\alpha = a + bi`$. We define $`\bar\alpha`$ to be $`a - bi`$."

<a id="decl-conj"></a>

The conjugate $`\bar z = a - bi`$, where $`z = a + bi`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="C : Type u_1">C</span> := (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) - (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
</pre>

<sub>**Built from:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used to build:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Unfolded by:** [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z")</sub>

<details><summary><sub><b>Results about it</b> (13)</sub></summary>

<sub>[`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`conj_add`](#decl-conj-add "LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β"), [`conj_conj`](#decl-conj-conj "LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z"), [`inv_eq`](#decl-inv-eq "LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2"), [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

</details>

<a id="decl-conj-repr"></a>

$`\overline{a + bi} = a - bi`$.

<pre>
<b>theorem</b> <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> ((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) - (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ conj (↑a + ↑b * i) = ↑a - ↑b * i</i>
  rw [<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `conj`:</i>
  <i>--   ⊢ ↑(re (↑a + ↑b * i)) - ↑(im (↑a + ↑b * i)) * i = ↑a - ↑b * i</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ ↑a - ↑(im (↑a + ↑b * i)) * i = ↑a - ↑b * i</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ ↑a - ↑b * i = ↑a - ↑b * i</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Unfolds:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")</sub>

<details><summary><sub><b>Used by</b> (8)</sub></summary>

<sub>[`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`conj_add`](#decl-conj-add "LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β"), [`conj_conj`](#decl-conj-conj "LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

</details>

Lang's example: $`\overline{2 + 3i} = 2 - 3i`$.

<pre>
<b>example</b> : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> ((2 : <span title="C : Type u_1">C</span>) + 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = 2 - 3 * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ conj (2 + 3 * i) = 2 - 3 * i</i>
  <b>have</b> <span title="this : conj (↑2 + ↑3 * i) = ↑2 - ↑3 * i"></span>:= <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a> (C := <span title="C : Type u_1">C</span>) 2 3
  <i>-- this : conj (↑2 + ↑3 * i) = ↑2 - ↑3 * i</i>
  <i>-- ⊢ conj (2 + 3 * i) = 2 - 3 * i</i>
  push_cast <b>at</b> <span title="this : conj (↑2 + ↑3 * i) = ↑2 - ↑3 * i">this</span>
  <i>-- this : conj (2 + 3 * i) = 2 - 3 * i</i>
  <i>-- ⊢ conj (2 + 3 * i) = 2 - 3 * i</i>
  exact <span title="this : conj (2 + 3 * i) = 2 - 3 * i">this</span>
  <i>-- ✓ goal closed</i>
</pre>

<a id="decl-mul-conj"></a>

"We see at once that $`\alpha\bar\alpha = a^2 + b^2`$" (p. 5):
$`(a + bi)(a - bi) = a^2 - b^2 i^2 = a^2 + b^2`$.

<pre>
<b>theorem</b> <a href="#decl-mul-conj" title="LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)">mul_conj</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="z : C">z</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : C">z</span> = ((<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ z * conj z = ↑(re z ^ 2 + im z ^ 2)</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.3713775605._hygCtx._hyg.51 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ (↑a + ↑b * i) * conj (↑a + ↑b * i) = ↑(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  rw [<a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(a ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑(a ^ 2 + b ^ 2)</i>
  push_cast
  <i>-- ⊢ (↑a + ↑b * i) * (↑a - ↑b * i) = ↑a ^ 2 + ↑b ^ 2</i>
  linear_combination (-(<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) ^ 2) * <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="C : Type u_1">C</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`mul_inv`](#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="division-p-5"></a>

## Division (p. 5)

Division is not one of Lang's conditions. He derives it. If $`\alpha = a + bi \ne 0`$, let
$`\lambda = \bar\alpha / (a^2 + b^2)`$. Then $`\alpha\lambda = \alpha\bar\alpha/(a^2+b^2) = 1`$.
The division by $`a^2 + b^2`$ is division of *real* numbers.

<a id="decl-normsq-ne-zero"></a>

If $`\alpha \ne 0`$ then $`a^2 + b^2 \ne 0`$: otherwise $`a = b = 0`$ and $`\alpha = 0`$.

<pre>
<b>theorem</b> <a href="#decl-normsq-ne-zero" title="LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0">normSq_ne_zero</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0) : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2 ≠ 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- hz : z ≠ 0</i>
  <i>-- ⊢ re z ^ 2 + im z ^ 2 ≠ 0</i>
  intro <span title="h : re z ^ 2 + im z ^ 2 = 0">h</span>
  <i>-- h : re z ^ 2 + im z ^ 2 = 0</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="ha : re z = 0">ha</span> : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> = 0 := <b>by</b> nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)]
  <i>-- ha : re z = 0</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hb : im z = 0">hb</span> : <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> = 0 := <b>by</b> nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)]
  <i>-- hb : im z = 0</i>
  <i>-- ⊢ False</i>
  apply <span title="hz : z ≠ 0">hz</span>
  <i>-- ⊢ z = 0</i>
  rw [<a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span>, <span title="ha : re z = 0">ha</span>, <span title="hb : im z = 0">hb</span>]
  <i>-- after rewriting with `re_add_im z`:</i>
  <i>--   ⊢ ↑(re z) + ↑(im z) * i = 0</i>
  <i>-- after rewriting with `ha`:</i>
  <i>--   ⊢ ↑0 + ↑(im z) * i = 0</i>
  <i>-- after rewriting with `hb`:</i>
  <i>--   ⊢ ↑0 + ↑0 * i = 0</i>
  push_cast
  <i>-- ⊢ 0 + 0 * i = 0</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")<br>**Used by:** [`mul_inv`](#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1")</sub>

<a id="decl-inv"></a>

The inverse $`\lambda = \bar\alpha \cdot \dfrac{1}{a^2 + b^2}`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="C : Type u_1">C</span> := (((<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2)⁻¹ : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : C">z</span>
</pre>

<sub>**Built from:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C")<br>**Used to build:** [`newtonQuot`](S05_ComplexDifferentiability.md#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Unfolded by:** [`mul_inv`](#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`inv_eq`](#decl-inv-eq "LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z")</sub>

<details><summary><sub><b>Results about it</b> (17)</sub></summary>

<sub>[`mul_inv`](#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`inv_mul`](#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1"), [`eq_inv`](#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`inv_one_add_I`](#decl-inv-one-add-i "LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)"), [`inv_eq`](#decl-inv-eq "LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z"), [`cabs_inv`](S05_ComplexDifferentiability.md#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`inv_ne_zero`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0"), [`inv_sub_inv`](S05_ComplexDifferentiability.md#decl-inv-sub-inv "LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`recip`](S05_ComplexDifferentiability.md#decl-haslimit-recip "LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w)"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`div`](S05_ComplexDifferentiability.md#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_inv_pow`](S05_ComplexDifferentiability.md#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`differentiable_rational`](S05_ComplexDifferentiability.md#decl-differentiable-rational "LangComplex.differentiable_rational {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P Q : Polynomial C) {z : C} (hQ : Polynomial.eval z Q ≠ 0) : ∃ a, HasDeriv (fun w => Polynomial.eval w P * inv (Polynomial.eval w Q)) z a"), [`inv_inv'`](S05_ComplexDifferentiability.md#decl-inv-inv "LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z"), [`isHolomorphicAut_inv`](S05_ComplexDifferentiability.md#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}"), [`inv_eq_inv`](S05_ComplexDifferentiability.md#decl-inv-eq-inv "LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹")</sub>

</details>

<a id="decl-mul-inv"></a>

$`\alpha\lambda = 1`$, because
```math
\alpha \cdot \dfrac{\bar\alpha}{a^2+b^2} = \dfrac{\alpha\bar\alpha}{a^2+b^2} = 1.
```

<pre>
<b>theorem</b> <a href="#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0) : <span title="z : C">z</span> * <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- hz : z ≠ 0</i>
  <i>-- ⊢ z * inv z = 1</i>
  rw [<a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L117" title="mul_left_comm {G : Type u_3} [CommSemigroup G] (a b c : G) : a * (b * c) = b * (a * c)">mul_left_comm</a>, <a href="#decl-mul-conj" title="LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)">mul_conj</a>, ← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L138" title="algebraMap.coe_mul {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] (a b : R) : ↑(a * b) = ↑a * ↑b">algebraMap.coe_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/NeZero.lean#L55" title="inv_mul_cancel₀ {G₀ : Type u_3} [GroupWithZero G₀] {a : G₀} (h : a ≠ 0) : a⁻¹ * a = 1">inv_mul_cancel₀</a> (<a href="#decl-normsq-ne-zero" title="LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0">normSq_ne_zero</a> <span title="hz : z ≠ 0">hz</span>),
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L126" title="algebraMap.coe_one {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑1 = 1">algebraMap.coe_one</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Unfolds:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`normSq_ne_zero`](#decl-normsq-ne-zero "LangComplex.normSq_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : re z ^ 2 + im z ^ 2 ≠ 0")</sub>

<details><summary><sub><b>Used by</b> (8)</sub></summary>

<sub>[`inv_mul`](#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1"), [`inv_sub_inv`](S05_ComplexDifferentiability.md#decl-inv-sub-inv "LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`div`](S05_ComplexDifferentiability.md#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_id`](S05_ComplexDifferentiability.md#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`hasDeriv_inv_pow`](S05_ComplexDifferentiability.md#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`hasDeriv_iff_exists_phi`](S05_ComplexDifferentiability.md#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<a id="decl-inv-mul"></a>

$`\lambda\alpha = 1`$ too, by commutativity.

<pre>
<b>theorem</b> <a href="#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0) : <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> * <span title="z : C">z</span> = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- hz : z ≠ 0</i>
  <i>-- ⊢ inv z * z = 1</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L268" title="mul_comm {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a">mul_comm</a>, <a href="#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hz : z ≠ 0">hz</span>]
  <i>-- after rewriting with `mul_comm`:</i>
  <i>--   ⊢ z * inv z = 1</i>
  <i>-- after rewriting with `mul_inv hz`:</i>
  <i>--   ⊢ 1 = 1</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`mul_inv`](#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1")<br>**Used by:** [`eq_inv`](#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`cabs_inv`](S05_ComplexDifferentiability.md#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`inv_ne_zero`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0"), [`newtonQuot_mul`](S05_ComplexDifferentiability.md#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h"), [`inv_inv'`](S05_ComplexDifferentiability.md#decl-inv-inv "LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z")</sub>

<a id="decl-eq-inv"></a>

An inverse is unique: if $`\alpha\mu = 1`$, then $`\mu = \lambda`$. This justifies
calling $`\lambda`$ *the* inverse.

<pre>
<b>theorem</b> <a href="#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a> {<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="h : z * w = 1">h</span> : <span title="z : C">z</span> * <span title="w : C">w</span> = 1) : <span title="w : C">w</span> = <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- h : z * w = 1</i>
  <i>-- ⊢ w = inv z</i>
  <b>have</b> <span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0 := <b>by</b>
    rintro <span title="a._@._internal.0.30020262._hygCtx._hyg.57 : z = 0">rfl</span>
    <i>-- w : C</i>
    <i>-- h : 0 * w = 1</i>
    <i>-- ⊢ False</i>
    exact <a href="#decl-zero-ne-one" title="LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1">zero_ne_one'</a> (<b>by</b> simpa using <span title="h : 0 * w = 1">h</span>)
  <i>-- hz : z ≠ 0</i>
  <i>-- ⊢ w = inv z</i>
  <b>calc</b> <span title="w : C">w</span> = (<a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> * <span title="z : C">z</span>) * <span title="w : C">w</span> := <b>by</b> rw [<a href="#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> <span title="hz : z ≠ 0">hz</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L91" title="one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a">one_mul</a>]
    _ = <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> * (<span title="z : C">z</span> * <span title="w : C">w</span>) := <b>by</b> ring
    _ = <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> := <b>by</b> rw [<span title="h : z * w = 1">h</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L95" title="mul_one {M : Type u_2} [MulOneClass M] (a : M) : a * 1 = a">mul_one</a>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`zero_ne_one'`](#decl-zero-ne-one "LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1"), [`inv_mul`](#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1")<br>**Used by:** [`inv_one_add_I`](#decl-inv-one-add-i "LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`div`](S05_ComplexDifferentiability.md#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_inv_pow`](S05_ComplexDifferentiability.md#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`inv_inv'`](S05_ComplexDifferentiability.md#decl-inv-inv "LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z"), [`inv_eq_inv`](S05_ComplexDifferentiability.md#decl-inv-eq-inv "LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹")</sub>

<a id="decl-inv-one-add-i"></a>

**Example** (p. 5): "the conjugate of $`1 + i`$ is $`1 - i`$ and $`(1 + i)(1 - i) = 2`$.
Hence $`(1 + i)^{-1} = \dfrac{1 - i}{2}`$."

<pre>
<b>theorem</b> <a href="#decl-inv-one-add-i" title="LangComplex.inv_one_add_I {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : inv (1 + i) = ↑(1 / 2) * (1 - i)">inv_one_add_I</a> : <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (1 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>) = ((1 / 2 : ℝ) : <span title="C : Type u_1">C</span>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ inv (1 + i) = ↑(1 / 2) * (1 - i)</i>
  <b>have</b> <span title="h2 : (1 + i) * (1 - i) = 2">h2</span> : (1 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = 2 := <b>by</b>
    linear_combination (-1 : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="C : Type u_1">C</span>)
  <i>-- h2 : (1 + i) * (1 - i) = 2</i>
  <i>-- ⊢ inv (1 + i) = ↑(1 / 2) * (1 - i)</i>
  symm
  <i>-- ⊢ ↑(1 / 2) * (1 - i) = inv (1 + i)</i>
  apply <a href="#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a>
  <i>-- ⊢ (1 + i) * (↑(1 / 2) * (1 - i)) = 1</i>
  <b>calc</b> (1 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>) * (((1 / 2 : ℝ) : <span title="C : Type u_1">C</span>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
        = ((1 / 2 : ℝ) : <span title="C : Type u_1">C</span>) * ((1 + <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) * (1 - <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)) := <b>by</b> ring
    _ = ((1 / 2 : ℝ) : <span title="C : Type u_1">C</span>) * 2 := <b>by</b> rw [<span title="h2 : (1 + i) * (1 - i) = 2">h2</span>]
    _ = ((1 / 2 * 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b> rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L138" title="algebraMap.coe_mul {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] (a b : R) : ↑(a * b) = ↑a * ↑b">algebraMap.coe_mul</a>, <a href="#decl-ofreal-ofnat" title="LangComplex.ofReal_ofNat {C : Type u_1} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] : ↑(OfNat.ofNat n) = OfNat.ofNat n">ofReal_ofNat</a>]
    _ = 1 := <b>by</b> norm_num
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`ofReal_ofNat`](#decl-ofreal-ofnat "LangComplex.ofReal_ofNat {C : Type u_1} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] : ↑(OfNat.ofNat n) = OfNat.ofNat n"), [`eq_inv`](#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z")</sub>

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

<pre>
<b>theorem</b> <a href="#decl-conj-mul" title="LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β">conj_mul</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) = <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ conj (α * β) = conj α * conj β</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.268093080._hygCtx._hyg.41 : α = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="α : C">α</span>
  <i>-- β : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ conj ((↑a + ↑b * i) * β) = conj (↑a + ↑b * i) * conj β</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.268093080._hygCtx._hyg.47 : β = ↑c + ↑d * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="β : C">β</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ conj ((↑a + ↑b * i) * (↑c + ↑d * i)) = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)</i>
  rw [<a href="#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>]
  <i>-- after rewriting with `mul_repr`:</i>
  <i>--   ⊢ conj (↑(a * c - b * d) + ↑(a * d + b * c) * i) = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = conj (↑a + ↑b * i) * conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = (↑a - ↑b * i) * conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a * c - b * d) - ↑(a * d + b * c) * i = (↑a - ↑b * i) * (↑c - ↑d * i)</i>
  push_cast
  <i>-- ⊢ ↑a * ↑c - ↑b * ↑d - (↑a * ↑d + ↑b * ↑c) * i = (↑a - ↑b * i) * (↑c - ↑d * i)</i>
  linear_combination (-(<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <span title="d : ℝ">d</span>) * <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="C : Type u_1">C</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`mul_repr`](#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")</sub>

<a id="decl-conj-add"></a>

$`\overline{\alpha + \beta} = \bar\alpha + \bar\beta`$. Both sides equal
$`(a + c) - (b + d)i`$.

<pre>
<b>theorem</b> <a href="#decl-conj-add" title="LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β">conj_add</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) = <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ conj (α + β) = conj α + conj β</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.2003708._hygCtx._hyg.41 : α = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="α : C">α</span>
  <i>-- β : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ conj (↑a + ↑b * i + β) = conj (↑a + ↑b * i) + conj β</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.2003708._hygCtx._hyg.47 : β = ↑c + ↑d * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="β : C">β</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ conj (↑a + ↑b * i + (↑c + ↑d * i)) = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)</i>
  rw [<a href="#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>]
  <i>-- after rewriting with `add_repr`:</i>
  <i>--   ⊢ conj (↑(a + c) + ↑(b + d) * i) = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a + c) - ↑(b + d) * i = conj (↑a + ↑b * i) + conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a + c) - ↑(b + d) * i = ↑a - ↑b * i + conj (↑c + ↑d * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑(a + c) - ↑(b + d) * i = ↑a - ↑b * i + (↑c - ↑d * i)</i>
  push_cast
  <i>-- ⊢ ↑a + ↑c - (↑b + ↑d) * i = ↑a - ↑b * i + (↑c - ↑d * i)</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`add_repr`](#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")</sub>

<a id="decl-conj-conj"></a>

$`\bar{\bar\alpha} = \alpha`$: $`\overline{a - bi} = \overline{a + (-b)i} = a + bi`$.

<pre>
<b>theorem</b> <a href="#decl-conj-conj" title="LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α">conj_conj</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) = <span title="α : C">α</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α : C</i>
  <i>-- ⊢ conj (conj α) = α</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.284412544._hygCtx._hyg.33 : α = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="α : C">α</span>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ conj (conj (↑a + ↑b * i)) = ↑a + ↑b * i</i>
  <b>have</b> <span title="h : ↑a - ↑b * i = ↑a + ↑(-b) * i">h</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) - (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + ((-<span title="b : ℝ">b</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- h : ↑a - ↑b * i = ↑a + ↑(-b) * i</i>
  <i>-- ⊢ conj (conj (↑a + ↑b * i)) = ↑a + ↑b * i</i>
  rw [<a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <span title="h : ↑a - ↑b * i = ↑a + ↑(-b) * i">h</span>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>]
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ conj (↑a - ↑b * i) = ↑a + ↑b * i</i>
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ conj (↑a + ↑(-b) * i) = ↑a + ↑b * i</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑a - ↑(-b) * i = ↑a + ↑b * i</i>
  push_cast
  <i>-- ⊢ ↑a - -↑b * i = ↑a + ↑b * i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="real-part-imaginary-part-absolute-value-pp-5-6"></a>

## Real part, imaginary part, absolute value (pp. 5–6)

<a id="decl-add-conj"></a>

$`\alpha + \bar\alpha = 2a = 2\,\mathrm{Re}(\alpha)`$.

<pre>
<b>theorem</b> <a href="#decl-add-conj" title="LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)">add_conj</a> (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : <span title="α : C">α</span> + <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> = 2 * (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="α : C">α</span> : <span title="C : Type u_1">C</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α : C</i>
  <i>-- ⊢ α + conj α = 2 * ↑(re α)</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.811405942._hygCtx._hyg.39 : α = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="α : C">α</span>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ ↑a + ↑b * i + conj (↑a + ↑b * i) = 2 * ↑(re (↑a + ↑b * i))</i>
  rw [<a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑a + ↑b * i + (↑a - ↑b * i) = 2 * ↑(re (↑a + ↑b * i))</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ ↑a + ↑b * i + (↑a - ↑b * i) = 2 * ↑a</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")</sub>

<a id="decl-cabs"></a>

The absolute value $`\lvert\alpha\rvert = \sqrt{a_1^2 + a_2^2}`$ (p. 6).

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ℝ := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L111" title="Real.sqrt (x : ℝ) : ℝ">Real.sqrt</a> (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2)

<b>theorem</b> <a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : 0 ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L143" title="Real.sqrt_nonneg (x : ℝ) : 0 ≤ √x">Real.sqrt_nonneg</a> _
</pre>

<sub>`cabs` **Built from:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")</sub>

<details><summary><sub><code>cabs</code> <b>Used to build</b> (8)</sub></summary>

<sub>[`closedUnitDisc`](S03_ComplexValuedFunctions.md#decl-closedunitdisc "LangComplex.closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : Set C"), [`disc`](S04_LimitsAndCompactSets.md#decl-disc "LangComplex.disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C"), [`closedDisc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.closedDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) (r : ℝ) : Set C"), [`IsBoundedSet`](S04_LimitsAndCompactSets.md#decl-isboundedset "LangComplex.IsBoundedSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) : Prop"), [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop"), [`SeqLim`](S04_LimitsAndCompactSets.md#decl-seqlim "LangComplex.SeqLim {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (w : C) : Prop"), [`IsCauchySeq`](S04_LimitsAndCompactSets.md#decl-iscauchyseq "LangComplex.IsCauchySeq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) : Prop"), [`IsAccumPt`](S04_LimitsAndCompactSets.md#decl-isaccumpt "LangComplex.IsAccumPt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : ℕ → C) (v : C) : Prop")</sub>

</details>

<details><summary><sub><code>cabs</code> <b>Unfolded by</b> (9)</sub></summary>

<sub>[`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`cabs_neg`](#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`cabs_eq`](#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`cabs_expi`](S02_PolarForm.md#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`cabs_pow`](S03_ComplexValuedFunctions.md#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n"), [`cabs_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|")</sub>

</details>

<details><summary><sub><code>cabs</code> <b>Results about it</b> (32)</sub></summary>

<sub>[`cabs_nonneg`](#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_sq`](#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2"), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z"), [`inv_eq`](#decl-inv-eq "LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`re_le_cabs`](#decl-re-le-cabs "LangComplex.re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : re z ≤ cabs z"), [`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2"), [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β"), [`triangle_sum`](#decl-triangle-sum "LangComplex.triangle_sum {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {ι : Type u_2} (s : Finset ι) (z : ι → C) : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)"), [`cabs_neg`](#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`cabs_eq`](#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`cabs_expi`](S02_PolarForm.md#decl-cabs-expi "LangComplex.cabs_expi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (θ : ℝ) : cabs (expi θ) = 1"), [`polar_form`](S02_PolarForm.md#decl-polar-form "LangComplex.polar_form {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, z = ↑(cabs z) * expi θ"), [`cabs_polar`](S03_ComplexValuedFunctions.md#decl-cabs-polar "LangComplex.cabs_polar {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs (↑r * expi θ) = r"), [`cabs_pow`](S03_ComplexValuedFunctions.md#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n"), [`polar_form_Ico`](S03_ComplexValuedFunctions.md#decl-polar-form-ico "LangComplex.polar_form_Ico {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] (z : C) : ∃ θ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = ↑(cabs z) * expi θ"), [`cabs_sub_comm`](S04_LimitsAndCompactSets.md#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](S04_LimitsAndCompactSets.md#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`cabs_le_cabs_sub_add`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w"), [`cabs_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`abs_re_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`mem_disc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`uniformContinuous`](S04_LimitsAndCompactSets.md#decl-iscompactset-uniformcontinuous "LangComplex.IsCompactSet.uniformContinuous {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {S : Set C} (hS : IsCompactSet S) {f : C → C} (hf : ContinuousOn' f S) (ε : ℝ) : ε > 0 → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε"), [`cabs_one`](S05_ComplexDifferentiability.md#decl-cabs-one "LangComplex.cabs_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 1 = 1"), [`cabs_inv`](S05_ComplexDifferentiability.md#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`congr`](S05_ComplexDifferentiability.md#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

</details>

<sub>`cabs_nonneg` **About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")</sub>

<details><summary><sub><code>cabs_nonneg</code> <b>Used by</b> (13)</sub></summary>

<sub>[`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β"), [`pow_mem_closedUnitDisc`](S03_ComplexValuedFunctions.md#decl-pow-mem-closedunitdisc "LangComplex.pow_mem_closedUnitDisc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ∈ closedUnitDisc) (n : ℕ) : z ^ n ∈ closedUnitDisc"), [`pow_image_sector`](S03_ComplexValuedFunctions.md#decl-pow-image-sector "LangComplex.pow_image_sector {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) : (fun z => z ^ n) '' sector n = closedUnitDisc"), [`pow_eq_polar_iff`](S03_ComplexValuedFunctions.md#decl-pow-eq-polar-iff "LangComplex.pow_eq_polar_iff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) : w ^ n = ↑r * expi θ ↔ ∃ k < n, w = ↑(r ^ (↑n)⁻¹) * expi (θ / ↑n + 2 * pi * ↑k / ↑n)"), [`unique`](S04_LimitsAndCompactSets.md#decl-seqlim-unique "LangComplex.SeqLim.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') : w = w'"), [`mul`](S05_ComplexDifferentiability.md#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`unique`](S05_ComplexDifferentiability.md#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`isOpenSet_ne_zero`](S05_ComplexDifferentiability.md#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<a id="decl-cabs-sq"></a>

$`\lvert\alpha\rvert^2 = a_1^2 + a_2^2`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-sq" title="LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2">cabs_sq</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ^ 2 = <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2 :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L177" title="Real.sq_sqrt {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x">Real.sq_sqrt</a> (<b>by</b> positivity)
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used by:** [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z"), [`inv_eq`](#decl-inv-eq "LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

<a id="decl-cabs-sq-eq-mul-conj"></a>

"We observe that $`\lvert\alpha\rvert^2 = \alpha\bar\alpha`$."

<pre>
<b>theorem</b> <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) = <span title="z : C">z</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ ↑(cabs z ^ 2) = z * conj z</i>
  rw [<a href="#decl-cabs-sq" title="LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2">cabs_sq</a>, <a href="#decl-mul-conj" title="LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)">mul_conj</a>]
  <i>-- after rewriting with `cabs_sq`:</i>
  <i>--   ⊢ ↑(re z ^ 2 + im z ^ 2) = z * conj z</i>
  <i>-- after rewriting with `mul_conj`:</i>
  <i>--   ⊢ ↑(re z ^ 2 + im z ^ 2) = ↑(re z ^ 2 + im z ^ 2)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`mul_conj`](#decl-mul-conj "LangComplex.mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z * conj z = ↑(re z ^ 2 + im z ^ 2)"), [`cabs_sq`](#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2")<br>**Used by:** [`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")</sub>

<a id="decl-inv-eq"></a>

"In terms of the absolute value, we can write
$`\alpha^{-1} = \bar\alpha/\lvert\alpha\rvert^2`$."

<pre>
<b>theorem</b> <a href="#decl-inv-eq" title="LangComplex.inv_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : inv z = ↑(cabs z ^ 2)⁻¹ * conj z">inv_eq</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span> = (((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> ^ 2)⁻¹ : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ inv z = ↑(cabs z ^ 2)⁻¹ * conj z</i>
  rw [<a href="#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a>, <a href="#decl-cabs-sq" title="LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2">cabs_sq</a>]
  <i>-- after rewriting with `inv`:</i>
  <i>--   ⊢ ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z = ↑(cabs z ^ 2)⁻¹ * conj z</i>
  <i>-- after rewriting with `cabs_sq`:</i>
  <i>--   ⊢ ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z = ↑(re z ^ 2 + im z ^ 2)⁻¹ * conj z</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`inv`](#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`cabs_sq`](#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2")</sub>

<a id="decl-cabs-conj"></a>

$`\lvert\alpha\rvert = \lvert\bar\alpha\rvert`$, "because $`(-a_2)^2 = a_2^2`$" (p. 6).

<pre>
<b>theorem</b> <a href="#decl-cabs-conj" title="LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z">cabs_conj</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : C">z</span>) = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ cabs (conj z) = cabs z</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.1468718371._hygCtx._hyg.34 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ cabs (conj (↑a + ↑b * i)) = cabs (↑a + ↑b * i)</i>
  <b>have</b> <span title="h : ↑a - ↑b * i = ↑a + ↑(-b) * i">h</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) - (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> = (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + ((-<span title="b : ℝ">b</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- h : ↑a - ↑b * i = ↑a + ↑(-b) * i</i>
  <i>-- ⊢ cabs (conj (↑a + ↑b * i)) = cabs (↑a + ↑b * i)</i>
  rw [<a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>, <span title="h : ↑a - ↑b * i = ↑a + ↑(-b) * i">h</span>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L148" title="neg_sq {R : Type u} [Monoid R] [HasDistribNeg R] (a : R) : (-a) ^ 2 = a ^ 2">neg_sq</a>]
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ cabs (↑a - ↑b * i) = cabs (↑a + ↑b * i)</i>
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ cabs (↑a + ↑(-b) * i) = cabs (↑a + ↑b * i)</i>
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (↑a + ↑(-b) * i) ^ 2 + im (↑a + ↑(-b) * i) ^ 2) = cabs (↑a + ↑b * i)</i>
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (↑a + ↑(-b) * i) ^ 2 + im (↑a + ↑(-b) * i) ^ 2) =</i>
  <i>--       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ √(a ^ 2 + im (↑a + ↑(-b) * i) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ √(a ^ 2 + (-b) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)</i>
  <i>-- after rewriting with `neg_sq`:</i>
  <i>--   ⊢ √(a ^ 2 + b ^ 2) = √(a ^ 2 + b ^ 2)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i")<br>**Used by:** [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")</sub>

<a id="decl-re-le-cabs"></a>

The real part is at most the absolute value:
```math
a \le \lvert a\rvert = \sqrt{a^2} \le \sqrt{a^2 + b^2}.
```
Lang uses this in the proof of Theorem 1.2 and asks for a justification in Exercise 5.

<pre>
<b>theorem</b> <a href="#decl-re-le-cabs" title="LangComplex.re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : re z ≤ cabs z">re_le_cabs</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ re z ≤ cabs z</i>
  <b>calc</b> <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ≤ |<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span>| := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L67" title="le_abs_self {α : Type u_1} [Lattice α] [AddGroup α] (a : α) : a ≤ |a|">le_abs_self</a> _
    _ = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L111" title="Real.sqrt (x : ℝ) : ℝ">Real.sqrt</a> (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2) := (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L188" title="Real.sqrt_sq_eq_abs (x : ℝ) : √(x ^ 2) = |x|">Real.sqrt_sq_eq_abs</a> _).symm
    _ ≤ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L111" title="Real.sqrt (x : ℝ) : ℝ">Real.sqrt</a> (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> ^ 2 + <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> ^ 2) := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L208" title="Real.sqrt_le_sqrt {x y : ℝ} (h : x ≤ y) : √x ≤ √y">Real.sqrt_le_sqrt</a> (<b>by</b> nlinarith [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L608" title="sq_nonneg {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a ^ 2">sq_nonneg</a> (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span>)])
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ")<br>**Used by:** [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")</sub>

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

<pre>
<b>theorem</b> <a href="#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ cabs (α * β) = cabs α * cabs β</i>
  <b>have</b> <span title="in_C : ↑(cabs (α * β) ^ 2) = ↑(cabs α ^ 2 * cabs β ^ 2)">in_C</span> : ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b>
    <b>calc</b> ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) ^ 2 : ℝ) : <span title="C : Type u_1">C</span>)
          = <span title="α : C">α</span> * <span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) := <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a> _
      _ = <span title="α : C">α</span> * <span title="β : C">β</span> * (<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span>) := <b>by</b> rw [<a href="#decl-conj-mul" title="LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β">conj_mul</a>]
      _ = (<span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) * (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span>) := <b>by</b> ring
      _ = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) * ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b>
          rw [<a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a>, <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a>]
          <i>-- after rewriting with `cabs_sq_eq_mul_conj`:</i>
          <i>--   ⊢ α * conj α * (β * conj β) = α * conj α * ↑(cabs β ^ 2)</i>
          <i>-- after rewriting with `cabs_sq_eq_mul_conj`:</i>
          <i>--   ⊢ α * conj α * (β * conj β) = α * conj α * (β * conj β)</i>
          <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
      _ = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b> push_cast; ring
  <i>-- in_C : ↑(cabs (α * β) ^ 2) = ↑(cabs α ^ 2 * cabs β ^ 2)</i>
  <i>-- ⊢ cabs (α * β) = cabs α * cabs β</i>
  <b>have</b> <span title="in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2">in_R</span> : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> * <span title="β : C">β</span>) ^ 2 = (<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span>) ^ 2 := <b>by</b>
    rw [<a href="#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp <span title="in_C : ↑(cabs (α * β) ^ 2) = ↑(cabs α ^ 2 * cabs β ^ 2)">in_C</span>]
    <i>-- ⊢ cabs α ^ 2 * cabs β ^ 2 = (cabs α * cabs β) ^ 2</i>
    ring
  <i>-- in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2</i>
  <i>-- ⊢ cabs (α * β) = cabs α * cabs β</i>
  <i>-- "Taking the square root": both sides are ≥ 0.</i>
  exact (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L765" title="sq_eq_sq₀ {M₀ : Type u_2} [MonoidWithZero M₀] [LinearOrder M₀] [PosMulStrictMono M₀] {a b : M₀} [MulPosMono M₀] (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 = b ^ 2 ↔ a = b">sq_eq_sq₀</a> (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L70" title="mul_nonneg {α : Type u_1} [MulZeroClass α] {a b : α} [Preorder α] [PosMulMono α] (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b">mul_nonneg</a> (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _) (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _))).mp <span title="in_R : cabs (α * β) ^ 2 = (cabs α * cabs β) ^ 2">in_R</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`ofReal_inj`](#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`cabs_nonneg`](#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z")</sub>

<details><summary><sub><b>Used by</b> (8)</sub></summary>

<sub>[`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β"), [`cabs_pow`](S03_ComplexValuedFunctions.md#decl-cabs-pow "LangComplex.cabs_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n"), [`cabs_inv`](S05_ComplexDifferentiability.md#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`mul_ne_zero'`](S05_ComplexDifferentiability.md#decl-mul-ne-zero "LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0"), [`mul`](S05_ComplexDifferentiability.md#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`continuousAt_inv`](S05_ComplexDifferentiability.md#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<a id="decl-cabs-add-sq"></a>

The identity at the heart of the triangle inequality (p. 7):
```math
\lvert\alpha + \beta\rvert^2
= \lvert\alpha\rvert^2 + 2\,\mathrm{Re}(\beta\bar\alpha) + \lvert\beta\rvert^2.
```

*Proof (Lang).* Expand $`(\alpha + \beta)(\bar\alpha + \bar\beta)`$. The two middle terms
are $`\beta\bar\alpha + \alpha\bar\beta`$, and $`\alpha\bar\beta = \overline{\beta\bar\alpha}`$,
so they add up to $`2\,\mathrm{Re}(\beta\bar\alpha)`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-add-sq" title="LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2">cabs_add_sq</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) :
    <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) ^ 2 = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 + 2 * <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2</i>
  <b>have</b> <span title="in_C : ↑(cabs (α + β) ^ 2) = ↑(cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2)">in_C</span> : ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) ^ 2 : ℝ) : <span title="C : Type u_1">C</span>)
      = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 + 2 * <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b>
    <b>calc</b> ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) ^ 2 : ℝ) : <span title="C : Type u_1">C</span>)
          = (<span title="α : C">α</span> + <span title="β : C">β</span>) * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) := <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a> _
      _ = (<span title="α : C">α</span> + <span title="β : C">β</span>) * (<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span>) := <b>by</b> rw [<a href="#decl-conj-add" title="LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β">conj_add</a>]
      _ = <span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + <span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + <span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span> + <span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span> := <b>by</b> ring
      _ = <span title="α : C">α</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span> + <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>)) + <span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="β : C">β</span> := <b>by</b>
          rw [<a href="#decl-conj-mul" title="LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β">conj_mul</a>, <a href="#decl-conj-conj" title="LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α">conj_conj</a>]
          <i>-- after rewriting with `conj_mul`:</i>
          <i>--   ⊢ α * conj α + β * conj α + α * conj β + β * conj β =</i>
          <i>--       α * conj α + (β * conj α + conj β * conj (conj α)) + β * conj β</i>
          <i>-- after rewriting with `conj_conj`:</i>
          <i>--   ⊢ α * conj α + β * conj α + α * conj β + β * conj β =</i>
          <i>--       α * conj α + (β * conj α + conj β * α) + β * conj β</i>
          ring
          <i>-- ✓ goal closed</i>
      _ = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) + 2 * (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) : <span title="C : Type u_1">C</span>)
            + ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b>
          rw [<a href="#decl-add-conj" title="LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)">add_conj</a>, <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a>, <a href="#decl-cabs-sq-eq-mul-conj" title="LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z">cabs_sq_eq_mul_conj</a>]
          <i>-- after rewriting with `add_conj`:</i>
          <i>--   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =</i>
          <i>--       ↑(cabs α ^ 2) + 2 * ↑(re (β * conj α)) + ↑(cabs β ^ 2)</i>
          <i>-- after rewriting with `cabs_sq_eq_mul_conj`:</i>
          <i>--   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =</i>
          <i>--       α * conj α + 2 * ↑(re (β * conj α)) + ↑(cabs β ^ 2)</i>
          <i>-- after rewriting with `cabs_sq_eq_mul_conj`:</i>
          <i>--   ⊢ α * conj α + 2 * ↑(re (β * conj α)) + β * conj β =</i>
          <i>--       α * conj α + 2 * ↑(re (β * conj α)) + β * conj β</i>
          <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
      _ = ((<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> ^ 2 + 2 * <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> ^ 2 : ℝ) : <span title="C : Type u_1">C</span>) := <b>by</b> push_cast; ring
  <i>-- in_C : ↑(cabs (α + β) ^ 2) = ↑(cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2)</i>
  <i>-- ⊢ cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2</i>
  exact <a href="#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp <span title="in_C : ↑(cabs (α + β) ^ 2) = ↑(cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2)">in_C</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`ofReal_ofNat`](#decl-ofreal-ofnat "LangComplex.ofReal_ofNat {C : Type u_1} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] : ↑(OfNat.ofNat n) = OfNat.ofNat n"), [`ofReal_inj`](#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`conj_mul`](#decl-conj-mul "LangComplex.conj_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α * β) = conj α * conj β"), [`conj_add`](#decl-conj-add "LangComplex.conj_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : conj (α + β) = conj α + conj β"), [`conj_conj`](#decl-conj-conj "LangComplex.conj_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : conj (conj α) = α"), [`add_conj`](#decl-add-conj "LangComplex.add_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α : C) : α + conj α = 2 * ↑(re α)"), [`cabs_sq_eq_mul_conj`](#decl-cabs-sq-eq-mul-conj "LangComplex.cabs_sq_eq_mul_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ↑(cabs z ^ 2) = z * conj z")<br>**Used by:** [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")</sub>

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

<pre>
<b>theorem</b> <a href="#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> (<span title="α : C">α</span> <span title="β : C">β</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- α β : C</i>
  <i>-- ⊢ cabs (α + β) ≤ cabs α + cabs β</i>
  <b>have</b> <span title="re_le : re (β * conj α) ≤ cabs β * cabs α">re_le</span> : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> := <b>by</b>
    <b>calc</b> <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="β : C">β</span> * <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) := <a href="#decl-re-le-cabs" title="LangComplex.re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : re z ≤ cabs z">re_le_cabs</a> _
      _ = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="α : C">α</span>) := <a href="#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a> _ _
      _ = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span> * <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> := <b>by</b> rw [<a href="#decl-cabs-conj" title="LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z">cabs_conj</a>]
  <i>-- re_le : re (β * conj α) ≤ cabs β * cabs α</i>
  <i>-- ⊢ cabs (α + β) ≤ cabs α + cabs β</i>
  <b>have</b> <span title="squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2">squared</span> : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="α : C">α</span> + <span title="β : C">β</span>) ^ 2 ≤ (<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span> + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="β : C">β</span>) ^ 2 := <b>by</b>
    rw [<a href="#decl-cabs-add-sq" title="LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2">cabs_add_sq</a>]
    <i>-- ⊢ cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2 ≤ (cabs α + cabs β) ^ 2</i>
    nlinarith only [<span title="re_le : re (β * conj α) ≤ cabs β * cabs α">re_le</span>]
  <i>-- squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2</i>
  <i>-- ⊢ cabs (α + β) ≤ cabs α + cabs β</i>
  exact (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L775" title="sq_le_sq₀ {M₀ : Type u_2} [MonoidWithZero M₀] [LinearOrder M₀] [PosMulStrictMono M₀] {a b : M₀} [MulPosMono M₀] (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 ↔ a ≤ b">sq_le_sq₀</a> (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean#L745" title="add_nonneg {α : Type u_1} {a b : α} [AddZeroClass α] [Preorder α] [AddLeftMono α] (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b">add_nonneg</a> (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _) (<a href="#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _))).mp <span title="squared : cabs (α + β) ^ 2 ≤ (cabs α + cabs β) ^ 2">squared</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`cabs_nonneg`](#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_conj`](#decl-cabs-conj "LangComplex.cabs_conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (conj z) = cabs z"), [`re_le_cabs`](#decl-re-le-cabs "LangComplex.re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : re z ≤ cabs z"), [`cabs_mul`](#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_add_sq`](#decl-cabs-add-sq "LangComplex.cabs_add_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ^ 2 = cabs α ^ 2 + 2 * re (β * conj α) + cabs β ^ 2")<br>**Used by:** [`triangle_sum`](#decl-triangle-sum "LangComplex.triangle_sum {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {ι : Type u_2} (s : Finset ι) (z : ι → C) : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)"), [`dist_triangle`](S04_LimitsAndCompactSets.md#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`cabs_le_cabs_sub_add`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w"), [`add`](S04_LimitsAndCompactSets.md#decl-seqlim-add "LangComplex.SeqLim.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z z' : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z' w') : SeqLim (fun n => z n + z' n) (w + w')"), [`add`](S05_ComplexDifferentiability.md#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`mul`](S05_ComplexDifferentiability.md#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)")</sub>

<a id="decl-triangle-sum"></a>

"It also applies to a sum of several terms":
$`\lvert z_1 + \cdots + z_n\rvert \le \lvert z_1\rvert + \cdots + \lvert z_n\rvert`$.
Lang leaves the proof implicit. It is induction on the number of terms, using the
triangle inequality at each step.

<pre>
<b>theorem</b> <a href="#decl-triangle-sum" title="LangComplex.triangle_sum {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {ι : Type u_2} (s : Finset ι) (z : ι → C) : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)">triangle_sum</a> {<span title="ι : Type u_2">ι</span> : Type*} (<span title="s : Finset ι">s</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Defs.lean#L74" title="Finset (α : Type u_3) : Type u_3">Finset</a> <span title="ι : Type u_2">ι</span>) (<span title="z : ι → C">z</span> : <span title="ι : Type u_2">ι</span> → <span title="C : Type u_1">C</span>) :
    <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (∑ <span title="k : ι">k</span> ∈ <span title="s : Finset ι">s</span>, <span title="z : ι → C">z</span> <span title="k : ι">k</span>) ≤ ∑ <span title="k : ι">k</span> ∈ <span title="s : Finset ι">s</span>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ι → C">z</span> <span title="k : ι">k</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ι : Type u_2</i>
  <i>-- s : Finset ι</i>
  <i>-- z : ι → C</i>
  <i>-- ⊢ cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)</i>
  classical
  induction <span title="s : Finset ι">s</span> using <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Insert.lean#L497" title="Finset.induction_on {α : Type u_3} {motive : Finset α → Prop} [DecidableEq α] (s : Finset α) (empty : motive ∅) (insert : ∀ (a : α) (s : Finset α), a ∉ s → motive s → motive (insert a s)) : motive s">Finset.induction_on</a> <b>with</b>
  | <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Empty.lean#L92" title="Finset.empty {α : Type u_1} : Finset α">empty</a> =&gt;
    <b>have</b> <span title="h0 : 0 = ↑0 + ↑0 * i">h0</span> : (0 : <span title="C : Type u_1">C</span>) = ((0 : ℝ) : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
    <i>-- case empty</i>
    <i>-- h0 : 0 = ↑0 + ↑0 * i</i>
    <i>-- ⊢ cabs (∑ k ∈ ∅, z k) ≤ ∑ k ∈ ∅, cabs (z k)</i>
    simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L376" title="Finset.sum_empty {ι : Type u_1} {M : Type u_3} {f : ι → M} [AddCommMonoid M] : ∑ x ∈ ∅, f x = 0">Finset.sum_empty</a>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <span title="h0 : 0 = ↑0 + ↑0 * i">h0</span>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
    <i>-- case empty</i>
    <i>-- ⊢ √(0 ^ 2 + 0 ^ 2) ≤ 0</i>
    norm_num
    <i>-- ✓ goal closed</i>
  | insert <span title="k : ι">k</span> <span title="s : Finset ι">s</span> <span title="hk : k ∉ s">hk</span> <span title="ih : cabs (∑ k ∈ s, z k) ≤ ∑ k ∈ s, cabs (z k)">ih</span> =&gt;
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L48" title="Finset.sum_insert {ι : Type u_1} {M : Type u_4} {s : Finset ι} {a : ι} [AddCommMonoid M] {f : ι → M} [DecidableEq ι] : a ∉ s → ∑ x ∈ insert a s, f x = f a + ∑ x ∈ s, f x">Finset.sum_insert</a> <span title="hk : k ∉ s">hk</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L48" title="Finset.sum_insert {ι : Type u_1} {M : Type u_4} {s : Finset ι} {a : ι} [AddCommMonoid M] {f : ι → M} [DecidableEq ι] : a ∉ s → ∑ x ∈ insert a s, f x = f a + ∑ x ∈ s, f x">Finset.sum_insert</a> <span title="hk : k ∉ s">hk</span>]
    <i>-- after rewriting with `Finset.sum_insert hk`:</i>
    <i>--   case insert</i>
    <i>--   ⊢ cabs (z k + ∑ x ∈ s, z x) ≤ ∑ k ∈ insert k s, cabs (z k)</i>
    <i>-- after rewriting with `Finset.sum_insert hk`:</i>
    <i>--   case insert</i>
    <i>--   ⊢ cabs (z k + ∑ x ∈ s, z x) ≤ cabs (z k) + ∑ x ∈ s, cabs (z x)</i>
    <b>calc</b> <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ι → C">z</span> <span title="k : ι">k</span> + ∑ <span title="j : ι">j</span> ∈ <span title="s : Finset ι">s</span>, <span title="z : ι → C">z</span> <span title="j : ι">j</span>) ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ι → C">z</span> <span title="k : ι">k</span>) + <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (∑ <span title="j : ι">j</span> ∈ <span title="s : Finset ι">s</span>, <span title="z : ι → C">z</span> <span title="j : ι">j</span>) := <a href="#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> _ _
      _ ≤ <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ι → C">z</span> <span title="k : ι">k</span>) + ∑ <span title="j : ι">j</span> ∈ <span title="s : Finset ι">s</span>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : ι → C">z</span> <span title="j : ι">j</span>) := <b>by</b> linarith
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`triangle`](#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="exercise-p-7"></a>

## Exercise: $`\lvert -z\rvert = \lvert z\rvert`$ (p. 7)

Lang states this and writes only "Proof?". Try it before opening the solution. Hint:
if $`z = a + bi`$ then $`-z = (-a) + (-b)i`$, and $`(-a)^2 = a^2`$.

<details>
<summary>Solution</summary>

<a id="decl-cabs-neg"></a>

<pre>
<b>theorem</b> <a href="#decl-cabs-neg" title="LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z">cabs_neg</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (-<span title="z : C">z</span>) = <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ cabs (-z) = cabs z</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.2267622421._hygCtx._hyg.36 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ cabs (-(↑a + ↑b * i)) = cabs (↑a + ↑b * i)</i>
  <b>have</b> <span title="h : -(↑a + ↑b * i) = ↑(-a) + ↑(-b) * i">h</span> : -((<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = ((-<span title="a : ℝ">a</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((-<span title="b : ℝ">b</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    push_cast
    <i>-- ⊢ -(↑a + ↑b * i) = -↑a + -↑b * i</i>
    ring
  <i>-- h : -(↑a + ↑b * i) = ↑(-a) + ↑(-b) * i</i>
  <i>-- ⊢ cabs (-(↑a + ↑b * i)) = cabs (↑a + ↑b * i)</i>
  rw [<span title="h : -(↑a + ↑b * i) = ↑(-a) + ↑(-b) * i">h</span>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L148" title="neg_sq {R : Type u} [Monoid R] [HasDistribNeg R] (a : R) : (-a) ^ 2 = a ^ 2">neg_sq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L148" title="neg_sq {R : Type u} [Monoid R] [HasDistribNeg R] (a : R) : (-a) ^ 2 = a ^ 2">neg_sq</a>]
  <i>-- after rewriting with `h`:</i>
  <i>--   ⊢ cabs (↑(-a) + ↑(-b) * i) = cabs (↑a + ↑b * i)</i>
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (↑(-a) + ↑(-b) * i) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) = cabs (↑a + ↑b * i)</i>
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re (↑(-a) + ↑(-b) * i) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) =</i>
  <i>--       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ √((-a) ^ 2 + im (↑(-a) + ↑(-b) * i) ^ 2) =</i>
  <i>--       √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(re (↑a + ↑b * i) ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(a ^ 2 + im (↑a + ↑b * i) ^ 2)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ √((-a) ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)</i>
  <i>-- after rewriting with `neg_sq`:</i>
  <i>--   ⊢ √(a ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2)</i>
  <i>-- after rewriting with `neg_sq`:</i>
  <i>--   ⊢ √(a ^ 2 + b ^ 2) = √(a ^ 2 + b ^ 2)</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Unfolds:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")<br>**Used by:** [`cabs_sub_comm`](S04_LimitsAndCompactSets.md#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`recip`](S05_ComplexDifferentiability.md#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`isOpenSet_ne_zero`](S05_ComplexDifferentiability.md#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}")</sub>

</details>

<pre>
<b>end</b> LangComplex
</pre>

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

<pre>
<b>noncomputable</b> <b>instance</b> mathlibModel : <a href="#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> ℂ <b>where</b>
  i := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L240" title="Complex.I : ℂ">Complex.I</a>
  i_mul_i := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L252" title="Complex.I_mul_I : Complex.I * Complex.I = -1">Complex.I_mul_I</a>
  repr <span title="z : ℂ">z</span> := ⟨(<span title="z : ℂ">z</span>.re, <span title="z : ℂ">z</span>.im), <b>by</b> simp [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L264" title="Complex.re_add_im (z : ℂ) : ↑z.re + ↑z.im * Complex.I = z">Complex.re_add_im</a>], <b>fun</b> <span title="p : ℝ × ℝ">p</span> <span title="hp : (fun p =&gt; z = ↑p.1 + ↑p.2 * Complex.I) p">hp</span> =&gt; <b>by</b>
    <i>-- z : ℂ</i>
    <i>-- p : ℝ × ℝ</i>
    <i>-- hp : (fun p =&gt; z = ↑p.1 + ↑p.2 * Complex.I) p</i>
    <i>-- ⊢ p = (z.re, z.im)</i>
    <b>have</b> <span title="h1 : z.re = (↑p.1 + ↑p.2 * Complex.I).re">h1</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L415" title="congrArg {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂">congrArg</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L37" title="Complex.re (self : ℂ) : ℝ">Complex.re</a> <span title="hp : (fun p =&gt; z = ↑p.1 + ↑p.2 * Complex.I) p">hp</span>
    <i>-- h1 : z.re = (↑p.1 + ↑p.2 * Complex.I).re</i>
    <i>-- ⊢ p = (z.re, z.im)</i>
    <b>have</b> <span title="h2 : z.im = (↑p.1 + ↑p.2 * Complex.I).im">h2</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L415" title="congrArg {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂">congrArg</a> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L39" title="Complex.im (self : ℂ) : ℝ">Complex.im</a> <span title="hp : (fun p =&gt; z = ↑p.1 + ↑p.2 * Complex.I) p">hp</span>
    <i>-- h2 : z.im = (↑p.1 + ↑p.2 * Complex.I).im</i>
    <i>-- ⊢ p = (z.re, z.im)</i>
    simp <b>at</b> <span title="h1 : z.re = (↑p.1 + ↑p.2 * Complex.I).re">h1</span> <span title="h2 : z.im = (↑p.1 + ↑p.2 * Complex.I).im">h2</span>
    <i>-- h1 : z.re = p.1</i>
    <i>-- h2 : z.im = p.2</i>
    <i>-- ⊢ p = (z.re, z.im)</i>
    ext &lt;;&gt; simp [<span title="h1 : z.re = p.1">h1</span>, <span title="h2 : z.im = p.2">h2</span>]⟩
    <i>-- ✓ goal closed</i>

<b>namespace</b> LangComplex
</pre>

<sub>**Built from:** [`LangComplex`](#decl-langcomplex "LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1")</sub>

<details><summary><sub><b>Results about it</b> (10)</sub></summary>

<sub>[`i_eq`](#decl-i-eq "LangComplex.i_eq : i = Complex.I"), [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i"), [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im"), [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`cabs_eq`](#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`expi_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)"), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z"), [`inv_eq_inv`](S05_ComplexDifferentiability.md#decl-inv-eq-inv "LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹"), [`hasDeriv_iff`](S05_ComplexDifferentiability.md#decl-inv-eq-inv "LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z")</sub>

</details>

**The bridge.** On `ℂ`, Lang's notions agree with Mathlib's. Each proof uses
uniqueness of representation: both sides are "the $`a`$ of $`z = a + bi`$".

<a id="decl-i-eq"></a>

In the model, Lang's $`i`$ is Mathlib's `Complex.I`.

<pre>
<b>theorem</b> <a href="#decl-i-eq" title="LangComplex.i_eq : i = Complex.I">i_eq</a> : (<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : ℂ) = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L240" title="Complex.I : ℂ">Complex.I</a> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`mathlibModel`](#decl-mathlibmodel)<br>**Used by:** [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i"), [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`expi_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.expi_eq (θ : ℝ) : expi θ = Complex.exp (↑θ * Complex.I)")</sub>

<a id="decl-coe-eq"></a>

In the model, the coercion from ℝ is Mathlib's `Complex.ofReal`.

<pre>
<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a> (<span title="a : ℝ">a</span> : ℝ) : ((<span title="a : ℝ">a</span> : ℝ) : ℂ) = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L83" title="Complex.ofReal (r : ℝ) : ℂ">Complex.ofReal</a> <span title="a : ℝ">a</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>

<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i">repr_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <span title="z : ℂ">z</span> = ((<span title="z : ℂ">z</span>.re : ℝ) : ℂ) + ((<span title="z : ℂ">z</span>.im : ℝ) : ℂ) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- z : ℂ</i>
  <i>-- ⊢ z = ↑z.re + ↑z.im * i</i>
  rw [<a href="#decl-i-eq" title="LangComplex.i_eq : i = Complex.I">i_eq</a>, <a href="#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a>, <a href="#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L264" title="Complex.re_add_im (z : ℂ) : ↑z.re + ↑z.im * Complex.I = z">Complex.re_add_im</a>]
  <i>-- after rewriting with `i_eq`:</i>
  <i>--   ⊢ z = ↑z.re + ↑z.im * Complex.I</i>
  <i>-- after rewriting with `coe_eq`:</i>
  <i>--   ⊢ z = ↑z.re + ↑z.im * Complex.I</i>
  <i>-- after rewriting with `coe_eq`:</i>
  <i>--   ⊢ z = ↑z.re + ↑z.im * Complex.I</i>
  <i>-- after rewriting with `Complex.re_add_im`:</i>
  <i>--   ⊢ z = z</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.re_eq (z : ℂ) : re z = z.re">re_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : ℂ">z</span> = <span title="z : ℂ">z</span>.re := (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> (<a href="#decl-coe-eq" title="LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i">repr_eq</a> <span title="z : ℂ">z</span>)).1

<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.im_eq (z : ℂ) : im z = z.im">im_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : ℂ">z</span> = <span title="z : ℂ">z</span>.im := (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> (<a href="#decl-coe-eq" title="LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i">repr_eq</a> <span title="z : ℂ">z</span>)).2

<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z">conj_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> <span title="z : ℂ">z</span> = (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Basic.lean#L344" title="starRingEnd (R : Type u) [CommSemiring R] [StarRing R] : R →+* R">starRingEnd</a> ℂ) <span title="z : ℂ">z</span> := <b>by</b>
  <i>-- z : ℂ</i>
  <i>-- ⊢ conj z = (starRingEnd ℂ) z</i>
  rw [<a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a>, <a href="#decl-coe-eq" title="LangComplex.re_eq (z : ℂ) : re z = z.re">re_eq</a>, <a href="#decl-coe-eq" title="LangComplex.im_eq (z : ℂ) : im z = z.im">im_eq</a>, <a href="#decl-i-eq" title="LangComplex.i_eq : i = Complex.I">i_eq</a>, <a href="#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a>, <a href="#decl-coe-eq" title="LangComplex.coe_eq (a : ℝ) : ↑a = ↑a">coe_eq</a>]
  <i>-- after rewriting with `conj`:</i>
  <i>--   ⊢ ↑(re z) - ↑(im z) * i = (starRingEnd ℂ) z</i>
  <i>-- after rewriting with `re_eq`:</i>
  <i>--   ⊢ ↑z.re - ↑(im z) * i = (starRingEnd ℂ) z</i>
  <i>-- after rewriting with `im_eq`:</i>
  <i>--   ⊢ ↑z.re - ↑z.im * i = (starRingEnd ℂ) z</i>
  <i>-- after rewriting with `i_eq`:</i>
  <i>--   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z</i>
  <i>-- after rewriting with `coe_eq`:</i>
  <i>--   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z</i>
  <i>-- after rewriting with `coe_eq`:</i>
  <i>--   ⊢ ↑z.re - ↑z.im * Complex.I = (starRingEnd ℂ) z</i>
  apply <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L61" title="Complex.ext {z w : ℂ} : z.re = w.re → z.im = w.im → z = w">Complex.ext</a> &lt;;&gt; simp
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-coe-eq" title="LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖">cabs_eq</a> (<span title="z : ℂ">z</span> : ℂ) : <a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="z : ℂ">z</span> = ‖<span title="z : ℂ">z</span>‖ := <b>by</b>
  <i>-- z : ℂ</i>
  <i>-- ⊢ cabs z = ‖z‖</i>
  rw [<a href="#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a>, <a href="#decl-coe-eq" title="LangComplex.re_eq (z : ℂ) : re z = z.re">re_eq</a>, <a href="#decl-coe-eq" title="LangComplex.im_eq (z : ℂ) : im z = z.im">im_eq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L31" title="Complex.norm_def (z : ℂ) : ‖z‖ = √(Complex.normSq z)">Complex.norm_def</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L516" title="Complex.normSq_apply (z : ℂ) : Complex.normSq z = z.re * z.re + z.im * z.im">Complex.normSq_apply</a>]
  <i>-- after rewriting with `cabs`:</i>
  <i>--   ⊢ √(re z ^ 2 + im z ^ 2) = ‖z‖</i>
  <i>-- after rewriting with `re_eq`:</i>
  <i>--   ⊢ √(z.re ^ 2 + im z ^ 2) = ‖z‖</i>
  <i>-- after rewriting with `im_eq`:</i>
  <i>--   ⊢ √(z.re ^ 2 + z.im ^ 2) = ‖z‖</i>
  <i>-- after rewriting with `Complex.norm_def`:</i>
  <i>--   ⊢ √(z.re ^ 2 + z.im ^ 2) = √(Complex.normSq z)</i>
  <i>-- after rewriting with `Complex.normSq_apply`:</i>
  <i>--   ⊢ √(z.re ^ 2 + z.im ^ 2) = √(z.re * z.re + z.im * z.im)</i>
  ring_nf
  <i>-- ✓ goal closed</i>
</pre>

<sub>`coe_eq` **Used by:** [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i"), [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>`repr_eq` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`mathlibModel`](#decl-mathlibmodel) · **Uses:** [`i_eq`](#decl-i-eq "LangComplex.i_eq : i = Complex.I"), [`coe_eq`](#decl-coe-eq "LangComplex.coe_eq (a : ℝ) : ↑a = ↑a")<br>**Used by:** [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im")</sub>

<sub>`re_eq` **About:** [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`mathlibModel`](#decl-mathlibmodel) · **Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i")<br>**Used by:** [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`cabs_eq`](#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>`im_eq` **About:** [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`mathlibModel`](#decl-mathlibmodel) · **Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`repr_eq`](#decl-coe-eq "LangComplex.repr_eq (z : ℂ) : z = ↑z.re + ↑z.im * i")<br>**Used by:** [`conj_eq`](#decl-coe-eq "LangComplex.conj_eq (z : ℂ) : conj z = (starRingEnd ℂ) z"), [`cabs_eq`](#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`cexp_eq`](S02_PolarForm.md#decl-expi-eq "LangComplex.cexp_eq (z : ℂ) : cexp z = Complex.exp z")</sub>

<sub>`conj_eq` **About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`mathlibModel`](#decl-mathlibmodel) · **Unfolds:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`i_eq`](#decl-i-eq "LangComplex.i_eq : i = Complex.I"), [`coe_eq`](#decl-coe-eq "LangComplex.coe_eq (a : ℝ) : ↑a = ↑a"), [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im")</sub>

<sub>`cabs_eq` **About:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`mathlibModel`](#decl-mathlibmodel) · **Unfolds:** [`cabs`](#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_eq`](#decl-coe-eq "LangComplex.re_eq (z : ℂ) : re z = z.re"), [`im_eq`](#decl-coe-eq "LangComplex.im_eq (z : ℂ) : im z = z.im")<br>**Used by:** [`hasDeriv_iff`](S05_ComplexDifferentiability.md#decl-inv-eq-inv "LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z")</sub>

So Lang's Theorem 1.2, proved above from his axioms alone, gives Mathlib's
`norm_mul` and `norm_add_le` for `ℂ`.

<pre>
<b>example</b> (<span title="z : ℂ">z</span> <span title="w : ℂ">w</span> : ℂ) : ‖<span title="z : ℂ">z</span> * <span title="w : ℂ">w</span>‖ = ‖<span title="z : ℂ">z</span>‖ * ‖<span title="w : ℂ">w</span>‖ := <b>by</b>
  <i>-- z w : ℂ</i>
  <i>-- ⊢ ‖z * w‖ = ‖z‖ * ‖w‖</i>
  simpa only [<a href="#decl-coe-eq" title="LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖">cabs_eq</a>] using <a href="#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a> <span title="z : ℂ">z</span> <span title="w : ℂ">w</span>
  <i>-- ✓ goal closed</i>

<b>example</b> (<span title="z : ℂ">z</span> <span title="w : ℂ">w</span> : ℂ) : ‖<span title="z : ℂ">z</span> + <span title="w : ℂ">w</span>‖ ≤ ‖<span title="z : ℂ">z</span>‖ + ‖<span title="w : ℂ">w</span>‖ := <b>by</b>
  <i>-- z w : ℂ</i>
  <i>-- ⊢ ‖z + w‖ ≤ ‖z‖ + ‖w‖</i>
  simpa only [<a href="#decl-coe-eq" title="LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖">cabs_eq</a>] using <a href="#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> <span title="z : ℂ">z</span> <span title="w : ℂ">w</span>
  <i>-- ✓ goal closed</i>

<b>end</b> LangComplex
</pre>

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

<pre>
<b>namespace</b> LangComplex

<b>variable</b> {<span title="C : Type u_1">C</span> <span title="D : Type u_2">D</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="D : Type u_2">D</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="D : Type u_2">D</span>]
</pre>

<a id="decl-repr-inj"></a>

Comparing coefficients: if $`a + bi = c + di`$ then $`a = c`$ and $`b = d`$. This is
condition 3, uniqueness, in its most usable form.

<pre>
<b>theorem</b> <a href="#decl-repr-inj" title="LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d">repr_inj</a> {<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> <span title="c : ℝ">c</span> <span title="d : ℝ">d</span> : ℝ} (<span title="h : ↑a + ↑b * i = ↑c + ↑d * i">h</span> : (<span title="a : ℝ">a</span> : <span title="C : Type u_1">C</span>) + (<span title="b : ℝ">b</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> = (<span title="c : ℝ">c</span> : <span title="C : Type u_1">C</span>) + (<span title="d : ℝ">d</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) :
    <span title="a : ℝ">a</span> = <span title="c : ℝ">c</span> ∧ <span title="b : ℝ">b</span> = <span title="d : ℝ">d</span> :=
  <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨</a>(<a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>).symm.trans (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <span title="h : ↑a + ↑b * i = ↑c + ↑d * i">h</span>).1, (<a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a> <span title="a : ℝ">a</span> <span title="b : ℝ">b</span>).symm.trans (<a href="#decl-eq-of-repr" title="LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b">eq_of_repr</a> <span title="h : ↑a + ↑b * i = ↑c + ↑d * i">h</span>).2<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟩</a>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`eq_of_repr`](#decl-eq-of-repr "LangComplex.eq_of_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} {a b : ℝ} (h : z = ↑a + ↑b * i) : re z = a ∧ im z = b"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b")<br>**Used by:** [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i")</sub>

<a id="decl-sqrt-neg-one"></a>

**Step 1.** The only square roots of $`-1`$ are $`i`$ and $`-i`$. Write $`w = a + bi`$. Then
$`w^2 = (a^2 - b^2) + 2abi = -1 + 0i`$, so $`a^2 - b^2 = -1`$ and $`ab = 0`$. If $`b = 0`$ then
$`a^2 = -1`$, which no real number satisfies. So $`a = 0`$ and $`b^2 = 1`$, so $`b = \pm 1`$.

<pre>
<b>theorem</b> <a href="#decl-sqrt-neg-one" title="LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i">sqrt_neg_one</a> {<span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="h : w * w = -1">h</span> : <span title="w : C">w</span> * <span title="w : C">w</span> = -1) : <span title="w : C">w</span> = <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> ∨ <span title="w : C">w</span> = -<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- w : C</i>
  <i>-- h : w * w = -1</i>
  <i>-- ⊢ w = i ∨ w = -i</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.3340755860._hygCtx._hyg.56 : w = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b : ℝ</i>
  <i>-- h : (↑a + ↑b * i) * (↑a + ↑b * i) = -1</i>
  <i>-- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i</i>
  <b>have</b> <span title="h' : ↑(a * a - b * b) + ↑(a * b + b * a) * i = ↑(-1) + ↑0 * i">h'</span> : ((<span title="a : ℝ">a</span> * <span title="a : ℝ">a</span> - <span title="b : ℝ">b</span> * <span title="b : ℝ">b</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="a : ℝ">a</span> * <span title="b : ℝ">b</span> + <span title="b : ℝ">b</span> * <span title="a : ℝ">a</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
      = ((-1 : ℝ) : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
    rw [← <a href="#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <span title="h : (↑a + ↑b * i) * (↑a + ↑b * i) = -1">h</span>]
    <i>-- after rewriting with `← mul_repr`:</i>
    <i>--   ⊢ (↑a + ↑b * i) * (↑a + ↑b * i) = ↑(-1) + ↑0 * i</i>
    <i>-- after rewriting with `h`:</i>
    <i>--   ⊢ -1 = ↑(-1) + ↑0 * i</i>
    push_cast
    <i>-- ⊢ -1 = -1 + 0 * i</i>
    ring
  <i>-- h' : ↑(a * a - b * b) + ↑(a * b + b * a) * i = ↑(-1) + ↑0 * i</i>
  <i>-- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i</i>
  obtain ⟨<span title="h1 : a * a - b * b = -1">h1</span>, <span title="h2 : a * b + b * a = 0">h2</span>⟩ := <a href="#decl-repr-inj" title="LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d">repr_inj</a> <span title="h' : ↑(a * a - b * b) + ↑(a * b + b * a) * i = ↑(-1) + ↑0 * i">h'</span>
  <i>-- h1 : a * a - b * b = -1</i>
  <i>-- h2 : a * b + b * a = 0</i>
  <i>-- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i</i>
  <b>have</b> <span title="ha : a = 0">ha</span> : <span title="a : ℝ">a</span> = 0 := <b>by</b>
    by_contra <span title="ha : ¬a = 0">ha</span>
    <i>-- ha : ¬a = 0</i>
    <i>-- ⊢ False</i>
    <b>have</b> <span title="hb : b = 0">hb</span> : <span title="b : ℝ">b</span> = 0 := <b>by</b>
      <b>have</b> <span title="hab : a * b = 0">hab</span> : <span title="a : ℝ">a</span> * <span title="b : ℝ">b</span> = 0 := <b>by</b> linarith only [<span title="h2 : a * b + b * a = 0">h2</span>]
      <i>-- hab : a * b = 0</i>
      <i>-- ⊢ b = 0</i>
      exact (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="hab : a * b = 0">hab</span>).resolve_left <span title="ha : ¬a = 0">ha</span>
    <i>-- hb : b = 0</i>
    <i>-- ⊢ False</i>
    exact <a href="#decl-no-real-sqrt-neg-one" title="no_real_sqrt_neg_one : ¬∃ x, x ^ 2 = -1">no_real_sqrt_neg_one</a> <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="a : ℝ">a</span>, <b>by</b> rw [<span title="hb : b = 0">hb</span>] <b>at</b> <span title="h1 : a * a - b * b = -1">h1</span>; linear_combination <span title="h1 : a * a - 0 * 0 = -1">h1</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ha : a = 0</i>
  <i>-- ⊢ ↑a + ↑b * i = i ∨ ↑a + ↑b * i = -i</i>
  subst <span title="ha : a = 0">ha</span>
  <i>-- b : ℝ</i>
  <i>-- h : (↑0 + ↑b * i) * (↑0 + ↑b * i) = -1</i>
  <i>-- h' : ↑(0 * 0 - b * b) + ↑(0 * b + b * 0) * i = ↑(-1) + ↑0 * i</i>
  <i>-- h1 : 0 * 0 - b * b = -1</i>
  <i>-- h2 : 0 * b + b * 0 = 0</i>
  <i>-- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i</i>
  <b>have</b> <span title="hb : (b - 1) * (b + 1) = 0">hb</span> : (<span title="b : ℝ">b</span> - 1) * (<span title="b : ℝ">b</span> + 1) = 0 := <b>by</b> linear_combination -<span title="h1 : 0 * 0 - b * b = -1">h1</span>
  <i>-- hb : (b - 1) * (b + 1) = 0</i>
  <i>-- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i</i>
  rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="hb : (b - 1) * (b + 1) = 0">hb</span> <b>with</b> <span title="hb : b - 1 = 0">hb</span> | <span title="hb : b + 1 = 0">hb</span>
  <i>-- case inl</i>
  <i>-- hb✝ : (b - 1) * (b + 1) = 0</i>
  <i>-- hb : b - 1 = 0</i>
  <i>-- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- hb✝ : (b - 1) * (b + 1) = 0</i>
  <i>-- hb : b + 1 = 0</i>
  <i>-- ⊢ ↑0 + ↑b * i = i ∨ ↑0 + ↑b * i = -i</i>
  · left
    <i>-- case inl</i>
    <i>-- ⊢ ↑0 + ↑b * i = i</i>
    rw [<b>show</b> <span title="b : ℝ">b</span> = 1 <b>by</b> linarith only [<span title="hb : b - 1 = 0">hb</span>]]
    <i>-- case inl</i>
    <i>-- ⊢ ↑0 + ↑1 * i = i</i>
    push_cast
    <i>-- case inl</i>
    <i>-- ⊢ 0 + 1 * i = i</i>
    ring
    <i>-- ✓ goal closed</i>
  · right
    <i>-- case inr</i>
    <i>-- ⊢ ↑0 + ↑b * i = -i</i>
    rw [<b>show</b> <span title="b : ℝ">b</span> = -1 <b>by</b> linarith only [<span title="hb : b + 1 = 0">hb</span>]]
    <i>-- case inr</i>
    <i>-- ⊢ ↑0 + ↑(-1) * i = -i</i>
    push_cast
    <i>-- case inr</i>
    <i>-- ⊢ 0 + -1 * i = -i</i>
    ring
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C") · **Uses:** [`no_real_sqrt_neg_one`](#decl-no-real-sqrt-neg-one "no_real_sqrt_neg_one : ¬∃ x, x ^ 2 = -1"), [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`mul_repr`](#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i"), [`repr_inj`](#decl-repr-inj "LangComplex.repr_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b c d : ℝ} (h : ↑a + ↑b * i = ↑c + ↑d * i) : a = c ∧ b = d")<br>**Used by:** [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)")</sub>

<a id="decl-alghom-apply"></a>

**Step 2.** A homomorphism of models is determined by where it sends $`i`$:
$`\varphi(a + bi) = \varphi(a) + \varphi(b)\,\varphi(i) = a + b\,\varphi(i)`$. Here
`C →ₐ[ℝ] D` is Mathlib's type of maps respecting $`+`$, $`\times`$ and the reals
("ℝ-algebra homomorphisms"); `map_add`, `map_mul` and `commutes` are those three
properties. Only the source `C` needs to be a model here.

<pre>
<b>theorem</b> <a href="#decl-alghom-apply" title="LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i">algHom_apply</a> (<span title="φ : C →ₐ[ℝ] D">φ</span> : <span title="C : Type u_1">C</span> →ₐ[ℝ] <span title="D : Type u_2">D</span>) (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <span title="φ : C →ₐ[ℝ] D">φ</span> <span title="z : C">z</span> = (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) + (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) * <span title="φ : C →ₐ[ℝ] D">φ</span> <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- D : Type u_2</i>
  <i>-- φ : C →ₐ[ℝ] D</i>
  <i>-- z : C</i>
  <i>-- ⊢ φ z = ↑(re z) + ↑(im z) * φ i</i>
  conv_lhs =&gt; rw [<a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span>]
  <i>-- ⊢ φ (↑(re z) + ↑(im z) * i) = ↑(re z) + ↑(im z) * φ i</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L325" title="map_add {M : Type u_4} {N : Type u_5} {F : Type u_9} [Add M] [Add N] [FunLike F M N] [AddHomClass F M N] (f : F) (x y : M) : f (x + y) = f x + f y">map_add</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L326" title="map_mul {M : Type u_4} {N : Type u_5} {F : Type u_9} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F) (x y : M) : f (x * y) = f x * f y">map_mul</a>]
  <i>-- after rewriting with `map_add`:</i>
  <i>--   ⊢ φ ↑(re z) + φ (↑(im z) * i) = ↑(re z) + ↑(im z) * φ i</i>
  <i>-- after rewriting with `map_mul`:</i>
  <i>--   ⊢ φ ↑(re z) + φ ↑(im z) * φ i = ↑(re z) + ↑(im z) * φ i</i>
  <i>-- `erw`: the coercion `(a : C)` is `algebraMap ℝ C a` only after unfolding a definition</i>
  erw [<span title="φ : C →ₐ[ℝ] D">φ</span>.commutes, <span title="φ : C →ₐ[ℝ] D">φ</span>.commutes]
  <i>-- ✓ goal closed</i>

<b>variable</b> [<a href="#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="D : Type u_2">D</span>]
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")<br>**Used by:** [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)")</sub>

<a id="decl-iso"></a>

**Step 3.** The isomorphism $`a + bi \mapsto a + bi`$ between any two models. Its
inverse is the same recipe in the other direction, and it respects $`+`$ and $`\times`$
because both models add and multiply by the same rules (`add_repr`, `mul_repr`).

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> : <span title="C : Type u_1">C</span> ≃ₐ[ℝ] <span title="D : Type u_2">D</span> <b>where</b>
  toFun <span title="z : C">z</span> := (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) + (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
  invFun <span title="w : D">w</span> := (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : D">w</span> : <span title="C : Type u_1">C</span>) + (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : D">w</span> : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
  left_inv <span title="z : C">z</span> := <b>by</b>
    <i>-- C : Type u_1</i>
    <i>-- D : Type u_2</i>
    <i>-- z : C</i>
    <i>-- ⊢ (fun w =&gt; ↑(re w) + ↑(im w) * i) ((fun z =&gt; ↑(re z) + ↑(im z) * i) z) = z</i>
    dsimp only
    <i>-- ⊢ ↑(re (↑(re z) + ↑(im z) * i)) + ↑(im (↑(re z) + ↑(im z) * i)) * i = z</i>
    rw [<a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, ← <a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="z : C">z</span>]
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(re z) + ↑(im (↑(re z) + ↑(im z) * i)) * i = z</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * i = z</i>
    <i>-- after rewriting with `← re_add_im z`:</i>
    <i>--   ⊢ z = z</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  right_inv <span title="w : D">w</span> := <b>by</b>
    <i>-- C : Type u_1</i>
    <i>-- D : Type u_2</i>
    <i>-- w : D</i>
    <i>-- ⊢ (fun z =&gt; ↑(re z) + ↑(im z) * i) ((fun w =&gt; ↑(re w) + ↑(im w) * i) w) = w</i>
    dsimp only
    <i>-- ⊢ ↑(re (↑(re w) + ↑(im w) * i)) + ↑(im (↑(re w) + ↑(im w) * i)) * i = w</i>
    rw [<a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, ← <a href="#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="w : D">w</span>]
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(re w) + ↑(im (↑(re w) + ↑(im w) * i)) * i = w</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(re w) + ↑(im w) * i = w</i>
    <i>-- after rewriting with `← re_add_im w`:</i>
    <i>--   ⊢ w = w</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  map_mul' <span title="x : C">x</span> <span title="y : C">y</span> := <b>by</b>
    <i>-- C : Type u_1</i>
    <i>-- D : Type u_2</i>
    <i>-- x y : C</i>
    <i>-- ⊢ ↑(re (x * y)) + ↑(im (x * y)) * i = (↑(re x) + ↑(im x) * i) * (↑(re y) + ↑(im y) * i)</i>
    obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.2864189145._hygCtx._hyg.176 : x = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="x : C">x</span>
    <i>-- y : C</i>
    <i>-- a b : ℝ</i>
    <i>-- ⊢ ↑(re ((↑a + ↑b * i) * y)) + ↑(im ((↑a + ↑b * i) * y)) * i =</i>
    <i>--     (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) * (↑(re y) + ↑(im y) * i)</i>
    obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.2864189145._hygCtx._hyg.182 : y = ↑c + ↑d * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="y : C">y</span>
    <i>-- a b c d : ℝ</i>
    <i>-- ⊢ ↑(re ((↑a + ↑b * i) * (↑c + ↑d * i))) + ↑(im ((↑a + ↑b * i) * (↑c + ↑d * i))) * i =</i>
    <i>--     (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *</i>
    <i>--       (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    rw [<a href="#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>]
    <i>-- after rewriting with `mul_repr`:</i>
    <i>--   ⊢ ↑(re (↑(a * c - b * d) + ↑(a * d + b * c) * i)) +</i>
    <i>--         ↑(im (↑(a * c - b * d) + ↑(a * d + b * c) * i)) * i =</i>
    <i>--       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(im (↑(a * c - b * d) + ↑(a * d + b * c) * i)) * i =</i>
    <i>--       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =</i>
    <i>--       (↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i) *</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =</i>
    <i>--       (↑a + ↑(im (↑a + ↑b * i)) * i) * (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i =</i>
    <i>--       (↑a + ↑b * i) * (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = (↑a + ↑b * i) * (↑c + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = (↑a + ↑b * i) * (↑c + ↑d * i)</i>
    <i>-- after rewriting with `mul_repr`:</i>
    <i>--   ⊢ ↑(a * c - b * d) + ↑(a * d + b * c) * i = ↑(a * c - b * d) + ↑(a * d + b * c) * i</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  map_add' <span title="x : C">x</span> <span title="y : C">y</span> := <b>by</b>
    <i>-- C : Type u_1</i>
    <i>-- D : Type u_2</i>
    <i>-- x y : C</i>
    <i>-- ⊢ ↑(re (x + y)) + ↑(im (x + y)) * i = ↑(re x) + ↑(im x) * i + (↑(re y) + ↑(im y) * i)</i>
    obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.2864189145._hygCtx._hyg.223 : x = ↑a + ↑b * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="x : C">x</span>
    <i>-- y : C</i>
    <i>-- a b : ℝ</i>
    <i>-- ⊢ ↑(re (↑a + ↑b * i + y)) + ↑(im (↑a + ↑b * i + y)) * i =</i>
    <i>--     ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i + (↑(re y) + ↑(im y) * i)</i>
    obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.2864189145._hygCtx._hyg.229 : y = ↑c + ↑d * i">rfl</span>⟩ := <a href="#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="y : C">y</span>
    <i>-- a b c d : ℝ</i>
    <i>-- ⊢ ↑(re (↑a + ↑b * i + (↑c + ↑d * i))) + ↑(im (↑a + ↑b * i + (↑c + ↑d * i))) * i =</i>
    <i>--     ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +</i>
    <i>--       (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    rw [<a href="#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>]
    <i>-- after rewriting with `add_repr`:</i>
    <i>--   ⊢ ↑(re (↑(a + c) + ↑(b + d) * i)) + ↑(im (↑(a + c) + ↑(b + d) * i)) * i =</i>
    <i>--       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(im (↑(a + c) + ↑(b + d) * i)) * i =</i>
    <i>--       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i =</i>
    <i>--       ↑(re (↑a + ↑b * i)) + ↑(im (↑a + ↑b * i)) * i +</i>
    <i>--         (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i =</i>
    <i>--       ↑a + ↑(im (↑a + ↑b * i)) * i + (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑(re (↑c + ↑d * i)) + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑c + ↑(im (↑c + ↑d * i)) * i)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i = ↑a + ↑b * i + (↑c + ↑d * i)</i>
    <i>-- after rewriting with `add_repr`:</i>
    <i>--   ⊢ ↑(a + c) + ↑(b + d) * i = ↑(a + c) + ↑(b + d) * i</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  commutes' <span title="r : ℝ">r</span> := <b>by</b>
    <i>-- C : Type u_1</i>
    <i>-- D : Type u_2</i>
    <i>-- r : ℝ</i>
    <i>-- ⊢ ↑(re ((algebraMap ℝ C) r)) + ↑(im ((algebraMap ℝ C) r)) * i = (algebraMap ℝ D) r</i>
    <b>have</b> <span title="h : ↑r = ↑r + ↑0 * i">h</span> : ((<span title="r : ℝ">r</span> : ℝ) : <span title="C : Type u_1">C</span>) = (<span title="r : ℝ">r</span> : <span title="C : Type u_1">C</span>) + ((0 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
    <i>-- h : ↑r = ↑r + ↑0 * i</i>
    <i>-- ⊢ ↑(re ((algebraMap ℝ C) r)) + ↑(im ((algebraMap ℝ C) r)) * i = (algebraMap ℝ D) r</i>
    change ((<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> ((<span title="r : ℝ">r</span> : ℝ) : <span title="C : Type u_1">C</span>) : ℝ) : <span title="D : Type u_2">D</span>) + ((<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> ((<span title="r : ℝ">r</span> : ℝ) : <span title="C : Type u_1">C</span>) : ℝ) : <span title="D : Type u_2">D</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> = ((<span title="r : ℝ">r</span> : ℝ) : <span title="D : Type u_2">D</span>)
    <i>-- ⊢ ↑(re ↑r) + ↑(im ↑r) * i = ↑r</i>
    rw [<span title="h : ↑r = ↑r + ↑0 * i">h</span>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
    <i>-- after rewriting with `h`:</i>
    <i>--   ⊢ ↑(re (↑r + ↑0 * i)) + ↑(im (↑r + ↑0 * i)) * i = ↑r</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ ↑r + ↑(im (↑r + ↑0 * i)) * i = ↑r</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ ↑r + ↑0 * i = ↑r</i>
    push_cast
    <i>-- ⊢ ↑r + 0 * i = ↑r</i>
    ring
    <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-iso" title="LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i">iso_apply</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : (<a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) = (<a href="#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) + (<a href="#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> : <span title="D : Type u_2">D</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

<sub>`iso` **Built from:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_add_im`](#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`exists_repr`](#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`add_repr`](#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i"), [`mul_repr`](#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i")<br>**Results about it:** [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i"), [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

<sub>`iso_apply` **About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D")<br>**Used by:** [`algHom_cases`](#decl-alghom-cases "LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)"), [`iso_ne_conj_iso`](#decl-iso-ne-conj-iso "LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)")</sub>

<a id="decl-alghom-cases"></a>

**The two isomorphisms.** Every homomorphism of models is `iso`, or `iso` followed by
conjugation: $`\varphi(i)`$ is a square root of $`-1`$, so it is $`i`$ or $`-i`$ (step 1), and
that decides everything (step 2).

<pre>
<b>theorem</b> <a href="#decl-alghom-cases" title="LangComplex.algHom_cases {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (φ : C →ₐ[ℝ] D) : (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)">algHom_cases</a> (<span title="φ : C →ₐ[ℝ] D">φ</span> : <span title="C : Type u_1">C</span> →ₐ[ℝ] <span title="D : Type u_2">D</span>) :
    (∀ <span title="z : C">z</span>, <span title="φ : C →ₐ[ℝ] D">φ</span> <span title="z : C">z</span> = <a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> <span title="z : C">z</span>) ∨ (∀ <span title="z : C">z</span>, <span title="φ : C →ₐ[ℝ] D">φ</span> <span title="z : C">z</span> = <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> <span title="z : C">z</span>)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- D : Type u_2</i>
  <i>-- φ : C →ₐ[ℝ] D</i>
  <i>-- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)</i>
  <b>have</b> <span title="hsq : φ i * φ i = -1">hsq</span> : <span title="φ : C →ₐ[ℝ] D">φ</span> <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> * <span title="φ : C →ₐ[ℝ] D">φ</span> <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> = -1 := <b>by</b> rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L326" title="map_mul {M : Type u_4} {N : Type u_5} {F : Type u_9} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F) (x y : M) : f (x * y) = f x * f y">map_mul</a>, <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L446" title="map_neg {G : Type u_7} {H : Type u_8} {F : Type u_9} [FunLike F G H] [AddGroup G] [SubtractionMonoid H] [AddMonoidHomClass F G H] (f : F) (a : G) : f (-a) = -f a">map_neg</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L234" title="map_one {M : Type u_4} {N : Type u_5} {F : Type u_9} [One M] [One N] [FunLike F M N] [OneHomClass F M N] (f : F) : f 1 = 1">map_one</a>]
  <i>-- hsq : φ i * φ i = -1</i>
  <i>-- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)</i>
  rcases <a href="#decl-sqrt-neg-one" title="LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i">sqrt_neg_one</a> <span title="hsq : φ i * φ i = -1">hsq</span> <b>with</b> <span title="h : φ i = i">h</span> | <span title="h : φ i = -i">h</span>
  <i>-- case inl</i>
  <i>-- h : φ i = i</i>
  <i>-- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- h : φ i = -i</i>
  <i>-- ⊢ (∀ (z : C), φ z = iso z) ∨ ∀ (z : C), φ z = conj (iso z)</i>
  · left
    <i>-- case inl</i>
    <i>-- ⊢ ∀ (z : C), φ z = iso z</i>
    intro <span title="z : C">z</span>
    <i>-- case inl</i>
    <i>-- z : C</i>
    <i>-- ⊢ φ z = iso z</i>
    rw [<a href="#decl-alghom-apply" title="LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i">algHom_apply</a>, <span title="h : φ i = i">h</span>, <a href="#decl-iso" title="LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i">iso_apply</a>]
    <i>-- after rewriting with `algHom_apply`:</i>
    <i>--   case inl</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * φ i = iso z</i>
    <i>-- after rewriting with `h`:</i>
    <i>--   case inl</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * i = iso z</i>
    <i>-- after rewriting with `iso_apply`:</i>
    <i>--   case inl</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * i = ↑(re z) + ↑(im z) * i</i>
    <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
  · right
    <i>-- case inr</i>
    <i>-- ⊢ ∀ (z : C), φ z = conj (iso z)</i>
    intro <span title="z : C">z</span>
    <i>-- case inr</i>
    <i>-- z : C</i>
    <i>-- ⊢ φ z = conj (iso z)</i>
    rw [<a href="#decl-alghom-apply" title="LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i">algHom_apply</a>, <span title="h : φ i = -i">h</span>, <a href="#decl-iso" title="LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i">iso_apply</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>]
    <i>-- after rewriting with `algHom_apply`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * φ i = conj (iso z)</i>
    <i>-- after rewriting with `h`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * -i = conj (iso z)</i>
    <i>-- after rewriting with `iso_apply`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * -i = conj (↑(re z) + ↑(im z) * i)</i>
    <i>-- after rewriting with `conj_repr`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ ↑(re z) + ↑(im z) * -i = ↑(re z) - ↑(im z) * i</i>
    ring
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`sqrt_neg_one`](#decl-sqrt-neg-one "LangComplex.sqrt_neg_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (h : w * w = -1) : w = i ∨ w = -i"), [`algHom_apply`](#decl-alghom-apply "LangComplex.algHom_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] (φ : C →ₐ[ℝ] D) (z : C) : φ z = ↑(re z) + ↑(im z) * φ i"), [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i")</sub>

<a id="decl-iso-ne-conj-iso"></a>

…and they really are two: `iso` sends $`i`$ to $`i`$, the other sends it to $`-i`$, and
$`i \ne -i`$ (otherwise $`2 = -2i^2 = 0`$).

<pre>
<b>theorem</b> <a href="#decl-iso-ne-conj-iso" title="LangComplex.iso_ne_conj_iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : iso i ≠ conj (iso i)">iso_ne_conj_iso</a> : (<a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> (<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>) : <span title="D : Type u_2">D</span>) ≠ <a href="#decl-conj" title="LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">conj</a> (<a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a> (<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- D : Type u_2</i>
  <i>-- ⊢ iso i ≠ conj (iso i)</i>
  <b>have</b> <span title="hi : i = ↑0 + ↑1 * i">hi</span> : (<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="C : Type u_1">C</span>) = ((0 : ℝ) : <span title="C : Type u_1">C</span>) + ((1 : ℝ) : <span title="C : Type u_1">C</span>) * <a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- hi : i = ↑0 + ↑1 * i</i>
  <i>-- ⊢ iso i ≠ conj (iso i)</i>
  rw [<a href="#decl-iso" title="LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i">iso_apply</a>, <span title="hi : i = ↑0 + ↑1 * i">hi</span>, <a href="#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="#decl-conj-repr" title="LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i">conj_repr</a>]
  <i>-- after rewriting with `iso_apply`:</i>
  <i>--   ⊢ ↑(re i) + ↑(im i) * i ≠ conj (↑(re i) + ↑(im i) * i)</i>
  <i>-- after rewriting with `hi`:</i>
  <i>--   ⊢ ↑(re (↑0 + ↑1 * i)) + ↑(im (↑0 + ↑1 * i)) * i ≠</i>
  <i>--       conj (↑(re (↑0 + ↑1 * i)) + ↑(im (↑0 + ↑1 * i)) * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ ↑0 + ↑(im (↑0 + ↑1 * i)) * i ≠ conj (↑0 + ↑(im (↑0 + ↑1 * i)) * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ ↑0 + ↑1 * i ≠ conj (↑0 + ↑1 * i)</i>
  <i>-- after rewriting with `conj_repr`:</i>
  <i>--   ⊢ ↑0 + ↑1 * i ≠ ↑0 - ↑1 * i</i>
  intro <span title="h : ↑0 + ↑1 * i = ↑0 - ↑1 * i">h</span>
  <i>-- h : ↑0 + ↑1 * i = ↑0 - ↑1 * i</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h2 : ↑2 = ↑0">h2</span> : ((2 : ℝ) : <span title="D : Type u_2">D</span>) = ((0 : ℝ) : <span title="D : Type u_2">D</span>) := <b>by</b>
    push_cast <b>at</b> <span title="h : ↑0 + ↑1 * i = ↑0 - ↑1 * i">h</span> ⊢
    <i>-- h : 0 + 1 * i = 0 - 1 * i</i>
    <i>-- ⊢ 2 = 0</i>
    linear_combination (-(<a href="#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> : <span title="D : Type u_2">D</span>)) * <span title="h : 0 + 1 * i = 0 - 1 * i">h</span> + 2 * <a href="#decl-langcomplex" title="LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : i * i = -1">i_mul_i</a> (C := <span title="D : Type u_2">D</span>)
  <i>-- h2 : ↑2 = ↑0</i>
  <i>-- ⊢ False</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/NeZero.lean#L37" title="two_ne_zero {α : Type u_2} [Zero α] [OfNat α 2] [NeZero 2] : 2 ≠ 0">two_ne_zero</a> (<a href="#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp <span title="h2 : ↑2 = ↑0">h2</span>)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`conj`](#decl-conj "LangComplex.conj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`iso`](#decl-iso "LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D") · **Uses:** [`i_mul_i`](#decl-langcomplex "LangComplex.i_mul_i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : LangComplex.i * LangComplex.i = -1"), [`ofReal_ofNat`](#decl-ofreal-ofnat "LangComplex.ofReal_ofNat {C : Type u_1} [CommRing C] [Algebra ℝ C] (n : ℕ) [n.AtLeastTwo] : ↑(OfNat.ofNat n) = OfNat.ofNat n"), [`re_repr`](#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`ofReal_inj`](#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`conj_repr`](#decl-conj-repr "LangComplex.conj_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : conj (↑a + ↑b * i) = ↑a - ↑b * i"), [`iso_apply`](#decl-iso "LangComplex.iso_apply {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] (z : C) : iso z = ↑(re z) + ↑(im z) * i")</sub>

In particular, every model of Lang's axioms is a copy of Mathlib's `ℂ`:

<pre>
<b>noncomputable</b> <b>example</b> : <span title="C : Type u_1">C</span> ≃ₐ[ℝ] ℂ := <a href="#decl-iso" title="LangComplex.iso {C : Type u_1} {D : Type u_2} [CommRing C] [Algebra ℝ C] [LangComplex C] [CommRing D] [Algebra ℝ D] [LangComplex D] : C ≃ₐ[ℝ] D">iso</a>
</pre>

**Mathlib's view.** Mathlib packages steps 2 and 3 as `Complex.lift`: in *any*
ℝ-algebra $`A`$ (commutative or not, even infinite-dimensional), each element $`j`$ with
$`j^2 = -1`$ gives exactly one homomorphism $`\mathbb C \to A`$ sending $`I \mapsto j`$. And it
names conjugation `Complex.conjAe`, an element of `Gal(ℂ/ℝ)`.

<pre>
<b>example</b> {<span title="A : Type u_3">A</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L146" title="Ring (R : Type u) : Type u">Ring</a> <span title="A : Type u_3">A</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="A : Type u_3">A</span>] :
    {<span title="j : A">j</span> : <span title="A : Type u_3">A</span> // <span title="j : A">j</span> * <span title="j : A">j</span> = -1} ≃ (ℂ →ₐ[ℝ] <span title="A : Type u_3">A</span>) :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Complex/Module.lean#L334" title="Complex.lift {A : Type u_1} [Ring A] [Algebra ℝ A] : { I' // I' * I' = -1 } ≃ (ℂ →ₐ[ℝ] A)">Complex.lift</a>

<b>example</b> : Gal(ℂ/ℝ) := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Complex/Module.lean#L250" title="Complex.conjAe : Gal(ℂ/ℝ)">Complex.conjAe</a>

<b>end</b> LangComplex

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S01_Definition.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
