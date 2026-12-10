<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S05_ComplexDifferentiability.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Chapter I, §5. Complex Differentiability

*Lang, Complex Analysis, pp. 27–31.*

Lang defines the derivative of a complex function exactly as in calculus, as the limit
of the Newton quotient $`\bigl(f(z+h) - f(z)\bigr)/h`$, and says that "the usual proofs of
a first course in calculus [...] are valid for complex differentiability". We follow him
and run through them again: sum, product, quotient and chain rules.

**What this section needs.** Only the algebra of $`\mathbb C`$ (§1) and the definition of a
limit (§4). No calculus, and not even the completeness of $`\mathbb R`$: every limit here
is computed from limits we already know, never shown to exist from nothing.

**The rules for limits.** In §4 Lang says "we have the rules for limits of sums,
products, quotients as in calculus". This section is where they are needed, so they are
proved here first (sums, products, $`1/w`$ near $`w_0 \neq 0`$, and substituting one limit
into a continuous function). They are the real work; the differentiation rules then
follow quickly.

**Conventions.** Lang takes $`f`$ on an open set $`U`$, and $`h`$ small enough that
$`z + h \in U`$. A Lean function `f : C → C` is defined everywhere, and the limit as
$`h \to 0`$ only looks at small $`h`$, so we let $`h`$ range over all $`h \neq 0`$: since $`U`$ is
open, a disc around $`z`$ lies inside $`U`$, and what $`f`$ does outside $`U`$ cannot matter.
We write $`1/w`$ as `inv w` (§1), because Lang's axioms give $`\mathbb C`$ an inverse but we
never declared it a field. And we use a relation, "$`f`$ has derivative $`a`$ at $`z`$", rather
than a function $`f'`$; the derivative is unique (`HasDeriv.unique`), so this is the same
thing.

| Lang | here |
|---|---|
| $`f'(z) = a`$ | `HasDeriv f z a` |
| $`f`$ differentiable at $`z`$ | `∃ a, HasDeriv f z a` |
| $`f`$ holomorphic on $`U`$ | `Holomorphic f U` |
| $`1/w`$ | `inv w` |
| holomorphic isomorphism $`f : U \to V`$ with inverse $`g`$ | `IsHolomorphicIso f g U V` |

<a id="contents"></a>

## Contents

- [The absolute value of $`1/w`$](#the-absolute-value-of)
  - [`cabs_one`](#decl-cabs-one)
  - [`cabs_inv`](#decl-cabs-inv): $`\lvert 1/w\rvert = 1/\lvert w\rvert`$, because $`\lvert 1/w\rvert\,\lvert w\rvert = \lvert (1/w) w\rvert = 1`$.
  - [`mul_ne_zero'`](#decl-mul-ne-zero): $`\mathbb C`$ has no zero divisors: if $`v, w \neq 0`$ then $`\lvert vw\rvert = \lvert v\rvert\lvert w\rvert \neq 0`$.
  - [`inv_sub_inv`](#decl-inv-sub-inv): $`1/v - 1/w = (w - v)/(vw)`$.
- [The rules for limits (§4, p. 20)](#the-rules-for-limits-4-p-20)
  - [`HasLimit.const`](#decl-haslimit-const): A constant has itself as its limit.
  - [`HasLimit.id`](#decl-haslimit-id): $`\lim_{z\to\alpha} z = \alpha`$: take $`\delta = \varepsilon`$.
  - [`HasLimit.mono`](#decl-haslimit-mono): A limit over $`S`$ is also a limit over any smaller set $`T \subseteq S`$.
  - [`HasLimit.congr`](#decl-haslimit-congr): **Only values near $`\alpha`$ matter.** If $`f = g`$ on $`S`$ near $`\alpha`$ (within some $`r > 0`$), they have the same limits.
  - [`HasLimit.add`](#decl-haslimit-add): **Limit of a sum** $`= `$ sum of the limits: the same $`\varepsilon/2`$ argument as for sequences (`SeqLim.add`).
  - [`HasLimit.mul`](#decl-haslimit-mul): **Limit of a product** $`= `$ product of the limits.
  - [`continuousAt_inv`](#decl-continuousat-inv): **$`1/w`$ is continuous** at every $`w_0 \neq 0`$.
  - [`HasLimit.comp_continuousAt`](#decl-haslimit-comp-continuousat): **Substituting a limit into a continuous function.** If $`f(z) \to v`$ as $`z \to \alpha`$ and $`g`$ is continuous at $`v`$, then $`g(f(z)) \to g(v)`$.
  - [`HasLimit.recip`](#decl-haslimit-recip): **Limit of a quotient.** If $`g(z) \to w \neq 0`$ then $`1/g(z) \to 1/w`$.
  - [`HasLimit.unique`](#decl-haslimit-unique): A limit is unique, provided $`\alpha`$ is adherent to $`S`$ (otherwise there is nothing to approach $`\alpha`$ through): the argument of `SeqLim.unique`.
- [The derivative (p. 27)](#the-derivative-p-27)
  - [`newtonQuot`](#decl-newtonquot): The **Newton quotient** $`\bigl(f(z+h) - f(z)\bigr)/h`$.
  - [`HasDeriv`](#decl-hasderiv): $`f'(z) = a`$: the Newton quotient tends to $`a`$ as $`h \to 0`$, $`h \neq 0`$.
  - [`isAdherent_ne_zero`](#decl-isadherent-ne-zero): $`0`$ is adherent to the nonzero numbers: $`h = r/2`$ is a nonzero point in $`D(0, r)`$.
  - [`HasDeriv.unique`](#decl-hasderiv-unique): The derivative is unique, so Lang can write $`f'(z)`$ for it.
  - [`newtonQuot_mul`](#decl-newtonquot-mul): Undoing the division: $`f(z+h) = f(z) + \text{(Newton quotient)}\cdot h`$ for $`h \neq 0`$.
  - [`HasDeriv.tendsto`](#decl-hasderiv-tendsto): **Differentiable implies continuous** (p.
  - [`HasDeriv.continuousAt`](#decl-hasderiv-continuousat): The same, in the form of §4: $`f`$ is continuous at $`z`$.
- [Sums, products and quotients (pp. 27–28)](#sums-products-and-quotients-pp-27-28)
  - [`HasDeriv.add`](#decl-hasderiv-add): **Sum.** $`(f+g)'(z) = f'(z) + g'(z)`$: "immediate from the theorem that the limit of a sum is the sum of the limits", since the Newton quotient of $`f + g`$ is the sum of theirs.
  - [`HasDeriv.mul`](#decl-hasderiv-mul): **Product.** $`(fg)'(z) = f'(z)g(z) + f(z)g'(z)`$.
  - [`HasDeriv.recip`](#decl-hasderiv-recip): **The quotient $`1/g`$.** If $`g(z) \neq 0`$ then $`(1/g)'(z) = -g'(z)/g(z)^2`$.
  - [`HasDeriv.div`](#decl-hasderiv-div): **Quotient.** If $`g(z) \neq 0`$ then $`(f/g)'(z) = \bigl(g(z)f'(z) - f(z)g'(z)\bigr)/g(z)^2`$: write $`f/g = f \cdot (1/g)`$ and use the rules for a product and for $`1/g`$.
- [Examples (pp. 28–29)](#examples-pp-28-29)
  - [`hasDeriv_const`](#decl-hasderiv-const): $`\dfrac{d}{dz}c = 0`$.
  - [`hasDeriv_id`](#decl-hasderiv-id): $`\dfrac{d}{dz}z = 1`$: the Newton quotient is $`h/h = 1`$.
  - [`hasDeriv_pow`](#decl-hasderiv-pow): $`\dfrac{d}{dz}z^n = nz^{n-1}`$, "from the formula for a product and induction".
  - [`hasDeriv_inv_pow`](#decl-hasderiv-inv-pow): "The rule for a quotient also shows that this formula remains valid when $`n`$ is a negative integer": $`\dfrac{d}{dz}z^{-n} = -nz^{-n-1}`$ for $`z \neq 0`$.
  - [`hasDeriv_polynomial`](#decl-hasderiv-polynomial): Every polynomial is differentiable, with derivative its formal derivative $`P'`$.
  - [`differentiable_rational`](#decl-differentiable-rational): **Rational functions.** $`P/Q`$ is differentiable at every $`z`$ with $`Q(z) \neq 0`$.
- [The chain rule (pp. 29–30)](#the-chain-rule-pp-29-30)
  - [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi): **Differentiability without denominators.** $`f'(z) = a`$ if and only if there is a function $`\varphi`$ with $`\varphi(0) = 0`$,
  - [`HasDeriv.comp`](#decl-hasderiv-comp): **Chain rule.** If $`f'(z)`$ exists and $`g'(w)`$ exists at $`w = f(z)`$, then $`(g \circ f)'(z) = g'(f(z))\,f'(z)`$.
- [Holomorphic functions (pp. 30–31)](#holomorphic-functions-pp-30-31)
  - [`Holomorphic`](#decl-holomorphic): $`f`$ is **holomorphic** on $`U`$ if it is differentiable at every point of $`U`$.
  - [`IsHolomorphicIso`](#decl-isholomorphiciso): A **holomorphic isomorphism** $`f : U \to V`$ between open sets: $`f`$ is holomorphic and has a holomorphic inverse $`g : V \to U`$, that is, $`g \circ f = \mathrm{id}_U`$ and $`f \circ g = \mathrm{id}_V`$.
  - [`IsHolomorphicAut`](#decl-isholomorphicaut): A **holomorphic automorphism** of $`U`$ is a holomorphic isomorphism of $`U`$ with itself.
  - [`isOpenSet_ne_zero`](#decl-isopenset-ne-zero): The nonzero numbers form an open set: the disc of radius $`\lvert\alpha\rvert`$ around $`\alpha \neq 0`$ does not contain $`0`$.
  - [`inv_inv'`](#decl-inv-inv): $`1/(1/z) = z`$.
- [Mathlib's view](#mathlib-s-view)
  - [`inv_eq_inv`](#decl-inv-eq-inv)

<pre>
<b>module</b>

<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Ch01.S04_LimitsAndCompactSets
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>open</b> <b>scoped</b> algebraMap

<b>namespace</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>namespace</b> LangComplex

<b>variable</b> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="S01_Definition.md#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>]
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="the-absolute-value-of"></a>

## The absolute value of $`1/w`$

Two facts from §1 that Lang uses without comment.

<a id="decl-cabs-one"></a>

<pre>
<b>theorem</b> <a href="#decl-cabs-one" title="LangComplex.cabs_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 1 = 1">cabs_one</a> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (1 : <span title="C : Type u_1">C</span>) = 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ cabs 1 = 1</i>
  <b>have</b> <span title="h : cabs ↑1 = |1|">h</span> := <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a> (C := <span title="C : Type u_1">C</span>) 1
  <i>-- h : cabs ↑1 = |1|</i>
  <i>-- ⊢ cabs 1 = 1</i>
  rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L126" title="algebraMap.coe_one {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑1 = 1">algebraMap.coe_one</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Abs.lean#L47" title="abs_one {α : Type u_1} [Ring α] [LinearOrder α] [IsOrderedRing α] : |1| = 1">abs_one</a>] <b>at</b> <span title="h : cabs ↑1 = |1|">h</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`cabs_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|")<br>**Used by:** [`cabs_inv`](#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹")</sub>

<a id="decl-cabs-inv"></a>

$`\lvert 1/w\rvert = 1/\lvert w\rvert`$, because
$`\lvert 1/w\rvert\,\lvert w\rvert = \lvert (1/w) w\rvert = 1`$.

<pre>
<b>theorem</b> <a href="#decl-cabs-inv" title="LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹">cabs_inv</a> {<span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) = (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>)⁻¹ := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- w : C</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ cabs (inv w) = (cabs w)⁻¹</i>
  <b>have</b> <span title="h : cabs (inv w) * cabs w = 1">h</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> = 1 := <b>by</b> rw [← <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <a href="S01_Definition.md#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> <span title="hw : w ≠ 0">hw</span>, <a href="#decl-cabs-one" title="LangComplex.cabs_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 1 = 1">cabs_one</a>]
  <i>-- h : cabs (inv w) * cabs w = 1</i>
  <i>-- ⊢ cabs (inv w) = (cabs w)⁻¹</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L339" title="eq_inv_of_mul_eq_one_left {G : Type u_1} [DivisionMonoid G] {a b : G} (h : a * b = 1) : a = b⁻¹">eq_inv_of_mul_eq_one_left</a> <span title="h : cabs (inv w) * cabs w = 1">h</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`inv_mul`](S01_Definition.md#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_one`](#decl-cabs-one "LangComplex.cabs_one {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 1 = 1")<br>**Used by:** [`continuousAt_inv`](#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<a id="decl-mul-ne-zero"></a>

$`\mathbb C`$ has no zero divisors: if $`v, w \neq 0`$ then
$`\lvert vw\rvert = \lvert v\rvert\lvert w\rvert \neq 0`$.

<pre>
<b>theorem</b> <a href="#decl-mul-ne-zero" title="LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0">mul_ne_zero'</a> {<span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hv : v ≠ 0">hv</span> : <span title="v : C">v</span> ≠ 0) (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) : <span title="v : C">v</span> * <span title="w : C">w</span> ≠ 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- v w : C</i>
  <i>-- hv : v ≠ 0</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ v * w ≠ 0</i>
  intro <span title="h : v * w = 0">h</span>
  <i>-- h : v * w = 0</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h' : cabs v * cabs w = 0">h'</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> = 0 := <b>by</b> rw [← <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <span title="h : v * w = 0">h</span>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
  <i>-- h' : cabs v * cabs w = 0</i>
  <i>-- ⊢ False</i>
  rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="h' : cabs v * cabs w = 0">h'</span> <b>with</b> <span title="h0 : cabs v = 0">h0</span> | <span title="h0 : cabs w = 0">h0</span>
  <i>-- case inl</i>
  <i>-- h0 : cabs v = 0</i>
  <i>-- ⊢ False</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- h0 : cabs w = 0</i>
  <i>-- ⊢ False</i>
  · exact <span title="hv : v ≠ 0">hv</span> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h0 : cabs v = 0">h0</span>)
    <i>-- ✓ goal closed</i>
  · exact <span title="hw : w ≠ 0">hw</span> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h0 : cabs w = 0">h0</span>)
    <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> {<span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="n : ℕ">n</span> : ℕ) (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) : <span title="w : C">w</span> ^ <span title="n : ℕ">n</span> ≠ 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- w : C</i>
  <i>-- n : ℕ</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ w ^ n ≠ 0</i>
  induction <span title="n : ℕ">n</span> <b>with</b>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt;
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407" title="pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1">pow_zero</a>]
    <i>-- case zero</i>
    <i>-- ⊢ 1 ≠ 0</i>
    exact <a href="S01_Definition.md#decl-zero-ne-one" title="LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1">zero_ne_one'</a>.symm
    <i>-- ✓ goal closed</i>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="n : ℕ">n</span> <span title="ih : w ^ n ≠ 0">ih</span> =&gt;
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L411" title="pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a">pow_succ</a>]
    <i>-- case succ</i>
    <i>-- ⊢ w ^ n * w ≠ 0</i>
    exact <a href="#decl-mul-ne-zero" title="LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0">mul_ne_zero'</a> <span title="ih : w ^ n ≠ 0">ih</span> <span title="hw : w ≠ 0">hw</span>
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-mul-ne-zero" title="LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0">inv_ne_zero</a> {<span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) : <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span> ≠ 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- w : C</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ inv w ≠ 0</i>
  intro <span title="h : inv w = 0">h</span>
  <i>-- h : inv w = 0</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : inv w * w = 1"></span>:= <a href="S01_Definition.md#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> <span title="hw : w ≠ 0">hw</span>
  <i>-- this : inv w * w = 1</i>
  <i>-- ⊢ False</i>
  rw [<span title="h : inv w = 0">h</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L40" title="MulZeroClass.zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0">zero_mul</a>] <b>at</b> <span title="this : inv w * w = 1">this</span>
  <i>-- after rewriting with `h`:</i>
  <i>--   this : 0 * w = 1</i>
  <i>--   ⊢ False</i>
  <i>-- after rewriting with `zero_mul`:</i>
  <i>--   this : 0 = 1</i>
  <i>--   ⊢ False</i>
  exact <a href="S01_Definition.md#decl-zero-ne-one" title="LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1">zero_ne_one'</a> <span title="this : 0 = 1">this</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>`mul_ne_zero'` **Uses:** [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0")<br>**Used by:** [`pow_ne_zero'`](#decl-mul-ne-zero "LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))")</sub>

<sub>`pow_ne_zero'` **Uses:** [`zero_ne_one'`](S01_Definition.md#decl-zero-ne-one "LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1"), [`mul_ne_zero'`](#decl-mul-ne-zero "LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0")<br>**Used by:** [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`div`](#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_inv_pow`](#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))")</sub>

<sub>`inv_ne_zero` **About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`zero_ne_one'`](S01_Definition.md#decl-zero-ne-one "LangComplex.zero_ne_one' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : 0 ≠ 1"), [`inv_mul`](S01_Definition.md#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1")<br>**Used by:** [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

<a id="decl-inv-sub-inv"></a>

$`1/v - 1/w = (w - v)/(vw)`$.

<pre>
<b>theorem</b> <a href="#decl-inv-sub-inv" title="LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)">inv_sub_inv</a> {<span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hv : v ≠ 0">hv</span> : <span title="v : C">v</span> ≠ 0) (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) :
    <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span> - <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span> = (<span title="w : C">w</span> - <span title="v : C">v</span>) * (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- v w : C</i>
  <i>-- hv : v ≠ 0</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ inv v - inv w = (w - v) * (inv v * inv w)</i>
  <b>calc</b> <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span> - <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span> = <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span> * (<span title="w : C">w</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) - (<span title="v : C">v</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span> := <b>by</b>
        rw [<a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hw : w ≠ 0">hw</span>, <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hv : v ≠ 0">hv</span>]; ring
        <i>-- after rewriting with `mul_inv hw`:</i>
        <i>--   ⊢ inv v - inv w = inv v * 1 - v * inv v * inv w</i>
        <i>-- after rewriting with `mul_inv hv`:</i>
        <i>--   ⊢ inv v - inv w = inv v * 1 - 1 * inv w</i>
    _ = (<span title="w : C">w</span> - <span title="v : C">v</span>) * (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="v : C">v</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) := <b>by</b> ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1")<br>**Used by:** [`continuousAt_inv`](#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-rules-for-limits-4-p-20"></a>

## The rules for limits (§4, p. 20)

Throughout, $`S`$ is a set and $`\alpha`$ a point, and $`\lim`$ means $`\lim_{z\to\alpha,\,z\in S}`$,
as in §4 (`HasLimit f S α w`).

<a id="decl-haslimit-const"></a>

A constant has itself as its limit.

<pre>
<b>theorem</b> <a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> <span title="c : C">c</span> : <span title="C : Type u_1">C</span>) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> _ =&gt; <span title="c : C">c</span>) <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="c : C">c</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- S : Set C</i>
  <i>-- α c : C</i>
  <i>-- ⊢ HasLimit (fun x =&gt; c) S α c</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun x =&gt; c) z - c) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>1, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a>, <b>fun</b> <span title="z : C">z</span> _ _ =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- x✝¹ : z ∈ S</i>
  <i>-- x✝ : cabs (z - α) &lt; 1</i>
  <i>-- ⊢ cabs ((fun x =&gt; c) z - c) &lt; ε</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
  <i>-- after rewriting with `sub_self`:</i>
  <i>--   ⊢ cabs 0 &lt; ε</i>
  <i>-- after rewriting with `cabs_zero`:</i>
  <i>--   ⊢ 0 &lt; ε</i>
  exact <span title="hε : ε &gt; 0">hε</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop") · **Uses:** [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0")</sub>

<details><summary><sub><b>Used by</b> (7)</sub></summary>

<sub>[`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

</details>

<a id="decl-haslimit-id"></a>

$`\lim_{z\to\alpha} z = \alpha`$: take $`\delta = \varepsilon`$.

<pre>
<b>theorem</b> <a href="#decl-haslimit-id" title="LangComplex.HasLimit.id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : HasLimit (fun z =&gt; z) S α α">HasLimit.id</a> (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="α : C">α</span> : <span title="C : Type u_1">C</span>) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="z : C">z</span> =&gt; <span title="z : C">z</span>) <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="α : C">α</span> :=
  <b>fun</b> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="ε : ℝ">ε</span>, <span title="hε : ε &gt; 0">hε</span>, <b>fun</b> _ _ <span title="hz : cabs (x✝¹ - α) &lt; ε">hz</span> =&gt; <span title="hz : cabs (x✝¹ - α) &lt; ε">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop")<br>**Used by:** [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)")</sub>

<a id="decl-haslimit-mono"></a>

A limit over $`S`$ is also a limit over any smaller set $`T \subseteq S`$.

<pre>
<b>theorem</b> <a href="#decl-haslimit-mono" title="LangComplex.HasLimit.mono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S T : Set C} {α w : C} (h : HasLimit f S α w) (hTS : T ⊆ S) : HasLimit f T α w">HasLimit.mono</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> <span title="T : Set C">T</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="h : HasLimit f S α w">h</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>)
    (<span title="hTS : T ⊆ S">hTS</span> : <span title="T : Set C">T</span> ⊆ <span title="S : Set C">S</span>) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="T : Set C">T</span> <span title="α : C">α</span> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- S T : Set C</i>
  <i>-- α w : C</i>
  <i>-- h : HasLimit f S α w</i>
  <i>-- hTS : T ⊆ S</i>
  <i>-- ⊢ HasLimit f T α w</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ T, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε">hf</span>⟩ := <span title="h : HasLimit f S α w">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ T, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ T">hz</span> <span title="hzα : cabs (z - α) &lt; δ">hzα</span> =&gt; <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε">hf</span> <span title="z : C">z</span> (<span title="hTS : T ⊆ S">hTS</span> <span title="hz : z ∈ T">hz</span>) <span title="hzα : cabs (z - α) &lt; δ">hzα</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop")<br>**Used by:** [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0")</sub>

<a id="decl-haslimit-congr"></a>

**Only values near $`\alpha`$ matter.** If $`f = g`$ on $`S`$ near $`\alpha`$ (within some
$`r > 0`$), they have the same limits.

<pre>
<b>theorem</b> <a href="#decl-haslimit-congr" title="LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 &lt; r) (hfg : ∀ z ∈ S, cabs (z - α) &lt; r → f z = g z) : HasLimit g S α w">HasLimit.congr</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="h : HasLimit f S α w">h</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>)
    {<span title="r : ℝ">r</span> : ℝ} (<span title="hr : 0 &lt; r">hr</span> : 0 &lt; <span title="r : ℝ">r</span>) (<span title="hfg : ∀ z ∈ S, cabs (z - α) &lt; r → f z = g z">hfg</span> : ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="z : C">z</span> - <span title="α : C">α</span>) &lt; <span title="r : ℝ">r</span> → <span title="f : C → C">f</span> <span title="z : C">z</span> = <span title="g : C → C">g</span> <span title="z : C">z</span>) :
    <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="g : C → C">g</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- S : Set C</i>
  <i>-- α w : C</i>
  <i>-- h : HasLimit f S α w</i>
  <i>-- r : ℝ</i>
  <i>-- hr : 0 &lt; r</i>
  <i>-- hfg : ∀ z ∈ S, cabs (z - α) &lt; r → f z = g z</i>
  <i>-- ⊢ HasLimit g S α w</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (g z - w) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε">hf</span>⟩ := <span title="h : HasLimit f S α w">h</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (g z - w) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="r : ℝ">r</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hr : 0 &lt; r">hr</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> <span title="hzα : cabs (z - α) &lt; min δ r">hzα</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- hz : z ∈ S</i>
  <i>-- hzα : cabs (z - α) &lt; min δ r</i>
  <i>-- ⊢ cabs (g z - w) &lt; ε</i>
  rw [← <span title="hfg : ∀ z ∈ S, cabs (z - α) &lt; r → f z = g z">hfg</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ r">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _))]
  <i>-- ⊢ cabs (f z - w) &lt; ε</i>
  exact <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - w) &lt; ε">hf</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ r">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop")</sub>

<details><summary><sub><b>Used by</b> (7)</sub></summary>

<sub>[`add`](#decl-hasderiv-add "LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w + g w) z (a + b)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

</details>

<a id="decl-haslimit-add"></a>

**Limit of a sum** $`= `$ sum of the limits: the same $`\varepsilon/2`$ argument as for
sequences (`SeqLim.add`).

<pre>
<b>theorem</b> <a href="#decl-haslimit-add" title="LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z =&gt; f z + g z) S α (v + w)">HasLimit.add</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasLimit f S α v">hf</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="v : C">v</span>)
    (<span title="hg : HasLimit g S α w">hg</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="g : C → C">g</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="z : C">z</span> =&gt; <span title="f : C → C">f</span> <span title="z : C">z</span> + <span title="g : C → C">g</span> <span title="z : C">z</span>) <span title="S : Set C">S</span> <span title="α : C">α</span> (<span title="v : C">v</span> + <span title="w : C">w</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- S : Set C</i>
  <i>-- α v w : C</i>
  <i>-- hf : HasLimit f S α v</i>
  <i>-- hg : HasLimit g S α w</i>
  <i>-- ⊢ HasLimit (fun z =&gt; f z + g z) S α (v + w)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; ε / 2">hf</span>⟩ := <span title="hf : HasLimit f S α v">hf</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- hf✝ : HasLimit f S α v</i>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; ε / 2</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  obtain ⟨<span title="δ' : ℝ">δ'</span>, <span title="hδ' : δ' &gt; 0">hδ'</span>, <span title="hg : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (g z - w) &lt; ε / 2">hg</span>⟩ := <span title="hg : HasLimit g S α w">hg</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- hg✝ : HasLimit g S α w</i>
  <i>-- δ' : ℝ</i>
  <i>-- hδ' : δ' &gt; 0</i>
  <i>-- hg : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (g z - w) &lt; ε / 2</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hδ' : δ' &gt; 0">hδ'</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> <span title="hzα : cabs (z - α) &lt; min δ δ'">hzα</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- hz : z ∈ S</i>
  <i>-- hzα : cabs (z - α) &lt; min δ δ'</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  <b>have</b> <span title="h1 : cabs (f z - v) &lt; ε / 2">h1</span> := <span title="hf : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; ε / 2">hf</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ δ'">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- h1 : cabs (f z - v) &lt; ε / 2</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  <b>have</b> <span title="h2 : cabs (g z - w) &lt; ε / 2">h2</span> := <span title="hg : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (g z - w) &lt; ε / 2">hg</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ δ'">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _))
  <i>-- h2 : cabs (g z - w) &lt; ε / 2</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  <b>have</b> <span title="this : cabs (f z - v + (g z - w)) ≤ cabs (f z - v) + cabs (g z - w)"></span>:= <a href="S01_Definition.md#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span>) (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>)
  <i>-- this : cabs (f z - v + (g z - w)) ≤ cabs (f z - v) + cabs (g z - w)</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  rw [<b>show</b> <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span> + (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>) = <span title="f : C → C">f</span> <span title="z : C">z</span> + <span title="g : C → C">g</span> <span title="z : C">z</span> - (<span title="v : C">v</span> + <span title="w : C">w</span>) <b>by</b> ring] <b>at</b> <span title="this : cabs (f z - v + (g z - w)) ≤ cabs (f z - v) + cabs (g z - w)">this</span>
  <i>-- this : cabs (f z + g z - (v + w)) ≤ cabs (f z - v) + cabs (g z - w)</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z + g z) z - (v + w)) &lt; ε</i>
  linarith only [<span title="this : cabs (f z + g z - (v + w)) ≤ cabs (f z - v) + cabs (g z - w)">this</span>, <span title="h1 : cabs (f z - v) &lt; ε / 2">h1</span>, <span title="h2 : cabs (g z - w) &lt; ε / 2">h2</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop") · **Uses:** [`triangle`](S01_Definition.md#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β")<br>**Used by:** [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`add`](#decl-hasderiv-add "LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w + g w) z (a + b)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

<a id="decl-haslimit-mul"></a>

**Limit of a product** $`= `$ product of the limits.

*Proof.* Write
```math
f(z)g(z) - vw = \bigl(f(z) - v\bigr)g(z) + v\bigl(g(z) - w\bigr).
```
Near $`\alpha`$, $`\lvert g(z)\rvert \le \lvert w\rvert + 1`$ (take $`\varepsilon = 1`$ in the
limit of $`g`$). So if $`\lvert f(z) - v\rvert < \varepsilon / 2(\lvert w\rvert + 1)`$ and
$`\lvert g(z) - w\rvert < \varepsilon / 2(\lvert v\rvert + 1)`$, both terms are less than
$`\varepsilon/2`$.

<pre>
<b>theorem</b> <a href="#decl-haslimit-mul" title="LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z =&gt; f z * g z) S α (v * w)">HasLimit.mul</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasLimit f S α v">hf</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="v : C">v</span>)
    (<span title="hg : HasLimit g S α w">hg</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="g : C → C">g</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="z : C">z</span> =&gt; <span title="f : C → C">f</span> <span title="z : C">z</span> * <span title="g : C → C">g</span> <span title="z : C">z</span>) <span title="S : Set C">S</span> <span title="α : C">α</span> (<span title="v : C">v</span> * <span title="w : C">w</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- S : Set C</i>
  <i>-- α v w : C</i>
  <i>-- hf : HasLimit f S α v</i>
  <i>-- hg : HasLimit g S α w</i>
  <i>-- ⊢ HasLimit (fun z =&gt; f z * g z) S α (v * w)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="hv : 0 &lt; cabs v + 1">hv</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1 := <b>by</b> linarith only [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="v : C">v</span>]
  <i>-- hv : 0 &lt; cabs v + 1</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="hw : 0 &lt; cabs w + 1">hw</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> + 1 := <b>by</b> linarith only [<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="w : C">w</span>]
  <i>-- hw : 0 &lt; cabs w + 1</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  obtain ⟨<span title="δ₁ : ℝ">δ₁</span>, <span title="hδ₁ : δ₁ &gt; 0">hδ₁</span>, <span title="hg1 : ∀ z ∈ S, cabs (z - α) &lt; δ₁ → cabs (g z - w) &lt; 1">hg1</span>⟩ := <span title="hg : HasLimit g S α w">hg</span> 1 <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a>
  <i>-- δ₁ : ℝ</i>
  <i>-- hδ₁ : δ₁ &gt; 0</i>
  <i>-- hg1 : ∀ z ∈ S, cabs (z - α) &lt; δ₁ → cabs (g z - w) &lt; 1</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  obtain ⟨<span title="δ₂ : ℝ">δ₂</span>, <span title="hδ₂ : δ₂ &gt; 0">hδ₂</span>, <span title="hf2 : ∀ z ∈ S, cabs (z - α) &lt; δ₂ → cabs (f z - v) &lt; ε / (2 * (cabs w + 1))">hf2</span>⟩ := <span title="hf : HasLimit f S α v">hf</span> (<span title="ε : ℝ">ε</span> / (2 * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> + 1))) (<b>by</b> positivity)
  <i>-- δ₂ : ℝ</i>
  <i>-- hδ₂ : δ₂ &gt; 0</i>
  <i>-- hf2 : ∀ z ∈ S, cabs (z - α) &lt; δ₂ → cabs (f z - v) &lt; ε / (2 * (cabs w + 1))</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  obtain ⟨<span title="δ₃ : ℝ">δ₃</span>, <span title="hδ₃ : δ₃ &gt; 0">hδ₃</span>, <span title="hg3 : ∀ z ∈ S, cabs (z - α) &lt; δ₃ → cabs (g z - w) &lt; ε / (2 * (cabs v + 1))">hg3</span>⟩ := <span title="hg : HasLimit g S α w">hg</span> (<span title="ε : ℝ">ε</span> / (2 * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1))) (<b>by</b> positivity)
  <i>-- δ₃ : ℝ</i>
  <i>-- hδ₃ : δ₃ &gt; 0</i>
  <i>-- hg3 : ∀ z ∈ S, cabs (z - α) &lt; δ₃ → cabs (g z - w) &lt; ε / (2 * (cabs v + 1))</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ₁ : ℝ">δ₁</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ₂ : ℝ">δ₂</span> <span title="δ₃ : ℝ">δ₃</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ₁ : δ₁ &gt; 0">hδ₁</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ₂ : δ₂ &gt; 0">hδ₂</span> <span title="hδ₃ : δ₃ &gt; 0">hδ₃</span>), <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> <span title="hzα : cabs (z - α) &lt; min δ₁ (min δ₂ δ₃)">hzα</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- z : C</i>
  <i>-- hz : z ∈ S</i>
  <i>-- hzα : cabs (z - α) &lt; min δ₁ (min δ₂ δ₃)</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="h1 : cabs (g z - w) &lt; 1">h1</span> := <span title="hg1 : ∀ z ∈ S, cabs (z - α) &lt; δ₁ → cabs (g z - w) &lt; 1">hg1</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ₁ (min δ₂ δ₃)">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- h1 : cabs (g z - w) &lt; 1</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="h2 : cabs (f z - v) &lt; ε / (2 * (cabs w + 1))">h2</span> := <span title="hf2 : ∀ z ∈ S, cabs (z - α) &lt; δ₂ → cabs (f z - v) &lt; ε / (2 * (cabs w + 1))">hf2</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ₁ (min δ₂ δ₃)">hzα</span>.trans_le ((<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _).trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _)))
  <i>-- h2 : cabs (f z - v) &lt; ε / (2 * (cabs w + 1))</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="h3 : cabs (g z - w) &lt; ε / (2 * (cabs v + 1))">h3</span> := <span title="hg3 : ∀ z ∈ S, cabs (z - α) &lt; δ₃ → cabs (g z - w) &lt; ε / (2 * (cabs v + 1))">hg3</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ₁ (min δ₂ δ₃)">hzα</span>.trans_le ((<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _).trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _)))
  <i>-- h3 : cabs (g z - w) &lt; ε / (2 * (cabs v + 1))</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <i>-- near α, |g z| ≤ |w| + 1</i>
  <b>have</b> <span title="hgz : cabs (g z) ≤ cabs w + 1">hgz</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>) ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> + 1 := <b>by</b>
    <b>have</b> <span title="this : cabs (g z) ≤ cabs (g z - w) + cabs w"></span>:= <a href="S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add" title="LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w">cabs_le_cabs_sub_add</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>) <span title="w : C">w</span>
    <i>-- this : cabs (g z) ≤ cabs (g z - w) + cabs w</i>
    <i>-- ⊢ cabs (g z) ≤ cabs w + 1</i>
    linarith only [<span title="this : cabs (g z) ≤ cabs (g z - w) + cabs w">this</span>, <span title="h1 : cabs (g z - w) &lt; 1">h1</span>]
  <i>-- hgz : cabs (g z) ≤ cabs w + 1</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="first : cabs ((f z - v) * g z) ≤ ε / 2">first</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> ((<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span>) ≤ <span title="ε : ℝ">ε</span> / 2 := <b>by</b>
    rw [<a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>]
    <i>-- ⊢ cabs (f z - v) * cabs (g z) ≤ ε / 2</i>
    <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span>) * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>)
        ≤ <span title="ε : ℝ">ε</span> / (2 * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> + 1)) * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> + 1) := <b>by</b>
          gcongr
          <i>-- case c0</i>
          <i>-- ⊢ 0 ≤ cabs (g z)</i>
          exact <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _
          <i>-- ✓ goal closed</i>
      _ = <span title="ε : ℝ">ε</span> / 2 := <b>by</b> field_simp
  <i>-- first : cabs ((f z - v) * g z) ≤ ε / 2</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="second : cabs (v * (g z - w)) &lt; ε / 2">second</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="v : C">v</span> * (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>)) &lt; <span title="ε : ℝ">ε</span> / 2 := <b>by</b>
    rw [<a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>]
    <i>-- ⊢ cabs v * cabs (g z - w) &lt; ε / 2</i>
    <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>)
        ≤ (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1) * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>) := <b>by</b>
          gcongr
          <i>-- case ha</i>
          <i>-- ⊢ 0 ≤ cabs (g z - w)</i>
          <i>--</i>
          <i>-- case hbc</i>
          <i>-- ⊢ cabs v ≤ cabs v + 1</i>
          · exact <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _
            <i>-- ✓ goal closed</i>
          · linarith only
            <i>-- ✓ goal closed</i>
      _ &lt; (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1) * (<span title="ε : ℝ">ε</span> / (2 * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="v : C">v</span> + 1))) := <b>by</b> gcongr
      _ = <span title="ε : ℝ">ε</span> / 2 := <b>by</b> field_simp
  <i>-- second : cabs (v * (g z - w)) &lt; ε / 2</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  <b>have</b> <span title="this : cabs ((f z - v) * g z + v * (g z - w)) ≤ cabs ((f z - v) * g z) + cabs (v * (g z - w))"></span>:= <a href="S01_Definition.md#decl-triangle" title="LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β">triangle</a> ((<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span>) (<span title="v : C">v</span> * (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>))
  <i>-- this :</i>
  <i>--   cabs ((f z - v) * g z + v * (g z - w)) ≤ cabs ((f z - v) * g z) + cabs (v * (g z - w))</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  rw [<b>show</b> (<span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="v : C">v</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span> + <span title="v : C">v</span> * (<span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="w : C">w</span>) = <span title="f : C → C">f</span> <span title="z : C">z</span> * <span title="g : C → C">g</span> <span title="z : C">z</span> - <span title="v : C">v</span> * <span title="w : C">w</span> <b>by</b> ring] <b>at</b> <span title="this : cabs ((f z - v) * g z + v * (g z - w)) ≤ cabs ((f z - v) * g z) + cabs (v * (g z - w))">this</span>
  <i>-- this : cabs (f z * g z - v * w) ≤ cabs ((f z - v) * g z) + cabs (v * (g z - w))</i>
  <i>-- ⊢ cabs ((fun z =&gt; f z * g z) z - v * w) &lt; ε</i>
  linarith only [<span title="this : cabs (f z * g z - v * w) ≤ cabs ((f z - v) * g z) + cabs (v * (g z - w))">this</span>, <span title="first : cabs ((f z - v) * g z) ≤ ε / 2">first</span>, <span title="second : cabs (v * (g z - w)) &lt; ε / 2">second</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`triangle`](S01_Definition.md#decl-triangle "LangComplex.triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α + β) ≤ cabs α + cabs β"), [`cabs_le_cabs_sub_add`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w")<br>**Used by:** [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

<a id="decl-continuousat-inv"></a>

**$`1/w`$ is continuous** at every $`w_0 \neq 0`$.

*Proof.* If $`\lvert w - w_0\rvert < \lvert w_0\rvert/2`$ then
$`\lvert w\rvert > \lvert w_0\rvert/2`$, so
```math
\left\lvert \frac1w - \frac1{w_0}\right\rvert = \frac{\lvert w_0 - w\rvert}{\lvert w\rvert
\lvert w_0\rvert} < \frac{2\lvert w - w_0\rvert}{\lvert w_0\rvert^2},
```
which is less than $`\varepsilon`$ once $`\lvert w - w_0\rvert < \varepsilon\lvert w_0\rvert^2/2`$.

<pre>
<b>theorem</b> <a href="#decl-continuousat-inv" title="LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀">continuousAt_inv</a> {<span title="w₀ : C">w₀</span> : <span title="C : Type u_1">C</span>} (<span title="hw₀ : w₀ ≠ 0">hw₀</span> : <span title="w₀ : C">w₀</span> ≠ 0) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) :
    <a href="S04_LimitsAndCompactSets.md#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="S : Set C">S</span> <span title="w₀ : C">w₀</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- w₀ : C</i>
  <i>-- hw₀ : w₀ ≠ 0</i>
  <i>-- S : Set C</i>
  <i>-- ⊢ ContinuousAt' inv S w₀</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - w₀) &lt; δ → cabs (inv z - inv w₀) &lt; ε</i>
  <b>have</b> <span title="hpos : 0 &lt; cabs w₀">hpos</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> := <b>by</b>
    rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="w₀ : C">w₀</span>).lt_or_eq <b>with</b> <span title="h : 0 &lt; cabs w₀">h</span> | <span title="h : 0 = cabs w₀">h</span>
    <i>-- case inl</i>
    <i>-- h : 0 &lt; cabs w₀</i>
    <i>-- ⊢ 0 &lt; cabs w₀</i>
    <i>--</i>
    <i>-- case inr</i>
    <i>-- h : 0 = cabs w₀</i>
    <i>-- ⊢ 0 &lt; cabs w₀</i>
    · exact <span title="h : 0 &lt; cabs w₀">h</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h : 0 = cabs w₀">h</span>.symm) <span title="hw₀ : w₀ ≠ 0">hw₀</span>
  <i>-- hpos : 0 &lt; cabs w₀</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - w₀) &lt; δ → cabs (inv z - inv w₀) &lt; ε</i>
  refine ⟨<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> / 2) (<span title="ε : ℝ">ε</span> * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> ^ 2 / 2), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> (<b>by</b> positivity) (<b>by</b> positivity),
    <b>fun</b> <span title="w : C">w</span> _ <span title="hw : cabs (w - w₀) &lt; min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2)">hw</span> =&gt; ?_⟩
  <i>-- w : C</i>
  <i>-- x✝ : w ∈ S</i>
  <i>-- hw : cabs (w - w₀) &lt; min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2)</i>
  <i>-- ⊢ cabs (inv w - inv w₀) &lt; ε</i>
  <b>have</b> <span title="hw1 : cabs (w - w₀) &lt; cabs w₀ / 2">hw1</span> := <span title="hw : cabs (w - w₀) &lt; min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2)">hw</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _)
  <i>-- hw1 : cabs (w - w₀) &lt; cabs w₀ / 2</i>
  <i>-- ⊢ cabs (inv w - inv w₀) &lt; ε</i>
  <b>have</b> <span title="hw2 : cabs (w - w₀) &lt; ε * cabs w₀ ^ 2 / 2">hw2</span> := <span title="hw : cabs (w - w₀) &lt; min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2)">hw</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _)
  <i>-- hw2 : cabs (w - w₀) &lt; ε * cabs w₀ ^ 2 / 2</i>
  <i>-- ⊢ cabs (inv w - inv w₀) &lt; ε</i>
  <i>-- |w| &gt; |w₀|/2, so in particular w ≠ 0</i>
  <b>have</b> <span title="hbig : cabs w₀ / 2 &lt; cabs w">hbig</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> / 2 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b>
    <b>have</b> <span title="this : cabs w₀ ≤ cabs (w₀ - w) + cabs w"></span>:= <a href="S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add" title="LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w">cabs_le_cabs_sub_add</a> <span title="w₀ : C">w₀</span> <span title="w : C">w</span>
    <i>-- this : cabs w₀ ≤ cabs (w₀ - w) + cabs w</i>
    <i>-- ⊢ cabs w₀ / 2 &lt; cabs w</i>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a>] <b>at</b> <span title="this : cabs w₀ ≤ cabs (w₀ - w) + cabs w">this</span>
    <i>-- this : cabs w₀ ≤ cabs (w - w₀) + cabs w</i>
    <i>-- ⊢ cabs w₀ / 2 &lt; cabs w</i>
    linarith only [<span title="this : cabs w₀ ≤ cabs (w - w₀) + cabs w">this</span>, <span title="hw1 : cabs (w - w₀) &lt; cabs w₀ / 2">hw1</span>]
  <i>-- hbig : cabs w₀ / 2 &lt; cabs w</i>
  <i>-- ⊢ cabs (inv w - inv w₀) &lt; ε</i>
  <b>have</b> <span title="hw0 : w ≠ 0">hw0</span> : <span title="w : C">w</span> ≠ 0 := <b>by</b>
    rintro <span title="a._@._internal.0.360017835._hygCtx._hyg.272 : w = 0">rfl</span>
    <i>-- x✝ : 0 ∈ S</i>
    <i>-- hw : cabs (0 - w₀) &lt; min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2)</i>
    <i>-- hw1 : cabs (0 - w₀) &lt; cabs w₀ / 2</i>
    <i>-- hw2 : cabs (0 - w₀) &lt; ε * cabs w₀ ^ 2 / 2</i>
    <i>-- hbig : cabs w₀ / 2 &lt; cabs 0</i>
    <i>-- ⊢ False</i>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>] <b>at</b> <span title="hbig : cabs w₀ / 2 &lt; cabs 0">hbig</span>
    <i>-- hbig : cabs w₀ / 2 &lt; 0</i>
    <i>-- ⊢ False</i>
    linarith only [<span title="hbig : cabs w₀ / 2 &lt; 0">hbig</span>, <span title="hpos : 0 &lt; cabs w₀">hpos</span>]
  <i>-- hw0 : w ≠ 0</i>
  <i>-- ⊢ cabs (inv w - inv w₀) &lt; ε</i>
  rw [<a href="#decl-inv-sub-inv" title="LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)">inv_sub_inv</a> <span title="hw0 : w ≠ 0">hw0</span> <span title="hw₀ : w₀ ≠ 0">hw₀</span>, <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <a href="#decl-cabs-inv" title="LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹">cabs_inv</a> <span title="hw0 : w ≠ 0">hw0</span>, <a href="#decl-cabs-inv" title="LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹">cabs_inv</a> <span title="hw₀ : w₀ ≠ 0">hw₀</span>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a>]
  <i>-- after rewriting with `inv_sub_inv hw0 hw₀`:</i>
  <i>--   ⊢ cabs ((w₀ - w) * (inv w * inv w₀)) &lt; ε</i>
  <i>-- after rewriting with `cabs_mul`:</i>
  <i>--   ⊢ cabs (w₀ - w) * cabs (inv w * inv w₀) &lt; ε</i>
  <i>-- after rewriting with `cabs_mul`:</i>
  <i>--   ⊢ cabs (w₀ - w) * (cabs (inv w) * cabs (inv w₀)) &lt; ε</i>
  <i>-- after rewriting with `cabs_inv hw0`:</i>
  <i>--   ⊢ cabs (w₀ - w) * ((cabs w)⁻¹ * cabs (inv w₀)) &lt; ε</i>
  <i>-- after rewriting with `cabs_inv hw₀`:</i>
  <i>--   ⊢ cabs (w₀ - w) * ((cabs w)⁻¹ * (cabs w₀)⁻¹) &lt; ε</i>
  <i>-- after rewriting with `cabs_sub_comm`:</i>
  <i>--   ⊢ cabs (w - w₀) * ((cabs w)⁻¹ * (cabs w₀)⁻¹) &lt; ε</i>
  <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : C">w</span> - <span title="w₀ : C">w₀</span>) * ((<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>)⁻¹ * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span>)⁻¹)
      ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : C">w</span> - <span title="w₀ : C">w₀</span>) * ((<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> / 2)⁻¹ * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span>)⁻¹) := <b>by</b>
        gcongr
        <i>-- case ha</i>
        <i>-- ⊢ 0 ≤ cabs (w - w₀)</i>
        exact <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _
        <i>-- ✓ goal closed</i>
    _ = <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="w : C">w</span> - <span title="w₀ : C">w₀</span>) * 2 / <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> ^ 2 := <b>by</b> field_simp
    _ &lt; <span title="ε : ℝ">ε</span> * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> ^ 2 / 2 * 2 / <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w₀ : C">w₀</span> ^ 2 := <b>by</b> gcongr
    _ = <span title="ε : ℝ">ε</span> := <b>by</b> field_simp
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`ContinuousAt'`](S04_LimitsAndCompactSets.md#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_sub_comm`](S04_LimitsAndCompactSets.md#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`cabs_le_cabs_sub_add`](S04_LimitsAndCompactSets.md#decl-cabs-le-cabs-sub-add "LangComplex.cabs_le_cabs_sub_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs z ≤ cabs (z - w) + cabs w"), [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`cabs_inv`](#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`inv_sub_inv`](#decl-inv-sub-inv "LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)")<br>**Used by:** [`recip`](#decl-haslimit-recip "LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w)")</sub>

<a id="decl-haslimit-comp-continuousat"></a>

**Substituting a limit into a continuous function.** If $`f(z) \to v`$ as
$`z \to \alpha`$ and $`g`$ is continuous at $`v`$, then $`g(f(z)) \to g(v)`$.

<pre>
<b>theorem</b> <a href="#decl-haslimit-comp-continuousat" title="LangComplex.HasLimit.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S T : Set C} {α v : C} (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) : HasLimit (fun z =&gt; g (f z)) S α (g v)">HasLimit.comp_continuousAt</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> <span title="T : Set C">T</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="v : C">v</span> : <span title="C : Type u_1">C</span>}
    (<span title="hf : HasLimit f S α v">hf</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="v : C">v</span>) (<span title="hg : ContinuousAt' g T v">hg</span> : <a href="S04_LimitsAndCompactSets.md#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <span title="g : C → C">g</span> <span title="T : Set C">T</span> <span title="v : C">v</span>) (<span title="hST : ∀ z ∈ S, f z ∈ T">hST</span> : ∀ <span title="z : C">z</span> ∈ <span title="S : Set C">S</span>, <span title="f : C → C">f</span> <span title="z : C">z</span> ∈ <span title="T : Set C">T</span>) :
    <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="z : C">z</span> =&gt; <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>)) <span title="S : Set C">S</span> <span title="α : C">α</span> (<span title="g : C → C">g</span> <span title="v : C">v</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- S T : Set C</i>
  <i>-- α v : C</i>
  <i>-- hf : HasLimit f S α v</i>
  <i>-- hg : ContinuousAt' g T v</i>
  <i>-- hST : ∀ z ∈ S, f z ∈ T</i>
  <i>-- ⊢ HasLimit (fun z =&gt; g (f z)) S α (g v)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; g (f z)) z - g v) &lt; ε</i>
  obtain ⟨<span title="η : ℝ">η</span>, <span title="hη : η &gt; 0">hη</span>, <span title="hgη : ∀ z ∈ T, cabs (z - v) &lt; η → cabs (g z - g v) &lt; ε">hgη</span>⟩ := <span title="hg : ContinuousAt' g T v">hg</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- η : ℝ</i>
  <i>-- hη : η &gt; 0</i>
  <i>-- hgη : ∀ z ∈ T, cabs (z - v) &lt; η → cabs (g z - g v) &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; g (f z)) z - g v) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; η">hfδ</span>⟩ := <span title="hf : HasLimit f S α v">hf</span> <span title="η : ℝ">η</span> <span title="hη : η &gt; 0">hη</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfδ : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; η</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z ∈ S, cabs (z - α) &lt; δ → cabs ((fun z =&gt; g (f z)) z - g v) &lt; ε</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> <span title="hzα : cabs (z - α) &lt; δ">hzα</span> =&gt; <span title="hgη : ∀ z ∈ T, cabs (z - v) &lt; η → cabs (g z - g v) &lt; ε">hgη</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) (<span title="hST : ∀ z ∈ S, f z ∈ T">hST</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span>) (<span title="hfδ : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; η">hfδ</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> <span title="hzα : cabs (z - α) &lt; δ">hzα</span>)<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop"), [`ContinuousAt'`](S04_LimitsAndCompactSets.md#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop")<br>**Used by:** [`recip`](#decl-haslimit-recip "LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w)"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

<a id="decl-haslimit-recip"></a>

**Limit of a quotient.** If $`g(z) \to w \neq 0`$ then $`1/g(z) \to 1/w`$.

<pre>
<b>theorem</b> <a href="#decl-haslimit-recip" title="LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z =&gt; inv (g z)) S α (inv w)">HasLimit.recip</a> {<span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hg : HasLimit g S α w">hg</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="g : C → C">g</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>)
    (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="z : C">z</span> =&gt; <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>)) <span title="S : Set C">S</span> <span title="α : C">α</span> (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span>) :=
  <span title="hg : HasLimit g S α w">hg</span>.comp_continuousAt (<a href="#decl-continuousat-inv" title="LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀">continuousAt_inv</a> <span title="hw : w ≠ 0">hw</span> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L210" title="Set.univ {α : Type u} : Set α">Set.univ</a>) (<b>fun</b> _ _ =&gt; <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L105" title="Set.mem_univ {α : Type u} (x : α) : x ∈ Set.univ">Set.mem_univ</a> _)
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop") · **Uses:** [`continuousAt_inv`](#decl-continuousat-inv "LangComplex.continuousAt_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) : ContinuousAt' inv S w₀"), [`comp_continuousAt`](#decl-haslimit-comp-continuousat "LangComplex.HasLimit.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S T : Set C} {α v : C} (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) : HasLimit (fun z => g (f z)) S α (g v)")<br>**Used by:** [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))")</sub>

<a id="decl-haslimit-unique"></a>

A limit is unique, provided $`\alpha`$ is adherent to $`S`$ (otherwise there is nothing to
approach $`\alpha`$ through): the argument of `SeqLim.unique`.

<pre>
<b>theorem</b> <a href="#decl-haslimit-unique" title="LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w">HasLimit.unique</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} {<span title="α : C">α</span> <span title="v : C">v</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hα : IsAdherent S α">hα</span> : <a href="S04_LimitsAndCompactSets.md#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> <span title="S : Set C">S</span> <span title="α : C">α</span>)
    (<span title="hv : HasLimit f S α v">hv</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="v : C">v</span>) (<span title="hw : HasLimit f S α w">hw</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="α : C">α</span> <span title="w : C">w</span>) : <span title="v : C">v</span> = <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- S : Set C</i>
  <i>-- α v w : C</i>
  <i>-- hα : IsAdherent S α</i>
  <i>-- hv : HasLimit f S α v</i>
  <i>-- hw : HasLimit f S α w</i>
  <i>-- ⊢ v = w</i>
  by_contra <span title="hne : ¬v = w">hne</span>
  <i>-- hne : ¬v = w</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hpos : 0 &lt; cabs (v - w)">hpos</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="v : C">v</span> - <span title="w : C">w</span>) := <b>by</b>
    rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> (<span title="v : C">v</span> - <span title="w : C">w</span>)).lt_or_eq <b>with</b> <span title="hlt : 0 &lt; cabs (v - w)">hlt</span> | <span title="heq : 0 = cabs (v - w)">heq</span>
    <i>-- case inl</i>
    <i>-- hlt : 0 &lt; cabs (v - w)</i>
    <i>-- ⊢ 0 &lt; cabs (v - w)</i>
    <i>--</i>
    <i>-- case inr</i>
    <i>-- heq : 0 = cabs (v - w)</i>
    <i>-- ⊢ 0 &lt; cabs (v - w)</i>
    · exact <span title="hlt : 0 &lt; cabs (v - w)">hlt</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L754" title="sub_eq_zero {G : Type u_3} [AddGroup G] {a b : G} : a - b = 0 ↔ a = b">sub_eq_zero</a>.mp (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="heq : 0 = cabs (v - w)">heq</span>.symm)) <span title="hne : ¬v = w">hne</span>
  <i>-- hpos : 0 &lt; cabs (v - w)</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfv : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; cabs (v - w) / 2">hfv</span>⟩ := <span title="hv : HasLimit f S α v">hv</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; cabs (v - w)">hpos</span>)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfv : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; cabs (v - w) / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="δ' : ℝ">δ'</span>, <span title="hδ' : δ' &gt; 0">hδ'</span>, <span title="hfw : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (f z - w) &lt; cabs (v - w) / 2">hfw</span>⟩ := <span title="hw : HasLimit f S α w">hw</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; cabs (v - w)">hpos</span>)
  <i>-- δ' : ℝ</i>
  <i>-- hδ' : δ' &gt; 0</i>
  <i>-- hfw : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (f z - w) &lt; cabs (v - w) / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="z : C">z</span>, <span title="hz : z ∈ S">hz</span>, <span title="hzα : z ∈ disc α (min δ δ')">hzα</span>⟩ := <span title="hα : IsAdherent S α">hα</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hδ' : δ' &gt; 0">hδ'</span>)
  <i>-- z : C</i>
  <i>-- hz : z ∈ S</i>
  <i>-- hzα : z ∈ disc α (min δ δ')</i>
  <i>-- ⊢ False</i>
  rw [<a href="S04_LimitsAndCompactSets.md#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>] <b>at</b> <span title="hzα : z ∈ disc α (min δ δ')">hzα</span>
  <i>-- hzα : cabs (z - α) &lt; min δ δ'</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h1 : cabs (f z - v) &lt; cabs (v - w) / 2">h1</span> := <span title="hfv : ∀ z ∈ S, cabs (z - α) &lt; δ → cabs (f z - v) &lt; cabs (v - w) / 2">hfv</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ δ'">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- h1 : cabs (f z - v) &lt; cabs (v - w) / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h2 : cabs (f z - w) &lt; cabs (v - w) / 2">h2</span> := <span title="hfw : ∀ z ∈ S, cabs (z - α) &lt; δ' → cabs (f z - w) &lt; cabs (v - w) / 2">hfw</span> <span title="z : C">z</span> <span title="hz : z ∈ S">hz</span> (<span title="hzα : cabs (z - α) &lt; min δ δ'">hzα</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _))
  <i>-- h2 : cabs (f z - w) &lt; cabs (v - w) / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : cabs (v - w) ≤ cabs (v - f z) + cabs (f z - w)"></span>:= <a href="S04_LimitsAndCompactSets.md#decl-dist-triangle" title="LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)">dist_triangle</a> <span title="v : C">v</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) <span title="w : C">w</span>
  <i>-- this : cabs (v - w) ≤ cabs (v - f z) + cabs (f z - w)</i>
  <i>-- ⊢ False</i>
  rw [<a href="S04_LimitsAndCompactSets.md#decl-cabs-sub-comm" title="LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)">cabs_sub_comm</a> <span title="v : C">v</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>)] <b>at</b> <span title="this : cabs (v - w) ≤ cabs (v - f z) + cabs (f z - w)">this</span>
  <i>-- this : cabs (v - w) ≤ cabs (f z - v) + cabs (f z - w)</i>
  <i>-- ⊢ False</i>
  linarith only [<span title="this : cabs (v - w) ≤ cabs (f z - v) + cabs (f z - w)">this</span>, <span title="h1 : cabs (f z - v) &lt; cabs (v - w) / 2">h1</span>, <span title="h2 : cabs (f z - w) &lt; cabs (v - w) / 2">h2</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](S04_LimitsAndCompactSets.md#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop"), [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_sub_comm`](S04_LimitsAndCompactSets.md#decl-cabs-sub-comm "LangComplex.cabs_sub_comm {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : cabs (z - w) = cabs (w - z)"), [`dist_triangle`](S04_LimitsAndCompactSets.md#decl-dist-triangle "LangComplex.dist_triangle {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c)"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`mem_disc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`unique`](#decl-hasderiv-unique "LangComplex.HasDeriv.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a b : C} (ha : HasDeriv f z a) (hb : HasDeriv f z b) : a = b")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-derivative-p-27"></a>

## The derivative (p. 27)

<a id="decl-newtonquot"></a>

The **Newton quotient** $`\bigl(f(z+h) - f(z)\bigr)/h`$.

<pre>
<b>noncomputable</b> <b>def</b> <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="z : C">z</span> <span title="h : C">h</span> : <span title="C : Type u_1">C</span>) : <span title="C : Type u_1">C</span> := (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="h : C">h</span>
</pre>

<sub>**Built from:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C")<br>**Used to build:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Results about it:** [`newtonQuot_mul`](#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h"), [`error_eq`](S06_CauchyRiemann.md#decl-error-eq "LangComplex.error_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z c w : C} (hw : w ≠ 0) : f (z + w) - f z - c * w = (newtonQuot f z w - c) * w")</sub>

<details><summary><sub><b>Unfolded by</b> (9)</sub></summary>

<sub>[`newtonQuot_mul`](#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h"), [`add`](#decl-hasderiv-add "LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w + g w) z (a + b)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<a id="decl-hasderiv"></a>

$`f'(z) = a`$: the Newton quotient tends to $`a`$ as $`h \to 0`$, $`h \neq 0`$.

<pre>
<b>def</b> <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="z : C">z</span> <span title="a : C">a</span> : <span title="C : Type u_1">C</span>) : Prop := <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span>) {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0} 0 <span title="a : C">a</span>
</pre>

<sub>**Built from:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop"), [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C")<br>**Used to build:** [`Holomorphic`](#decl-holomorphic "LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop")</sub>

<details><summary><sub><b>Results about it</b> (20)</sub></summary>

<sub>[`unique`](#decl-hasderiv-unique "LangComplex.HasDeriv.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a b : C} (ha : HasDeriv f z a) (hb : HasDeriv f z b) : a = b"), [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`continuousAt`](#decl-hasderiv-continuousat "LangComplex.HasDeriv.continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : ContinuousAt' f S z"), [`add`](#decl-hasderiv-add "LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w + g w) z (a + b)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`div`](#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))"), [`hasDeriv_inv_pow`](#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))"), [`differentiable_rational`](#decl-differentiable-rational "LangComplex.differentiable_rational {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P Q : Polynomial C) {z : C} (hQ : Polynomial.eval z Q ≠ 0) : ∃ a, HasDeriv (fun w => Polynomial.eval w P * inv (Polynomial.eval w Q)) z a"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)"), [`hasDeriv_iff`](#decl-inv-eq-inv "LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z"), [`hasRealDiff_of_hasDeriv`](S06_CauchyRiemann.md#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`cauchy_riemann`](S06_CauchyRiemann.md#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](S06_CauchyRiemann.md#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasDeriv_of_hasRealDiff`](S06_CauchyRiemann.md#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

</details>

<a id="decl-isadherent-ne-zero"></a>

$`0`$ is adherent to the nonzero numbers: $`h = r/2`$ is a nonzero point in $`D(0, r)`$. So
there is something to approach $`0`$ through.

<pre>
<b>theorem</b> <a href="#decl-isadherent-ne-zero" title="LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0">isAdherent_ne_zero</a> : <a href="S04_LimitsAndCompactSets.md#decl-isadherent" title="LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop">IsAdherent</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ IsAdherent {h | h ≠ 0} 0</i>
  intro <span title="r : ℝ">r</span> <span title="hr : r &gt; 0">hr</span>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- ⊢ ∃ z ∈ {h | h ≠ 0}, z ∈ disc 0 r</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>((<span title="r : ℝ">r</span> / 2 : ℝ) : <span title="C : Type u_1">C</span>), <b>fun</b> <span title="h : ↑(r / 2) = 0">h</span> =&gt; ?_, ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- case refine_1</i>
  <i>-- h : ↑(r / 2) = 0</i>
  <i>-- ⊢ False</i>
  <i>--</i>
  <i>-- case refine_2</i>
  <i>-- ⊢ ↑(r / 2) ∈ disc 0 r</i>
  · <b>have</b> <span title="this : r / 2 = 0"></span>: <span title="r : ℝ">r</span> / 2 = 0 := <a href="S01_Definition.md#decl-ofreal-inj" title="LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b">ofReal_inj</a>.mp (<span title="h : ↑(r / 2) = 0">h</span>.trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L122" title="algebraMap.coe_zero {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] : ↑0 = 0">algebraMap.coe_zero</a> (R := ℝ)).symm)
    <i>-- case refine_1</i>
    <i>-- this : r / 2 = 0</i>
    <i>-- ⊢ False</i>
    linarith only [<span title="this : r / 2 = 0">this</span>, <span title="hr : r &gt; 0">hr</span>]
    <i>-- ✓ goal closed</i>
  · rw [<a href="S04_LimitsAndCompactSets.md#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|">cabs_ofReal</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L91" title="abs_of_pos {α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : 0 &lt; a) : |a| = a">abs_of_pos</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hr : r &gt; 0">hr</span>)]
    <i>-- after rewriting with `mem_disc`:</i>
    <i>--   case refine_2</i>
    <i>--   ⊢ cabs (↑(r / 2) - 0) &lt; r</i>
    <i>-- after rewriting with `sub_zero`:</i>
    <i>--   case refine_2</i>
    <i>--   ⊢ cabs ↑(r / 2) &lt; r</i>
    <i>-- after rewriting with `cabs_ofReal`:</i>
    <i>--   case refine_2</i>
    <i>--   ⊢ |r / 2| &lt; r</i>
    <i>-- after rewriting with `abs_of_pos (half_pos hr)`:</i>
    <i>--   case refine_2</i>
    <i>--   ⊢ r / 2 &lt; r</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L128" title="half_lt_self {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] : 0 &lt; a → a / 2 &lt; a">half_lt_self</a> <span title="hr : r &gt; 0">hr</span>
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsAdherent`](S04_LimitsAndCompactSets.md#decl-isadherent "LangComplex.IsAdherent {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : Prop") · **Uses:** [`ofReal_inj`](S01_Definition.md#decl-ofreal-inj "LangComplex.ofReal_inj {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {a b : ℝ} : ↑a = ↑b ↔ a = b"), [`cabs_ofReal`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_ofReal {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (t : ℝ) : cabs ↑t = |t|"), [`mem_disc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`unique`](#decl-hasderiv-unique "LangComplex.HasDeriv.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a b : C} (ha : HasDeriv f z a) (hb : HasDeriv f z b) : a = b")</sub>

<a id="decl-hasderiv-unique"></a>

The derivative is unique, so Lang can write $`f'(z)`$ for it.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-unique" title="LangComplex.HasDeriv.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a b : C} (ha : HasDeriv f z a) (hb : HasDeriv f z b) : a = b">HasDeriv.unique</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="ha : HasDeriv f z a">ha</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="hb : HasDeriv f z b">hb</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="b : C">b</span>) :
    <span title="a : C">a</span> = <span title="b : C">b</span> :=
  <a href="#decl-haslimit-unique" title="LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w">HasLimit.unique</a> <a href="#decl-isadherent-ne-zero" title="LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0">isAdherent_ne_zero</a> <span title="ha : HasDeriv f z a">ha</span> <span title="hb : HasDeriv f z b">hb</span>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`unique`](#decl-haslimit-unique "LangComplex.HasLimit.unique {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α) (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w"), [`isAdherent_ne_zero`](#decl-isadherent-ne-zero "LangComplex.isAdherent_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsAdherent {h | h ≠ 0} 0")</sub>

<a id="decl-newtonquot-mul"></a>

Undoing the division: $`f(z+h) = f(z) + \text{(Newton quotient)}\cdot h`$ for
$`h \neq 0`$.

<pre>
<b>theorem</b> <a href="#decl-newtonquot-mul" title="LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h">newtonQuot_mul</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="h : C">h</span> : <span title="C : Type u_1">C</span>} (<span title="hh : h ≠ 0">hh</span> : <span title="h : C">h</span> ≠ 0) :
    <span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) = <span title="f : C → C">f</span> <span title="z : C">z</span> + <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="h : C">h</span> * <span title="h : C">h</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- z h : C</i>
  <i>-- hh : h ≠ 0</i>
  <i>-- ⊢ f (z + h) = f z + newtonQuot f z h * h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>, <a href="S01_Definition.md#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> <span title="hh : h ≠ 0">hh</span>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ f (z + h) = f z + (f (z + h) - f z) * inv h * h</i>
  <i>-- after rewriting with `mul_assoc`:</i>
  <i>--   ⊢ f (z + h) = f z + (f (z + h) - f z) * (inv h * h)</i>
  <i>-- after rewriting with `inv_mul hh`:</i>
  <i>--   ⊢ f (z + h) = f z + (f (z + h) - f z) * 1</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`inv_mul`](S01_Definition.md#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1")<br>**Used by:** [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0"), [`error_eq`](S06_CauchyRiemann.md#decl-error-eq "LangComplex.error_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z c w : C} (hw : w ≠ 0) : f (z + w) - f z - c * w = (newtonQuot f z w - c) * w")</sub>

<a id="decl-hasderiv-tendsto"></a>

**Differentiable implies continuous** (p. 27), in the form "$`f(z+h) \to f(z)`$ as
$`h \to 0`$".

*Proof (Lang).* For $`h \neq 0`$,
```math
f(z+h) - f(z) = \frac{f(z+h) - f(z)}{h}\cdot h,
```
and the limit of a product is the product of the limits, $`f'(z) \cdot 0 = 0`$. At $`h = 0`$
there is nothing to prove.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-tendsto" title="LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h =&gt; f (z + h)) S 0 (f z)">HasDeriv.tendsto</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) :
    <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="h : C">h</span> =&gt; <span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>)) <span title="S : Set C">S</span> 0 (<span title="f : C → C">f</span> <span title="z : C">z</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- z a : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- S : Set C</i>
  <i>-- ⊢ HasLimit (fun h =&gt; f (z + h)) S 0 (f z)</i>
  <i>-- the limit over h ≠ 0</i>
  <b>have</b> <span title="prod : HasLimit (fun h =&gt; newtonQuot f z h * h) {h | h ≠ 0} 0 (a * 0)">prod</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="h : C">h</span> =&gt; <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="h : C">h</span> * <span title="h : C">h</span>) {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0} 0 (<span title="a : C">a</span> * 0) :=
    <span title="hf : HasDeriv f z a">hf</span>.mul (<a href="#decl-haslimit-id" title="LangComplex.HasLimit.id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : HasLimit (fun z =&gt; z) S α α">HasLimit.id</a> _ _)
  <i>-- prod : HasLimit (fun h =&gt; newtonQuot f z h * h) {h | h ≠ 0} 0 (a * 0)</i>
  <i>-- ⊢ HasLimit (fun h =&gt; f (z + h)) S 0 (f z)</i>
  <b>have</b> <span title="sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z + a * 0)">sum</span> := (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 (<span title="f : C → C">f</span> <span title="z : C">z</span>)).add <span title="prod : HasLimit (fun h =&gt; newtonQuot f z h * h) {h | h ≠ 0} 0 (a * 0)">prod</span>
  <i>-- sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z + a * 0)</i>
  <i>-- ⊢ HasLimit (fun h =&gt; f (z + h)) S 0 (f z)</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z + a * 0)">sum</span>
  <i>-- after rewriting with `mul_zero`:</i>
  <i>--   sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z + 0)</i>
  <i>--   ⊢ HasLimit (fun h =&gt; f (z + h)) S 0 (f z)</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z)</i>
  <i>--   ⊢ HasLimit (fun h =&gt; f (z + h)) S 0 (f z)</i>
  <i>-- and at h = 0 there is nothing to prove</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ S, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; f (z + h)) z_1 - f z) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs ((fun z_2 =&gt; f z + newtonQuot f z z_2 * z_2) z_1 - f z) &lt; ε">hfδ</span>⟩ := <span title="sum : HasLimit (fun z_1 =&gt; f z + newtonQuot f z z_1 * z_1) {h | h ≠ 0} 0 (f z)">sum</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfδ :</i>
  <i>--   ∀ z_1 ∈ {h | h ≠ 0},</i>
  <i>--     cabs (z_1 - 0) &lt; δ → cabs ((fun z_2 =&gt; f z + newtonQuot f z z_2 * z_2) z_1 - f z) &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ S, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; f (z + h)) z_1 - f z) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : C">h</span> _ <span title="hh : cabs (h - 0) &lt; δ">hh</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- h : C</i>
  <i>-- x✝ : h ∈ S</i>
  <i>-- hh : cabs (h - 0) &lt; δ</i>
  <i>-- ⊢ cabs ((fun h =&gt; f (z + h)) h - f z) &lt; ε</i>
  dsimp only
  <i>-- ⊢ cabs (f (z + h) - f z) &lt; ε</i>
  by_cases <span title="h0 : h = 0">h0</span> : <span title="h : C">h</span> = 0
  <i>-- case pos</i>
  <i>-- h0 : h = 0</i>
  <i>-- ⊢ cabs (f (z + h) - f z) &lt; ε</i>
  <i>--</i>
  <i>-- case neg</i>
  <i>-- h0 : ¬h = 0</i>
  <i>-- ⊢ cabs (f (z + h) - f z) &lt; ε</i>
  · rw [<span title="h0 : h = 0">h0</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
    <i>-- after rewriting with `h0`:</i>
    <i>--   case pos</i>
    <i>--   ⊢ cabs (f (z + 0) - f z) &lt; ε</i>
    <i>-- after rewriting with `add_zero`:</i>
    <i>--   case pos</i>
    <i>--   ⊢ cabs (f z - f z) &lt; ε</i>
    <i>-- after rewriting with `sub_self`:</i>
    <i>--   case pos</i>
    <i>--   ⊢ cabs 0 &lt; ε</i>
    <i>-- after rewriting with `cabs_zero`:</i>
    <i>--   case pos</i>
    <i>--   ⊢ 0 &lt; ε</i>
    exact <span title="hε : ε &gt; 0">hε</span>
    <i>-- ✓ goal closed</i>
  · rw [<a href="#decl-newtonquot-mul" title="LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h">newtonQuot_mul</a> <span title="h0 : ¬h = 0">h0</span> (f := <span title="f : C → C">f</span>)]
    <i>-- case neg</i>
    <i>-- ⊢ cabs (f z + newtonQuot f z h * h - f z) &lt; ε</i>
    exact <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs ((fun z_2 =&gt; f z + newtonQuot f z z_2 * z_2) z_1 - f z) &lt; ε">hfδ</span> <span title="h : C">h</span> <span title="h0 : ¬h = 0">h0</span> <span title="hh : cabs (h - 0) &lt; δ">hh</span>
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`id`](#decl-haslimit-id "LangComplex.HasLimit.id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α : C) : HasLimit (fun z => z) S α α"), [`add`](#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`mul`](#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`newtonQuot_mul`](#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h")<br>**Used by:** [`continuousAt`](#decl-hasderiv-continuousat "LangComplex.HasDeriv.continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : ContinuousAt' f S z"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

<a id="decl-hasderiv-continuousat"></a>

The same, in the form of §4: $`f`$ is continuous at $`z`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-continuousat" title="LangComplex.HasDeriv.continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : ContinuousAt' f S z">HasDeriv.continuousAt</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="S : Set C">S</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) :
    <a href="S04_LimitsAndCompactSets.md#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <span title="f : C → C">f</span> <span title="S : Set C">S</span> <span title="z : C">z</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- z a : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- S : Set C</i>
  <i>-- ⊢ ContinuousAt' f S z</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ S, cabs (z_1 - z) &lt; δ → cabs (f z_1 - f z) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z_1 ∈ Set.univ, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; f (z + h)) z_1 - f z) &lt; ε">hfδ</span>⟩ := <span title="hf : HasDeriv f z a">hf</span>.tendsto <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L210" title="Set.univ {α : Type u} : Set α">Set.univ</a> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hfδ : ∀ z_1 ∈ Set.univ, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; f (z + h)) z_1 - f z) &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ S, cabs (z_1 - z) &lt; δ → cabs (f z_1 - f z) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="w : C">w</span> _ <span title="hw : cabs (w - z) &lt; δ">hw</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- w : C</i>
  <i>-- x✝ : w ∈ S</i>
  <i>-- hw : cabs (w - z) &lt; δ</i>
  <i>-- ⊢ cabs (f w - f z) &lt; ε</i>
  <b>have</b> <span title="this : cabs ((fun h =&gt; f (z + h)) (w - z) - f z) &lt; ε"></span>:= <span title="hfδ : ∀ z_1 ∈ Set.univ, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; f (z + h)) z_1 - f z) &lt; ε">hfδ</span> (<span title="w : C">w</span> - <span title="z : C">z</span>) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L105" title="Set.mem_univ {α : Type u} (x : α) : x ∈ Set.univ">Set.mem_univ</a> _) (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>])
  <i>-- this : cabs ((fun h =&gt; f (z + h)) (w - z) - f z) &lt; ε</i>
  <i>-- ⊢ cabs (f w - f z) &lt; ε</i>
  dsimp only <b>at</b> <span title="this : cabs ((fun h =&gt; f (z + h)) (w - z) - f z) &lt; ε">this</span>
  <i>-- this : cabs (f (z + (w - z)) - f z) &lt; ε</i>
  <i>-- ⊢ cabs (f w - f z) &lt; ε</i>
  rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L961" title="add_sub_cancel {G : Type u_3} [AddCommGroup G] (a b : G) : a + (b - a) = b">add_sub_cancel</a>] <b>at</b> <span title="this : cabs (f (z + (w - z)) - f z) &lt; ε">this</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`ContinuousAt'`](S04_LimitsAndCompactSets.md#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="sums-products-and-quotients-pp-27-28"></a>

## Sums, products and quotients (pp. 27–28)

From now on, $`f`$ and $`g`$ are differentiable at $`z`$, with $`f'(z) = a`$ and $`g'(z) = b`$.

<a id="decl-hasderiv-add"></a>

**Sum.** $`(f+g)'(z) = f'(z) + g'(z)`$: "immediate from the theorem that the limit of a
sum is the sum of the limits", since the Newton quotient of $`f + g`$ is the sum of theirs.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-add" title="LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w =&gt; f w + g w) z (a + b)">HasDeriv.add</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="hg : HasDeriv g z b">hg</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="g : C → C">g</span> <span title="z : C">z</span> <span title="b : C">b</span>) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="f : C → C">f</span> <span title="w : C">w</span> + <span title="g : C → C">g</span> <span title="w : C">w</span>) <span title="z : C">z</span> (<span title="a : C">a</span> + <span title="b : C">b</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- z a b : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- hg : HasDeriv g z b</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w + g w) z (a + b)</i>
  <b>have</b> <span title="sum : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 + newtonQuot g z z_1) {h | h ≠ 0} 0 (a + b)">sum</span> := <a href="#decl-haslimit-add" title="LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z =&gt; f z + g z) S α (v + w)">HasLimit.add</a> <span title="hf : HasDeriv f z a">hf</span> <span title="hg : HasDeriv g z b">hg</span>
  <i>-- sum : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 + newtonQuot g z z_1) {h | h ≠ 0} 0 (a + b)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w + g w) z (a + b)</i>
  refine <span title="sum : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 + newtonQuot g z z_1) {h | h ≠ 0} 0 (a + b)">sum</span>.congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> _ _ =&gt; ?_
  <i>-- h : C</i>
  <i>-- x✝¹ : h ∈ {h | h ≠ 0}</i>
  <i>-- x✝ : cabs (h - 0) &lt; 1</i>
  <i>-- ⊢ newtonQuot f z h + newtonQuot g z h = newtonQuot (fun w =&gt; f w + g w) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h + newtonQuot g z h = newtonQuot (fun w =&gt; f w + g w) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h + (g (z + h) - g z) * inv h =</i>
  <i>--       newtonQuot (fun w =&gt; f w + g w) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h + (g (z + h) - g z) * inv h =</i>
  <i>--       (f (z + h) + g (z + h) - (f z + g z)) * inv h</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`add`](#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)")<br>**Used by:** [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))")</sub>

<a id="decl-hasderiv-mul"></a>

**Product.** $`(fg)'(z) = f'(z)g(z) + f(z)g'(z)`$.

*Proof (Lang).* Write the numerator of the Newton quotient as
```math
f(z+h)g(z+h) - f(z)g(z+h) + f(z)g(z+h) - f(z)g(z),
```
so the Newton quotient of $`fg`$ is
```math
\frac{f(z+h) - f(z)}{h}\,g(z+h) + f(z)\,\frac{g(z+h) - g(z)}{h}.
```
Take limits, using $`g(z+h) \to g(z)`$ (`HasDeriv.tendsto`).

<pre>
<b>theorem</b> <a href="#decl-hasderiv-mul" title="LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w =&gt; f w * g w) z (a * g z + f z * b)">HasDeriv.mul</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="hg : HasDeriv g z b">hg</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="g : C → C">g</span> <span title="z : C">z</span> <span title="b : C">b</span>) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="f : C → C">f</span> <span title="w : C">w</span> * <span title="g : C → C">g</span> <span title="w : C">w</span>) <span title="z : C">z</span> (<span title="a : C">a</span> * <span title="g : C → C">g</span> <span title="z : C">z</span> + <span title="f : C → C">f</span> <span title="z : C">z</span> * <span title="b : C">b</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- z a b : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- hg : HasDeriv g z b</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * g w) z (a * g z + f z * b)</i>
  <b>have</b> <span title="first : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 * g (z + z_1)) {h | h ≠ 0} 0 (a * g z)">first</span> := <a href="#decl-haslimit-mul" title="LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z =&gt; f z * g z) S α (v * w)">HasLimit.mul</a> <span title="hf : HasDeriv f z a">hf</span> (<span title="hg : HasDeriv g z b">hg</span>.tendsto {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0})
  <i>-- first : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 * g (z + z_1)) {h | h ≠ 0} 0 (a * g z)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * g w) z (a * g z + f z * b)</i>
  <b>have</b> <span title="second : HasLimit (fun z_1 =&gt; f z * newtonQuot g z z_1) {h | h ≠ 0} 0 (f z * b)">second</span> := (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 (<span title="f : C → C">f</span> <span title="z : C">z</span>)).mul <span title="hg : HasDeriv g z b">hg</span>
  <i>-- second : HasLimit (fun z_1 =&gt; f z * newtonQuot g z z_1) {h | h ≠ 0} 0 (f z * b)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * g w) z (a * g z + f z * b)</i>
  refine (<span title="first : HasLimit (fun z_1 =&gt; newtonQuot f z z_1 * g (z + z_1)) {h | h ≠ 0} 0 (a * g z)">first</span>.add <span title="second : HasLimit (fun z_1 =&gt; f z * newtonQuot g z z_1) {h | h ≠ 0} 0 (f z * b)">second</span>).congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> _ _ =&gt; ?_
  <i>-- h : C</i>
  <i>-- x✝¹ : h ∈ {h | h ≠ 0}</i>
  <i>-- x✝ : cabs (h - 0) &lt; 1</i>
  <i>-- ⊢ newtonQuot f z h * g (z + h) + f z * newtonQuot g z h =</i>
  <i>--     newtonQuot (fun w =&gt; f w * g w) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h * g (z + h) + f z * newtonQuot g z h =</i>
  <i>--       newtonQuot (fun w =&gt; f w * g w) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h * g (z + h) + f z * ((g (z + h) - g z) * inv h) =</i>
  <i>--       newtonQuot (fun w =&gt; f w * g w) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ (f (z + h) - f z) * inv h * g (z + h) + f z * ((g (z + h) - g z) * inv h) =</i>
  <i>--       (f (z + h) * g (z + h) - f z * g z) * inv h</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`add`](#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`mul`](#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)")<br>**Used by:** [`div`](#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))"), [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))")</sub>

<a id="decl-hasderiv-recip"></a>

**The quotient $`1/g`$.** If $`g(z) \neq 0`$ then $`(1/g)'(z) = -g'(z)/g(z)^2`$.

*Proof (Lang).* We have
```math
\frac{1}{h}\left(\frac{1}{g(z+h)} - \frac{1}{g(z)}\right)
= -\frac{g(z+h) - g(z)}{h}\cdot\frac{1}{g(z+h)g(z)}.
```
Take limits, using $`g(z+h) \to g(z) \neq 0`$. The identity needs $`g(z+h) \neq 0`$, which
is true for small $`h`$ since $`g`$ is continuous at $`z`$; only small $`h`$ matter
(`HasLimit.congr`).

<pre>
<b>theorem</b> <a href="#decl-hasderiv-recip" title="LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))">HasDeriv.recip</a> {<span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="hg : HasDeriv g z b">hg</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="g : C → C">g</span> <span title="z : C">z</span> <span title="b : C">b</span>) (<span title="hgz : g z ≠ 0">hgz</span> : <span title="g : C → C">g</span> <span title="z : C">z</span> ≠ 0) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="w : C">w</span>)) <span title="z : C">z</span> (-<span title="b : C">b</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- g : C → C</i>
  <i>-- z b : C</i>
  <i>-- hg : HasDeriv g z b</i>
  <i>-- hgz : g z ≠ 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  <b>have</b> <span title="cont : HasLimit (fun h =&gt; g (z + h)) {h | h ≠ 0} 0 (g z)">cont</span> := <span title="hg : HasDeriv g z b">hg</span>.tendsto {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0}
  <i>-- cont : HasLimit (fun h =&gt; g (z + h)) {h | h ≠ 0} 0 (g z)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  <i>-- 1/(g(z+h)g(z)) → 1/g(z)²</i>
  <b>have</b> <span title="denom : HasLimit (fun h =&gt; inv (g (z + h) * g z)) {h | h ≠ 0} 0 (inv (g z ^ 2))">denom</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="h : C">h</span> =&gt; <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span>)) {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0} 0 (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2)) := <b>by</b>
    <b>have</b> <span title="this : HasLimit (fun z_1 =&gt; inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (inv (g z * g z))"></span>:= (<span title="cont : HasLimit (fun h =&gt; g (z + h)) {h | h ≠ 0} 0 (g z)">cont</span>.mul (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> _ _ (<span title="g : C → C">g</span> <span title="z : C">z</span>))).recip (<b>by</b> rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L433" title="sq {M : Type u_2} [Monoid M] (a : M) : a ^ 2 = a * a">sq</a>]; exact <a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> 2 <span title="hgz : g z ≠ 0">hgz</span>)
    <i>-- this : HasLimit (fun z_1 =&gt; inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (inv (g z * g z))</i>
    <i>-- ⊢ HasLimit (fun h =&gt; inv (g (z + h) * g z)) {h | h ≠ 0} 0 (inv (g z ^ 2))</i>
    rwa [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L433" title="sq {M : Type u_2} [Monoid M] (a : M) : a ^ 2 = a * a">sq</a>] <b>at</b> <span title="this : HasLimit (fun z_1 =&gt; inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (inv (g z * g z))">this</span>
  <i>-- denom : HasLimit (fun h =&gt; inv (g (z + h) * g z)) {h | h ≠ 0} 0 (inv (g z ^ 2))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  <b>have</b> <span title="lim : HasLimit (fun z_1 =&gt; -1 * newtonQuot g z z_1 * inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (-1 * b * inv (g z ^ 2))">lim</span> := ((<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 (-1)).mul <span title="hg : HasDeriv g z b">hg</span>).mul <span title="denom : HasLimit (fun h =&gt; inv (g (z + h) * g z)) {h | h ≠ 0} 0 (inv (g z ^ 2))">denom</span>
  <i>-- lim :</i>
  <i>--   HasLimit (fun z_1 =&gt; -1 * newtonQuot g z z_1 * inv (g (z + z_1) * g z)) {h | h ≠ 0} 0</i>
  <i>--     (-1 * b * inv (g z ^ 2))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L316" title="neg_one_mul {α : Type u} [MulOneClass α] [HasDistribNeg α] (a : α) : -1 * a = -a">neg_one_mul</a>] <b>at</b> <span title="lim : HasLimit (fun z_1 =&gt; -1 * newtonQuot g z z_1 * inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (-1 * b * inv (g z ^ 2))">lim</span>
  <i>-- lim :</i>
  <i>--   HasLimit (fun z_1 =&gt; -1 * newtonQuot g z z_1 * inv (g (z + z_1) * g z)) {h | h ≠ 0} 0</i>
  <i>--     (-b * inv (g z ^ 2))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  <i>-- for small h, g(z+h) ≠ 0</i>
  <b>have</b> <span title="hpos : 0 &lt; cabs (g z)">hpos</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>) := <b>by</b>
    rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>)).lt_or_eq <b>with</b> <span title="h : 0 &lt; cabs (g z)">h</span> | <span title="h : 0 = cabs (g z)">h</span>
    <i>-- case inl</i>
    <i>-- h : 0 &lt; cabs (g z)</i>
    <i>-- ⊢ 0 &lt; cabs (g z)</i>
    <i>--</i>
    <i>-- case inr</i>
    <i>-- h : 0 = cabs (g z)</i>
    <i>-- ⊢ 0 &lt; cabs (g z)</i>
    · exact <span title="h : 0 &lt; cabs (g z)">h</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h : 0 = cabs (g z)">h</span>.symm) <span title="hgz : g z ≠ 0">hgz</span>
  <i>-- hpos : 0 &lt; cabs (g z)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδg : ∀ z_1 ∈ Set.univ, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; g (z + h)) z_1 - g z) &lt; cabs (g z)">hδg</span>⟩ := <span title="hg : HasDeriv g z b">hg</span>.tendsto <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L210" title="Set.univ {α : Type u} : Set α">Set.univ</a> (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>)) <span title="hpos : 0 &lt; cabs (g z)">hpos</span>
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hδg :</i>
  <i>--   ∀ z_1 ∈ Set.univ,</i>
  <i>--     cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; g (z + h)) z_1 - g z) &lt; cabs (g z)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (g w)) z (-b * inv (g z ^ 2))</i>
  refine <span title="lim : HasLimit (fun z_1 =&gt; -1 * newtonQuot g z z_1 * inv (g (z + z_1) * g z)) {h | h ≠ 0} 0 (-b * inv (g z ^ 2))">lim</span>.congr <span title="hδ : δ &gt; 0">hδ</span> <b>fun</b> <span title="h : C">h</span> <span title="hh : h ∈ {h | h ≠ 0}">hh</span> <span title="hhδ : cabs (h - 0) &lt; δ">hhδ</span> =&gt; ?_
  <i>-- h : C</i>
  <i>-- hh : h ∈ {h | h ≠ 0}</i>
  <i>-- hhδ : cabs (h - 0) &lt; δ</i>
  <i>-- ⊢ -1 * newtonQuot g z h * inv (g (z + h) * g z) = newtonQuot (fun w =&gt; inv (g w)) z h</i>
  <b>have</b> <span title="hgh : g (z + h) ≠ 0">hgh</span> : <span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) ≠ 0 := <b>by</b>
    intro <span title="h0 : g (z + h) = 0">h0</span>
    <i>-- h0 : g (z + h) = 0</i>
    <i>-- ⊢ False</i>
    <b>have</b> <span title="this : cabs ((fun h =&gt; g (z + h)) h - g z) &lt; cabs (g z)"></span>:= <span title="hδg : ∀ z_1 ∈ Set.univ, cabs (z_1 - 0) &lt; δ → cabs ((fun h =&gt; g (z + h)) z_1 - g z) &lt; cabs (g z)">hδg</span> <span title="h : C">h</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L105" title="Set.mem_univ {α : Type u} (x : α) : x ∈ Set.univ">Set.mem_univ</a> _) <span title="hhδ : cabs (h - 0) &lt; δ">hhδ</span>
    <i>-- this : cabs ((fun h =&gt; g (z + h)) h - g z) &lt; cabs (g z)</i>
    <i>-- ⊢ False</i>
    dsimp only <b>at</b> <span title="this : cabs ((fun h =&gt; g (z + h)) h - g z) &lt; cabs (g z)">this</span>
    <i>-- this : cabs (g (z + h) - g z) &lt; cabs (g z)</i>
    <i>-- ⊢ False</i>
    rw [<span title="h0 : g (z + h) = 0">h0</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L254" title="zero_sub {G : Type u_1} [SubNegMonoid G] (a : G) : 0 - a = -a">zero_sub</a>, <a href="S01_Definition.md#decl-cabs-neg" title="LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z">cabs_neg</a>] <b>at</b> <span title="this : cabs (g (z + h) - g z) &lt; cabs (g z)">this</span>
    <i>-- after rewriting with `h0`:</i>
    <i>--   this : cabs (0 - g z) &lt; cabs (g z)</i>
    <i>--   ⊢ False</i>
    <i>-- after rewriting with `zero_sub`:</i>
    <i>--   this : cabs (-g z) &lt; cabs (g z)</i>
    <i>--   ⊢ False</i>
    <i>-- after rewriting with `cabs_neg`:</i>
    <i>--   this : cabs (g z) &lt; cabs (g z)</i>
    <i>--   ⊢ False</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/PartialOrder.lean#L86" title="lt_irrefl {α : Type u_1} [Preorder α] (a : α) : ¬a &lt; a">lt_irrefl</a> _ <span title="this : cabs (g z) &lt; cabs (g z)">this</span>
  <i>-- hgh : g (z + h) ≠ 0</i>
  <i>-- ⊢ -1 * newtonQuot g z h * inv (g (z + h) * g z) = newtonQuot (fun w =&gt; inv (g w)) z h</i>
  <i>-- the algebra: both sides are -(g(z+h) - g(z))/h · 1/(g(z+h)g(z))</i>
  <b>have</b> <span title="hprod : g (z + h) * g z ≠ 0">hprod</span> : <span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span> ≠ 0 := <a href="#decl-mul-ne-zero" title="LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0">mul_ne_zero'</a> <span title="hgh : g (z + h) ≠ 0">hgh</span> <span title="hgz : g z ≠ 0">hgz</span>
  <i>-- hprod : g (z + h) * g z ≠ 0</i>
  <i>-- ⊢ -1 * newtonQuot g z h * inv (g (z + h) * g z) = newtonQuot (fun w =&gt; inv (g w)) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-inv-sub-inv" title="LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)">inv_sub_inv</a> <span title="hgh : g (z + h) ≠ 0">hgh</span> <span title="hgz : g z ≠ 0">hgz</span>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ -1 * ((g (z + h) - g z) * inv h) * inv (g (z + h) * g z) =</i>
  <i>--       newtonQuot (fun w =&gt; inv (g w)) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ -1 * ((g (z + h) - g z) * inv h) * inv (g (z + h) * g z) =</i>
  <i>--       (inv (g (z + h)) - inv (g z)) * inv h</i>
  <i>-- after rewriting with `inv_sub_inv hgh hgz`:</i>
  <i>--   ⊢ -1 * ((g (z + h) - g z) * inv h) * inv (g (z + h) * g z) =</i>
  <i>--       (g z - g (z + h)) * (inv (g (z + h)) * inv (g z)) * inv h</i>
  <b>have</b> <span title="key : inv (g (z + h)) * inv (g z) = inv (g (z + h) * g z)">key</span> : <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>)) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>) = <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span>) := <b>by</b>
    apply <a href="S01_Definition.md#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a>
    <i>-- ⊢ g (z + h) * g z * (inv (g (z + h)) * inv (g z)) = 1</i>
    <b>calc</b> <span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) * <span title="g : C → C">g</span> <span title="z : C">z</span> * (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>)) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>))
        = (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> (<span title="z : C">z</span> + <span title="h : C">h</span>))) * (<span title="g : C → C">g</span> <span title="z : C">z</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>)) := <b>by</b> ring
      _ = 1 := <b>by</b> rw [<a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hgh : g (z + h) ≠ 0">hgh</span>, <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hgz : g z ≠ 0">hgz</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L91" title="one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a">one_mul</a>]
  <i>-- key : inv (g (z + h)) * inv (g z) = inv (g (z + h) * g z)</i>
  <i>-- ⊢ -1 * ((g (z + h) - g z) * inv h) * inv (g (z + h) * g z) =</i>
  <i>--     (g z - g (z + h)) * (inv (g (z + h)) * inv (g z)) * inv h</i>
  rw [<span title="key : inv (g (z + h)) * inv (g z) = inv (g (z + h) * g z)">key</span>]
  <i>-- ⊢ -1 * ((g (z + h) - g z) * inv h) * inv (g (z + h) * g z) =</i>
  <i>--     (g z - g (z + h)) * inv (g (z + h) * g z) * inv h</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`eq_inv`](S01_Definition.md#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_neg`](S01_Definition.md#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`mul_ne_zero'`](#decl-mul-ne-zero "LangComplex.mul_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0"), [`pow_ne_zero'`](#decl-mul-ne-zero "LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0"), [`inv_sub_inv`](#decl-inv-sub-inv "LangComplex.inv_sub_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : inv v - inv w = (w - v) * (inv v * inv w)"), [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`mul`](#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`recip`](#decl-haslimit-recip "LangComplex.HasLimit.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w) (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w)"), [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)")<br>**Used by:** [`div`](#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_inv_pow`](#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

<a id="decl-hasderiv-div"></a>

**Quotient.** If $`g(z) \neq 0`$ then
$`(f/g)'(z) = \bigl(g(z)f'(z) - f(z)g'(z)\bigr)/g(z)^2`$: write $`f/g = f \cdot (1/g)`$ and use
the rules for a product and for $`1/g`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-div" title="LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))">HasDeriv.div</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>) (<span title="hg : HasDeriv g z b">hg</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="g : C → C">g</span> <span title="z : C">z</span> <span title="b : C">b</span>)
    (<span title="hgz : g z ≠ 0">hgz</span> : <span title="g : C → C">g</span> <span title="z : C">z</span> ≠ 0) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="f : C → C">f</span> <span title="w : C">w</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="w : C">w</span>)) <span title="z : C">z</span> ((<span title="g : C → C">g</span> <span title="z : C">z</span> * <span title="a : C">a</span> - <span title="f : C → C">f</span> <span title="z : C">z</span> * <span title="b : C">b</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- z a b : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- hg : HasDeriv g z b</i>
  <i>-- hgz : g z ≠ 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))</i>
  <b>have</b> <span title="h : HasDeriv (fun w =&gt; f w * inv (g w)) z (a * inv (g z) + f z * (-b * inv (g z ^ 2)))">h</span> := <span title="hf : HasDeriv f z a">hf</span>.mul (<span title="hg : HasDeriv g z b">hg</span>.recip <span title="hgz : g z ≠ 0">hgz</span>)
  <i>-- h : HasDeriv (fun w =&gt; f w * inv (g w)) z (a * inv (g z) + f z * (-b * inv (g z ^ 2)))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))</i>
  <b>have</b> <span title="hsq : inv (g z) = g z * inv (g z ^ 2)">hsq</span> : <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span>) = <span title="g : C → C">g</span> <span title="z : C">z</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2) := <b>by</b>
    symm
    <i>-- ⊢ g z * inv (g z ^ 2) = inv (g z)</i>
    apply <a href="S01_Definition.md#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a>
    <i>-- ⊢ g z * (g z * inv (g z ^ 2)) = 1</i>
    <b>calc</b> <span title="g : C → C">g</span> <span title="z : C">z</span> * (<span title="g : C → C">g</span> <span title="z : C">z</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2)) = <span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2 * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="g : C → C">g</span> <span title="z : C">z</span> ^ 2) := <b>by</b> ring
      _ = 1 := <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> (<a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> 2 <span title="hgz : g z ≠ 0">hgz</span>)
  <i>-- hsq : inv (g z) = g z * inv (g z ^ 2)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))</i>
  rw [<span title="hsq : inv (g z) = g z * inv (g z ^ 2)">hsq</span>] <b>at</b> <span title="h : HasDeriv (fun w =&gt; f w * inv (g w)) z (a * inv (g z) + f z * (-b * inv (g z ^ 2)))">h</span>
  <i>-- h :</i>
  <i>--   HasDeriv (fun w =&gt; f w * inv (g w)) z</i>
  <i>--     (a * (g z * inv (g z ^ 2)) + f z * (-b * inv (g z ^ 2)))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))</i>
  convert <span title="h : HasDeriv (fun w =&gt; f w * inv (g w)) z (a * (g z * inv (g z ^ 2)) + f z * (-b * inv (g z ^ 2)))">h</span> using 1
  <i>-- ⊢ (g z * a - f z * b) * inv (g z ^ 2) =</i>
  <i>--     a * (g z * inv (g z ^ 2)) + f z * (-b * inv (g z ^ 2))</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`eq_inv`](S01_Definition.md#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`pow_ne_zero'`](#decl-mul-ne-zero "LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))")<br>**Used by:** [`differentiable_rational`](#decl-differentiable-rational "LangComplex.differentiable_rational {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P Q : Polynomial C) {z : C} (hQ : Polynomial.eval z Q ≠ 0) : ∃ a, HasDeriv (fun w => Polynomial.eval w P * inv (Polynomial.eval w Q)) z a")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="examples-pp-28-29"></a>

## Examples (pp. 28–29)

<a id="decl-hasderiv-const"></a>

$`\dfrac{d}{dz}c = 0`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-const" title="LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x =&gt; c) z 0">hasDeriv_const</a> (<span title="c : C">c</span> <span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> _ =&gt; <span title="c : C">c</span>) <span title="z : C">z</span> 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- c z : C</i>
  <i>-- ⊢ HasDeriv (fun x =&gt; c) z 0</i>
  refine (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> _ _ 0).congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> _ _ =&gt; ?_
  <i>-- c z h : C</i>
  <i>-- x✝¹ : h ∈ {h | h ≠ 0}</i>
  <i>-- x✝ : cabs (h - 0) &lt; 1</i>
  <i>-- ⊢ 0 = newtonQuot (fun x =&gt; c) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L40" title="MulZeroClass.zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0">zero_mul</a>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ 0 = (c - c) * inv h</i>
  <i>-- after rewriting with `sub_self`:</i>
  <i>--   ⊢ 0 = 0 * inv h</i>
  <i>-- after rewriting with `zero_mul`:</i>
  <i>--   ⊢ 0 = 0</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w")<br>**Used by:** [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))"), [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))")</sub>

<a id="decl-hasderiv-id"></a>

$`\dfrac{d}{dz}z = 1`$: the Newton quotient is $`h/h = 1`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-id" title="LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w =&gt; w) z 1">hasDeriv_id</a> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="w : C">w</span>) <span title="z : C">z</span> 1 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w) z 1</i>
  refine (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> _ _ 1).congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> <span title="hh : h ∈ {h | h ≠ 0}">hh</span> _ =&gt; ?_
  <i>-- z h : C</i>
  <i>-- hh : h ∈ {h | h ≠ 0}</i>
  <i>-- x✝ : cabs (h - 0) &lt; 1</i>
  <i>-- ⊢ 1 = newtonQuot (fun w =&gt; w) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>, <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hh : h ∈ {h | h ≠ 0}">hh</span>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ 1 = (z + h - z) * inv h</i>
  <i>-- after rewriting with `add_sub_cancel_left`:</i>
  <i>--   ⊢ 1 = h * inv h</i>
  <i>-- after rewriting with `mul_inv hh`:</i>
  <i>--   ⊢ 1 = 1</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w")<br>**Used by:** [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))"), [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

<a id="decl-hasderiv-pow"></a>

$`\dfrac{d}{dz}z^n = nz^{n-1}`$, "from the formula for a product and induction".

<pre>
<b>theorem</b> <a href="#decl-hasderiv-pow" title="LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">hasDeriv_pow</a> (<span title="n : ℕ">n</span> : ℕ) (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="w : C">w</span> ^ <span title="n : ℕ">n</span>) <span title="z : C">z</span> (<span title="n : ℕ">n</span> * <span title="z : C">z</span> ^ (<span title="n : ℕ">n</span> - 1)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- z : C</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))</i>
  induction <span title="n : ℕ">n</span> <b>with</b>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt;
    simpa only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407" title="pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1">pow_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Cast/Defs.lean#L80" title="Nat.cast_zero {R : Type u_1} [AddMonoidWithOne R] : ↑0 = 0">Nat.cast_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L40" title="MulZeroClass.zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0">zero_mul</a>] using <a href="#decl-hasderiv-const" title="LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x =&gt; c) z 0">hasDeriv_const</a> (1 : <span title="C : Type u_1">C</span>) <span title="z : C">z</span>
    <i>-- ✓ goal closed</i>
  | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="n : ℕ">n</span> <span title="ih : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">ih</span> =&gt;
    <b>have</b> <span title="h : HasDeriv (fun w =&gt; w ^ n * w) z (↑n * z ^ (n - 1) * z + z ^ n * 1)">h</span> := <span title="ih : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">ih</span>.mul (<a href="#decl-hasderiv-id" title="LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w =&gt; w) z 1">hasDeriv_id</a> <span title="z : C">z</span>)
    <i>-- case succ</i>
    <i>-- h : HasDeriv (fun w =&gt; w ^ n * w) z (↑n * z ^ (n - 1) * z + z ^ n * 1)</i>
    <i>-- ⊢ HasDeriv (fun w =&gt; w ^ (n + 1)) z (↑(n + 1) * z ^ (n + 1 - 1))</i>
    simp only [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L411" title="pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a">pow_succ</a>] <b>at</b> <span title="h : HasDeriv (fun w =&gt; w ^ n * w) z (↑n * z ^ (n - 1) * z + z ^ n * 1)">h</span>
    <i>-- case succ</i>
    <i>-- h : HasDeriv (fun w =&gt; w ^ (n + 1)) z (↑n * z ^ (n - 1) * z + z ^ n * 1)</i>
    <i>-- ⊢ HasDeriv (fun w =&gt; w ^ (n + 1)) z (↑(n + 1) * z ^ (n + 1 - 1))</i>
    convert <span title="h : HasDeriv (fun w =&gt; w ^ (n + 1)) z (↑n * z ^ (n - 1) * z + z ^ n * 1)">h</span> using 1
    <i>-- ⊢ ↑(n + 1) * z ^ (n + 1 - 1) = ↑n * z ^ (n - 1) * z + z ^ n * 1</i>
    <i>-- (n+1) z^n = n z^(n-1) · z + z^n</i>
    rw [<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L998" title="Nat.add_sub_cancel (n m : ℕ) : n + m - m = n">Nat.add_sub_cancel</a>]
    <i>-- ⊢ ↑(n + 1) * z ^ n = ↑n * z ^ (n - 1) * z + z ^ n * 1</i>
    cases <span title="n : ℕ">n</span> <b>with</b>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1364" title="Nat.zero : ℕ">zero</a> =&gt; simp
              <i>-- ✓ goal closed</i>
    | <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1371" title="Nat.succ (n : ℕ) : ℕ">succ</a> <span title="m : ℕ">m</span> =&gt;
      rw [<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L998" title="Nat.add_sub_cancel (n m : ℕ) : n + m - m = n">Nat.add_sub_cancel</a>]
      <i>-- case succ</i>
      <i>-- ⊢ ↑(m + 1 + 1) * z ^ (m + 1) = ↑(m + 1) * z ^ m * z + z ^ (m + 1) * 1</i>
      push_cast
      <i>-- case succ</i>
      <i>-- ⊢ (↑m + 1 + 1) * z ^ (m + 1) = (↑m + 1) * z ^ m * z + z ^ (m + 1) * 1</i>
      ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1")<br>**Used by:** [`hasDeriv_inv_pow`](#decl-hasderiv-inv-pow "LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w => inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))"), [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))")</sub>

<a id="decl-hasderiv-inv-pow"></a>

"The rule for a quotient also shows that this formula remains valid when $`n`$ is a
negative integer": $`\dfrac{d}{dz}z^{-n} = -nz^{-n-1}`$ for $`z \neq 0`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-inv-pow" title="LangComplex.hasDeriv_inv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) {z : C} (hz : z ≠ 0) : HasDeriv (fun w =&gt; inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))">hasDeriv_inv_pow</a> (<span title="n : ℕ">n</span> : ℕ) {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="w : C">w</span> ^ <span title="n : ℕ">n</span>)) <span title="z : C">z</span> (-<span title="n : ℕ">n</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="z : C">z</span> ^ (<span title="n : ℕ">n</span> + 1))) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- n : ℕ</i>
  <i>-- z : C</i>
  <i>-- hz : z ≠ 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))</i>
  <b>have</b> <span title="h : HasDeriv (fun w =&gt; inv (w ^ n)) z (-(↑n * z ^ (n - 1)) * inv ((z ^ n) ^ 2))">h</span> := (<a href="#decl-hasderiv-pow" title="LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">hasDeriv_pow</a> <span title="n : ℕ">n</span> <span title="z : C">z</span>).recip (<a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> <span title="n : ℕ">n</span> <span title="hz : z ≠ 0">hz</span>)
  <i>-- h : HasDeriv (fun w =&gt; inv (w ^ n)) z (-(↑n * z ^ (n - 1)) * inv ((z ^ n) ^ 2))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; inv (w ^ n)) z (-↑n * inv (z ^ (n + 1)))</i>
  convert <span title="h : HasDeriv (fun w =&gt; inv (w ^ n)) z (-(↑n * z ^ (n - 1)) * inv ((z ^ n) ^ 2))">h</span> using 1
  <i>-- ⊢ -↑n * inv (z ^ (n + 1)) = -(↑n * z ^ (n - 1)) * inv ((z ^ n) ^ 2)</i>
  <i>-- n z^(n-1) / z^(2n) = n / z^(n+1)</i>
  rcases <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L324" title="Nat.eq_zero_or_pos (n : ℕ) : n = 0 ∨ n &gt; 0">Nat.eq_zero_or_pos</a> <span title="n : ℕ">n</span> <b>with</b> <span title="h._@.1553483547._hygCtx._hyg.108 : n = 0">rfl</span> | <span title="hn : n &gt; 0">hn</span>
  <i>-- case inl</i>
  <i>-- h : HasDeriv (fun w =&gt; inv (w ^ 0)) z (-(↑0 * z ^ (0 - 1)) * inv ((z ^ 0) ^ 2))</i>
  <i>-- ⊢ -↑0 * inv (z ^ (0 + 1)) = -(↑0 * z ^ (0 - 1)) * inv ((z ^ 0) ^ 2)</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- hn : n &gt; 0</i>
  <i>-- ⊢ -↑n * inv (z ^ (n + 1)) = -(↑n * z ^ (n - 1)) * inv ((z ^ n) ^ 2)</i>
  · simp
    <i>-- ✓ goal closed</i>
  · obtain ⟨<span title="m : ℕ">m</span>, <span title="h._@.1553483547._hygCtx._hyg.120 : n = 0 + m + 1">rfl</span>⟩ := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Lemmas.lean#L383" title="Nat.exists_eq_add_of_lt {m n : ℕ} (h : m &lt; n) : ∃ k, n = m + k + 1">Nat.exists_eq_add_of_lt</a> <span title="hn : n &gt; 0">hn</span>
    <i>-- case inr</i>
    <i>-- m : ℕ</i>
    <i>-- h :</i>
    <i>--   HasDeriv (fun w =&gt; inv (w ^ (0 + m + 1))) z</i>
    <i>--     (-(↑(0 + m + 1) * z ^ (0 + m + 1 - 1)) * inv ((z ^ (0 + m + 1)) ^ 2))</i>
    <i>-- hn : 0 + m + 1 &gt; 0</i>
    <i>-- ⊢ -↑(0 + m + 1) * inv (z ^ (0 + m + 1 + 1)) =</i>
    <i>--     -(↑(0 + m + 1) * z ^ (0 + m + 1 - 1)) * inv ((z ^ (0 + m + 1)) ^ 2)</i>
    simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L90" title="zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a">zero_add</a>, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L998" title="Nat.add_sub_cancel (n m : ℕ) : n + m - m = n">Nat.add_sub_cancel</a>]
    <i>-- case inr</i>
    <i>-- ⊢ -↑(m + 1) * inv (z ^ (m + 1 + 1)) = -(↑(m + 1) * z ^ m) * inv ((z ^ (m + 1)) ^ 2)</i>
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L285" title="neg_mul {α : Type u} [Mul α] [HasDistribNeg α] (a b : α) : -a * b = -(a * b)">neg_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L285" title="neg_mul {α : Type u} [Mul α] [HasDistribNeg α] (a b : α) : -a * b = -(a * b)">neg_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>]
    <i>-- after rewriting with `neg_mul`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ -(↑(m + 1) * inv (z ^ (m + 1 + 1))) = -(↑(m + 1) * z ^ m) * inv ((z ^ (m + 1)) ^ 2)</i>
    <i>-- after rewriting with `neg_mul`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ -(↑(m + 1) * inv (z ^ (m + 1 + 1))) = -(↑(m + 1) * z ^ m * inv ((z ^ (m + 1)) ^ 2))</i>
    <i>-- after rewriting with `mul_assoc`:</i>
    <i>--   case inr</i>
    <i>--   ⊢ -(↑(m + 1) * inv (z ^ (m + 1 + 1))) = -(↑(m + 1) * (z ^ m * inv ((z ^ (m + 1)) ^ 2)))</i>
    congr 2
    <i>-- case inr.e_a</i>
    <i>-- ⊢ inv (z ^ (m + 1 + 1)) = z ^ m * inv ((z ^ (m + 1)) ^ 2)</i>
    <i>-- 1/z^(m+2) = z^m / (z^(m+1))²</i>
    symm
    <i>-- case inr.e_a</i>
    <i>-- ⊢ z ^ m * inv ((z ^ (m + 1)) ^ 2) = inv (z ^ (m + 1 + 1))</i>
    apply <a href="S01_Definition.md#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a>
    <i>-- case inr.e_a</i>
    <i>-- ⊢ z ^ (m + 1 + 1) * (z ^ m * inv ((z ^ (m + 1)) ^ 2)) = 1</i>
    <b>calc</b> <span title="z : C">z</span> ^ (<span title="m : ℕ">m</span> + 1 + 1) * (<span title="z : C">z</span> ^ <span title="m : ℕ">m</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> ((<span title="z : C">z</span> ^ (<span title="m : ℕ">m</span> + 1)) ^ 2))
        = <span title="z : C">z</span> ^ (2 * <span title="m : ℕ">m</span> + 2) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> ((<span title="z : C">z</span> ^ (<span title="m : ℕ">m</span> + 1)) ^ 2) := <b>by</b> ring
      _ = (<span title="z : C">z</span> ^ (<span title="m : ℕ">m</span> + 1)) ^ 2 * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> ((<span title="z : C">z</span> ^ (<span title="m : ℕ">m</span> + 1)) ^ 2) := <b>by</b> ring
      _ = 1 := <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> (<a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> 2 (<a href="#decl-mul-ne-zero" title="LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0">pow_ne_zero'</a> (<span title="m : ℕ">m</span> + 1) <span title="hz : z ≠ 0">hz</span>))
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`eq_inv`](S01_Definition.md#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z"), [`pow_ne_zero'`](#decl-mul-ne-zero "LangComplex.pow_ne_zero' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))")</sub>

**Example.** The derivative of $`z^2/(2z - 1)`$ is
```math
\frac{(2z-1)2z - 2z^2}{(2z-1)^2},
```
valid wherever $`2z - 1 \neq 0`$.

<pre>
<b>example</b> (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) (<span title="hz : 2 * z - 1 ≠ 0">hz</span> : 2 * <span title="z : C">z</span> - 1 ≠ 0) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="w : C">w</span> ^ 2 * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (2 * <span title="w : C">w</span> - 1)) <span title="z : C">z</span>
      (((2 * <span title="z : C">z</span> - 1) * (2 * <span title="z : C">z</span>) - 2 * <span title="z : C">z</span> ^ 2) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> ((2 * <span title="z : C">z</span> - 1) ^ 2)) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z : C</i>
  <i>-- hz : 2 * z - 1 ≠ 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z</i>
  <i>--     (((2 * z - 1) * (2 * z) - 2 * z ^ 2) * inv ((2 * z - 1) ^ 2))</i>
  <b>have</b> <span title="num : HasDeriv (fun w =&gt; w ^ 2) z (2 * z)">num</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="w : C">w</span> ^ 2) <span title="z : C">z</span> (2 * <span title="z : C">z</span>) := <b>by</b>
    convert <a href="#decl-hasderiv-pow" title="LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">hasDeriv_pow</a> 2 <span title="z : C">z</span> using 1
    <i>-- ⊢ 2 * z = ↑2 * z ^ (2 - 1)</i>
    norm_num
  <i>-- num : HasDeriv (fun w =&gt; w ^ 2) z (2 * z)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z</i>
  <i>--     (((2 * z - 1) * (2 * z) - 2 * z ^ 2) * inv ((2 * z - 1) ^ 2))</i>
  <b>have</b> <span title="den : HasDeriv (fun w =&gt; 2 * w - 1) z 2">den</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; 2 * <span title="w : C">w</span> - 1) <span title="z : C">z</span> 2 := <b>by</b>
    convert ((<a href="#decl-hasderiv-const" title="LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x =&gt; c) z 0">hasDeriv_const</a> 2 <span title="z : C">z</span>).mul (<a href="#decl-hasderiv-id" title="LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w =&gt; w) z 1">hasDeriv_id</a> <span title="z : C">z</span>)).add (<a href="#decl-hasderiv-const" title="LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x =&gt; c) z 0">hasDeriv_const</a> (-1) <span title="z : C">z</span>) using 1
    <i>-- case e'_5</i>
    <i>-- ⊢ (fun w =&gt; 2 * w - 1) = fun w =&gt; 2 * w + -1</i>
    <i>--</i>
    <i>-- case e'_7</i>
    <i>-- ⊢ 2 = 0 * z + 2 * 1 + 0</i>
    · ext <span title="w : C">w</span>
      <i>-- case e'_5</i>
      <i>-- w : C</i>
      <i>-- ⊢ 2 * w - 1 = 2 * w + -1</i>
      ring
      <i>-- ✓ goal closed</i>
    · ring
  <i>-- den : HasDeriv (fun w =&gt; 2 * w - 1) z 2</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z</i>
  <i>--     (((2 * z - 1) * (2 * z) - 2 * z ^ 2) * inv ((2 * z - 1) ^ 2))</i>
  <b>have</b> <span title="this : HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z (((2 * z - 1) * (2 * z) - z ^ 2 * 2) * inv ((2 * z - 1) ^ 2))"></span>:= <a href="#decl-hasderiv-div" title="LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w =&gt; f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))">HasDeriv.div</a> <span title="num : HasDeriv (fun w =&gt; w ^ 2) z (2 * z)">num</span> <span title="den : HasDeriv (fun w =&gt; 2 * w - 1) z 2">den</span> <span title="hz : 2 * z - 1 ≠ 0">hz</span>
  <i>-- this :</i>
  <i>--   HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z</i>
  <i>--     (((2 * z - 1) * (2 * z) - z ^ 2 * 2) * inv ((2 * z - 1) ^ 2))</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z</i>
  <i>--     (((2 * z - 1) * (2 * z) - 2 * z ^ 2) * inv ((2 * z - 1) ^ 2))</i>
  convert <span title="this : HasDeriv (fun w =&gt; w ^ 2 * inv (2 * w - 1)) z (((2 * z - 1) * (2 * z) - z ^ 2 * 2) * inv ((2 * z - 1) ^ 2))">this</span> using 2
  <i>-- ⊢ (2 * z - 1) * (2 * z) - 2 * z ^ 2 = (2 * z - 1) * (2 * z) - z ^ 2 * 2</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

More generally, a quotient of polynomials $`P(z)/Q(z)`$ is differentiable wherever
$`Q(z) \neq 0`$. A polynomial is built from constants and $`z`$ by sums and products, so its
derivative exists by the rules above; we use Mathlib's polynomials, which come with the
formal derivative $`P'`$.

<a id="decl-hasderiv-polynomial"></a>

Every polynomial is differentiable, with derivative its formal derivative $`P'`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-polynomial" title="LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))">hasDeriv_polynomial</a> (<span title="P : Polynomial C">P</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L69" title="Polynomial (R : Type u_1) [Semiring R] : Type u_1">Polynomial</a> <span title="C : Type u_1">C</span>) (<span title="z : C">z</span> : <span title="C : Type u_1">C</span>) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="P : Polynomial C">P</span>.eval <span title="w : C">w</span>) <span title="z : C">z</span> (<span title="P : Polynomial C">P</span>.derivative.eval <span title="z : C">z</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- P : Polynomial C</i>
  <i>-- z : C</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))</i>
  induction <span title="P : Polynomial C">P</span> using <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L847" title="Polynomial.induction_on' {R : Type u} [Semiring R] {motive : Polynomial R → Prop} (p : Polynomial R) (add : ∀ (p q : Polynomial R), motive p → motive q → motive (p + q)) (monomial : ∀ (n : ℕ) (a : R), motive ((Polynomial.monomial n) a)) : motive p">Polynomial.induction_on'</a> <b>with</b>
  | add <span title="P : Polynomial C">P</span> <span title="Q : Polynomial C">Q</span> <span title="hP : HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))">hP</span> <span title="hQ : HasDeriv (fun w =&gt; Polynomial.eval w Q) z (Polynomial.eval z (Polynomial.derivative Q))">hQ</span> =&gt;
    simpa only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L306" title="Polynomial.eval_add {R : Type u} [Semiring R] {p q : Polynomial R} {x : R} : Polynomial.eval x (p + q) = Polynomial.eval x p + Polynomial.eval x q">Polynomial.eval_add</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L126" title="Polynomial.derivative_add {R : Type u} [Semiring R] {f g : Polynomial R} : Polynomial.derivative (f + g) = Polynomial.derivative f + Polynomial.derivative g">Polynomial.derivative_add</a>] using <span title="hP : HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))">hP</span>.add <span title="hQ : HasDeriv (fun w =&gt; Polynomial.eval w Q) z (Polynomial.eval z (Polynomial.derivative Q))">hQ</span>
    <i>-- ✓ goal closed</i>
  | monomial <span title="n : ℕ">n</span> <span title="c : C">c</span> =&gt;
    <b>have</b> <span title="h : HasDeriv (fun w =&gt; c * w ^ n) z (0 * z ^ n + c * (↑n * z ^ (n - 1)))">h</span> := (<a href="#decl-hasderiv-const" title="LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x =&gt; c) z 0">hasDeriv_const</a> <span title="c : C">c</span> <span title="z : C">z</span>).mul (<a href="#decl-hasderiv-pow" title="LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w =&gt; w ^ n) z (↑n * z ^ (n - 1))">hasDeriv_pow</a> <span title="n : ℕ">n</span> <span title="z : C">z</span>)
    <i>-- case monomial</i>
    <i>-- h : HasDeriv (fun w =&gt; c * w ^ n) z (0 * z ^ n + c * (↑n * z ^ (n - 1)))</i>
    <i>-- ⊢ HasDeriv (fun w =&gt; Polynomial.eval w ((Polynomial.monomial n) c)) z</i>
    <i>--     (Polynomial.eval z (Polynomial.derivative ((Polynomial.monomial n) c)))</i>
    simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L298" title="Polynomial.eval_monomial {R : Type u} [Semiring R] {x : R} {n : ℕ} {a : R} : Polynomial.eval x ((Polynomial.monomial n) a) = a * x ^ n">Polynomial.eval_monomial</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L80" title="Polynomial.derivative_monomial {R : Type u} [Semiring R] (a : R) (n : ℕ) : Polynomial.derivative ((Polynomial.monomial n) a) = (Polynomial.monomial (n - 1)) (a * ↑n)">Polynomial.derivative_monomial</a>]
    <i>-- case monomial</i>
    <i>-- ⊢ HasDeriv (fun w =&gt; c * w ^ n) z (c * ↑n * z ^ (n - 1))</i>
    convert <span title="h : HasDeriv (fun w =&gt; c * w ^ n) z (0 * z ^ n + c * (↑n * z ^ (n - 1)))">h</span> using 1
    <i>-- ⊢ c * ↑n * z ^ (n - 1) = 0 * z ^ n + c * (↑n * z ^ (n - 1))</i>
    ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`add`](#decl-hasderiv-add "LangComplex.HasDeriv.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w + g w) z (a + b)"), [`mul`](#decl-hasderiv-mul "LangComplex.HasDeriv.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) : HasDeriv (fun w => f w * g w) z (a * g z + f z * b)"), [`hasDeriv_const`](#decl-hasderiv-const "LangComplex.hasDeriv_const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c z : C) : HasDeriv (fun x => c) z 0"), [`hasDeriv_pow`](#decl-hasderiv-pow "LangComplex.hasDeriv_pow {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (↑n * z ^ (n - 1))")<br>**Used by:** [`differentiable_rational`](#decl-differentiable-rational "LangComplex.differentiable_rational {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P Q : Polynomial C) {z : C} (hQ : Polynomial.eval z Q ≠ 0) : ∃ a, HasDeriv (fun w => Polynomial.eval w P * inv (Polynomial.eval w Q)) z a")</sub>

<a id="decl-differentiable-rational"></a>

**Rational functions.** $`P/Q`$ is differentiable at every $`z`$ with $`Q(z) \neq 0`$.

<pre>
<b>theorem</b> <a href="#decl-differentiable-rational" title="LangComplex.differentiable_rational {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P Q : Polynomial C) {z : C} (hQ : Polynomial.eval z Q ≠ 0) : ∃ a, HasDeriv (fun w =&gt; Polynomial.eval w P * inv (Polynomial.eval w Q)) z a">differentiable_rational</a> (<span title="P : Polynomial C">P</span> <span title="Q : Polynomial C">Q</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L69" title="Polynomial (R : Type u_1) [Semiring R] : Type u_1">Polynomial</a> <span title="C : Type u_1">C</span>) {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hQ : Polynomial.eval z Q ≠ 0">hQ</span> : <span title="Q : Polynomial C">Q</span>.eval <span title="z : C">z</span> ≠ 0) :
    ∃ <span title="a : C">a</span>, <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="P : Polynomial C">P</span>.eval <span title="w : C">w</span> * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<span title="Q : Polynomial C">Q</span>.eval <span title="w : C">w</span>)) <span title="z : C">z</span> <span title="a : C">a</span> :=
  <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, (<a href="#decl-hasderiv-polynomial" title="LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))">hasDeriv_polynomial</a> <span title="P : Polynomial C">P</span> <span title="z : C">z</span>).div (<a href="#decl-hasderiv-polynomial" title="LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w =&gt; Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))">hasDeriv_polynomial</a> <span title="Q : Polynomial C">Q</span> <span title="z : C">z</span>) <span title="hQ : Polynomial.eval z Q ≠ 0">hQ</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
</pre>

<sub>**About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`div`](#decl-hasderiv-div "LangComplex.HasDeriv.div {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2))"), [`hasDeriv_polynomial`](#decl-hasderiv-polynomial "LangComplex.hasDeriv_polynomial {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (P : Polynomial C) (z : C) : HasDeriv (fun w => Polynomial.eval w P) z (Polynomial.eval z (Polynomial.derivative P))")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-chain-rule-pp-29-30"></a>

## The chain rule (pp. 29–30)

"Again the proof is the same as in calculus, and depends on expressing differentiability
by an equivalent property not involving denominators."

<a id="decl-hasderiv-iff-exists-phi"></a>

**Differentiability without denominators.** $`f'(z) = a`$ if and only if there is a
function $`\varphi`$ with $`\varphi(0) = 0`$,
```math
f(z+h) - f(z) = ah + h\varphi(h) \quad\text{for all } h, \qquad\text{and}\qquad
\lim_{h\to0}\varphi(h) = 0.
```

*Proof (Lang).* Given $`f'(z) = a`$, let $`\varphi(h)`$ be the Newton quotient minus $`a`$, and
$`\varphi(0) = 0`$. Conversely, dividing by $`h`$ shows that the Newton quotient is
$`a + \varphi(h)`$, which tends to $`a`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-iff-exists-phi" title="LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0">hasDeriv_iff_exists_phi</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="z : C">z</span> <span title="a : C">a</span> : <span title="C : Type u_1">C</span>) :
    <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span> ↔ ∃ <span title="φ : C → C">φ</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>, <span title="φ : C → C">φ</span> 0 = 0 ∧ (∀ <span title="h : C">h</span>, <span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> = <span title="a : C">a</span> * <span title="h : C">h</span> + <span title="h : C">h</span> * <span title="φ : C → C">φ</span> <span title="h : C">h</span>) ∧
      <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> <span title="φ : C → C">φ</span> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L210" title="Set.univ {α : Type u} : Set α">Set.univ</a> 0 0 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- z a : C</i>
  <i>-- ⊢ HasDeriv f z a ↔</i>
  <i>--     ∃ φ,</i>
  <i>--       φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0</i>
  classical
  constructor
  <i>-- case mp</i>
  <i>-- ⊢ HasDeriv f z a →</i>
  <i>--     ∃ φ,</i>
  <i>--       φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0</i>
  <i>--</i>
  <i>-- case mpr</i>
  <i>-- ⊢ (∃ φ,</i>
  <i>--       φ 0 = 0 ∧</i>
  <i>--         (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0) →</i>
  <i>--     HasDeriv f z a</i>
  · intro <span title="hf : HasDeriv f z a">hf</span>
    <i>-- case mp</i>
    <i>-- hf : HasDeriv f z a</i>
    <i>-- ⊢ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0</i>
    refine ⟨<b>fun</b> <span title="h : C">h</span> =&gt; <b>if</b> <span title="h : C">h</span> = 0 <b>then</b> 0 <b>else</b> <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="h : C">h</span> - <span title="a : C">a</span>, <b>by</b> simp only [↓<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean#L15" title="reduceIte : Lean.Meta.Simp.Simproc">reduceIte</a>],
      <b>fun</b> <span title="h : C">h</span> =&gt; ?_, ?_⟩
    <i>-- case mp.refine_1</i>
    <i>-- h : C</i>
    <i>-- ⊢ f (z + h) - f z = a * h + h * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h</i>
    <i>--</i>
    <i>-- case mp.refine_2</i>
    <i>-- ⊢ HasLimit (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) Set.univ 0 0</i>
    · by_cases <span title="h0 : h = 0">h0</span> : <span title="h : C">h</span> = 0
      <i>-- case pos</i>
      <i>-- h0 : h = 0</i>
      <i>-- ⊢ f (z + h) - f z = a * h + h * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h</i>
      <i>--</i>
      <i>-- case neg</i>
      <i>-- h0 : ¬h = 0</i>
      <i>-- ⊢ f (z + h) - f z = a * h + h * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h</i>
      · rw [<span title="h0 : h = 0">h0</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L40" title="MulZeroClass.zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0">zero_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>]
        <i>-- after rewriting with `h0`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ f (z + 0) - f z = a * 0 + 0 * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) 0</i>
        <i>-- after rewriting with `add_zero`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ f z - f z = a * 0 + 0 * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) 0</i>
        <i>-- after rewriting with `sub_self`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ 0 = a * 0 + 0 * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) 0</i>
        <i>-- after rewriting with `mul_zero`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ 0 = 0 + 0 * (fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) 0</i>
        <i>-- after rewriting with `zero_mul`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ 0 = 0 + 0</i>
        <i>-- after rewriting with `add_zero`:</i>
        <i>--   case pos</i>
        <i>--   ⊢ 0 = 0</i>
        <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
      · simp only [<span title="h0 : ¬h = 0">h0</span>, ↓<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean#L15" title="reduceIte : Lean.Meta.Simp.Simproc">reduceIte</a>]
        <i>-- case neg</i>
        <i>-- ⊢ f (z + h) - f z = a * h + h * (newtonQuot f z h - a)</i>
        rw [<a href="#decl-newtonquot-mul" title="LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h">newtonQuot_mul</a> <span title="h0 : ¬h = 0">h0</span> (f := <span title="f : C → C">f</span>)]
        <i>-- case neg</i>
        <i>-- ⊢ f z + newtonQuot f z h * h - f z = a * h + h * (newtonQuot f z h - a)</i>
        ring
        <i>-- ✓ goal closed</i>
    · intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.refine_2</i>
      <i>-- ε : ℝ</i>
      <i>-- hε : ε &gt; 0</i>
      <i>-- ⊢ ∃ δ &gt; 0,</i>
      <i>--     ∀ z_1 ∈ Set.univ,</i>
      <i>--       cabs (z_1 - 0) &lt; δ →</i>
      <i>--         cabs ((fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) z_1 - 0) &lt; ε</i>
      obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - a) &lt; ε">hfδ</span>⟩ := <span title="hf : HasDeriv f z a">hf</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
      <i>-- case mp.refine_2</i>
      <i>-- δ : ℝ</i>
      <i>-- hδ : δ &gt; 0</i>
      <i>-- hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - a) &lt; ε</i>
      <i>-- ⊢ ∃ δ &gt; 0,</i>
      <i>--     ∀ z_1 ∈ Set.univ,</i>
      <i>--       cabs (z_1 - 0) &lt; δ →</i>
      <i>--         cabs ((fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) z_1 - 0) &lt; ε</i>
      refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : C">h</span> _ <span title="hh : cabs (h - 0) &lt; δ">hh</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
      <i>-- case mp.refine_2</i>
      <i>-- h : C</i>
      <i>-- x✝ : h ∈ Set.univ</i>
      <i>-- hh : cabs (h - 0) &lt; δ</i>
      <i>-- ⊢ cabs ((fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h - 0) &lt; ε</i>
      by_cases <span title="h0 : h = 0">h0</span> : <span title="h : C">h</span> = 0
      <i>-- case pos</i>
      <i>-- h0 : h = 0</i>
      <i>-- ⊢ cabs ((fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h - 0) &lt; ε</i>
      <i>--</i>
      <i>-- case neg</i>
      <i>-- h0 : ¬h = 0</i>
      <i>-- ⊢ cabs ((fun h =&gt; if h = 0 then 0 else newtonQuot f z h - a) h - 0) &lt; ε</i>
      · simp only [<span title="h0 : h = 0">h0</span>, ↓<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean#L15" title="reduceIte : Lean.Meta.Simp.Simproc">reduceIte</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
        <i>-- case pos</i>
        <i>-- ⊢ 0 &lt; ε</i>
        exact <span title="hε : ε &gt; 0">hε</span>
        <i>-- ✓ goal closed</i>
      · simp only [<span title="h0 : ¬h = 0">h0</span>, ↓<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean#L15" title="reduceIte : Lean.Meta.Simp.Simproc">reduceIte</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>]
        <i>-- case neg</i>
        <i>-- ⊢ cabs (newtonQuot f z h - a) &lt; ε</i>
        exact <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - a) &lt; ε">hfδ</span> <span title="h : C">h</span> <span title="h0 : ¬h = 0">h0</span> <span title="hh : cabs (h - 0) &lt; δ">hh</span>
        <i>-- ✓ goal closed</i>
  · rintro ⟨<span title="φ : C → C">φ</span>, -, <span title="hφ : ∀ (h : C), f (z + h) - f z = a * h + h * φ h">hφ</span>, <span title="hlim : HasLimit φ Set.univ 0 0">hlim</span>⟩
    <i>-- case mpr</i>
    <i>-- φ : C → C</i>
    <i>-- hφ : ∀ (h : C), f (z + h) - f z = a * h + h * φ h</i>
    <i>-- hlim : HasLimit φ Set.univ 0 0</i>
    <i>-- ⊢ HasDeriv f z a</i>
    <b>have</b> <span title="this : HasLimit (fun z =&gt; a + φ z) {h | h ≠ 0} 0 (a + 0)"></span>:= (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 <span title="a : C">a</span>).add (<span title="hlim : HasLimit φ Set.univ 0 0">hlim</span>.mono (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L591" title="Set.subset_univ {α : Type u} (s : Set α) : s ⊆ Set.univ">Set.subset_univ</a> _))
    <i>-- case mpr</i>
    <i>-- this : HasLimit (fun z =&gt; a + φ z) {h | h ≠ 0} 0 (a + 0)</i>
    <i>-- ⊢ HasDeriv f z a</i>
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="this : HasLimit (fun z =&gt; a + φ z) {h | h ≠ 0} 0 (a + 0)">this</span>
    <i>-- case mpr</i>
    <i>-- this : HasLimit (fun z =&gt; a + φ z) {h | h ≠ 0} 0 a</i>
    <i>-- ⊢ HasDeriv f z a</i>
    refine <span title="this : HasLimit (fun z =&gt; a + φ z) {h | h ≠ 0} 0 a">this</span>.congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> <span title="hh : h ∈ {h | h ≠ 0}">hh</span> _ =&gt; ?_
    <i>-- case mpr</i>
    <i>-- h : C</i>
    <i>-- hh : h ∈ {h | h ≠ 0}</i>
    <i>-- x✝ : cabs (h - 0) &lt; 1</i>
    <i>-- ⊢ a + φ h = newtonQuot f z h</i>
    rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <span title="hφ : ∀ (h : C), f (z + h) - f z = a * h + h * φ h">hφ</span> <span title="h : C">h</span>]
    <i>-- after rewriting with `newtonQuot`:</i>
    <i>--   case mpr</i>
    <i>--   ⊢ a + φ h = (f (z + h) - f z) * inv h</i>
    <i>-- after rewriting with `hφ h`:</i>
    <i>--   case mpr</i>
    <i>--   ⊢ a + φ h = (a * h + h * φ h) * inv h</i>
    <b>calc</b> <span title="a : C">a</span> + <span title="φ : C → C">φ</span> <span title="h : C">h</span> = (<span title="a : C">a</span> * <span title="h : C">h</span> + <span title="h : C">h</span> * <span title="φ : C → C">φ</span> <span title="h : C">h</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="h : C">h</span> := <b>by</b>
          rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L97" title="add_mul {R : Type v} [Mul R] [Add R] [RightDistribClass R] (a b c : R) : (a + b) * c = a * c + b * c">add_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>, <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hh : h ∈ {h | h ≠ 0}">hh</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L268" title="mul_comm {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a">mul_comm</a> <span title="h : C">h</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166" title="mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)">mul_assoc</a>, <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hh : h ∈ {h | h ≠ 0}">hh</span>]; ring
          <i>-- after rewriting with `add_mul`:</i>
          <i>--   ⊢ a + φ h = a * h * inv h + h * φ h * inv h</i>
          <i>-- after rewriting with `mul_assoc`:</i>
          <i>--   ⊢ a + φ h = a * (h * inv h) + h * φ h * inv h</i>
          <i>-- after rewriting with `mul_inv hh`:</i>
          <i>--   ⊢ a + φ h = a * 1 + h * φ h * inv h</i>
          <i>-- after rewriting with `mul_comm h`:</i>
          <i>--   ⊢ a + φ h = a * 1 + φ h * h * inv h</i>
          <i>-- after rewriting with `mul_assoc`:</i>
          <i>--   ⊢ a + φ h = a * 1 + φ h * (h * inv h)</i>
          <i>-- after rewriting with `mul_inv hh`:</i>
          <i>--   ⊢ a + φ h = a * 1 + φ h * 1</i>
      _ = _ := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasLimit`](S04_LimitsAndCompactSets.md#decl-haslimit "LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop"), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`mono`](#decl-haslimit-mono "LangComplex.HasLimit.mono {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {S T : Set C} {α w : C} (h : HasLimit f S α w) (hTS : T ⊆ S) : HasLimit f T α w"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`add`](#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`newtonQuot_mul`](#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h")<br>**Used by:** [`comp`](#decl-hasderiv-comp "LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a)")</sub>

<a id="decl-hasderiv-comp"></a>

**Chain rule.** If $`f'(z)`$ exists and $`g'(w)`$ exists at $`w = f(z)`$, then
$`(g \circ f)'(z) = g'(f(z))\,f'(z)`$.

*Proof (Lang).* Let $`k = f(z+h) - f(z)`$. By the previous theorem there is $`\psi`$ with
$`\psi(k) \to 0`$ and
```math
g(w + k) - g(w) = g'(w)k + k\psi(k).
```
Dividing by $`h`$,
```math
\frac{g(f(z+h)) - g(f(z))}{h} = g'(w)\,\frac{f(z+h) - f(z)}{h}
+ \frac{f(z+h) - f(z)}{h}\,\psi(k).
```
As $`h \to 0`$, $`k \to 0`$ by the continuity of $`f`$, so $`\psi(k) \to 0`$, and the right side
tends to $`g'(w)f'(z)`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-comp" title="LangComplex.HasDeriv.comp {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g (f z) b) : HasDeriv (fun w =&gt; g (f w)) z (b * a)">HasDeriv.comp</a> {<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="a : C">a</span> <span title="b : C">b</span> : <span title="C : Type u_1">C</span>} (<span title="hf : HasDeriv f z a">hf</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>)
    (<span title="hg : HasDeriv g (f z) b">hg</span> : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) <span title="b : C">b</span>) : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> (<b>fun</b> <span title="w : C">w</span> =&gt; <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="w : C">w</span>)) <span title="z : C">z</span> (<span title="b : C">b</span> * <span title="a : C">a</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f g : C → C</i>
  <i>-- z a b : C</i>
  <i>-- hf : HasDeriv f z a</i>
  <i>-- hg : HasDeriv g (f z) b</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  obtain ⟨<span title="ψ : C → C">ψ</span>, <span title="hψ0 : ψ 0 = 0">hψ0</span>, <span title="hψ : ∀ (h : C), g (f z + h) - g (f z) = b * h + h * ψ h">hψ</span>, <span title="hψlim : HasLimit ψ Set.univ 0 0">hψlim</span>⟩ := (<a href="#decl-hasderiv-iff-exists-phi" title="LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0">hasDeriv_iff_exists_phi</a> <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) <span title="b : C">b</span>).mp <span title="hg : HasDeriv g (f z) b">hg</span>
  <i>-- ψ : C → C</i>
  <i>-- hψ0 : ψ 0 = 0</i>
  <i>-- hψ : ∀ (h : C), g (f z + h) - g (f z) = b * h + h * ψ h</i>
  <i>-- hψlim : HasLimit ψ Set.univ 0 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  <i>-- k(h) → 0 as h → 0</i>
  <b>have</b> <span title="hk : HasLimit (fun h =&gt; f (z + h) - f z) {h | h ≠ 0} 0 0">hk</span> : <a href="S04_LimitsAndCompactSets.md#decl-haslimit" title="LangComplex.HasLimit {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α w : C) : Prop">HasLimit</a> (<b>fun</b> <span title="h : C">h</span> =&gt; <span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>) {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0} 0 0 := <b>by</b>
    <b>have</b> <span title="this : HasLimit (fun z_1 =&gt; f (z + z_1) + -f z) {h | h ≠ 0} 0 (f z + -f z)"></span>:= (<span title="hf : HasDeriv f z a">hf</span>.tendsto {<span title="h : C">h</span> | <span title="h : C">h</span> ≠ 0}).add (<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 (-<span title="f : C → C">f</span> <span title="z : C">z</span>))
    <i>-- this : HasLimit (fun z_1 =&gt; f (z + z_1) + -f z) {h | h ≠ 0} 0 (f z + -f z)</i>
    <i>-- ⊢ HasLimit (fun h =&gt; f (z + h) - f z) {h | h ≠ 0} 0 0</i>
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L61" title="add_neg_cancel {G : Type u_1} [AddGroup G] (a : G) : a + -a = 0">add_neg_cancel</a>] <b>at</b> <span title="this : HasLimit (fun z_1 =&gt; f (z + z_1) + -f z) {h | h ≠ 0} 0 (f z + -f z)">this</span>
    <i>-- this : HasLimit (fun z_1 =&gt; f (z + z_1) + -f z) {h | h ≠ 0} 0 0</i>
    <i>-- ⊢ HasLimit (fun h =&gt; f (z + h) - f z) {h | h ≠ 0} 0 0</i>
    simpa only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L240" title="sub_eq_add_neg {G : Type u_1} [SubNegMonoid G] (a b : G) : a - b = a + -b">sub_eq_add_neg</a>] using <span title="this : HasLimit (fun z_1 =&gt; f (z + z_1) + -f z) {h | h ≠ 0} 0 0">this</span>
  <i>-- hk : HasLimit (fun h =&gt; f (z + h) - f z) {h | h ≠ 0} 0 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  <i>-- so ψ(k(h)) → ψ(0) = 0</i>
  <b>have</b> <span title="hψc : ContinuousAt' ψ Set.univ 0">hψc</span> : <a href="S04_LimitsAndCompactSets.md#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a> <span title="ψ : C → C">ψ</span> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L210" title="Set.univ {α : Type u} : Set α">Set.univ</a> 0 := <b>by</b>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-continuousat" title="LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop">ContinuousAt'</a>, <span title="hψ0 : ψ 0 = 0">hψ0</span>]
    <i>-- after rewriting with `ContinuousAt'`:</i>
    <i>--   ⊢ HasLimit ψ Set.univ 0 (ψ 0)</i>
    <i>-- after rewriting with `hψ0`:</i>
    <i>--   ⊢ HasLimit ψ Set.univ 0 0</i>
    exact <span title="hψlim : HasLimit ψ Set.univ 0 0">hψlim</span>
  <i>-- hψc : ContinuousAt' ψ Set.univ 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  <b>have</b> <span title="hψk : HasLimit (fun z_1 =&gt; ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (ψ 0)">hψk</span> := <span title="hk : HasLimit (fun h =&gt; f (z + h) - f z) {h | h ≠ 0} 0 0">hk</span>.comp_continuousAt <span title="hψc : ContinuousAt' ψ Set.univ 0">hψc</span> (<b>fun</b> _ _ =&gt; <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L105" title="Set.mem_univ {α : Type u} (x : α) : x ∈ Set.univ">Set.mem_univ</a> _)
  <i>-- hψk : HasLimit (fun z_1 =&gt; ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (ψ 0)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  rw [<span title="hψ0 : ψ 0 = 0">hψ0</span>] <b>at</b> <span title="hψk : HasLimit (fun z_1 =&gt; ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (ψ 0)">hψk</span>
  <i>-- hψk : HasLimit (fun z_1 =&gt; ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 0</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  <b>have</b> <span title="lim : HasLimit (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (b * a + a * 0)">lim</span> := ((<a href="#decl-haslimit-const" title="LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x =&gt; c) S α c">HasLimit.const</a> {<span title="h : C">h</span> : <span title="C : Type u_1">C</span> | <span title="h : C">h</span> ≠ 0} 0 <span title="b : C">b</span>).mul <span title="hf : HasDeriv f z a">hf</span>).add (<a href="#decl-haslimit-mul" title="LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z =&gt; f z * g z) S α (v * w)">HasLimit.mul</a> <span title="hf : HasDeriv f z a">hf</span> <span title="hψk : HasLimit (fun z_1 =&gt; ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 0">hψk</span>)
  <i>-- lim :</i>
  <i>--   HasLimit</i>
  <i>--     (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z))</i>
  <i>--     {h | h ≠ 0} 0 (b * a + a * 0)</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="lim : HasLimit (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (b * a + a * 0)">lim</span>
  <i>-- after rewriting with `mul_zero`:</i>
  <i>--   lim :</i>
  <i>--     HasLimit</i>
  <i>--       (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z))</i>
  <i>--       {h | h ≠ 0} 0 (b * a + 0)</i>
  <i>--   ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   lim :</i>
  <i>--     HasLimit</i>
  <i>--       (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z))</i>
  <i>--       {h | h ≠ 0} 0 (b * a)</i>
  <i>--   ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  refine <span title="lim : HasLimit (fun z_1 =&gt; b * newtonQuot f z z_1 + newtonQuot f z z_1 * ψ (f (z + z_1) - f z)) {h | h ≠ 0} 0 (b * a)">lim</span>.congr <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L64" title="one_pos {α : Type u_1} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero 1] : 0 &lt; 1">one_pos</a> <b>fun</b> <span title="h : C">h</span> _ _ =&gt; ?_
  <i>-- h : C</i>
  <i>-- x✝¹ : h ∈ {h | h ≠ 0}</i>
  <i>-- x✝ : cabs (h - 0) &lt; 1</i>
  <i>-- ⊢ b * newtonQuot f z h + newtonQuot f z h * ψ (f (z + h) - f z) =</i>
  <i>--     newtonQuot (fun w =&gt; g (f w)) z h</i>
  <i>-- with k = f(z+h) - f(z): g(w + k) - g(w) = g'(w)k + kψ(k)</i>
  <b>have</b> <span title="step : g (f (z + h)) - g (f z) = b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)">step</span> : <span title="g : C → C">g</span> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>)) - <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) =
      <span title="b : C">b</span> * (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>) + (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>) * <span title="ψ : C → C">ψ</span> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>) := <b>by</b>
    <b>have</b> <span title="this : g (f z + (f (z + h) - f z)) - g (f z) = b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)"></span>:= <span title="hψ : ∀ (h : C), g (f z + h) - g (f z) = b * h + h * ψ h">hψ</span> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="h : C">h</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span>)
    <i>-- this :</i>
    <i>--   g (f z + (f (z + h) - f z)) - g (f z) =</i>
    <i>--     b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)</i>
    <i>-- ⊢ g (f (z + h)) - g (f z) =</i>
    <i>--     b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)</i>
    rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L961" title="add_sub_cancel {G : Type u_3} [AddCommGroup G] (a b : G) : a + (b - a) = b">add_sub_cancel</a>] <b>at</b> <span title="this : g (f z + (f (z + h) - f z)) - g (f z) = b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)">this</span>
  <i>-- step :</i>
  <i>--   g (f (z + h)) - g (f z) =</i>
  <i>--     b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)</i>
  <i>-- ⊢ b * newtonQuot f z h + newtonQuot f z h * ψ (f (z + h) - f z) =</i>
  <i>--     newtonQuot (fun w =&gt; g (f w)) z h</i>
  rw [<a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>, <span title="step : g (f (z + h)) - g (f z) = b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)">step</span>]
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ b * ((f (z + h) - f z) * inv h) + (f (z + h) - f z) * inv h * ψ (f (z + h) - f z) =</i>
  <i>--       newtonQuot (fun w =&gt; g (f w)) z h</i>
  <i>-- after rewriting with `newtonQuot`:</i>
  <i>--   ⊢ b * ((f (z + h) - f z) * inv h) + (f (z + h) - f z) * inv h * ψ (f (z + h) - f z) =</i>
  <i>--       (g (f (z + h)) - g (f z)) * inv h</i>
  <i>-- after rewriting with `step`:</i>
  <i>--   ⊢ b * ((f (z + h) - f z) * inv h) + (f (z + h) - f z) * inv h * ψ (f (z + h) - f z) =</i>
  <i>--       (b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z)) * inv h</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Unfolds:** [`ContinuousAt'`](S04_LimitsAndCompactSets.md#decl-continuousat "LangComplex.ContinuousAt' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (S : Set C) (α : C) : Prop"), [`newtonQuot`](#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`const`](#decl-haslimit-const "LangComplex.HasLimit.const {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (S : Set C) (α c : C) : HasLimit (fun x => c) S α c"), [`congr`](#decl-haslimit-congr "LangComplex.HasLimit.congr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w) {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) : HasLimit g S α w"), [`add`](#decl-haslimit-add "LangComplex.HasLimit.add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w)"), [`mul`](#decl-haslimit-mul "LangComplex.HasLimit.mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v) (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w)"), [`comp_continuousAt`](#decl-haslimit-comp-continuousat "LangComplex.HasLimit.comp_continuousAt {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f g : C → C} {S T : Set C} {α v : C} (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) : HasLimit (fun z => g (f z)) S α (g v)"), [`tendsto`](#decl-hasderiv-tendsto "LangComplex.HasDeriv.tendsto {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) : HasLimit (fun h => f (z + h)) S 0 (f z)"), [`hasDeriv_iff_exists_phi`](#decl-hasderiv-iff-exists-phi "LangComplex.hasDeriv_iff_exists_phi {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : HasDeriv f z a ↔ ∃ φ, φ 0 = 0 ∧ (∀ (h : C), f (z + h) - f z = a * h + h * φ h) ∧ HasLimit φ Set.univ 0 0")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="holomorphic-functions-pp-30-31"></a>

## Holomorphic functions (pp. 30–31)

<a id="decl-holomorphic"></a>

$`f`$ is **holomorphic** on $`U`$ if it is differentiable at every point of $`U`$. (Lang
takes $`U`$ open; we state that separately where it is needed.)

<pre>
<b>def</b> <a href="#decl-holomorphic" title="LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop">Holomorphic</a> (<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="U : Set C">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := ∀ <span title="z : C">z</span> ∈ <span title="U : Set C">U</span>, ∃ <span title="a : C">a</span>, <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="a : C">a</span>
</pre>

<sub>**Built from:** [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop")<br>**Used to build:** [`IsHolomorphicIso`](#decl-isholomorphiciso "LangComplex.IsHolomorphicIso {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U V : Set C) : Prop") · **Results about it:** [`holomorphic_of_cauchy_riemann`](S06_CauchyRiemann.md#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<a id="decl-isholomorphiciso"></a>

A **holomorphic isomorphism** $`f : U \to V`$ between open sets: $`f`$ is holomorphic and
has a holomorphic inverse $`g : V \to U`$, that is, $`g \circ f = \mathrm{id}_U`$ and
$`f \circ g = \mathrm{id}_V`$.

<pre>
<b>def</b> <a href="#decl-isholomorphiciso" title="LangComplex.IsHolomorphicIso {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U V : Set C) : Prop">IsHolomorphicIso</a> (<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="U : Set C">U</span> <span title="V : Set C">V</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop :=
  <a href="S04_LimitsAndCompactSets.md#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> <span title="U : Set C">U</span> ∧ <a href="S04_LimitsAndCompactSets.md#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> <span title="V : Set C">V</span> ∧ <a href="#decl-holomorphic" title="LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop">Holomorphic</a> <span title="f : C → C">f</span> <span title="U : Set C">U</span> ∧ <a href="#decl-holomorphic" title="LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop">Holomorphic</a> <span title="g : C → C">g</span> <span title="V : Set C">V</span> ∧
    (∀ <span title="z : C">z</span> ∈ <span title="U : Set C">U</span>, <span title="f : C → C">f</span> <span title="z : C">z</span> ∈ <span title="V : Set C">V</span>) ∧ (∀ <span title="w : C">w</span> ∈ <span title="V : Set C">V</span>, <span title="g : C → C">g</span> <span title="w : C">w</span> ∈ <span title="U : Set C">U</span>) ∧
    (∀ <span title="z : C">z</span> ∈ <span title="U : Set C">U</span>, <span title="g : C → C">g</span> (<span title="f : C → C">f</span> <span title="z : C">z</span>) = <span title="z : C">z</span>) ∧ (∀ <span title="w : C">w</span> ∈ <span title="V : Set C">V</span>, <span title="f : C → C">f</span> (<span title="g : C → C">g</span> <span title="w : C">w</span>) = <span title="w : C">w</span>)
</pre>

<sub>**Built from:** [`IsOpenSet`](S04_LimitsAndCompactSets.md#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop"), [`Holomorphic`](#decl-holomorphic "LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop")<br>**Used to build:** [`IsHolomorphicAut`](#decl-isholomorphicaut "LangComplex.IsHolomorphicAut {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U : Set C) : Prop")</sub>

<a id="decl-isholomorphicaut"></a>

A **holomorphic automorphism** of $`U`$ is a holomorphic isomorphism of $`U`$ with
itself.

<pre>
<b>def</b> <a href="#decl-isholomorphicaut" title="LangComplex.IsHolomorphicAut {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U : Set C) : Prop">IsHolomorphicAut</a> (<span title="f : C → C">f</span> <span title="g : C → C">g</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>) (<span title="U : Set C">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) : Prop := <a href="#decl-isholomorphiciso" title="LangComplex.IsHolomorphicIso {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U V : Set C) : Prop">IsHolomorphicIso</a> <span title="f : C → C">f</span> <span title="g : C → C">g</span> <span title="U : Set C">U</span> <span title="U : Set C">U</span>
</pre>

<sub>**Built from:** [`IsHolomorphicIso`](#decl-isholomorphiciso "LangComplex.IsHolomorphicIso {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U V : Set C) : Prop")<br>**Results about it:** [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

An example that is not in Lang: $`z \mapsto 1/z`$ is a holomorphic automorphism of the
plane with $`0`$ removed, and is its own inverse.

<a id="decl-isopenset-ne-zero"></a>

The nonzero numbers form an open set: the disc of radius $`\lvert\alpha\rvert`$ around
$`\alpha \neq 0`$ does not contain $`0`$.

<pre>
<b>theorem</b> <a href="#decl-isopenset-ne-zero" title="LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}">isOpenSet_ne_zero</a> : <a href="S04_LimitsAndCompactSets.md#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | <span title="z : C">z</span> ≠ 0} := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ IsOpenSet {z | z ≠ 0}</i>
  intro <span title="α : C">α</span> <span title="hα : α ∈ {z | z ≠ 0}">hα</span>
  <i>-- α : C</i>
  <i>-- hα : α ∈ {z | z ≠ 0}</i>
  <i>-- ⊢ ∃ r &gt; 0, disc α r ⊆ {z | z ≠ 0}</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="α : C">α</span>, ?_, <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ disc α (cabs α)">hz</span> <span title="h0 : z = 0">h0</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- case refine_1</i>
  <i>-- ⊢ cabs α &gt; 0</i>
  <i>--</i>
  <i>-- case refine_2</i>
  <i>-- z : C</i>
  <i>-- hz : z ∈ disc α (cabs α)</i>
  <i>-- h0 : z = 0</i>
  <i>-- ⊢ False</i>
  · rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="α : C">α</span>).lt_or_eq <b>with</b> <span title="h : 0 &lt; cabs α">h</span> | <span title="h : 0 = cabs α">h</span>
    <i>-- case refine_1.inl</i>
    <i>-- h : 0 &lt; cabs α</i>
    <i>-- ⊢ cabs α &gt; 0</i>
    <i>--</i>
    <i>-- case refine_1.inr</i>
    <i>-- h : 0 = cabs α</i>
    <i>-- ⊢ cabs α &gt; 0</i>
    · exact <span title="h : 0 &lt; cabs α">h</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h : 0 = cabs α">h</span>.symm) <span title="hα : α ∈ {z | z ≠ 0}">hα</span>
      <i>-- ✓ goal closed</i>
  · rw [<a href="S04_LimitsAndCompactSets.md#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, <span title="h0 : z = 0">h0</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L254" title="zero_sub {G : Type u_1} [SubNegMonoid G] (a : G) : 0 - a = -a">zero_sub</a>, <a href="S01_Definition.md#decl-cabs-neg" title="LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z">cabs_neg</a>] <b>at</b> <span title="hz : z ∈ disc α (cabs α)">hz</span>
    <i>-- after rewriting with `mem_disc`:</i>
    <i>--   case refine_2</i>
    <i>--   hz : cabs (z - α) &lt; cabs α</i>
    <i>--   ⊢ False</i>
    <i>-- after rewriting with `h0`:</i>
    <i>--   case refine_2</i>
    <i>--   hz : cabs (0 - α) &lt; cabs α</i>
    <i>--   ⊢ False</i>
    <i>-- after rewriting with `zero_sub`:</i>
    <i>--   case refine_2</i>
    <i>--   hz : cabs (-α) &lt; cabs α</i>
    <i>--   ⊢ False</i>
    <i>-- after rewriting with `cabs_neg`:</i>
    <i>--   case refine_2</i>
    <i>--   hz : cabs α &lt; cabs α</i>
    <i>--   ⊢ False</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/PartialOrder.lean#L86" title="lt_irrefl {α : Type u_1} [Preorder α] (a : α) : ¬a &lt; a">lt_irrefl</a> _ <span title="hz : cabs α &lt; cabs α">hz</span>
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`IsOpenSet`](S04_LimitsAndCompactSets.md#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop") · **Uses:** [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_neg`](S01_Definition.md#decl-cabs-neg "LangComplex.cabs_neg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs (-z) = cabs z"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`mem_disc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r")<br>**Used by:** [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

<a id="decl-inv-inv"></a>

$`1/(1/z) = z`$.

<pre>
<b>theorem</b> <a href="#decl-inv-inv" title="LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z">inv_inv'</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span>} (<span title="hz : z ≠ 0">hz</span> : <span title="z : C">z</span> ≠ 0) : <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> (<a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : C">z</span>) = <span title="z : C">z</span> :=
  (<a href="S01_Definition.md#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a> (<a href="S01_Definition.md#decl-inv-mul" title="LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1">inv_mul</a> <span title="hz : z ≠ 0">hz</span>)).symm

<b>theorem</b> <a href="#decl-inv-inv" title="LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}">isHolomorphicAut_inv</a> : <a href="#decl-isholomorphicaut" title="LangComplex.IsHolomorphicAut {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U : Set C) : Prop">IsHolomorphicAut</a> <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | <span title="z : C">z</span> ≠ 0} := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- ⊢ IsHolomorphicAut inv inv {z | z ≠ 0}</i>
  <b>have</b> <span title="hol : Holomorphic inv {z | z ≠ 0}">hol</span> : <a href="#decl-holomorphic" title="LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop">Holomorphic</a> <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> {<span title="z : C">z</span> : <span title="C : Type u_1">C</span> | <span title="z : C">z</span> ≠ 0} := <b>fun</b> <span title="z : C">z</span> <span title="hz : z ∈ {z | z ≠ 0}">hz</span> =&gt;
    <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, (<a href="#decl-hasderiv-id" title="LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w =&gt; w) z 1">hasDeriv_id</a> <span title="z : C">z</span>).recip <span title="hz : z ∈ {z | z ≠ 0}">hz</span><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- hol : Holomorphic inv {z | z ≠ 0}</i>
  <i>-- ⊢ IsHolomorphicAut inv inv {z | z ≠ 0}</i>
  exact ⟨<a href="#decl-isopenset-ne-zero" title="LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}">isOpenSet_ne_zero</a>, <a href="#decl-isopenset-ne-zero" title="LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}">isOpenSet_ne_zero</a>, <span title="hol : Holomorphic inv {z | z ≠ 0}">hol</span>, <span title="hol : Holomorphic inv {z | z ≠ 0}">hol</span>, <b>fun</b> _ <span title="hz : x✝ ∈ {z | z ≠ 0}">hz</span> =&gt; <a href="#decl-mul-ne-zero" title="LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0">inv_ne_zero</a> <span title="hz : x✝ ∈ {z | z ≠ 0}">hz</span>,
    <b>fun</b> _ <span title="hw : x✝ ∈ {z | z ≠ 0}">hw</span> =&gt; <a href="#decl-mul-ne-zero" title="LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0">inv_ne_zero</a> <span title="hw : x✝ ∈ {z | z ≠ 0}">hw</span>, <b>fun</b> _ <span title="hz : x✝ ∈ {z | z ≠ 0}">hz</span> =&gt; <a href="#decl-inv-inv" title="LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z">inv_inv'</a> <span title="hz : x✝ ∈ {z | z ≠ 0}">hz</span>, <b>fun</b> _ <span title="hw : x✝ ∈ {z | z ≠ 0}">hw</span> =&gt; <a href="#decl-inv-inv" title="LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z">inv_inv'</a> <span title="hw : x✝ ∈ {z | z ≠ 0}">hw</span>⟩
  <i>-- ✓ goal closed</i>

<b>end</b> LangComplex
</pre>

<sub>`inv_inv'` **About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C") · **Uses:** [`inv_mul`](S01_Definition.md#decl-inv-mul "LangComplex.inv_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv z * z = 1"), [`eq_inv`](S01_Definition.md#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z")<br>**Used by:** [`isHolomorphicAut_inv`](#decl-inv-inv "LangComplex.isHolomorphicAut_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsHolomorphicAut inv inv {z | z ≠ 0}")</sub>

<sub>`isHolomorphicAut_inv` **About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`IsHolomorphicAut`](#decl-isholomorphicaut "LangComplex.IsHolomorphicAut {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f g : C → C) (U : Set C) : Prop") · **Uses:** [`inv_ne_zero`](#decl-mul-ne-zero "LangComplex.inv_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : inv w ≠ 0"), [`recip`](#decl-hasderiv-recip "LangComplex.HasDeriv.recip {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) : HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2))"), [`hasDeriv_id`](#decl-hasderiv-id "LangComplex.hasDeriv_id {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : HasDeriv (fun w => w) z 1"), [`isOpenSet_ne_zero`](#decl-isopenset-ne-zero "LangComplex.isOpenSet_ne_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : IsOpenSet {z | z ≠ 0}"), [`inv_inv'`](#decl-inv-inv "LangComplex.inv_inv' {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : inv (inv z) = z")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="mathlib-s-view"></a>

## Mathlib's view

Mathlib's `HasDerivAt f a z` is defined differently: through the *Fréchet derivative*, a
linear map approximating $`f`$, and with limits expressed by *filters*. For functions of
one variable it says the same thing, and Mathlib proves it in the Newton-quotient form
(`hasDerivAt_iff_tendsto_slope_zero`). So on Mathlib's ℂ our `HasDeriv` is Mathlib's
`HasDerivAt`, and every rule above is a Mathlib theorem: `HasDerivAt.add`,
`HasDerivAt.mul`, `HasDerivAt.inv`, `HasDerivAt.div`, `HasDerivAt.comp`,
`hasDerivAt_pow`, `Polynomial.hasDerivAt`. Mathlib's word for "holomorphic on an open
set $`U`$" is `DifferentiableOn ℂ f U`.

<a id="decl-inv-eq-inv"></a>

<pre>
<b>namespace</b> LangComplex

<b>theorem</b> <a href="#decl-inv-eq-inv" title="LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹">inv_eq_inv</a> {<span title="z : ℂ">z</span> : ℂ} (<span title="hz : z ≠ 0">hz</span> : <span title="z : ℂ">z</span> ≠ 0) : <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="z : ℂ">z</span> = <span title="z : ℂ">z</span>⁻¹ :=
  (<a href="S01_Definition.md#decl-eq-inv" title="LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z">eq_inv</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L228" title="mul_inv_cancel₀ {G₀ : Type u} [GroupWithZero G₀] {a : G₀} (h : a ≠ 0) : a * a⁻¹ = 1">mul_inv_cancel₀</a> <span title="hz : z ≠ 0">hz</span>)).symm

<b>theorem</b> <a href="#decl-inv-eq-inv" title="LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z">hasDeriv_iff</a> (<span title="f : ℂ → ℂ">f</span> : ℂ → ℂ) (<span title="z : ℂ">z</span> <span title="a : ℂ">a</span> : ℂ) : <a href="#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : ℂ → ℂ">f</span> <span title="z : ℂ">z</span> <span title="a : ℂ">a</span> ↔ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="f : ℂ → ℂ">f</span> <span title="a : ℂ">a</span> <span title="z : ℂ">z</span> := <b>by</b>
  <i>-- f : ℂ → ℂ</i>
  <i>-- z a : ℂ</i>
  <i>-- ⊢ HasDeriv f z a ↔ HasDerivAt f a z</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L82" title="hasDerivAt_iff_tendsto_slope_zero {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} : HasDerivAt f f' x ↔ Filter.Tendsto (fun t =&gt; t⁻¹ • (f (x + t) - f x)) (nhdsWithin 0 {0}ᶜ) (nhds f')">hasDerivAt_iff_tendsto_slope_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L864" title="Metric.tendsto_nhdsWithin_nhds {α : Type u} {β : Type v} [PseudoMetricSpace α] {s : Set α} [PseudoMetricSpace β] {f : α → β} {a : α} {b : β} : Filter.Tendsto f (nhdsWithin a s) (nhds b) ↔ ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ ⦃x : α⦄, x ∈ s → dist x a &lt; δ → dist (f x) b &lt; ε">Metric.tendsto_nhdsWithin_nhds</a>]
  <i>-- after rewriting with `hasDerivAt_iff_tendsto_slope_zero`:</i>
  <i>--   ⊢ HasDeriv f z a ↔</i>
  <i>--       Filter.Tendsto (fun t =&gt; t⁻¹ • (f (z + t) - f z)) (nhdsWithin 0 {0}ᶜ) (nhds a)</i>
  <i>-- after rewriting with `Metric.tendsto_nhdsWithin_nhds`:</i>
  <i>--   ⊢ HasDeriv f z a ↔</i>
  <i>--       ∀ ε &gt; 0,</i>
  <i>--         ∃ δ &gt; 0, ∀ ⦃x : ℂ⦄, x ∈ {0}ᶜ → dist x 0 &lt; δ → dist (x⁻¹ • (f (z + x) - f z)) a &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L291" title="forall₂_congr {α : Sort u_1} {β : α → Sort u_2} {p q : (a : α) → β a → Prop} (h : ∀ (a : α) (b : β a), p a b ↔ q a b) : (∀ (a : α) (b : β a), p a b) ↔ ∀ (a : α) (b : β a), q a b">forall₂_congr</a> <b>fun</b> <span title="ε : ℝ">ε</span> _ =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L286" title="exists_congr {α : Sort u_1} {p q : α → Prop} (h : ∀ (a : α), p a ↔ q a) : (∃ a, p a) ↔ ∃ a, q a">exists_congr</a> <b>fun</b> <span title="δ : ℝ">δ</span> =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/SimpLemmas.lean#L306" title="and_congr_right {a b c : Prop} (h : a → (b ↔ c)) : a ∧ b ↔ a ∧ c">and_congr_right</a> <b>fun</b> _ =&gt; ?_
  <i>-- ε : ℝ</i>
  <i>-- x✝¹ : ε &gt; 0</i>
  <i>-- δ : ℝ</i>
  <i>-- x✝ : δ &gt; 0</i>
  <i>-- ⊢ (∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - a) &lt; ε) ↔</i>
  <i>--     ∀ ⦃x : ℂ⦄, x ∈ {0}ᶜ → dist x 0 &lt; δ → dist (x⁻¹ • (f (z + x) - f z)) a &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/PropLemmas.lean#L283" title="forall_congr' {α : Sort u_1} {p q : α → Prop} (h : ∀ (a : α), p a ↔ q a) : (∀ (a : α), p a) ↔ ∀ (a : α), q a">forall_congr'</a> <b>fun</b> <span title="h : ℂ">h</span> =&gt; ?_
  <i>-- h : ℂ</i>
  <i>-- ⊢ h ∈ {h | h ≠ 0} → cabs (h - 0) &lt; δ → cabs (newtonQuot f z h - a) &lt; ε ↔</i>
  <i>--     h ∈ {0}ᶜ → dist h 0 &lt; δ → dist (h⁻¹ • (f (z + h) - f z)) a &lt; ε</i>
  simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L74" title="Set.mem_ofPred_eq {α : Type u} {x : α} {p : α → Prop} : (x ∈ {y | p y}) = p x">Set.mem_ofPred_eq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L112" title="Set.mem_compl_iff {α : Type u} (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s">Set.mem_compl_iff</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Insert.lean#L159" title="Set.mem_singleton_iff {α : Type u_1} {a b : α} : a ∈ {b} ↔ a = b">Set.mem_singleton_iff</a>, <a href="#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>,
    <a href="S01_Definition.md#decl-coe-eq" title="LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖">cabs_eq</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L872" title="dist_eq_norm {E : Type u_4} [SeminormedAddCommGroup E] (a b : E) : dist a b = ‖a - b‖">dist_eq_norm</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L72" title="smul_eq_mul {α : Type u_9} [Mul α] (a b : α) : a • b = a * b">smul_eq_mul</a>]
  <i>-- ⊢ h ≠ 0 → ‖h - 0‖ &lt; δ → ‖(f (z + h) - f z) * inv h - a‖ &lt; ε ↔</i>
  <i>--     ¬h = 0 → ‖h - 0‖ &lt; δ → ‖h⁻¹ * (f (z + h) - f z) - a‖ &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L1769" title="imp_congr_right {a b c : Prop} (h : a → (b ↔ c)) : a → b ↔ a → c">imp_congr_right</a> <b>fun</b> <span title="hh : h ≠ 0">hh</span> =&gt; ?_
  <i>-- hh : h ≠ 0</i>
  <i>-- ⊢ ‖h - 0‖ &lt; δ → ‖(f (z + h) - f z) * inv h - a‖ &lt; ε ↔</i>
  <i>--     ‖h - 0‖ &lt; δ → ‖h⁻¹ * (f (z + h) - f z) - a‖ &lt; ε</i>
  rw [<a href="#decl-inv-eq-inv" title="LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹">inv_eq_inv</a> <span title="hh : h ≠ 0">hh</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L268" title="mul_comm {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a">mul_comm</a>]
  <i>-- after rewriting with `inv_eq_inv hh`:</i>
  <i>--   ⊢ ‖h - 0‖ &lt; δ → ‖(f (z + h) - f z) * h⁻¹ - a‖ &lt; ε ↔</i>
  <i>--       ‖h - 0‖ &lt; δ → ‖h⁻¹ * (f (z + h) - f z) - a‖ &lt; ε</i>
  <i>-- after rewriting with `mul_comm`:</i>
  <i>--   ⊢ ‖h - 0‖ &lt; δ → ‖h⁻¹ * (f (z + h) - f z) - a‖ &lt; ε ↔</i>
  <i>--       ‖h - 0‖ &lt; δ → ‖h⁻¹ * (f (z + h) - f z) - a‖ &lt; ε</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>`inv_eq_inv` **About:** [`inv`](S01_Definition.md#decl-inv "LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C"), [`mathlibModel`](S01_Definition.md#decl-mathlibmodel) · **Uses:** [`eq_inv`](S01_Definition.md#decl-eq-inv "LangComplex.eq_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z w : C} (h : z * w = 1) : w = inv z")<br>**Used by:** [`hasDeriv_iff`](#decl-inv-eq-inv "LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z")</sub>

<sub>`hasDeriv_iff` **About:** [`mathlibModel`](S01_Definition.md#decl-mathlibmodel), [`HasDeriv`](#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop") · **Uses:** [`cabs_eq`](S01_Definition.md#decl-coe-eq "LangComplex.cabs_eq (z : ℂ) : cabs z = ‖z‖"), [`inv_eq_inv`](#decl-inv-eq-inv "LangComplex.inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹")</sub>

So Lang's chain rule, proved from his axioms, gives Mathlib's.

<pre>
<b>example</b> {<span title="f : ℂ → ℂ">f</span> <span title="g : ℂ → ℂ">g</span> : ℂ → ℂ} {<span title="z : ℂ">z</span> <span title="a : ℂ">a</span> <span title="b : ℂ">b</span> : ℂ} (<span title="hf : HasDerivAt f a z">hf</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="f : ℂ → ℂ">f</span> <span title="a : ℂ">a</span> <span title="z : ℂ">z</span>) (<span title="hg : HasDerivAt g b (f z)">hg</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="g : ℂ → ℂ">g</span> <span title="b : ℂ">b</span> (<span title="f : ℂ → ℂ">f</span> <span title="z : ℂ">z</span>)) :
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> (<b>fun</b> <span title="w : ℂ">w</span> =&gt; <span title="g : ℂ → ℂ">g</span> (<span title="f : ℂ → ℂ">f</span> <span title="w : ℂ">w</span>)) (<span title="b : ℂ">b</span> * <span title="a : ℂ">a</span>) <span title="z : ℂ">z</span> := <b>by</b>
  <i>-- f g : ℂ → ℂ</i>
  <i>-- z a b : ℂ</i>
  <i>-- hf : HasDerivAt f a z</i>
  <i>-- hg : HasDerivAt g b (f z)</i>
  <i>-- ⊢ HasDerivAt (fun w =&gt; g (f w)) (b * a) z</i>
  rw [← <a href="#decl-inv-eq-inv" title="LangComplex.hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z">hasDeriv_iff</a>] <b>at</b> <span title="hf : HasDerivAt f a z">hf</span> <span title="hg : HasDerivAt g b (f z)">hg</span> ⊢
  <i>-- hf : HasDeriv f z a</i>
  <i>-- hg : HasDeriv g (f z) b</i>
  <i>-- ⊢ HasDeriv (fun w =&gt; g (f w)) z (b * a)</i>
  exact <span title="hf : HasDeriv f z a">hf</span>.comp <span title="hg : HasDeriv g (f z) b">hg</span>
  <i>-- ✓ goal closed</i>

<b>end</b> LangComplex

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S05_ComplexDifferentiability.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S05_ComplexDifferentiability.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
