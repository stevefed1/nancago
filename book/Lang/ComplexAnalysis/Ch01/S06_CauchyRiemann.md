<!-- Generated from Nancago/Lang/ComplexAnalysis/Ch01/S06_CauchyRiemann.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Chapter I, §6. The Cauchy–Riemann Equations

*Lang, Complex Analysis, pp. 31–33.*

Write $`f(x + iy) = u(x, y) + iv(x, y)`$. What does complex differentiability of $`f`$ say
about the two real functions $`u`$ and $`v`$? Lang's answer: the vector field
$`F(x, y) = \bigl(u(x, y), v(x, y)\bigr)`$ is differentiable in the sense of real
variables, and its Jacobian matrix has the special form
```math
J_F = \begin{pmatrix} a & -b \\ b & a\end{pmatrix}, \qquad f'(z) = a + bi.
```
Reading off the entries gives the **Cauchy–Riemann equations**
$`\partial u/\partial x = \partial v/\partial y`$ and
$`\partial u/\partial y = -\partial v/\partial x`$. Conversely, Lang says, "it is
immediately verified by reversing the above steps" that $`u, v`$ satisfying them give a
holomorphic $`f`$, provided they are continuously differentiable.

**What this section needs.** The first half (holomorphic ⇒ Cauchy–Riemann) is algebra and
limits, like §5. The converse is where real analysis comes in. "Reversing the steps"
gives it when $`F`$ is differentiable in the real sense (Theorem 6.2 below). To get there
from continuous *partial* derivatives (Exercise 1) needs the **mean value theorem**, which
we add to [the prerequisites](../Prerequisites.md) as a fourth fact about $`\mathbb R`$.
Still no $`\cos`$, $`\sin`$ or $`e^x`$.

**Real differentiability.** Lang writes the real derivative of $`F`$ as
```math
F(x+h, y+k) - F(x, y) = (ah - bk,\ bh + ak) + \sigma_1(h,k)h + \sigma_2(h,k)k
```
with $`\sigma_1, \sigma_2 \to 0`$. We use the equivalent $`\varepsilon`$–$`\delta`$ form, one
component at a time: the error is at most $`\varepsilon(\lvert h\rvert + \lvert k\rvert)`$
for $`h, k`$ small enough.

| Lang | here |
|---|---|
| $`u(x, y)`$, $`v(x, y)`$ | `realPartXY f x y`, `imagPartXY f x y` (§3) |
| $`u(x+h, y+k) - u(x,y) = ph + qk + {}`$(small) | `HasRealDiff u x y p q` |
| $`\partial u/\partial x = p`$ at $`(x, y)`$ | `HasPartialX u x y p` |
| $`\partial u/\partial y = q`$ at $`(x, y)`$ | `HasPartialY u x y q` |
| $`g'(t) = d`$, $`g`$ a real function | `Reals.HasDerivR g t d` (prerequisites) |

<a id="contents"></a>

## Contents

- [Real and imaginary parts of sums and products](#real-and-imaginary-parts-of-sums-and-products)
  - [`re_add`](#decl-re-add)
  - [`re_mul`](#decl-re-mul): $`\mathrm{Re}(cw) = \mathrm{Re}\,c\,\mathrm{Re}\,w - \mathrm{Im}\,c\,\mathrm{Im}\,w`$.
  - [`im_mul`](#decl-im-mul): $`\mathrm{Im}(cw) = \mathrm{Re}\,c\,\mathrm{Im}\,w + \mathrm{Im}\,c\,\mathrm{Re}\,w`$.
  - [`add_shift`](#decl-add-shift): Moving from $`z = x + iy`$ by $`w = h + ik`$ lands at $`(x + h) + i(y + k)`$.
- [Real differentiability and partial derivatives](#real-differentiability-and-partial-derivatives)
  - [`HasRealDiff`](#decl-hasrealdiff): $`u`$ is **differentiable** at $`(x, y)`$ in the sense of real variables, with partial derivatives $`p`$ and $`q`$: given $`\varepsilon > 0`$, for all small enough $`h, k`$,
  - [`HasPartialX`](#decl-haspartialx): $`\partial u/\partial x = p`$ at $`(x, y)`$: the derivative of $`t \mapsto u(t, y)`$ at $`x`$.
  - [`HasPartialY`](#decl-haspartialy): $`\partial u/\partial y = q`$ at $`(x, y)`$: the derivative of $`t \mapsto u(x, t)`$ at $`y`$.
  - [`hasDerivR_unique`](#decl-hasderivr-unique): A real derivative is unique: $`h = \delta/2`$ is a nonzero number below any $`\delta`$.
  - [`HasRealDiff.partialX`](#decl-hasrealdiff-partialx): **Real differentiability gives the partial derivatives**: take $`k = 0`$, then $`h = 0`$.
- [Holomorphic ⇒ the Cauchy–Riemann equations (pp. 31–32)](#holomorphic-the-cauchy-riemann-equations-pp-31-32)
  - [`error_eq`](#decl-error-eq): The error in the linear approximation: for $`w \neq 0`$, $`f(z + w) - f(z) - cw = \bigl(\text{Newton quotient} - c\bigr)w`$.
  - [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv): **Theorem 6.1.** If $`f'(z) = a + bi`$, then the vector field $`F = (u, v)`$ is differentiable at $`(x, y)`$ in the sense of real variables, with Jacobian matrix
  - [`cauchy_riemann`](#decl-cauchy-riemann): **The Cauchy–Riemann equations.** If $`f`$ is differentiable at $`z = x + iy`$ and $`u, v`$ have partial derivatives there, then
  - [`jacobian_det`](#decl-jacobian-det): **The Jacobian determinant** is $`\Delta_F = a^2 + b^2 = \lvert f'(z)\rvert^2`$ (p.
- [The converse (p. 32)](#the-converse-p-32)
  - [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff): **Theorem 6.2.** If $`u`$ and $`v`$ are differentiable at $`(x, y)`$ in the sense of real variables and their partial derivatives satisfy the Cauchy–Riemann equations, then $`f`$ is differentiable at $`z = x + iy`$, with $`f'(z) = \partial u/\partial x - i\,\partial u/\partial y`$.
- [Exercise 1 (p. 33)](#exercise-1-p-33)
  - [`ContinuousAt₂`](#decl-continuousat): $`g(x, y)`$ is **continuous** at $`(x_0, y_0)`$, for a function of two real variables.
  - [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials): **Continuous partial derivatives give real differentiability.** Suppose that near $`(x, y)`$, $`u`$ has partial derivatives $`u_x(s, t)`$ and $`u_y(s, t)`$ and that these are continuous at $`(x, y)`$.
  - [`IsC1On`](#decl-isc1on): $`u`$ is **continuously differentiable** on $`U`$: at every $`x + iy \in U`$ its partial derivatives are $`u_x(x, y)`$ and $`u_y(x, y)`$, and these are continuous.
  - [`holomorphic_of_cauchy_riemann`](#decl-holomorphic-of-cauchy-riemann): **Exercise 1.** If $`u`$ and $`v`$ are continuously differentiable on the open set $`U`$ and satisfy the Cauchy–Riemann equations there, then $`f = u + iv`$ is holomorphic on $`U`$.
- [Mathlib's view](#mathlib-s-view)

<pre>
<b>module</b>

<b>public</b> <b>import</b> Nancago.Lang.ComplexAnalysis.Ch01.S05_ComplexDifferentiability
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>open</b> <b>scoped</b> algebraMap

<b>namespace</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>open</b> Reals

<b>namespace</b> LangComplex

<b>variable</b> {<span title="C : Type u_1">C</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="C : Type u_1">C</span>] [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94" title="Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] : Type (max u v)">Algebra</a> ℝ <span title="C : Type u_1">C</span>] [<a href="S01_Definition.md#decl-langcomplex" title="LangComplex (C : Type u_1) [CommRing C] [Algebra ℝ C] : Type u_1">LangComplex</a> <span title="C : Type u_1">C</span>]
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="real-and-imaginary-parts-of-sums-and-products"></a>

## Real and imaginary parts of sums and products

Facts from §1 that the computation uses.

<a id="decl-re-add"></a>

<pre>
<b>theorem</b> <a href="#decl-re-add" title="LangComplex.re_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z + w) = re z + re w">re_add</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="z : C">z</span> + <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="z : C">z</span> + <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ re (z + w) = re z + re w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.3146950701._hygCtx._hyg.41 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ re (↑a + ↑b * i + w) = re (↑a + ↑b * i) + re w</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.3146950701._hygCtx._hyg.47 : w = ↑c + ↑d * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ re (↑a + ↑b * i + (↑c + ↑d * i)) = re (↑a + ↑b * i) + re (↑c + ↑d * i)</i>
  rw [<a href="S01_Definition.md#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>]
  <i>-- after rewriting with `add_repr`:</i>
  <i>--   ⊢ re (↑(a + c) + ↑(b + d) * i) = re (↑a + ↑b * i) + re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a + c = re (↑a + ↑b * i) + re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a + c = a + re (↑c + ↑d * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a + c = a + c</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>

<b>theorem</b> <a href="#decl-re-add" title="LangComplex.im_add {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z + w) = im z + im w">im_add</a> (<span title="z : C">z</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="z : C">z</span> + <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="z : C">z</span> + <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- z w : C</i>
  <i>-- ⊢ im (z + w) = im z + im w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.1250540912._hygCtx._hyg.41 : z = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ im (↑a + ↑b * i + w) = im (↑a + ↑b * i) + im w</i>
  obtain ⟨<span title="c : ℝ">c</span>, <span title="d : ℝ">d</span>, <span title="h._@.1250540912._hygCtx._hyg.47 : w = ↑c + ↑d * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b c d : ℝ</i>
  <i>-- ⊢ im (↑a + ↑b * i + (↑c + ↑d * i)) = im (↑a + ↑b * i) + im (↑c + ↑d * i)</i>
  rw [<a href="S01_Definition.md#decl-add-repr" title="LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i">add_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `add_repr`:</i>
  <i>--   ⊢ im (↑(a + c) + ↑(b + d) * i) = im (↑a + ↑b * i) + im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b + d = im (↑a + ↑b * i) + im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b + d = b + im (↑c + ↑d * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ b + d = b + d</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>`re_add` **About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`add_repr`](S01_Definition.md#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i")</sub>

<sub>`im_add` **About:** [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`add_repr`](S01_Definition.md#decl-add-repr "LangComplex.add_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : ↑a + ↑b * i + (↑c + ↑d * i) = ↑(a + c) + ↑(b + d) * i")</sub>

<a id="decl-re-mul"></a>

$`\mathrm{Re}(cw) = \mathrm{Re}\,c\,\mathrm{Re}\,w - \mathrm{Im}\,c\,\mathrm{Im}\,w`$.

<pre>
<b>theorem</b> <a href="#decl-re-mul" title="LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w">re_mul</a> (<span title="c : C">c</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="c : C">c</span> * <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> * <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span> - <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> * <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- c w : C</i>
  <i>-- ⊢ re (c * w) = re c * re w - im c * im w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.1410924086._hygCtx._hyg.47 : c = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="c : C">c</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ re ((↑a + ↑b * i) * w) = re (↑a + ↑b * i) * re w - im (↑a + ↑b * i) * im w</i>
  obtain ⟨<span title="h : ℝ">h</span>, <span title="k : ℝ">k</span>, <span title="h._@.1410924086._hygCtx._hyg.53 : w = ↑h + ↑k * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b h k : ℝ</i>
  <i>-- ⊢ re ((↑a + ↑b * i) * (↑h + ↑k * i)) =</i>
  <i>--     re (↑a + ↑b * i) * re (↑h + ↑k * i) - im (↑a + ↑b * i) * im (↑h + ↑k * i)</i>
  rw [<a href="S01_Definition.md#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `mul_repr`:</i>
  <i>--   ⊢ re (↑(a * h - b * k) + ↑(a * k + b * h) * i) =</i>
  <i>--       re (↑a + ↑b * i) * re (↑h + ↑k * i) - im (↑a + ↑b * i) * im (↑h + ↑k * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a * h - b * k =</i>
  <i>--       re (↑a + ↑b * i) * re (↑h + ↑k * i) - im (↑a + ↑b * i) * im (↑h + ↑k * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a * h - b * k = a * re (↑h + ↑k * i) - im (↑a + ↑b * i) * im (↑h + ↑k * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a * h - b * k = a * h - im (↑a + ↑b * i) * im (↑h + ↑k * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ a * h - b * k = a * h - b * im (↑h + ↑k * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ a * h - b * k = a * h - b * k</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`mul_repr`](S01_Definition.md#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i")<br>**Used by:** [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<a id="decl-im-mul"></a>

$`\mathrm{Im}(cw) = \mathrm{Re}\,c\,\mathrm{Im}\,w + \mathrm{Im}\,c\,\mathrm{Re}\,w`$.

<pre>
<b>theorem</b> <a href="#decl-im-mul" title="LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w">im_mul</a> (<span title="c : C">c</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>) : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="c : C">c</span> * <span title="w : C">w</span>) = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> * <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span> + <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> * <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- c w : C</i>
  <i>-- ⊢ im (c * w) = re c * im w + im c * re w</i>
  obtain ⟨<span title="a : ℝ">a</span>, <span title="b : ℝ">b</span>, <span title="h._@.755586805._hygCtx._hyg.47 : c = ↑a + ↑b * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="c : C">c</span>
  <i>-- w : C</i>
  <i>-- a b : ℝ</i>
  <i>-- ⊢ im ((↑a + ↑b * i) * w) = re (↑a + ↑b * i) * im w + im (↑a + ↑b * i) * re w</i>
  obtain ⟨<span title="h : ℝ">h</span>, <span title="k : ℝ">k</span>, <span title="h._@.755586805._hygCtx._hyg.53 : w = ↑h + ↑k * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="w : C">w</span>
  <i>-- a b h k : ℝ</i>
  <i>-- ⊢ im ((↑a + ↑b * i) * (↑h + ↑k * i)) =</i>
  <i>--     re (↑a + ↑b * i) * im (↑h + ↑k * i) + im (↑a + ↑b * i) * re (↑h + ↑k * i)</i>
  rw [<a href="S01_Definition.md#decl-mul-repr" title="LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i">mul_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `mul_repr`:</i>
  <i>--   ⊢ im (↑(a * h - b * k) + ↑(a * k + b * h) * i) =</i>
  <i>--       re (↑a + ↑b * i) * im (↑h + ↑k * i) + im (↑a + ↑b * i) * re (↑h + ↑k * i)</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ a * k + b * h =</i>
  <i>--       re (↑a + ↑b * i) * im (↑h + ↑k * i) + im (↑a + ↑b * i) * re (↑h + ↑k * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a * k + b * h = a * im (↑h + ↑k * i) + im (↑a + ↑b * i) * re (↑h + ↑k * i)</i>
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ a * k + b * h = a * im (↑h + ↑k * i) + im (↑a + ↑b * i) * h</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ a * k + b * h = a * k + im (↑a + ↑b * i) * h</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ a * k + b * h = a * k + b * h</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<sub>**About:** [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`mul_repr`](S01_Definition.md#decl-mul-repr "LangComplex.mul_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b c d : ℝ) : (↑a + ↑b * i) * (↑c + ↑d * i) = ↑(a * c - b * d) + ↑(a * d + b * c) * i")<br>**Used by:** [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<a id="decl-add-shift"></a>

Moving from $`z = x + iy`$ by $`w = h + ik`$ lands at $`(x + h) + i(y + k)`$.

<pre>
<b>theorem</b> <a href="#decl-add-shift" title="LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i">add_shift</a> (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ) (<span title="w : C">w</span> : <span title="C : Type u_1">C</span>) :
    (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> + <span title="w : C">w</span> = ((<span title="x : ℝ">x</span> + <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="y : ℝ">y</span> + <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- x y : ℝ</i>
  <i>-- w : C</i>
  <i>-- ⊢ ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i</i>
  conv_lhs =&gt; rw [<a href="S01_Definition.md#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="w : C">w</span>]
  <i>-- ⊢ ↑x + ↑y * i + (↑(re w) + ↑(im w) * i) = ↑(x + re w) + ↑(y + im w) * i</i>
  push_cast
  <i>-- ⊢ ↑x + ↑y * i + (↑(re w) + ↑(im w) * i) = ↑x + ↑(re w) + (↑y + ↑(im w)) * i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ") · **Uses:** [`re_add_im`](S01_Definition.md#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i")<br>**Used by:** [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="real-differentiability-and-partial-derivatives"></a>

## Real differentiability and partial derivatives

<a id="decl-hasrealdiff"></a>

$`u`$ is **differentiable** at $`(x, y)`$ in the sense of real variables, with partial
derivatives $`p`$ and $`q`$: given $`\varepsilon > 0`$, for all small enough $`h, k`$,
```math
\lvert u(x+h, y+k) - u(x, y) - (ph + qk)\rvert \le \varepsilon(\lvert h\rvert +
\lvert k\rvert).
```

<pre>
<b>def</b> <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> (<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ) (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> <span title="q : ℝ">q</span> : ℝ) : Prop :=
  ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> : ℝ, |<span title="h : ℝ">h</span>| &lt; <span title="δ : ℝ">δ</span> → |<span title="k : ℝ">k</span>| &lt; <span title="δ : ℝ">δ</span> →
    |<span title="u : ℝ → ℝ → ℝ">u</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<span title="p : ℝ">p</span> * <span title="h : ℝ">h</span> + <span title="q : ℝ">q</span> * <span title="k : ℝ">k</span>)| ≤ <span title="ε : ℝ">ε</span> * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|)
</pre>

<sub>**Results about it:** [`partialX`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialX u x y p"), [`partialY`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialY u x y q"), [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)"), [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

<a id="decl-haspartialx"></a>

$`\partial u/\partial x = p`$ at $`(x, y)`$: the derivative of $`t \mapsto u(t, y)`$ at
$`x`$.

<pre>
<b>def</b> <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> (<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ) (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> : ℝ) : Prop := <a href="../Prerequisites.md#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> (<b>fun</b> <span title="t : ℝ">t</span> =&gt; <span title="u : ℝ → ℝ → ℝ">u</span> <span title="t : ℝ">t</span> <span title="y : ℝ">y</span>) <span title="x : ℝ">x</span> <span title="p : ℝ">p</span>
</pre>

<sub>**Built from:** [`HasDerivR`](../Prerequisites.md#decl-hasderivr "Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop")<br>**Used to build:** [`IsC1On`](#decl-isc1on "LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop") · **Results about it:** [`partialX`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialX u x y p"), [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

<a id="decl-haspartialy"></a>

$`\partial u/\partial y = q`$ at $`(x, y)`$: the derivative of $`t \mapsto u(x, t)`$ at
$`y`$.

<pre>
<b>def</b> <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> (<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ) (<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="q : ℝ">q</span> : ℝ) : Prop := <a href="../Prerequisites.md#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> (<b>fun</b> <span title="t : ℝ">t</span> =&gt; <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span>) <span title="y : ℝ">y</span> <span title="q : ℝ">q</span>
</pre>

<sub>**Built from:** [`HasDerivR`](../Prerequisites.md#decl-hasderivr "Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop")<br>**Used to build:** [`IsC1On`](#decl-isc1on "LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop") · **Results about it:** [`partialY`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialY u x y q"), [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…"), [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

<a id="decl-hasderivr-unique"></a>

A real derivative is unique: $`h = \delta/2`$ is a nonzero number below any $`\delta`$.

<pre>
<b>theorem</b> <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> {<span title="g : ℝ → ℝ">g</span> : ℝ → ℝ} {<span title="x : ℝ">x</span> <span title="d : ℝ">d</span> <span title="d' : ℝ">d'</span> : ℝ} (<span title="h : HasDerivR g x d">h</span> : <a href="../Prerequisites.md#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span> <span title="d : ℝ">d</span>)
    (<span title="h' : HasDerivR g x d'">h'</span> : <a href="../Prerequisites.md#decl-hasderivr" title="Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop">HasDerivR</a> <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span> <span title="d' : ℝ">d'</span>) : <span title="d : ℝ">d</span> = <span title="d' : ℝ">d'</span> := <b>by</b>
  <i>-- g : ℝ → ℝ</i>
  <i>-- x d d' : ℝ</i>
  <i>-- h : HasDerivR g x d</i>
  <i>-- h' : HasDerivR g x d'</i>
  <i>-- ⊢ d = d'</i>
  by_contra <span title="hne : ¬d = d'">hne</span>
  <i>-- hne : ¬d = d'</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="hpos : 0 &lt; |d - d'|">hpos</span> : 0 &lt; |<span title="d : ℝ">d</span> - <span title="d' : ℝ">d'</span>| := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L227" title="abs_pos {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] {a : α} : 0 &lt; |a| ↔ a ≠ 0">abs_pos</a>.mpr (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L762" title="sub_ne_zero {G : Type u_3} [AddGroup G] {a b : G} : a - b ≠ 0 ↔ a ≠ b">sub_ne_zero</a>.mpr <span title="hne : ¬d = d'">hne</span>)
  <i>-- hpos : 0 &lt; |d - d'|</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hg : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ → |(g (x + h) - g x) / h - d| &lt; |d - d'| / 2">hg</span>⟩ := <span title="h : HasDerivR g x d">h</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; |d - d'|">hpos</span>)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hg : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ → |(g (x + h) - g x) / h - d| &lt; |d - d'| / 2</i>
  <i>-- ⊢ False</i>
  obtain ⟨<span title="δ' : ℝ">δ'</span>, <span title="hδ' : δ' &gt; 0">hδ'</span>, <span title="hg' : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ' → |(g (x + h) - g x) / h - d'| &lt; |d - d'| / 2">hg'</span>⟩ := <span title="h' : HasDerivR g x d'">h'</span> _ (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hpos : 0 &lt; |d - d'|">hpos</span>)
  <i>-- δ' : ℝ</i>
  <i>-- hδ' : δ' &gt; 0</i>
  <i>-- hg' : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ' → |(g (x + h) - g x) / h - d'| &lt; |d - d'| / 2</i>
  <i>-- ⊢ False</i>
  set <span title="t : ℝ">t</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span> / 2
  <i>-- t : ℝ := min δ δ' / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="ht : 0 &lt; t">ht</span> : 0 &lt; <span title="t : ℝ">t</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hδ' : δ' &gt; 0">hδ'</span>)
  <i>-- ht : 0 &lt; t</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="htδ : |t| &lt; min δ δ'">htδ</span> : |<span title="t : ℝ">t</span>| &lt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span> := <b>by</b> rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L91" title="abs_of_pos {α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : 0 &lt; a) : |a| = a">abs_of_pos</a> <span title="ht : 0 &lt; t">ht</span>]; exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L128" title="half_lt_self {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] : 0 &lt; a → a / 2 &lt; a">half_lt_self</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hδ' : δ' &gt; 0">hδ'</span>)
  <i>-- htδ : |t| &lt; min δ δ'</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h1 : |(g (x + t) - g x) / t - d| &lt; |d - d'| / 2">h1</span> := <span title="hg : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ → |(g (x + h) - g x) / h - d| &lt; |d - d'| / 2">hg</span> <span title="t : ℝ">t</span> <span title="ht : 0 &lt; t">ht</span>.ne' (<span title="htδ : |t| &lt; min δ δ'">htδ</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- h1 : |(g (x + t) - g x) / t - d| &lt; |d - d'| / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="h2 : |(g (x + t) - g x) / t - d'| &lt; |d - d'| / 2">h2</span> := <span title="hg' : ∀ (h : ℝ), h ≠ 0 → |h| &lt; δ' → |(g (x + h) - g x) / h - d'| &lt; |d - d'| / 2">hg'</span> <span title="t : ℝ">t</span> <span title="ht : 0 &lt; t">ht</span>.ne' (<span title="htδ : |t| &lt; min δ δ'">htδ</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _))
  <i>-- h2 : |(g (x + t) - g x) / t - d'| &lt; |d - d'| / 2</i>
  <i>-- ⊢ False</i>
  <b>have</b> <span title="this : |d - d'| ≤ |d - (g (x + t) - g x) / t| + |(g (x + t) - g x) / t - d'|"></span>:= <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Abs.lean#L176" title="abs_sub_le {G : Type u_1} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (a b c : G) : |a - c| ≤ |a - b| + |b - c|">abs_sub_le</a> <span title="d : ℝ">d</span> ((<span title="g : ℝ → ℝ">g</span> (<span title="x : ℝ">x</span> + <span title="t : ℝ">t</span>) - <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span>) / <span title="t : ℝ">t</span>) <span title="d' : ℝ">d'</span>
  <i>-- this : |d - d'| ≤ |d - (g (x + t) - g x) / t| + |(g (x + t) - g x) / t - d'|</i>
  <i>-- ⊢ False</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L76" title="abs_sub_comm {α : Type u_1} [Lattice α] [AddGroup α] (a b : α) : |a - b| = |b - a|">abs_sub_comm</a> <span title="d : ℝ">d</span> ((<span title="g : ℝ → ℝ">g</span> (<span title="x : ℝ">x</span> + <span title="t : ℝ">t</span>) - <span title="g : ℝ → ℝ">g</span> <span title="x : ℝ">x</span>) / <span title="t : ℝ">t</span>)] <b>at</b> <span title="this : |d - d'| ≤ |d - (g (x + t) - g x) / t| + |(g (x + t) - g x) / t - d'|">this</span>
  <i>-- this : |d - d'| ≤ |(g (x + t) - g x) / t - d| + |(g (x + t) - g x) / t - d'|</i>
  <i>-- ⊢ False</i>
  linarith only [<span title="this : |d - d'| ≤ |(g (x + t) - g x) / t - d| + |(g (x + t) - g x) / t - d'|">this</span>, <span title="h1 : |(g (x + t) - g x) / t - d| &lt; |d - d'| / 2">h1</span>, <span title="h2 : |(g (x + t) - g x) / t - d'| &lt; |d - d'| / 2">h2</span>]
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasDerivR`](../Prerequisites.md#decl-hasderivr "Reals.HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop")<br>**Used by:** [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

<a id="decl-hasrealdiff-partialx"></a>

**Real differentiability gives the partial derivatives**: take $`k = 0`$, then $`h = 0`$.

<pre>
<b>theorem</b> <a href="#decl-hasrealdiff-partialx" title="LangComplex.HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialX u x y p">HasRealDiff.partialX</a> {<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> <span title="q : ℝ">q</span> : ℝ} (<span title="hu : HasRealDiff u x y p q">hu</span> : <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> <span title="q : ℝ">q</span>) :
    <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> := <b>by</b>
  <i>-- u : ℝ → ℝ → ℝ</i>
  <i>-- x y p q : ℝ</i>
  <i>-- hu : HasRealDiff u x y p q</i>
  <i>-- ⊢ HasPartialX u x y p</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h : ℝ),</i>
  <i>--       h ≠ 0 → |h| &lt; δ → |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)">hδu</span>⟩ := <span title="hu : HasRealDiff u x y p q">hu</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hδu :</i>
  <i>--   ∀ (h k : ℝ),</i>
  <i>--     |h| &lt; δ →</i>
  <i>--       |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h : ℝ),</i>
  <i>--       h ≠ 0 → |h| &lt; δ → |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : ℝ">h</span> <span title="hh : h ≠ 0">hh</span> <span title="hhδ : |h| &lt; δ">hhδ</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- h : ℝ</i>
  <i>-- hh : h ≠ 0</i>
  <i>-- hhδ : |h| &lt; δ</i>
  <i>-- ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <b>have</b> <span title="hd : |u (x + h) (y + 0) - u x y - (p * h + q * 0)| ≤ ε / 2 * (|h| + |0|)">hd</span> := <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)">hδu</span> <span title="h : ℝ">h</span> 0 <span title="hhδ : |h| &lt; δ">hhδ</span> (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>])
  <i>-- hd : |u (x + h) (y + 0) - u x y - (p * h + q * 0)| ≤ ε / 2 * (|h| + |0|)</i>
  <i>-- ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>] <b>at</b> <span title="hd : |u (x + h) (y + 0) - u x y - (p * h + q * 0)| ≤ ε / 2 * (|h| + |0|)">hd</span>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   hd : |u (x + h) y - u x y - (p * h + q * 0)| ≤ ε / 2 * (|h| + |0|)</i>
  <i>--   ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <i>-- after rewriting with `mul_zero`:</i>
  <i>--   hd : |u (x + h) y - u x y - (p * h + 0)| ≤ ε / 2 * (|h| + |0|)</i>
  <i>--   ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   hd : |u (x + h) y - u x y - p * h| ≤ ε / 2 * (|h| + |0|)</i>
  <i>--   ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <i>-- after rewriting with `abs_zero`:</i>
  <i>--   hd : |u (x + h) y - u x y - p * h| ≤ ε / 2 * (|h| + 0)</i>
  <i>--   ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   hd : |u (x + h) y - u x y - p * h| ≤ ε / 2 * |h|</i>
  <i>--   ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <b>have</b> <span title="hpos : 0 &lt; |h|">hpos</span> : 0 &lt; |<span title="h : ℝ">h</span>| := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L227" title="abs_pos {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] {a : α} : 0 &lt; |a| ↔ a ≠ 0">abs_pos</a>.mpr <span title="hh : h ≠ 0">hh</span>
  <i>-- hpos : 0 &lt; |h|</i>
  <i>-- ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  <b>have</b> <span title="key : (u (x + h) y - u x y) / h - p = (u (x + h) y - u x y - p * h) / h">key</span> : (<span title="u : ℝ → ℝ → ℝ">u</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) <span title="y : ℝ">y</span> - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) / <span title="h : ℝ">h</span> - <span title="p : ℝ">p</span> = (<span title="u : ℝ → ℝ → ℝ">u</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) <span title="y : ℝ">y</span> - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - <span title="p : ℝ">p</span> * <span title="h : ℝ">h</span>) / <span title="h : ℝ">h</span> := <b>by</b>
    field_simp
  <i>-- key : (u (x + h) y - u x y) / h - p = (u (x + h) y - u x y - p * h) / h</i>
  <i>-- ⊢ |((fun t =&gt; u t y) (x + h) - (fun t =&gt; u t y) x) / h - p| &lt; ε</i>
  rw [<span title="key : (u (x + h) y - u x y) / h - p = (u (x + h) y - u x y - p * h) / h">key</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L673" title="abs_div {α : Type u_1} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b : α) : |a / b| = |a| / |b|">abs_div</a>]
  <i>-- after rewriting with `key`:</i>
  <i>--   ⊢ |(u (x + h) y - u x y - p * h) / h| &lt; ε</i>
  <i>-- after rewriting with `abs_div`:</i>
  <i>--   ⊢ |u (x + h) y - u x y - p * h| / |h| &lt; ε</i>
  <b>calc</b> |<span title="u : ℝ → ℝ → ℝ">u</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) <span title="y : ℝ">y</span> - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - <span title="p : ℝ">p</span> * <span title="h : ℝ">h</span>| / |<span title="h : ℝ">h</span>| ≤ <span title="ε : ℝ">ε</span> / 2 * |<span title="h : ℝ">h</span>| / |<span title="h : ℝ">h</span>| := <b>by</b> gcongr
    _ = <span title="ε : ℝ">ε</span> / 2 := <b>by</b> field_simp
    _ &lt; <span title="ε : ℝ">ε</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L128" title="half_lt_self {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] : 0 &lt; a → a / 2 &lt; a">half_lt_self</a> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ✓ goal closed</i>

<b>theorem</b> <a href="#decl-hasrealdiff-partialx" title="LangComplex.HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialY u x y q">HasRealDiff.partialY</a> {<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> <span title="q : ℝ">q</span> : ℝ} (<span title="hu : HasRealDiff u x y p q">hu</span> : <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="p : ℝ">p</span> <span title="q : ℝ">q</span>) :
    <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="q : ℝ">q</span> := <b>by</b>
  <i>-- u : ℝ → ℝ → ℝ</i>
  <i>-- x y p q : ℝ</i>
  <i>-- hu : HasRealDiff u x y p q</i>
  <i>-- ⊢ HasPartialY u x y q</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h : ℝ),</i>
  <i>--       h ≠ 0 → |h| &lt; δ → |((fun t =&gt; u x t) (y + h) - (fun t =&gt; u x t) y) / h - q| &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)">hδu</span>⟩ := <span title="hu : HasRealDiff u x y p q">hu</span> (<span title="ε : ℝ">ε</span> / 2) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hε : ε &gt; 0">hε</span>)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hδu :</i>
  <i>--   ∀ (h k : ℝ),</i>
  <i>--     |h| &lt; δ →</i>
  <i>--       |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h : ℝ),</i>
  <i>--       h ≠ 0 → |h| &lt; δ → |((fun t =&gt; u x t) (y + h) - (fun t =&gt; u x t) y) / h - q| &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="k : ℝ">k</span> <span title="hk : k ≠ 0">hk</span> <span title="hkδ : |k| &lt; δ">hkδ</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- k : ℝ</i>
  <i>-- hk : k ≠ 0</i>
  <i>-- hkδ : |k| &lt; δ</i>
  <i>-- ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <b>have</b> <span title="hd : |u (x + 0) (y + k) - u x y - (p * 0 + q * k)| ≤ ε / 2 * (|0| + |k|)">hd</span> := <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε / 2 * (|h| + |k|)">hδu</span> 0 <span title="k : ℝ">k</span> (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>]) <span title="hkδ : |k| &lt; δ">hkδ</span>
  <i>-- hd : |u (x + 0) (y + k) - u x y - (p * 0 + q * k)| ≤ ε / 2 * (|0| + |k|)</i>
  <i>-- ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L90" title="zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a">zero_add</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L90" title="zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a">zero_add</a>] <b>at</b> <span title="hd : |u (x + 0) (y + k) - u x y - (p * 0 + q * k)| ≤ ε / 2 * (|0| + |k|)">hd</span>
  <i>-- after rewriting with `add_zero`:</i>
  <i>--   hd : |u x (y + k) - u x y - (p * 0 + q * k)| ≤ ε / 2 * (|0| + |k|)</i>
  <i>--   ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <i>-- after rewriting with `mul_zero`:</i>
  <i>--   hd : |u x (y + k) - u x y - (0 + q * k)| ≤ ε / 2 * (|0| + |k|)</i>
  <i>--   ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <i>-- after rewriting with `zero_add`:</i>
  <i>--   hd : |u x (y + k) - u x y - q * k| ≤ ε / 2 * (|0| + |k|)</i>
  <i>--   ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <i>-- after rewriting with `abs_zero`:</i>
  <i>--   hd : |u x (y + k) - u x y - q * k| ≤ ε / 2 * (0 + |k|)</i>
  <i>--   ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <i>-- after rewriting with `zero_add`:</i>
  <i>--   hd : |u x (y + k) - u x y - q * k| ≤ ε / 2 * |k|</i>
  <i>--   ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <b>have</b> <span title="hpos : 0 &lt; |k|">hpos</span> : 0 &lt; |<span title="k : ℝ">k</span>| := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L227" title="abs_pos {α : Type u_1} [AddGroup α] [LinearOrder α] [AddLeftMono α] {a : α} : 0 &lt; |a| ↔ a ≠ 0">abs_pos</a>.mpr <span title="hk : k ≠ 0">hk</span>
  <i>-- hpos : 0 &lt; |k|</i>
  <i>-- ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  <b>have</b> <span title="key : (u x (y + k) - u x y) / k - q = (u x (y + k) - u x y - q * k) / k">key</span> : (<span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) / <span title="k : ℝ">k</span> - <span title="q : ℝ">q</span> = (<span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - <span title="q : ℝ">q</span> * <span title="k : ℝ">k</span>) / <span title="k : ℝ">k</span> := <b>by</b>
    field_simp
  <i>-- key : (u x (y + k) - u x y) / k - q = (u x (y + k) - u x y - q * k) / k</i>
  <i>-- ⊢ |((fun t =&gt; u x t) (y + k) - (fun t =&gt; u x t) y) / k - q| &lt; ε</i>
  rw [<span title="key : (u x (y + k) - u x y) / k - q = (u x (y + k) - u x y - q * k) / k">key</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L673" title="abs_div {α : Type u_1} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a b : α) : |a / b| = |a| / |b|">abs_div</a>]
  <i>-- after rewriting with `key`:</i>
  <i>--   ⊢ |(u x (y + k) - u x y - q * k) / k| &lt; ε</i>
  <i>-- after rewriting with `abs_div`:</i>
  <i>--   ⊢ |u x (y + k) - u x y - q * k| / |k| &lt; ε</i>
  <b>calc</b> |<span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - <span title="q : ℝ">q</span> * <span title="k : ℝ">k</span>| / |<span title="k : ℝ">k</span>| ≤ <span title="ε : ℝ">ε</span> / 2 * |<span title="k : ℝ">k</span>| / |<span title="k : ℝ">k</span>| := <b>by</b> gcongr
    _ = <span title="ε : ℝ">ε</span> / 2 := <b>by</b> field_simp
    _ &lt; <span title="ε : ℝ">ε</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L128" title="half_lt_self {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] : 0 &lt; a → a / 2 &lt; a">half_lt_self</a> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>`partialX` **About:** [`HasRealDiff`](#decl-hasrealdiff "LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop"), [`HasPartialX`](#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop")<br>**Used by:** [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

<sub>`partialY` **About:** [`HasRealDiff`](#decl-hasrealdiff "LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop"), [`HasPartialY`](#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop")<br>**Used by:** [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="holomorphic-the-cauchy-riemann-equations-pp-31-32"></a>

## Holomorphic ⇒ the Cauchy–Riemann equations (pp. 31–32)

Fix $`z = x + iy`$ and suppose $`f'(z) = c = a + bi`$.

<a id="decl-error-eq"></a>

The error in the linear approximation: for $`w \neq 0`$,
$`f(z + w) - f(z) - cw = \bigl(\text{Newton quotient} - c\bigr)w`$.

<pre>
<b>theorem</b> <a href="#decl-error-eq" title="LangComplex.error_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z c w : C} (hw : w ≠ 0) : f (z + w) - f z - c * w = (newtonQuot f z w - c) * w">error_eq</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="z : C">z</span> <span title="c : C">c</span> <span title="w : C">w</span> : <span title="C : Type u_1">C</span>} (<span title="hw : w ≠ 0">hw</span> : <span title="w : C">w</span> ≠ 0) :
    <span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span> = (<a href="S05_ComplexDifferentiability.md#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="w : C">w</span> - <span title="c : C">c</span>) * <span title="w : C">w</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- z c w : C</i>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ f (z + w) - f z - c * w = (newtonQuot f z w - c) * w</i>
  rw [<a href="S05_ComplexDifferentiability.md#decl-newtonquot-mul" title="LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h">newtonQuot_mul</a> <span title="hw : w ≠ 0">hw</span> (f := <span title="f : C → C">f</span>)]
  <i>-- ⊢ f z + newtonQuot f z w * w - f z - c * w = (newtonQuot f z w - c) * w</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`newtonQuot`](S05_ComplexDifferentiability.md#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`newtonQuot_mul`](S05_ComplexDifferentiability.md#decl-newtonquot-mul "LangComplex.newtonQuot_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z h : C} (hh : h ≠ 0) : f (z + h) = f z + newtonQuot f z h * h")<br>**Used by:** [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

<a id="decl-hasrealdiff-of-hasderiv"></a>

**Theorem 6.1.** If $`f'(z) = a + bi`$, then the vector field $`F = (u, v)`$ is
differentiable at $`(x, y)`$ in the sense of real variables, with Jacobian matrix
```math
\begin{pmatrix} a & -b \\ b & a \end{pmatrix}.
```

*Proof (Lang).* For $`w = h + ik`$, by §5 (`hasDeriv_iff_exists_phi`),
```math
f(z + w) - f(z) = (a + bi)(h + ik) + w\varphi(w) = (ah - bk) + i(bh + ak) + w\varphi(w).
```
Take real and imaginary parts. The error terms are at most
$`\lvert w\varphi(w)\rvert \le (\lvert h\rvert + \lvert k\rvert)\lvert\varphi(w)\rvert`$,
and $`\varphi(w) \to 0`$.

<pre>
<b>theorem</b> <a href="#decl-hasrealdiff-of-hasderiv" title="LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)">hasRealDiff_of_hasDeriv</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ} {<span title="c : C">c</span> : <span title="C : Type u_1">C</span>}
    (<span title="hf : HasDeriv f (↑x + ↑y * i) c">hf</span> : <a href="S05_ComplexDifferentiability.md#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) <span title="c : C">c</span>) :
    <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span>) (-<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span>) ∧
      <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span>) (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- x y : ℝ</i>
  <i>-- c : C</i>
  <i>-- hf : HasDeriv f (↑x + ↑y * i) c</i>
  <i>-- ⊢ HasRealDiff (realPartXY f) x y (re c) (-im c) ∧</i>
  <i>--     HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  set <span title="z : C">z</span> : <span title="C : Type u_1">C</span> := (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
  <i>-- z : C := ↑x + ↑y * i</i>
  <i>-- hf : HasDeriv f z c</i>
  <i>-- ⊢ HasRealDiff (realPartXY f) x y (re c) (-im c) ∧</i>
  <i>--     HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  <i>-- for small w, |f(z+w) - f(z) - cw| ≤ ε|w|</i>
  <b>have</b> <span title="small : ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">small</span> : ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> : ℝ, |<span title="h : ℝ">h</span>| &lt; <span title="δ : ℝ">δ</span> → |<span title="k : ℝ">k</span>| &lt; <span title="δ : ℝ">δ</span> →
      <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
        ≤ <span title="ε : ℝ">ε</span> * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|) := <b>by</b>
    intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- ε : ℝ</i>
    <i>-- hε : ε &gt; 0</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
    obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε">hfδ</span>⟩ := <span title="hf : HasDeriv f z c">hf</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- δ : ℝ</i>
    <i>-- hδ : δ &gt; 0</i>
    <i>-- hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span> / 2, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; δ / 2">hh</span> <span title="hk : |k| &lt; δ / 2">hk</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- h k : ℝ</i>
    <i>-- hh : |h| &lt; δ / 2</i>
    <i>-- hk : |k| &lt; δ / 2</i>
    <i>-- ⊢ cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
    set <span title="w : C">w</span> : <span title="C : Type u_1">C</span> := (<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
    <i>-- w : C := ↑h + ↑k * i</i>
    <i>-- ⊢ cabs (f (z + w) - f z - c * w) ≤ ε * (|h| + |k|)</i>
    <b>have</b> <span title="hw : cabs w ≤ |h| + |k|">hw</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> ≤ |<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>| := <b>by</b>
      <b>have</b> <span title="this : cabs w ≤ |re w| + |im w|"></span>:= <a href="S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> <span title="w : C">w</span>
      <i>-- this : cabs w ≤ |re w| + |im w|</i>
      <i>-- ⊢ cabs w ≤ |h| + |k|</i>
      rwa [<a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>] <b>at</b> <span title="this : cabs w ≤ |re w| + |im w|">this</span>
    <i>-- hw : cabs w ≤ |h| + |k|</i>
    <i>-- ⊢ cabs (f (z + w) - f z - c * w) ≤ ε * (|h| + |k|)</i>
    by_cases <span title="w0 : w = 0">w0</span> : <span title="w : C">w</span> = 0
    <i>-- case pos</i>
    <i>-- w0 : w = 0</i>
    <i>-- ⊢ cabs (f (z + w) - f z - c * w) ≤ ε * (|h| + |k|)</i>
    <i>--</i>
    <i>-- case neg</i>
    <i>-- w0 : ¬w = 0</i>
    <i>-- ⊢ cabs (f (z + w) - f z - c * w) ≤ ε * (|h| + |k|)</i>
    · rw [<span title="w0 : w = 0">w0</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L94" title="add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a">add_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L42" title="MulZeroClass.mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0">mul_zero</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>, <a href="S04_LimitsAndCompactSets.md#decl-cabs-ofreal" title="LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0">cabs_zero</a>]
      <i>-- after rewriting with `w0`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ cabs (f (z + 0) - f z - c * 0) ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `add_zero`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ cabs (f z - f z - c * 0) ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `sub_self`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ cabs (0 - c * 0) ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `mul_zero`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ cabs (0 - 0) ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `sub_zero`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ cabs 0 ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `cabs_zero`:</i>
      <i>--   case pos</i>
      <i>--   ⊢ 0 ≤ ε * (|h| + |k|)</i>
      positivity
      <i>-- ✓ goal closed</i>
    · rw [<a href="#decl-error-eq" title="LangComplex.error_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z c w : C} (hw : w ≠ 0) : f (z + w) - f z - c * w = (newtonQuot f z w - c) * w">error_eq</a> <span title="w0 : ¬w = 0">w0</span>, <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>]
      <i>-- after rewriting with `error_eq w0`:</i>
      <i>--   case neg</i>
      <i>--   ⊢ cabs ((newtonQuot f z w - c) * w) ≤ ε * (|h| + |k|)</i>
      <i>-- after rewriting with `cabs_mul`:</i>
      <i>--   case neg</i>
      <i>--   ⊢ cabs (newtonQuot f z w - c) * cabs w ≤ ε * (|h| + |k|)</i>
      <b>have</b> <span title="hlt : cabs (newtonQuot f z w - c) &lt; ε">hlt</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="S05_ComplexDifferentiability.md#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="w : C">w</span> - <span title="c : C">c</span>) &lt; <span title="ε : ℝ">ε</span> :=
        <span title="hfδ : ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε">hfδ</span> <span title="w : C">w</span> <span title="w0 : ¬w = 0">w0</span> (<b>by</b> rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>]; linarith only [<span title="hw : cabs w ≤ |h| + |k|">hw</span>, <span title="hh : |h| &lt; δ / 2">hh</span>, <span title="hk : |k| &lt; δ / 2">hk</span>])
      <i>-- case neg</i>
      <i>-- hlt : cabs (newtonQuot f z w - c) &lt; ε</i>
      <i>-- ⊢ cabs (newtonQuot f z w - c) * cabs w ≤ ε * (|h| + |k|)</i>
      <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<a href="S05_ComplexDifferentiability.md#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="w : C">w</span> - <span title="c : C">c</span>) * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> ≤ <span title="ε : ℝ">ε</span> * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b>
            gcongr
            <i>-- case ha</i>
            <i>-- z : C := ⋯</i>
            <i>-- w : C := ⋯</i>
            <i>-- ⊢ 0 ≤ cabs w</i>
            exact <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> _
            <i>-- ✓ goal closed</i>
        _ ≤ <span title="ε : ℝ">ε</span> * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|) := <b>by</b> gcongr
  <i>-- small :</i>
  <i>--   ∀ ε &gt; 0,</i>
  <i>--     ∃ δ &gt; 0,</i>
  <i>--       ∀ (h k : ℝ),</i>
  <i>--         |h| &lt; δ →</i>
  <i>--           |k| &lt; δ →</i>
  <i>--             cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
  <i>-- ⊢ HasRealDiff (realPartXY f) x y (re c) (-im c) ∧</i>
  <i>--     HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  <i>-- real and imaginary parts of f(z + w) - f(z) - cw</i>
  <b>have</b> <span title="parts : ∀ (h k : ℝ), re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧ im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)">parts</span> : ∀ <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> : ℝ,
      <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
        = <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> * <span title="h : ℝ">h</span> + -<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> * <span title="k : ℝ">k</span>) ∧
      <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>))
        = <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> * <span title="h : ℝ">h</span> + <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> * <span title="k : ℝ">k</span>) := <b>by</b>
    intro <span title="h : ℝ">h</span> <span title="k : ℝ">k</span>
    <i>-- h k : ℝ</i>
    <i>-- ⊢ re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--     im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <b>have</b> <span title="hz : z + (↑h + ↑k * i) = ↑(x + h) + ↑(y + k) * i">hz</span> : <span title="z : C">z</span> + ((<span title="h : ℝ">h</span> : <span title="C : Type u_1">C</span>) + (<span title="k : ℝ">k</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) = ((<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
      rw [<a href="#decl-add-shift" title="LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i">add_shift</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
    <i>-- hz : z + (↑h + ↑k * i) = ↑(x + h) + ↑(y + k) * i</i>
    <i>-- ⊢ re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--     im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>, <a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>, <a href="#decl-re-mul" title="LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w">re_mul</a>, <a href="#decl-im-mul" title="LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w">im_mul</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <span title="hz : z + (↑h + ↑k * i) = ↑(x + h) + ↑(y + k) * i">hz</span>]
    <i>-- after rewriting with `re_sub`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i)) - f z) - re (c * (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `re_sub`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) - re (c * (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `im_sub`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) - re (c * (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i)) - f z) - im (c * (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `im_sub`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) - re (c * (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i))) - im (f z) - im (c * (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `re_mul`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) -</i>
    <i>--           (re c * re (↑h + ↑k * i) - im c * im (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i))) - im (f z) - im (c * (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `im_mul`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) -</i>
    <i>--           (re c * re (↑h + ↑k * i) - im c * im (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i))) - im (f z) -</i>
    <i>--           (re c * im (↑h + ↑k * i) + im c * re (↑h + ↑k * i)) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) - (re c * h - im c * im (↑h + ↑k * i)) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i))) - im (f z) - (re c * im (↑h + ↑k * i) + im c * h) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ re (f (z + (↑h + ↑k * i))) - re (f z) - (re c * h - im c * k) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (z + (↑h + ↑k * i))) - im (f z) - (re c * k + im c * h) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    <i>-- after rewriting with `hz`:</i>
    <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (re c * h - im c * k) =</i>
    <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
    <i>--       im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (re c * k + im c * h) =</i>
    <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    constructor
    <i>-- case left</i>
    <i>-- z : C := ⋯</i>
    <i>-- ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (re c * h - im c * k) =</i>
    <i>--     realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k)</i>
    <i>--</i>
    <i>-- case right</i>
    <i>-- z : C := ⋯</i>
    <i>-- ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (re c * k + im c * h) =</i>
    <i>--     imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
    · rw [<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a>, <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a>]; ring
      <i>-- after rewriting with `realPartXY`:</i>
      <i>--   case left</i>
      <i>--   z : C := ↑x + ↑y * i</i>
      <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (re c * h - im c * k) =</i>
      <i>--       re (f (↑(x + h) + ↑(y + k) * i)) - realPartXY f x y - (re c * h + -im c * k)</i>
      <i>-- after rewriting with `realPartXY`:</i>
      <i>--   case left</i>
      <i>--   z : C := ↑x + ↑y * i</i>
      <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (re c * h - im c * k) =</i>
      <i>--       re (f (↑(x + h) + ↑(y + k) * i)) - re (f (↑x + ↑y * i)) - (re c * h + -im c * k)</i>
    · rw [<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a>, <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a>]; ring
  <i>-- parts :</i>
  <i>--   ∀ (h k : ℝ),</i>
  <i>--     re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
  <i>--         realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧</i>
  <i>--       im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) =</i>
  <i>--         imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)</i>
  <i>-- ⊢ HasRealDiff (realPartXY f) x y (re c) (-im c) ∧</i>
  <i>--     HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  constructor
  <i>-- case left</i>
  <i>-- z : C := ⋯</i>
  <i>-- ⊢ HasRealDiff (realPartXY f) x y (re c) (-im c)</i>
  <i>--</i>
  <i>-- case right</i>
  <i>-- z : C := ⋯</i>
  <i>-- ⊢ HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  · intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case left</i>
    <i>-- z : C := ↑x + ↑y * i</i>
    <i>-- ε : ℝ</i>
    <i>-- hε : ε &gt; 0</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ →</i>
    <i>--           |realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k)| ≤</i>
    <i>--             ε * (|h| + |k|)</i>
    obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδf : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">hδf</span>⟩ := <span title="small : ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">small</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case left</i>
    <i>-- δ : ℝ</i>
    <i>-- hδ : δ &gt; 0</i>
    <i>-- hδf :</i>
    <i>--   ∀ (h k : ℝ),</i>
    <i>--     |h| &lt; δ →</i>
    <i>--       |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ →</i>
    <i>--           |realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k)| ≤</i>
    <i>--             ε * (|h| + |k|)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; δ">hh</span> <span title="hk : |k| &lt; δ">hk</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case left</i>
    <i>-- h k : ℝ</i>
    <i>-- hh : |h| &lt; δ</i>
    <i>-- hk : |k| &lt; δ</i>
    <i>-- ⊢ |realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k)| ≤</i>
    <i>--     ε * (|h| + |k|)</i>
    rw [← (<span title="parts : ∀ (h k : ℝ), re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧ im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)">parts</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span>).1]
    <i>-- case left</i>
    <i>-- ⊢ |re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i))| ≤ ε * (|h| + |k|)</i>
    exact (<a href="S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> _).trans (<span title="hδf : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">hδf</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; δ">hh</span> <span title="hk : |k| &lt; δ">hk</span>)
    <i>-- ✓ goal closed</i>
  · intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case right</i>
    <i>-- z : C := ↑x + ↑y * i</i>
    <i>-- ε : ℝ</i>
    <i>-- hε : ε &gt; 0</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ →</i>
    <i>--           |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)| ≤</i>
    <i>--             ε * (|h| + |k|)</i>
    obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδf : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">hδf</span>⟩ := <span title="small : ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">small</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
    <i>-- case right</i>
    <i>-- δ : ℝ</i>
    <i>-- hδ : δ &gt; 0</i>
    <i>-- hδf :</i>
    <i>--   ∀ (h k : ℝ),</i>
    <i>--     |h| &lt; δ →</i>
    <i>--       |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)</i>
    <i>-- ⊢ ∃ δ &gt; 0,</i>
    <i>--     ∀ (h k : ℝ),</i>
    <i>--       |h| &lt; δ →</i>
    <i>--         |k| &lt; δ →</i>
    <i>--           |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)| ≤</i>
    <i>--             ε * (|h| + |k|)</i>
    refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <b>fun</b> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; δ">hh</span> <span title="hk : |k| &lt; δ">hk</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
    <i>-- case right</i>
    <i>-- h k : ℝ</i>
    <i>-- hh : |h| &lt; δ</i>
    <i>-- hk : |k| &lt; δ</i>
    <i>-- ⊢ |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)| ≤</i>
    <i>--     ε * (|h| + |k|)</i>
    rw [← (<span title="parts : ∀ (h k : ℝ), re (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧ im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k)">parts</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span>).2]
    <i>-- case right</i>
    <i>-- ⊢ |im (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i))| ≤ ε * (|h| + |k|)</i>
    exact (<a href="S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> _).trans (<span title="hδf : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → cabs (f (z + (↑h + ↑k * i)) - f z - c * (↑h + ↑k * i)) ≤ ε * (|h| + |k|)">hδf</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; δ">hh</span> <span title="hk : |k| &lt; δ">hk</span>)
    <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`re`](S01_Definition.md#decl-re "LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`im`](S01_Definition.md#decl-im "LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`HasDeriv`](S05_ComplexDifferentiability.md#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop"), [`HasRealDiff`](#decl-hasrealdiff "LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop") · **Unfolds:** [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`cabs_zero`](S04_LimitsAndCompactSets.md#decl-cabs-ofreal "LangComplex.cabs_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] : cabs 0 = 0"), [`re_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_re_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`re_mul`](#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`add_shift`](#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i"), [`error_eq`](#decl-error-eq "LangComplex.error_eq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {z c w : C} (hw : w ≠ 0) : f (z + w) - f z - c * w = (newtonQuot f z w - c) * w")<br>**Used by:** [`cauchy_riemann`](#decl-cauchy-riemann "LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…"), [`jacobian_det`](#decl-jacobian-det "LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…")</sub>

<a id="decl-cauchy-riemann"></a>

**The Cauchy–Riemann equations.** If $`f`$ is differentiable at $`z = x + iy`$ and $`u, v`$
have partial derivatives there, then
```math
\frac{\partial u}{\partial x} = \frac{\partial v}{\partial y}, \qquad
\frac{\partial u}{\partial y} = -\frac{\partial v}{\partial x}, \qquad
f'(z) = \frac{\partial u}{\partial x} - i\frac{\partial u}{\partial y}.
```
(By Theorem 6.1 the partial derivatives do exist; since they are unique, any values
we are given are the entries $`a, -b, b, a`$ of the Jacobian.)

<pre>
<b>theorem</b> <a href="#decl-cauchy-riemann" title="LangComplex.cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy…">cauchy_riemann</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ} {<span title="c : C">c</span> : <span title="C : Type u_1">C</span>}
    (<span title="hf : HasDeriv f (↑x + ↑y * i) c">hf</span> : <a href="S05_ComplexDifferentiability.md#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) <span title="c : C">c</span>) {<span title="ux : ℝ">ux</span> <span title="uy : ℝ">uy</span> <span title="vx : ℝ">vx</span> <span title="vy : ℝ">vy</span> : ℝ}
    (<span title="hux : HasPartialX (realPartXY f) x y ux">hux</span> : <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="ux : ℝ">ux</span>) (<span title="huy : HasPartialY (realPartXY f) x y uy">huy</span> : <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="uy : ℝ">uy</span>)
    (<span title="hvx : HasPartialX (imagPartXY f) x y vx">hvx</span> : <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="vx : ℝ">vx</span>) (<span title="hvy : HasPartialY (imagPartXY f) x y vy">hvy</span> : <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="vy : ℝ">vy</span>) :
    <span title="ux : ℝ">ux</span> = <span title="vy : ℝ">vy</span> ∧ <span title="uy : ℝ">uy</span> = -<span title="vx : ℝ">vx</span> ∧ <span title="c : C">c</span> = (<span title="ux : ℝ">ux</span> : <span title="C : Type u_1">C</span>) - (<span title="uy : ℝ">uy</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- x y : ℝ</i>
  <i>-- c : C</i>
  <i>-- hf : HasDeriv f (↑x + ↑y * i) c</i>
  <i>-- ux uy vx vy : ℝ</i>
  <i>-- hux : HasPartialX (realPartXY f) x y ux</i>
  <i>-- huy : HasPartialY (realPartXY f) x y uy</i>
  <i>-- hvx : HasPartialX (imagPartXY f) x y vx</i>
  <i>-- hvy : HasPartialY (imagPartXY f) x y vy</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  obtain ⟨<span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>, <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>⟩ := <a href="#decl-hasrealdiff-of-hasderiv" title="LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)">hasRealDiff_of_hasDeriv</a> <span title="hf : HasDeriv f (↑x + ↑y * i) c">hf</span>
  <i>-- hu : HasRealDiff (realPartXY f) x y (re c) (-im c)</i>
  <i>-- hv : HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  <b>have</b> <span title="e1 : ux = re c">e1</span> : <span title="ux : ℝ">ux</span> = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> := <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hux : HasPartialX (realPartXY f) x y ux">hux</span> <span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>.partialX
  <i>-- e1 : ux = re c</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  <b>have</b> <span title="e2 : uy = -im c">e2</span> : <span title="uy : ℝ">uy</span> = -<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> := <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="huy : HasPartialY (realPartXY f) x y uy">huy</span> <span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>.partialY
  <i>-- e2 : uy = -im c</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  <b>have</b> <span title="e3 : vx = im c">e3</span> : <span title="vx : ℝ">vx</span> = <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="c : C">c</span> := <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hvx : HasPartialX (imagPartXY f) x y vx">hvx</span> <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>.partialX
  <i>-- e3 : vx = im c</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  <b>have</b> <span title="e4 : vy = re c">e4</span> : <span title="vy : ℝ">vy</span> = <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="c : C">c</span> := <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hvy : HasPartialY (imagPartXY f) x y vy">hvy</span> <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>.partialY
  <i>-- e4 : vy = re c</i>
  <i>-- ⊢ ux = vy ∧ uy = -vx ∧ c = ↑ux - ↑uy * i</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨</a><b>by</b> rw [<span title="e1 : ux = re c">e1</span>, <span title="e4 : vy = re c">e4</span>], <b>by</b> rw [<span title="e2 : uy = -im c">e2</span>, <span title="e3 : vx = im c">e3</span>], ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟩</a>
  <i>-- ⊢ c = ↑ux - ↑uy * i</i>
  rw [<span title="e1 : ux = re c">e1</span>, <span title="e2 : uy = -im c">e2</span>, <a href="S01_Definition.md#decl-re-add-im" title="LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i">re_add_im</a> <span title="c : C">c</span>]
  <i>-- after rewriting with `e1`:</i>
  <i>--   ⊢ c = ↑(re c) - ↑uy * i</i>
  <i>-- after rewriting with `e2`:</i>
  <i>--   ⊢ c = ↑(re c) - ↑(-im c) * i</i>
  <i>-- after rewriting with `re_add_im c`:</i>
  <i>--   ⊢ ↑(re c) + ↑(im c) * i =</i>
  <i>--       ↑(re (↑(re c) + ↑(im c) * i)) - ↑(-im (↑(re c) + ↑(im c) * i)) * i</i>
  rw [<a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>]
  <i>-- after rewriting with `re_repr`:</i>
  <i>--   ⊢ ↑(re c) + ↑(im c) * i = ↑(re c) - ↑(-im (↑(re c) + ↑(im c) * i)) * i</i>
  <i>-- after rewriting with `im_repr`:</i>
  <i>--   ⊢ ↑(re c) + ↑(im c) * i = ↑(re c) - ↑(-im c) * i</i>
  push_cast
  <i>-- ⊢ ↑(re c) + ↑(im c) * i = ↑(re c) - -↑(im c) * i</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`HasDeriv`](S05_ComplexDifferentiability.md#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop"), [`HasPartialX`](#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop"), [`HasPartialY`](#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop") · **Uses:** [`re_add_im`](S01_Definition.md#decl-re-add-im "LangComplex.re_add_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : z = ↑(re z) + ↑(im z) * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`hasDerivR_unique`](#decl-hasderivr-unique "LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'"), [`partialX`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialX u x y p"), [`partialY`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialY u x y q"), [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

<a id="decl-jacobian-det"></a>

**The Jacobian determinant** is $`\Delta_F = a^2 + b^2 = \lvert f'(z)\rvert^2`$ (p. 33).
So $`\Delta_F \ge 0`$, and $`\Delta_F \neq 0`$ exactly when $`f'(z) \neq 0`$.

<pre>
<b>theorem</b> <a href="#decl-jacobian-det" title="LangComplex.jacobian_det {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) {ux uy vx vy : ℝ} (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy) (hvx : HasPartialX (imagPartXY f) x y vx) (hvy :…">jacobian_det</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ} {<span title="c : C">c</span> : <span title="C : Type u_1">C</span>}
    (<span title="hf : HasDeriv f (↑x + ↑y * i) c">hf</span> : <a href="S05_ComplexDifferentiability.md#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) <span title="c : C">c</span>) {<span title="ux : ℝ">ux</span> <span title="uy : ℝ">uy</span> <span title="vx : ℝ">vx</span> <span title="vy : ℝ">vy</span> : ℝ}
    (<span title="hux : HasPartialX (realPartXY f) x y ux">hux</span> : <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="ux : ℝ">ux</span>) (<span title="huy : HasPartialY (realPartXY f) x y uy">huy</span> : <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="uy : ℝ">uy</span>)
    (<span title="hvx : HasPartialX (imagPartXY f) x y vx">hvx</span> : <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="vx : ℝ">vx</span>) (<span title="hvy : HasPartialY (imagPartXY f) x y vy">hvy</span> : <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="vy : ℝ">vy</span>) :
    <span title="ux : ℝ">ux</span> * <span title="vy : ℝ">vy</span> - <span title="uy : ℝ">uy</span> * <span title="vx : ℝ">vx</span> = <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="c : C">c</span> ^ 2 := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- x y : ℝ</i>
  <i>-- c : C</i>
  <i>-- hf : HasDeriv f (↑x + ↑y * i) c</i>
  <i>-- ux uy vx vy : ℝ</i>
  <i>-- hux : HasPartialX (realPartXY f) x y ux</i>
  <i>-- huy : HasPartialY (realPartXY f) x y uy</i>
  <i>-- hvx : HasPartialX (imagPartXY f) x y vx</i>
  <i>-- hvy : HasPartialY (imagPartXY f) x y vy</i>
  <i>-- ⊢ ux * vy - uy * vx = cabs c ^ 2</i>
  obtain ⟨<span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>, <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>⟩ := <a href="#decl-hasrealdiff-of-hasderiv" title="LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)">hasRealDiff_of_hasDeriv</a> <span title="hf : HasDeriv f (↑x + ↑y * i) c">hf</span>
  <i>-- hu : HasRealDiff (realPartXY f) x y (re c) (-im c)</i>
  <i>-- hv : HasRealDiff (imagPartXY f) x y (im c) (re c)</i>
  <i>-- ⊢ ux * vy - uy * vx = cabs c ^ 2</i>
  rw [<a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hux : HasPartialX (realPartXY f) x y ux">hux</span> <span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>.partialX, <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="huy : HasPartialY (realPartXY f) x y uy">huy</span> <span title="hu : HasRealDiff (realPartXY f) x y (re c) (-im c)">hu</span>.partialY,
    <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hvx : HasPartialX (imagPartXY f) x y vx">hvx</span> <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>.partialX, <a href="#decl-hasderivr-unique" title="LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'">hasDerivR_unique</a> <span title="hvy : HasPartialY (imagPartXY f) x y vy">hvy</span> <span title="hv : HasRealDiff (imagPartXY f) x y (im c) (re c)">hv</span>.partialY, <a href="S01_Definition.md#decl-cabs-sq" title="LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2">cabs_sq</a>]
  <i>-- ⊢ re c * re c - -im c * im c = re c ^ 2 + im c ^ 2</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`cabs`](S01_Definition.md#decl-cabs "LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`HasDeriv`](S05_ComplexDifferentiability.md#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop"), [`HasPartialX`](#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop"), [`HasPartialY`](#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop") · **Uses:** [`cabs_sq`](S01_Definition.md#decl-cabs-sq "LangComplex.cabs_sq {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ^ 2 = re z ^ 2 + im z ^ 2"), [`hasDerivR_unique`](#decl-hasderivr-unique "LangComplex.hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d) (h' : HasDerivR g x d') : d = d'"), [`partialX`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialX u x y p"), [`partialY`](#decl-hasrealdiff-partialx "LangComplex.HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) : HasPartialY u x y q"), [`hasRealDiff_of_hasDeriv`](#decl-hasrealdiff-of-hasderiv "LangComplex.hasRealDiff_of_hasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y : ℝ} {c : C} (hf : HasDeriv f (↑x + ↑y * i) c) : HasRealDiff (realPartXY f) x y (re c) (-im c) ∧ HasRealDiff (imagPartXY f) x y (im c) (re c)")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="the-converse-p-32"></a>

## The converse (p. 32)

"Conversely, let $`u(x, y)`$ and $`v(x, y)`$ be two functions satisfying the Cauchy–Riemann
equations [...]. Then it is immediately verified by reversing the above steps that $`f`$ is
complex-differentiable." Reversing the steps needs the real differentiability of $`F`$,
which is where we start.

<a id="decl-hasderiv-of-hasrealdiff"></a>

**Theorem 6.2.** If $`u`$ and $`v`$ are differentiable at $`(x, y)`$ in the sense of real
variables and their partial derivatives satisfy the Cauchy–Riemann equations, then $`f`$ is
differentiable at $`z = x + iy`$, with
$`f'(z) = \partial u/\partial x - i\,\partial u/\partial y`$.

*Proof.* Lang's steps, reversed. Let $`c = u_x - iu_y`$, and $`w = h + ik \neq 0`$. By the
Cauchy–Riemann equations, $`cw = (u_x h + u_y k) + i(v_x h + v_y k)`$, so the real and
imaginary parts of $`E = f(z + w) - f(z) - cw`$ are the errors of $`u`$ and $`v`$. Each is at
most $`\varepsilon(\lvert h\rvert + \lvert k\rvert) \le 2\varepsilon\lvert w\rvert`$. So
$`\lvert E\rvert \le 4\varepsilon\lvert w\rvert`$, and the Newton quotient differs from $`c`$
by $`\lvert E\rvert/\lvert w\rvert \le 4\varepsilon`$.

<pre>
<b>theorem</b> <a href="#decl-hasderiv-of-hasrealdiff" title="LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)">hasDeriv_of_hasRealDiff</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="ux : ℝ">ux</span> <span title="uy : ℝ">uy</span> <span title="vx : ℝ">vx</span> <span title="vy : ℝ">vy</span> : ℝ}
    (<span title="hu : HasRealDiff (realPartXY f) x y ux uy">hu</span> : <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="ux : ℝ">ux</span> <span title="uy : ℝ">uy</span>) (<span title="hv : HasRealDiff (imagPartXY f) x y vx vy">hv</span> : <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="vx : ℝ">vx</span> <span title="vy : ℝ">vy</span>)
    (<span title="cr₁ : ux = vy">cr₁</span> : <span title="ux : ℝ">ux</span> = <span title="vy : ℝ">vy</span>) (<span title="cr₂ : uy = -vx">cr₂</span> : <span title="uy : ℝ">uy</span> = -<span title="vx : ℝ">vx</span>) :
    <a href="S05_ComplexDifferentiability.md#decl-hasderiv" title="LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop">HasDeriv</a> <span title="f : C → C">f</span> ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) ((<span title="ux : ℝ">ux</span> : <span title="C : Type u_1">C</span>) - (<span title="uy : ℝ">uy</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>) := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- x y ux uy vx vy : ℝ</i>
  <i>-- hu : HasRealDiff (realPartXY f) x y ux uy</i>
  <i>-- hv : HasRealDiff (imagPartXY f) x y vx vy</i>
  <i>-- cr₁ : ux = vy</i>
  <i>-- cr₂ : uy = -vx</i>
  <i>-- ⊢ HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)</i>
  set <span title="z : C">z</span> : <span title="C : Type u_1">C</span> := (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
  <i>-- z : C := ↑x + ↑y * i</i>
  <i>-- ⊢ HasDeriv f z (↑ux - ↑uy * i)</i>
  set <span title="c : C">c</span> : <span title="C : Type u_1">C</span> := (<span title="ux : ℝ">ux</span> : <span title="C : Type u_1">C</span>) - (<span title="uy : ℝ">uy</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>
  <i>-- c : C := ↑ux - ↑uy * i</i>
  <i>-- ⊢ HasDeriv f z c</i>
  <b>have</b> <span title="hc : c = ↑ux + ↑(-uy) * i">hc</span> : <span title="c : C">c</span> = (<span title="ux : ℝ">ux</span> : <span title="C : Type u_1">C</span>) + ((-<span title="uy : ℝ">uy</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
  <i>-- hc : c = ↑ux + ↑(-uy) * i</i>
  <i>-- ⊢ HasDeriv f z c</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε</i>
  obtain ⟨<span title="δ : ℝ">δ</span>, <span title="hδ : δ &gt; 0">hδ</span>, <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤ ε / 8 * (|h| + |k|)">hδu</span>⟩ := <span title="hu : HasRealDiff (realPartXY f) x y ux uy">hu</span> (<span title="ε : ℝ">ε</span> / 8) (<b>by</b> positivity)
  <i>-- δ : ℝ</i>
  <i>-- hδ : δ &gt; 0</i>
  <i>-- hδu :</i>
  <i>--   ∀ (h k : ℝ),</i>
  <i>--     |h| &lt; δ →</i>
  <i>--       |k| &lt; δ →</i>
  <i>--         |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤</i>
  <i>--           ε / 8 * (|h| + |k|)</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε</i>
  obtain ⟨<span title="δ' : ℝ">δ'</span>, <span title="hδ' : δ' &gt; 0">hδ'</span>, <span title="hδv : ∀ (h k : ℝ), |h| &lt; δ' → |k| &lt; δ' → |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤ ε / 8 * (|h| + |k|)">hδv</span>⟩ := <span title="hv : HasRealDiff (imagPartXY f) x y vx vy">hv</span> (<span title="ε : ℝ">ε</span> / 8) (<b>by</b> positivity)
  <i>-- δ' : ℝ</i>
  <i>-- hδ' : δ' &gt; 0</i>
  <i>-- hδv :</i>
  <i>--   ∀ (h k : ℝ),</i>
  <i>--     |h| &lt; δ' →</i>
  <i>--       |k| &lt; δ' →</i>
  <i>--         |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤</i>
  <i>--           ε / 8 * (|h| + |k|)</i>
  <i>-- ⊢ ∃ δ &gt; 0, ∀ z_1 ∈ {h | h ≠ 0}, cabs (z_1 - 0) &lt; δ → cabs (newtonQuot f z z_1 - c) &lt; ε</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ : δ &gt; 0">hδ</span> <span title="hδ' : δ' &gt; 0">hδ'</span>, <b>fun</b> <span title="w : C">w</span> <span title="hw : w ∈ {h | h ≠ 0}">hw</span> <span title="hwδ : cabs (w - 0) &lt; min δ δ'">hwδ</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- w : C</i>
  <i>-- hw : w ∈ {h | h ≠ 0}</i>
  <i>-- hwδ : cabs (w - 0) &lt; min δ δ'</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L74" title="Set.mem_ofPred_eq {α : Type u} {x : α} {p : α → Prop} : (x ∈ {y | p y}) = p x">Set.mem_ofPred_eq</a>] <b>at</b> <span title="hw : w ∈ {h | h ≠ 0}">hw</span>
  <i>-- hw : w ≠ 0</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L352" title="sub_zero {G : Type u_3} [SubNegZeroMonoid G] (a : G) : a - 0 = a">sub_zero</a>] <b>at</b> <span title="hwδ : cabs (w - 0) &lt; min δ δ'">hwδ</span>
  <i>-- hwδ : cabs w &lt; min δ δ'</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  set <span title="h : ℝ">h</span> := <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> <span title="w : C">w</span>
  <i>-- h : ℝ := re w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  set <span title="k : ℝ">k</span> := <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> <span title="w : C">w</span>
  <i>-- k : ℝ := im w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="hh : |h| ≤ cabs w">hh</span> : |<span title="h : ℝ">h</span>| ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <a href="S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs" title="LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z">abs_re_le_cabs</a> <span title="w : C">w</span>
  <i>-- hh : |h| ≤ cabs w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="hk : |k| ≤ cabs w">hk</span> : |<span title="k : ℝ">k</span>| ≤ <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <a href="S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs" title="LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z">abs_im_le_cabs</a> <span title="w : C">w</span>
  <i>-- hk : |k| ≤ cabs w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="eu : |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤ ε / 8 * (|h| + |k|)">eu</span> := <span title="hδu : ∀ (h k : ℝ), |h| &lt; δ → |k| &lt; δ → |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤ ε / 8 * (|h| + |k|)">hδu</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> (<b>by</b> linarith only [<span title="hh : |h| ≤ cabs w">hh</span>, <span title="hwδ : cabs w &lt; min δ δ'">hwδ</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>])
    (<b>by</b> linarith only [<span title="hk : |k| ≤ cabs w">hk</span>, <span title="hwδ : cabs w &lt; min δ δ'">hwδ</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>])
  <i>-- eu :</i>
  <i>--   |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤</i>
  <i>--     ε / 8 * (|h| + |k|)</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="ev : |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤ ε / 8 * (|h| + |k|)">ev</span> := <span title="hδv : ∀ (h k : ℝ), |h| &lt; δ' → |k| &lt; δ' → |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤ ε / 8 * (|h| + |k|)">hδv</span> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> (<b>by</b> linarith only [<span title="hh : |h| ≤ cabs w">hh</span>, <span title="hwδ : cabs w &lt; min δ δ'">hwδ</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>])
    (<b>by</b> linarith only [<span title="hk : |k| ≤ cabs w">hk</span>, <span title="hwδ : cabs w &lt; min δ δ'">hwδ</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> <span title="δ : ℝ">δ</span> <span title="δ' : ℝ">δ'</span>])
  <i>-- ev :</i>
  <i>--   |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤</i>
  <i>--     ε / 8 * (|h| + |k|)</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <i>-- the real and imaginary parts of E = f(z + w) - f(z) - cw</i>
  <b>have</b> <span title="hz : z + w = ↑(x + h) + ↑(y + k) * i">hz</span> : <span title="z : C">z</span> + <span title="w : C">w</span> = ((<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <a href="#decl-add-shift" title="LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i">add_shift</a> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="w : C">w</span>
  <i>-- hz : z + w = ↑(x + h) + ↑(y + k) * i</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="reE : re (f (z + w) - f z - c * w) = realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)">reE</span> : <a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>)
      = <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<span title="ux : ℝ">ux</span> * <span title="h : ℝ">h</span> + <span title="uy : ℝ">uy</span> * <span title="k : ℝ">k</span>) := <b>by</b>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w">re_sub</a>, <a href="#decl-re-mul" title="LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w">re_mul</a>, <span title="hc : c = ↑ux + ↑(-uy) * i">hc</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <span title="hz : z + w = ↑(x + h) + ↑(y + k) * i">hz</span>, <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a>, <a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a>]
    <i>-- after rewriting with `re_sub`:</i>
    <i>--   ⊢ re (f (z + w) - f z) - re (c * w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `re_sub`:</i>
    <i>--   ⊢ re (f (z + w)) - re (f z) - re (c * w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `re_mul`:</i>
    <i>--   ⊢ re (f (z + w)) - re (f z) - (re c * re w - im c * im w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `hc`:</i>
    <i>--   ⊢ re (f (z + w)) - re (f z) -</i>
    <i>--         (re (↑ux + ↑(-uy) * i) * re w - im (↑ux + ↑(-uy) * i) * im w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ re (f (z + w)) - re (f z) - (ux * re w - im (↑ux + ↑(-uy) * i) * im w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ re (f (z + w)) - re (f z) - (ux * re w - -uy * im w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `hz`:</i>
    <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (ux * re w - -uy * im w) =</i>
    <i>--       realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `realPartXY`:</i>
    <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (ux * re w - -uy * im w) =</i>
    <i>--       re (f (↑(x + h) + ↑(y + k) * i)) - realPartXY f x y - (ux * h + uy * k)</i>
    <i>-- after rewriting with `realPartXY`:</i>
    <i>--   ⊢ re (f (↑(x + h) + ↑(y + k) * i)) - re (f z) - (ux * re w - -uy * im w) =</i>
    <i>--       re (f (↑(x + h) + ↑(y + k) * i)) - re (f (↑x + ↑y * i)) - (ux * h + uy * k)</i>
    ring
  <i>-- reE :</i>
  <i>--   re (f (z + w) - f z - c * w) =</i>
  <i>--     realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="imE : im (f (z + w) - f z - c * w) = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)">imE</span> : <a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>)
      = <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<span title="vx : ℝ">vx</span> * <span title="h : ℝ">h</span> + <span title="vy : ℝ">vy</span> * <span title="k : ℝ">k</span>) := <b>by</b>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>, <a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w">im_sub</a>, <a href="#decl-im-mul" title="LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w">im_mul</a>, <span title="hc : c = ↑ux + ↑(-uy) * i">hc</span>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>, <span title="hz : z + w = ↑(x + h) + ↑(y + k) * i">hz</span>, <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a>, <a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a>, <span title="cr₁ : ux = vy">cr₁</span>, <span title="cr₂ : uy = -vx">cr₂</span>]
    <i>-- after rewriting with `im_sub`:</i>
    <i>--   ⊢ im (f (z + w) - f z) - im (c * w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `im_sub`:</i>
    <i>--   ⊢ im (f (z + w)) - im (f z) - im (c * w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `im_mul`:</i>
    <i>--   ⊢ im (f (z + w)) - im (f z) - (re c * im w + im c * re w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `hc`:</i>
    <i>--   ⊢ im (f (z + w)) - im (f z) -</i>
    <i>--         (re (↑ux + ↑(-uy) * i) * im w + im (↑ux + ↑(-uy) * i) * re w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   ⊢ im (f (z + w)) - im (f z) - (ux * im w + im (↑ux + ↑(-uy) * i) * re w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   ⊢ im (f (z + w)) - im (f z) - (ux * im w + -uy * re w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `hz`:</i>
    <i>--   ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (ux * im w + -uy * re w) =</i>
    <i>--       imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `imagPartXY`:</i>
    <i>--   ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (ux * im w + -uy * re w) =</i>
    <i>--       im (f (↑(x + h) + ↑(y + k) * i)) - imagPartXY f x y - (vx * h + vy * k)</i>
    <i>-- after rewriting with `imagPartXY`:</i>
    <i>--   ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (ux * im w + -uy * re w) =</i>
    <i>--       im (f (↑(x + h) + ↑(y + k) * i)) - im (f (↑x + ↑y * i)) - (vx * h + vy * k)</i>
    <i>-- after rewriting with `cr₁`:</i>
    <i>--   ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (vy * im w + -uy * re w) =</i>
    <i>--       im (f (↑(x + h) + ↑(y + k) * i)) - im (f (↑x + ↑y * i)) - (vx * h + vy * k)</i>
    <i>-- after rewriting with `cr₂`:</i>
    <i>--   ⊢ im (f (↑(x + h) + ↑(y + k) * i)) - im (f z) - (vy * im w + - -vx * re w) =</i>
    <i>--       im (f (↑(x + h) + ↑(y + k) * i)) - im (f (↑x + ↑y * i)) - (vx * h + vy * k)</i>
    ring
  <i>-- imE :</i>
  <i>--   im (f (z + w) - f z - c * w) =</i>
  <i>--     imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="hE : cabs (f (z + w) - f z - c * w) ≤ ε / 2 * cabs w">hE</span> : <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>) ≤ <span title="ε : ℝ">ε</span> / 2 * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b>
    <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>)
        ≤ |<a href="S01_Definition.md#decl-re" title="LangComplex.re {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">re</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>)| + |<a href="S01_Definition.md#decl-im" title="LangComplex.im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">im</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>)| :=
          <a href="S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> _
      _ ≤ <span title="ε : ℝ">ε</span> / 8 * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|) + <span title="ε : ℝ">ε</span> / 8 * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|) := <b>by</b> rw [<span title="reE : re (f (z + w) - f z - c * w) = realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)">reE</span>, <span title="imE : im (f (z + w) - f z - c * w) = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)">imE</span>]; exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean#L173" title="add_le_add {α : Type u_1} {a b c d : α} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d">add_le_add</a> <span title="eu : |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| ≤ ε / 8 * (|h| + |k|)">eu</span> <span title="ev : |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤ ε / 8 * (|h| + |k|)">ev</span>
                                                          <i>-- after rewriting with `reE`:</i>
                                                          <i>--   ⊢ |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| +</i>
                                                          <i>--         |im (f (z + w) - f z - c * w)| ≤</i>
                                                          <i>--       ε / 8 * (|h| + |k|) + ε / 8 * (|h| + |k|)</i>
                                                          <i>-- after rewriting with `imE`:</i>
                                                          <i>--   ⊢ |realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k)| +</i>
                                                          <i>--         |imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k)| ≤</i>
                                                          <i>--       ε / 8 * (|h| + |k|) + ε / 8 * (|h| + |k|)</i>
      _ ≤ <span title="ε : ℝ">ε</span> / 2 * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b> nlinarith only [<span title="hh : |h| ≤ cabs w">hh</span>, <span title="hk : |k| ≤ cabs w">hk</span>, <span title="hε : ε &gt; 0">hε</span>]
  <i>-- hE : cabs (f (z + w) - f z - c * w) ≤ ε / 2 * cabs w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <b>have</b> <span title="hwpos : 0 &lt; cabs w">hwpos</span> : 0 &lt; <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> := <b>by</b>
    rcases (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z">cabs_nonneg</a> <span title="w : C">w</span>).lt_or_eq <b>with</b> <span title="h' : 0 &lt; cabs w">h'</span> | <span title="h' : 0 = cabs w">h'</span>
    <i>-- case inl</i>
    <i>-- h' : 0 &lt; cabs w</i>
    <i>-- ⊢ 0 &lt; cabs w</i>
    <i>--</i>
    <i>-- case inr</i>
    <i>-- h' : 0 = cabs w</i>
    <i>-- ⊢ 0 &lt; cabs w</i>
    · exact <span title="h' : 0 &lt; cabs w">h'</span>
      <i>-- ✓ goal closed</i>
    · exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L330" title="absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b">absurd</a> (<a href="S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero" title="LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0">eq_zero_of_cabs_eq_zero</a> <span title="h' : 0 = cabs w">h'</span>.symm) <span title="hw : w ≠ 0">hw</span>
  <i>-- hwpos : 0 &lt; cabs w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  <i>-- the Newton quotient minus c is E/w</i>
  <b>have</b> <span title="hq : newtonQuot f z w - c = (f (z + w) - f z - c * w) * inv w">hq</span> : <a href="S05_ComplexDifferentiability.md#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a> <span title="f : C → C">f</span> <span title="z : C">z</span> <span title="w : C">w</span> - <span title="c : C">c</span> = (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>) * <a href="S01_Definition.md#decl-inv" title="LangComplex.inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : C">inv</a> <span title="w : C">w</span> := <b>by</b>
    rw [<a href="S05_ComplexDifferentiability.md#decl-newtonquot" title="LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C">newtonQuot</a>]
    <i>-- ⊢ (f (z + w) - f z) * inv w - c = (f (z + w) - f z - c * w) * inv w</i>
    linear_combination <span title="c : C">c</span> * <a href="S01_Definition.md#decl-mul-inv" title="LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1">mul_inv</a> <span title="hw : w ≠ 0">hw</span>
  <i>-- hq : newtonQuot f z w - c = (f (z + w) - f z - c * w) * inv w</i>
  <i>-- ⊢ cabs (newtonQuot f z w - c) &lt; ε</i>
  rw [<span title="hq : newtonQuot f z w - c = (f (z + w) - f z - c * w) * inv w">hq</span>, <a href="S01_Definition.md#decl-cabs-mul" title="LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β">cabs_mul</a>, <a href="S05_ComplexDifferentiability.md#decl-cabs-inv" title="LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹">cabs_inv</a> <span title="hw : w ≠ 0">hw</span>]
  <i>-- after rewriting with `hq`:</i>
  <i>--   ⊢ cabs ((f (z + w) - f z - c * w) * inv w) &lt; ε</i>
  <i>-- after rewriting with `cabs_mul`:</i>
  <i>--   ⊢ cabs (f (z + w) - f z - c * w) * cabs (inv w) &lt; ε</i>
  <i>-- after rewriting with `cabs_inv hw`:</i>
  <i>--   ⊢ cabs (f (z + w) - f z - c * w) * (cabs w)⁻¹ &lt; ε</i>
  <b>calc</b> <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> (<span title="f : C → C">f</span> (<span title="z : C">z</span> + <span title="w : C">w</span>) - <span title="f : C → C">f</span> <span title="z : C">z</span> - <span title="c : C">c</span> * <span title="w : C">w</span>) * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>)⁻¹ ≤ <span title="ε : ℝ">ε</span> / 2 * <a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span> * (<a href="S01_Definition.md#decl-cabs" title="LangComplex.cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ℝ">cabs</a> <span title="w : C">w</span>)⁻¹ := <b>by</b>
        gcongr
        <i>-- ✓ goal closed</i>
    _ = <span title="ε : ℝ">ε</span> / 2 := <b>by</b> field_simp
    _ &lt; <span title="ε : ℝ">ε</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L128" title="half_lt_self {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] : 0 &lt; a → a / 2 &lt; a">half_lt_self</a> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`HasDeriv`](S05_ComplexDifferentiability.md#decl-hasderiv "LangComplex.HasDeriv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z a : C) : Prop"), [`HasRealDiff`](#decl-hasrealdiff "LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop") · **Unfolds:** [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`newtonQuot`](S05_ComplexDifferentiability.md#decl-newtonquot "LangComplex.newtonQuot {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (z h : C) : C") · **Uses:** [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`mul_inv`](S01_Definition.md#decl-mul-inv "LangComplex.mul_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (hz : z ≠ 0) : z * inv z = 1"), [`cabs_nonneg`](S01_Definition.md#decl-cabs "LangComplex.cabs_nonneg {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : 0 ≤ cabs z"), [`cabs_mul`](S01_Definition.md#decl-cabs-mul "LangComplex.cabs_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (α β : C) : cabs (α * β) = cabs α * cabs β"), [`eq_zero_of_cabs_eq_zero`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.eq_zero_of_cabs_eq_zero {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {z : C} (h : cabs z = 0) : z = 0"), [`re_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.re_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : re (z - w) = re z - re w"), [`im_sub`](S04_LimitsAndCompactSets.md#decl-eq-zero-of-cabs-eq-zero "LangComplex.im_sub {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z w : C) : im (z - w) = im z - im w"), [`abs_re_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_re_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |re z| ≤ cabs z"), [`abs_im_le_cabs`](S04_LimitsAndCompactSets.md#decl-abs-re-le-cabs "LangComplex.abs_im_le_cabs {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : |im z| ≤ cabs z"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`cabs_inv`](S05_ComplexDifferentiability.md#decl-cabs-inv "LangComplex.cabs_inv {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹"), [`re_mul`](#decl-re-mul "LangComplex.re_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : re (c * w) = re c * re w - im c * im w"), [`im_mul`](#decl-im-mul "LangComplex.im_mul {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (c w : C) : im (c * w) = re c * im w + im c * re w"), [`add_shift`](#decl-add-shift "LangComplex.add_shift {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (x y : ℝ) (w : C) : ↑x + ↑y * i + w = ↑(x + re w) + ↑(y + im w) * i")<br>**Used by:** [`holomorphic_of_cauchy_riemann`](#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<sub>[↑ contents](#contents)</sub>

<a id="exercise-1-p-33"></a>

## Exercise 1 (p. 33)

"Prove in detail that if $`u, v`$ satisfy the Cauchy–Riemann equations, then the function
$`f(x + iy) = u(x, y) + iv(x, y)`$ is holomorphic." Here $`u, v`$ are continuously
differentiable, as Lang assumes in the text.

*Hint.* By Theorem 6.2 it is enough to show that a function $`u(x, y)`$ with continuous
partial derivatives is differentiable in the sense of real variables. Go from $`(x, y)`$ to
$`(x + h, y + k)`$ in two steps, first horizontally, then vertically, and apply the mean
value theorem to each step.

<details>
<summary>Solution</summary>

<a id="decl-continuousat"></a>

$`g(x, y)`$ is **continuous** at $`(x_0, y_0)`$, for a function of two real variables.

<pre>
<b>def</b> <a href="#decl-continuousat" title="LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop">ContinuousAt₂</a> (<span title="g : ℝ → ℝ → ℝ">g</span> : ℝ → ℝ → ℝ) (<span title="x₀ : ℝ">x₀</span> <span title="y₀ : ℝ">y₀</span> : ℝ) : Prop :=
  ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ, |<span title="x : ℝ">x</span> - <span title="x₀ : ℝ">x₀</span>| &lt; <span title="δ : ℝ">δ</span> → |<span title="y : ℝ">y</span> - <span title="y₀ : ℝ">y₀</span>| &lt; <span title="δ : ℝ">δ</span> → |<span title="g : ℝ → ℝ → ℝ">g</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - <span title="g : ℝ → ℝ → ℝ">g</span> <span title="x₀ : ℝ">x₀</span> <span title="y₀ : ℝ">y₀</span>| &lt; <span title="ε : ℝ">ε</span>
</pre>

<sub>**Used to build:** [`IsC1On`](#decl-isc1on "LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop") · **Results about it:** [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

<a id="decl-hasrealdiff-of-continuous-partials"></a>

**Continuous partial derivatives give real differentiability.** Suppose that near
$`(x, y)`$, $`u`$ has partial derivatives $`u_x(s, t)`$ and $`u_y(s, t)`$ and that these are
continuous at $`(x, y)`$. Then $`u`$ is differentiable at $`(x, y)`$.

*Proof.* By the mean value theorem, applied to $`s \mapsto u(s, y+k)`$ and to
$`t \mapsto u(x, t)`$,
```math
u(x+h, y+k) - u(x, y) = \underbrace{u_x(s, y+k)\,h}_{\text{horizontal}}
+ \underbrace{u_y(x, t)\,k}_{\text{vertical}}
```
for some $`s`$ between $`x`$ and $`x+h`$ and $`t`$ between $`y`$ and $`y+k`$. By continuity,
$`u_x(s, y+k)`$ and $`u_y(x, t)`$ are within $`\varepsilon`$ of $`u_x(x, y)`$ and $`u_y(x, y)`$.

<pre>
<b>theorem</b> <a href="#decl-hasrealdiff-of-continuous-partials" title="LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 &lt; δ₀) (hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…">hasRealDiff_of_continuous_partials</a> {<span title="u : ℝ → ℝ → ℝ">u</span> <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="uy : ℝ → ℝ → ℝ">uy</span> : ℝ → ℝ → ℝ} {<span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="δ₀ : ℝ">δ₀</span> : ℝ} (<span title="hδ₀ : 0 &lt; δ₀">hδ₀</span> : 0 &lt; <span title="δ₀ : ℝ">δ₀</span>)
    (<span title="hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)">hx</span> : ∀ <span title="s : ℝ">s</span> <span title="t : ℝ">t</span>, |<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span>| &lt; <span title="δ₀ : ℝ">δ₀</span> → |<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span>| &lt; <span title="δ₀ : ℝ">δ₀</span> → <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span>))
    (<span title="hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)">hy</span> : ∀ <span title="s : ℝ">s</span> <span title="t : ℝ">t</span>, |<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span>| &lt; <span title="δ₀ : ℝ">δ₀</span> → |<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span>| &lt; <span title="δ₀ : ℝ">δ₀</span> → <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span>))
    (<span title="cx : ContinuousAt₂ ux x y">cx</span> : <a href="#decl-continuousat" title="LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop">ContinuousAt₂</a> <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) (<span title="cy : ContinuousAt₂ uy x y">cy</span> : <a href="#decl-continuousat" title="LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop">ContinuousAt₂</a> <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) :
    <a href="#decl-hasrealdiff" title="LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop">HasRealDiff</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> (<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) (<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) := <b>by</b>
  <i>-- u ux uy : ℝ → ℝ → ℝ</i>
  <i>-- x y δ₀ : ℝ</i>
  <i>-- hδ₀ : 0 &lt; δ₀</i>
  <i>-- hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)</i>
  <i>-- hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)</i>
  <i>-- cx : ContinuousAt₂ ux x y</i>
  <i>-- cy : ContinuousAt₂ uy x y</i>
  <i>-- ⊢ HasRealDiff u x y (ux x y) (uy x y)</i>
  intro <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- ε : ℝ</i>
  <i>-- hε : ε &gt; 0</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h k : ℝ),</i>
  <i>--       |h| &lt; δ →</i>
  <i>--         |k| &lt; δ →</i>
  <i>--           |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  obtain ⟨<span title="δ₁ : ℝ">δ₁</span>, <span title="hδ₁ : δ₁ &gt; 0">hδ₁</span>, <span title="hcx : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₁ → |y_1 - y| &lt; δ₁ → |ux x_1 y_1 - ux x y| &lt; ε">hcx</span>⟩ := <span title="cx : ContinuousAt₂ ux x y">cx</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ₁ : ℝ</i>
  <i>-- hδ₁ : δ₁ &gt; 0</i>
  <i>-- hcx : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₁ → |y_1 - y| &lt; δ₁ → |ux x_1 y_1 - ux x y| &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h k : ℝ),</i>
  <i>--       |h| &lt; δ →</i>
  <i>--         |k| &lt; δ →</i>
  <i>--           |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  obtain ⟨<span title="δ₂ : ℝ">δ₂</span>, <span title="hδ₂ : δ₂ &gt; 0">hδ₂</span>, <span title="hcy : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₂ → |y_1 - y| &lt; δ₂ → |uy x_1 y_1 - uy x y| &lt; ε">hcy</span>⟩ := <span title="cy : ContinuousAt₂ uy x y">cy</span> <span title="ε : ℝ">ε</span> <span title="hε : ε &gt; 0">hε</span>
  <i>-- δ₂ : ℝ</i>
  <i>-- hδ₂ : δ₂ &gt; 0</i>
  <i>-- hcy : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₂ → |y_1 - y| &lt; δ₂ → |uy x_1 y_1 - uy x y| &lt; ε</i>
  <i>-- ⊢ ∃ δ &gt; 0,</i>
  <i>--     ∀ (h k : ℝ),</i>
  <i>--       |h| &lt; δ →</i>
  <i>--         |k| &lt; δ →</i>
  <i>--           |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  refine <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ₀ : ℝ">δ₀</span> (<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1449" title="Min.min {α : Type u} [self : Min α] : α → α → α">min</a> <span title="δ₁ : ℝ">δ₁</span> <span title="δ₂ : ℝ">δ₂</span>), <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ₀ : 0 &lt; δ₀">hδ₀</span> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L204" title="lt_min {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a &lt; b) (h₂ : a &lt; c) : a &lt; min b c">lt_min</a> <span title="hδ₁ : δ₁ &gt; 0">hδ₁</span> <span title="hδ₂ : δ₂ &gt; 0">hδ₂</span>), <b>fun</b> <span title="h : ℝ">h</span> <span title="k : ℝ">k</span> <span title="hh : |h| &lt; min δ₀ (min δ₁ δ₂)">hh</span> <span title="hk : |k| &lt; min δ₀ (min δ₁ δ₂)">hk</span> =&gt; ?_<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- h k : ℝ</i>
  <i>-- hh : |h| &lt; min δ₀ (min δ₁ δ₂)</i>
  <i>-- hk : |k| &lt; min δ₀ (min δ₁ δ₂)</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hh₀ : |h| &lt; δ₀">hh₀</span> := <span title="hh : |h| &lt; min δ₀ (min δ₁ δ₂)">hh</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _)
  <i>-- hh₀ : |h| &lt; δ₀</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hk₀ : |k| &lt; δ₀">hk₀</span> := <span title="hk : |k| &lt; min δ₀ (min δ₁ δ₂)">hk</span>.trans_le (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _)
  <i>-- hk₀ : |k| &lt; δ₀</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hh₁ : |h| &lt; δ₁">hh₁</span> := <span title="hh : |h| &lt; min δ₀ (min δ₁ δ₂)">hh</span>.trans_le ((<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _).trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- hh₁ : |h| &lt; δ₁</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hk₁ : |k| &lt; δ₁">hk₁</span> := <span title="hk : |k| &lt; min δ₀ (min δ₁ δ₂)">hk</span>.trans_le ((<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _).trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L162" title="min_le_left {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ a">min_le_left</a> _ _))
  <i>-- hk₁ : |k| &lt; δ₁</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hk₂ : |k| &lt; δ₂">hk₂</span> := <span title="hk : |k| &lt; min δ₀ (min δ₁ δ₂)">hk</span>.trans_le ((<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _).trans (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L165" title="min_le_right {α : Type u_1} [LinearOrder α] (a b : α) : min a b ≤ b">min_le_right</a> _ _))
  <i>-- hk₂ : |k| &lt; δ₂</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <i>-- horizontal step: u(x+h, y+k) - u(x, y+k) = u_x(s, y+k) h</i>
  obtain ⟨<span title="s : ℝ">s</span>, <span title="hs : s ∈ Set.uIcc x (x + h)">hs</span>, <span title="horiz : u (x + h) (y + k) - u x (y + k) = ux s (y + k) * (x + h - x)">horiz</span>⟩ := <a href="../Prerequisites.md#decl-mean-value" title="Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)">mean_value</a> (g := <b>fun</b> <span title="r : ℝ">r</span> =&gt; <span title="u : ℝ → ℝ → ℝ">u</span> <span title="r : ℝ">r</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>)) (g' := <b>fun</b> <span title="r : ℝ">r</span> =&gt; <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="r : ℝ">r</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>))
    (a := <span title="x : ℝ">x</span>) (b := <span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r ∈ Set.uIcc x (x + h)">hr</span> =&gt; <b>by</b>
      <b>have</b> <span title="this : |r - x| ≤ |x + h - x|"></span>:= <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Pointwise/Interval.lean#L532" title="Set.abs_sub_left_of_mem_uIcc {α : Type u_1} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a b c : α} (h : c ∈ Set.uIcc a b) : |c - a| ≤ |b - a|">Set.abs_sub_left_of_mem_uIcc</a> <span title="hr : r ∈ Set.uIcc x (x + h)">hr</span>
      <i>-- this : |r - x| ≤ |x + h - x|</i>
      <i>-- ⊢ HasDerivR (fun r =&gt; u r (y + k)) r (ux r (y + k))</i>
      rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>] <b>at</b> <span title="this : |r - x| ≤ |x + h - x|">this</span>
      <i>-- this : |r - x| ≤ |h|</i>
      <i>-- ⊢ HasDerivR (fun r =&gt; u r (y + k)) r (ux r (y + k))</i>
      exact <span title="hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)">hx</span> <span title="r : ℝ">r</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) (<b>by</b> linarith only [<span title="this : |r - x| ≤ |h|">this</span>, <span title="hh₀ : |h| &lt; δ₀">hh₀</span>]) (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>])
  <i>-- s : ℝ</i>
  <i>-- hs : s ∈ Set.uIcc x (x + h)</i>
  <i>-- horiz : u (x + h) (y + k) - u x (y + k) = ux s (y + k) * (x + h - x)</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <i>-- vertical step: u(x, y+k) - u(x, y) = u_y(x, t) k</i>
  obtain ⟨<span title="t : ℝ">t</span>, <span title="ht : t ∈ Set.uIcc y (y + k)">ht</span>, <span title="vert : u x (y + k) - u x y = uy x t * (y + k - y)">vert</span>⟩ := <a href="../Prerequisites.md#decl-mean-value" title="Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)">mean_value</a> (g := <b>fun</b> <span title="r : ℝ">r</span> =&gt; <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="r : ℝ">r</span>) (g' := <b>fun</b> <span title="r : ℝ">r</span> =&gt; <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="r : ℝ">r</span>)
    (a := <span title="y : ℝ">y</span>) (b := <span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) <b>fun</b> <span title="r : ℝ">r</span> <span title="hr : r ∈ Set.uIcc y (y + k)">hr</span> =&gt; <b>by</b>
      <b>have</b> <span title="this : |r - y| ≤ |y + k - y|"></span>:= <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Pointwise/Interval.lean#L532" title="Set.abs_sub_left_of_mem_uIcc {α : Type u_1} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a b c : α} (h : c ∈ Set.uIcc a b) : |c - a| ≤ |b - a|">Set.abs_sub_left_of_mem_uIcc</a> <span title="hr : r ∈ Set.uIcc y (y + k)">hr</span>
      <i>-- this : |r - y| ≤ |y + k - y|</i>
      <i>-- ⊢ HasDerivR (fun r =&gt; u x r) r (uy x r)</i>
      rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>] <b>at</b> <span title="this : |r - y| ≤ |y + k - y|">this</span>
      <i>-- this : |r - y| ≤ |k|</i>
      <i>-- ⊢ HasDerivR (fun r =&gt; u x r) r (uy x r)</i>
      exact <span title="hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)">hy</span> <span title="x : ℝ">x</span> <span title="r : ℝ">r</span> (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>]) (<b>by</b> linarith only [<span title="this : |r - y| ≤ |k|">this</span>, <span title="hk₀ : |k| &lt; δ₀">hk₀</span>])
  <i>-- t : ℝ</i>
  <i>-- ht : t ∈ Set.uIcc y (y + k)</i>
  <i>-- vert : u x (y + k) - u x y = uy x t * (y + k - y)</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  simp only [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>] <b>at</b> <span title="horiz : u (x + h) (y + k) - u x (y + k) = ux s (y + k) * (x + h - x)">horiz</span> <span title="vert : u x (y + k) - u x y = uy x t * (y + k - y)">vert</span>
  <i>-- horiz : u (x + h) (y + k) - u x (y + k) = ux s (y + k) * h</i>
  <i>-- vert : u x (y + k) - u x y = uy x t * k</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="hs' : |s - x| ≤ |h|">hs'</span> : |<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span>| ≤ |<span title="h : ℝ">h</span>| := <b>by</b>
    <b>have</b> <span title="this : |s - x| ≤ |x + h - x|"></span>:= <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Pointwise/Interval.lean#L532" title="Set.abs_sub_left_of_mem_uIcc {α : Type u_1} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a b c : α} (h : c ∈ Set.uIcc a b) : |c - a| ≤ |b - a|">Set.abs_sub_left_of_mem_uIcc</a> <span title="hs : s ∈ Set.uIcc x (x + h)">hs</span>
    <i>-- this : |s - x| ≤ |x + h - x|</i>
    <i>-- ⊢ |s - x| ≤ |h|</i>
    rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>] <b>at</b> <span title="this : |s - x| ≤ |x + h - x|">this</span>
  <i>-- hs' : |s - x| ≤ |h|</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="ht' : |t - y| ≤ |k|">ht'</span> : |<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span>| ≤ |<span title="k : ℝ">k</span>| := <b>by</b>
    <b>have</b> <span title="this : |t - y| ≤ |y + k - y|"></span>:= <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Pointwise/Interval.lean#L532" title="Set.abs_sub_left_of_mem_uIcc {α : Type u_1} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a b c : α} (h : c ∈ Set.uIcc a b) : |c - a| ≤ |b - a|">Set.abs_sub_left_of_mem_uIcc</a> <span title="ht : t ∈ Set.uIcc y (y + k)">ht</span>
    <i>-- this : |t - y| ≤ |y + k - y|</i>
    <i>-- ⊢ |t - y| ≤ |k|</i>
    rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>] <b>at</b> <span title="this : |t - y| ≤ |y + k - y|">this</span>
  <i>-- ht' : |t - y| ≤ |k|</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <i>-- continuity of the partial derivatives at (x, y)</i>
  <b>have</b> <span title="e1 : |ux s (y + k) - ux x y| &lt; ε">e1</span> : |<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="s : ℝ">s</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>| &lt; <span title="ε : ℝ">ε</span> :=
    <span title="hcx : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₁ → |y_1 - y| &lt; δ₁ → |ux x_1 y_1 - ux x y| &lt; ε">hcx</span> <span title="s : ℝ">s</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) (<b>by</b> linarith only [<span title="hs' : |s - x| ≤ |h|">hs'</span>, <span title="hh₁ : |h| &lt; δ₁">hh₁</span>]) (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L958" title="add_sub_cancel_left {G : Type u_3} [AddCommGroup G] (a b : G) : a + b - a = b">add_sub_cancel_left</a>])
  <i>-- e1 : |ux s (y + k) - ux x y| &lt; ε</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>have</b> <span title="e2 : |uy x t - uy x y| &lt; ε">e2</span> : |<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span> - <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>| &lt; <span title="ε : ℝ">ε</span> := <span title="hcy : ∀ (x_1 y_1 : ℝ), |x_1 - x| &lt; δ₂ → |y_1 - y| &lt; δ₂ → |uy x_1 y_1 - uy x y| &lt; ε">hcy</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span> (<b>by</b> rwa [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Defs.lean#L65" title="sub_self {G : Type u_1} [AddGroup G] (a : G) : a - a = 0">sub_self</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L103" title="abs_zero {α : Type u_1} [Lattice α] [AddGroup α] [AddLeftMono α] : |0| = 0">abs_zero</a>]) (<b>by</b> linarith)
  <i>-- e2 : |uy x t - uy x y| &lt; ε</i>
  <i>-- ⊢ |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)| ≤ ε * (|h| + |k|)</i>
  <b>calc</b> |<span title="u : ℝ → ℝ → ℝ">u</span> (<span title="x : ℝ">x</span> + <span title="h : ℝ">h</span>) (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> - (<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> * <span title="h : ℝ">h</span> + <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> * <span title="k : ℝ">k</span>)|
      = |(<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="s : ℝ">s</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) * <span title="h : ℝ">h</span> + (<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span> - <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) * <span title="k : ℝ">k</span>| := <b>by</b>
        congr 1
        <i>-- ⊢ u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k) =</i>
        <i>--     (ux s (y + k) - ux x y) * h + (uy x t - uy x y) * k</i>
        linear_combination <span title="horiz : u (x + h) (y + k) - u x (y + k) = ux s (y + k) * h">horiz</span> + <span title="vert : u x (y + k) - u x y = uy x t * k">vert</span>
        <i>-- ✓ goal closed</i>
    _ ≤ |(<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="s : ℝ">s</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) * <span title="h : ℝ">h</span>| + |(<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span> - <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) * <span title="k : ℝ">k</span>| := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L122" title="abs_add_le {α : Type u_1} [Lattice α] [AddCommGroup α] [AddLeftMono α] (a b : α) : |a + b| ≤ |a| + |b|">abs_add_le</a> _ _
    _ = |<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="s : ℝ">s</span> (<span title="y : ℝ">y</span> + <span title="k : ℝ">k</span>) - <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>| * |<span title="h : ℝ">h</span>| + |<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="t : ℝ">t</span> - <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>| * |<span title="k : ℝ">k</span>| := <b>by</b> rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Abs.lean#L52" title="abs_mul {α : Type u_1} [Ring α] [LinearOrder α] [IsOrderedRing α] (a b : α) : |a * b| = |a| * |b|">abs_mul</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Abs.lean#L52" title="abs_mul {α : Type u_1} [Ring α] [LinearOrder α] [IsOrderedRing α] (a b : α) : |a * b| = |a| * |b|">abs_mul</a>]
    _ ≤ <span title="ε : ℝ">ε</span> * |<span title="h : ℝ">h</span>| + <span title="ε : ℝ">ε</span> * |<span title="k : ℝ">k</span>| := <b>by</b> gcongr
    _ = <span title="ε : ℝ">ε</span> * (|<span title="h : ℝ">h</span>| + |<span title="k : ℝ">k</span>|) := <b>by</b> ring
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`HasRealDiff`](#decl-hasrealdiff "LangComplex.HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop"), [`HasPartialX`](#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop"), [`HasPartialY`](#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop"), [`ContinuousAt₂`](#decl-continuousat "LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop") · **Uses:** [`mean_value`](../Prerequisites.md#decl-mean-value "Reals.mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) : ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a)")<br>**Used by:** [`holomorphic_of_cauchy_riemann`](#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<a id="decl-isc1on"></a>

$`u`$ is **continuously differentiable** on $`U`$: at every $`x + iy \in U`$ its partial
derivatives are $`u_x(x, y)`$ and $`u_y(x, y)`$, and these are continuous.

<pre>
<b>def</b> <a href="#decl-isc1on" title="LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop">IsC1On</a> (<span title="u : ℝ → ℝ → ℝ">u</span> : ℝ → ℝ → ℝ) (<span title="U : Set C">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>) (<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="uy : ℝ → ℝ → ℝ">uy</span> : ℝ → ℝ → ℝ) : Prop :=
  ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ, (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> ∈ <span title="U : Set C">U</span> →
    <a href="#decl-haspartialx" title="LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop">HasPartialX</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> (<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) ∧ <a href="#decl-haspartialy" title="LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop">HasPartialY</a> <span title="u : ℝ → ℝ → ℝ">u</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> (<span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) ∧
      <a href="#decl-continuousat" title="LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop">ContinuousAt₂</a> <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> ∧ <a href="#decl-continuousat" title="LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop">ContinuousAt₂</a> <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>
</pre>

<sub>**Built from:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`HasPartialX`](#decl-haspartialx "LangComplex.HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop"), [`HasPartialY`](#decl-haspartialy "LangComplex.HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop"), [`ContinuousAt₂`](#decl-continuousat "LangComplex.ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop")<br>**Results about it:** [`holomorphic_of_cauchy_riemann`](#decl-holomorphic-of-cauchy-riemann "LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…")</sub>

<a id="decl-holomorphic-of-cauchy-riemann"></a>

**Exercise 1.** If $`u`$ and $`v`$ are continuously differentiable on the open set $`U`$
and satisfy the Cauchy–Riemann equations there, then $`f = u + iv`$ is holomorphic on $`U`$.

*Proof.* At $`z = x + iy \in U`$, a disc $`D(z, r)`$ lies in $`U`$, and so does the square
$`\lvert s - x\rvert, \lvert t - y\rvert < r/2`$. So the partial derivatives exist on that
square, and the previous theorem makes $`u`$ and $`v`$ differentiable at $`(x, y)`$.
Theorem 6.2 finishes.

<pre>
<b>theorem</b> <a href="#decl-holomorphic-of-cauchy-riemann" title="LangComplex.holomorphic_of_cauchy_riemann {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {U : Set C} (hU : IsOpenSet U) {ux uy vx vy : ℝ → ℝ → ℝ} (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy) (cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧…">holomorphic_of_cauchy_riemann</a> {<span title="f : C → C">f</span> : <span title="C : Type u_1">C</span> → <span title="C : Type u_1">C</span>} {<span title="U : Set C">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> <span title="C : Type u_1">C</span>} (<span title="hU : IsOpenSet U">hU</span> : <a href="S04_LimitsAndCompactSets.md#decl-isopenset" title="LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop">IsOpenSet</a> <span title="U : Set C">U</span>)
    {<span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="vx : ℝ → ℝ → ℝ">vx</span> <span title="vy : ℝ → ℝ → ℝ">vy</span> : ℝ → ℝ → ℝ}
    (<span title="hu : IsC1On (realPartXY f) U ux uy">hu</span> : <a href="#decl-isc1on" title="LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop">IsC1On</a> (<a href="S03_ComplexValuedFunctions.md#decl-realpartxy" title="LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">realPartXY</a> <span title="f : C → C">f</span>) <span title="U : Set C">U</span> <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="uy : ℝ → ℝ → ℝ">uy</span>) (<span title="hv : IsC1On (imagPartXY f) U vx vy">hv</span> : <a href="#decl-isc1on" title="LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop">IsC1On</a> (<a href="S03_ComplexValuedFunctions.md#decl-imagpartxy" title="LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ">imagPartXY</a> <span title="f : C → C">f</span>) <span title="U : Set C">U</span> <span title="vx : ℝ → ℝ → ℝ">vx</span> <span title="vy : ℝ → ℝ → ℝ">vy</span>)
    (<span title="cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧ uy x y = -vx x y">cr</span> : ∀ <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> : ℝ, (<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> ∈ <span title="U : Set C">U</span> → <span title="ux : ℝ → ℝ → ℝ">ux</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> = <span title="vy : ℝ → ℝ → ℝ">vy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> ∧ <span title="uy : ℝ → ℝ → ℝ">uy</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> = -<span title="vx : ℝ → ℝ → ℝ">vx</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span>) :
    <a href="S05_ComplexDifferentiability.md#decl-holomorphic" title="LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop">Holomorphic</a> <span title="f : C → C">f</span> <span title="U : Set C">U</span> := <b>by</b>
  <i>-- C : Type u_1</i>
  <i>-- f : C → C</i>
  <i>-- U : Set C</i>
  <i>-- hU : IsOpenSet U</i>
  <i>-- ux uy vx vy : ℝ → ℝ → ℝ</i>
  <i>-- hu : IsC1On (realPartXY f) U ux uy</i>
  <i>-- hv : IsC1On (imagPartXY f) U vx vy</i>
  <i>-- cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧ uy x y = -vx x y</i>
  <i>-- ⊢ Holomorphic f U</i>
  intro <span title="z : C">z</span> <span title="hz : z ∈ U">hz</span>
  <i>-- z : C</i>
  <i>-- hz : z ∈ U</i>
  <i>-- ⊢ ∃ a, HasDeriv f z a</i>
  obtain ⟨<span title="x : ℝ">x</span>, <span title="y : ℝ">y</span>, <span title="h._@.57533940._hygCtx._hyg.146 : z = ↑x + ↑y * i">rfl</span>⟩ := <a href="S01_Definition.md#decl-exists-repr" title="LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i">exists_repr</a> <span title="z : C">z</span>
  <i>-- x y : ℝ</i>
  <i>-- hz : ↑x + ↑y * i ∈ U</i>
  <i>-- ⊢ ∃ a, HasDeriv f (↑x + ↑y * i) a</i>
  obtain ⟨<span title="r : ℝ">r</span>, <span title="hr : r &gt; 0">hr</span>, <span title="hdisc : disc (↑x + ↑y * i) r ⊆ U">hdisc</span>⟩ := <span title="hU : IsOpenSet U">hU</span> _ <span title="hz : ↑x + ↑y * i ∈ U">hz</span>
  <i>-- r : ℝ</i>
  <i>-- hr : r &gt; 0</i>
  <i>-- hdisc : disc (↑x + ↑y * i) r ⊆ U</i>
  <i>-- ⊢ ∃ a, HasDeriv f (↑x + ↑y * i) a</i>
  <i>-- the square of half-side r/2 around (x, y) lies in the disc, hence in U</i>
  <b>have</b> <span title="square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U">square</span> : ∀ <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> : ℝ, |<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span>| &lt; <span title="r : ℝ">r</span> / 2 → |<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span>| &lt; <span title="r : ℝ">r</span> / 2 →
      (<span title="s : ℝ">s</span> : <span title="C : Type u_1">C</span>) + (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> ∈ <span title="U : Set C">U</span> := <b>by</b>
    intro <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span>
    <i>-- s t : ℝ</i>
    <i>-- hs : |s - x| &lt; r / 2</i>
    <i>-- ht : |t - y| &lt; r / 2</i>
    <i>-- ⊢ ↑s + ↑t * i ∈ U</i>
    apply <span title="hdisc : disc (↑x + ↑y * i) r ⊆ U">hdisc</span>
    <i>-- ⊢ ↑s + ↑t * i ∈ disc (↑x + ↑y * i) r</i>
    <b>have</b> <span title="hd : ↑s + ↑t * i - (↑x + ↑y * i) = ↑(s - x) + ↑(t - y) * i">hd</span> : (<span title="s : ℝ">s</span> : <span title="C : Type u_1">C</span>) + (<span title="t : ℝ">t</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> - ((<span title="x : ℝ">x</span> : <span title="C : Type u_1">C</span>) + (<span title="y : ℝ">y</span> : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)
        = ((<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a> := <b>by</b> push_cast; ring
    <i>-- hd : ↑s + ↑t * i - (↑x + ↑y * i) = ↑(s - x) + ↑(t - y) * i</i>
    <i>-- ⊢ ↑s + ↑t * i ∈ disc (↑x + ↑y * i) r</i>
    rw [<a href="S04_LimitsAndCompactSets.md#decl-closeddisc" title="LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) &lt; r">mem_disc</a>, <span title="hd : ↑s + ↑t * i - (↑x + ↑y * i) = ↑(s - x) + ↑(t - y) * i">hd</span>]
    <i>-- after rewriting with `mem_disc`:</i>
    <i>--   ⊢ cabs (↑s + ↑t * i - (↑x + ↑y * i)) &lt; r</i>
    <i>-- after rewriting with `hd`:</i>
    <i>--   ⊢ cabs (↑(s - x) + ↑(t - y) * i) &lt; r</i>
    <b>have</b> <span title="this : cabs (↑(s - x) + ↑(t - y) * i) ≤ |re (↑(s - x) + ↑(t - y) * i)| + |im (↑(s - x) + ↑(t - y) * i)|"></span>:= <a href="S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im" title="LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|">cabs_le_abs_re_add_abs_im</a> (((<span title="s : ℝ">s</span> - <span title="x : ℝ">x</span> : ℝ) : <span title="C : Type u_1">C</span>) + ((<span title="t : ℝ">t</span> - <span title="y : ℝ">y</span> : ℝ) : <span title="C : Type u_1">C</span>) * <a href="S01_Definition.md#decl-langcomplex" title="LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C">i</a>)
    <i>-- this :</i>
    <i>--   cabs (↑(s - x) + ↑(t - y) * i) ≤</i>
    <i>--     |re (↑(s - x) + ↑(t - y) * i)| + |im (↑(s - x) + ↑(t - y) * i)|</i>
    <i>-- ⊢ cabs (↑(s - x) + ↑(t - y) * i) &lt; r</i>
    rw [<a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a">re_repr</a>, <a href="S01_Definition.md#decl-eq-of-repr" title="LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b">im_repr</a>] <b>at</b> <span title="this : cabs (↑(s - x) + ↑(t - y) * i) ≤ |re (↑(s - x) + ↑(t - y) * i)| + |im (↑(s - x) + ↑(t - y) * i)|">this</span>
    <i>-- after rewriting with `re_repr`:</i>
    <i>--   this : cabs (↑(s - x) + ↑(t - y) * i) ≤ |s - x| + |im (↑(s - x) + ↑(t - y) * i)|</i>
    <i>--   ⊢ cabs (↑(s - x) + ↑(t - y) * i) &lt; r</i>
    <i>-- after rewriting with `im_repr`:</i>
    <i>--   this : cabs (↑(s - x) + ↑(t - y) * i) ≤ |s - x| + |t - y|</i>
    <i>--   ⊢ cabs (↑(s - x) + ↑(t - y) * i) &lt; r</i>
    linarith only [<span title="this : cabs (↑(s - x) + ↑(t - y) * i) ≤ |s - x| + |t - y|">this</span>, <span title="hs : |s - x| &lt; r / 2">hs</span>, <span title="ht : |t - y| &lt; r / 2">ht</span>]
  <i>-- square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U</i>
  <i>-- ⊢ ∃ a, HasDeriv f (↑x + ↑y * i) a</i>
  <b>have</b> <span title="hu' : HasRealDiff (realPartXY f) x y (ux x y) (uy x y)">hu'</span> := <a href="#decl-hasrealdiff-of-continuous-partials" title="LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 &lt; δ₀) (hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…">hasRealDiff_of_continuous_partials</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hr : r &gt; 0">hr</span>)
    (<b>fun</b> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span> =&gt; (<span title="hu : IsC1On (realPartXY f) U ux uy">hu</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U">square</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span>)).1)
    (<b>fun</b> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span> =&gt; (<span title="hu : IsC1On (realPartXY f) U ux uy">hu</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U">square</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span>)).2.1) (<span title="hu : IsC1On (realPartXY f) U ux uy">hu</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).2.2.1 (<span title="hu : IsC1On (realPartXY f) U ux uy">hu</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).2.2.2
  <i>-- hu' : HasRealDiff (realPartXY f) x y (ux x y) (uy x y)</i>
  <i>-- ⊢ ∃ a, HasDeriv f (↑x + ↑y * i) a</i>
  <b>have</b> <span title="hv' : HasRealDiff (imagPartXY f) x y (vx x y) (vy x y)">hv'</span> := <a href="#decl-hasrealdiff-of-continuous-partials" title="LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 &lt; δ₀) (hx : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| &lt; δ₀ → |t - y| &lt; δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…">hasRealDiff_of_continuous_partials</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Field/Basic.lean#L112" title="half_pos {α : Type u_1} [Semifield α] [PartialOrder α] [PosMulReflectLT α] {a : α} [IsStrictOrderedRing α] (h : 0 &lt; a) : 0 &lt; a / 2">half_pos</a> <span title="hr : r &gt; 0">hr</span>)
    (<b>fun</b> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span> =&gt; (<span title="hv : IsC1On (imagPartXY f) U vx vy">hv</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U">square</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span>)).1)
    (<b>fun</b> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span> =&gt; (<span title="hv : IsC1On (imagPartXY f) U vx vy">hv</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> (<span title="square : ∀ (s t : ℝ), |s - x| &lt; r / 2 → |t - y| &lt; r / 2 → ↑s + ↑t * i ∈ U">square</span> <span title="s : ℝ">s</span> <span title="t : ℝ">t</span> <span title="hs : |s - x| &lt; r / 2">hs</span> <span title="ht : |t - y| &lt; r / 2">ht</span>)).2.1) (<span title="hv : IsC1On (imagPartXY f) U vx vy">hv</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).2.2.1 (<span title="hv : IsC1On (imagPartXY f) U vx vy">hv</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).2.2.2
  <i>-- hv' : HasRealDiff (imagPartXY f) x y (vx x y) (vy x y)</i>
  <i>-- ⊢ ∃ a, HasDeriv f (↑x + ↑y * i) a</i>
  exact <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>_, <a href="#decl-hasderiv-of-hasrealdiff" title="LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)">hasDeriv_of_hasRealDiff</a> <span title="hu' : HasRealDiff (realPartXY f) x y (ux x y) (uy x y)">hu'</span> <span title="hv' : HasRealDiff (imagPartXY f) x y (vx x y) (vy x y)">hv'</span> (<span title="cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧ uy x y = -vx x y">cr</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).1 (<span title="cr : ∀ (x y : ℝ), ↑x + ↑y * i ∈ U → ux x y = vy x y ∧ uy x y = -vx x y">cr</span> <span title="x : ℝ">x</span> <span title="y : ℝ">y</span> <span title="hz : ↑x + ↑y * i ∈ U">hz</span>).2<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
  <i>-- ✓ goal closed</i>
</pre>

<sub>**About:** [`i`](S01_Definition.md#decl-langcomplex "LangComplex.i {C : Type u_1} {inst✝ : CommRing C} {inst✝¹ : Algebra ℝ C} [self : LangComplex C] : C"), [`realPartXY`](S03_ComplexValuedFunctions.md#decl-realpartxy "LangComplex.realPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`imagPartXY`](S03_ComplexValuedFunctions.md#decl-imagpartxy "LangComplex.imagPartXY {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (x y : ℝ) : ℝ"), [`IsOpenSet`](S04_LimitsAndCompactSets.md#decl-isopenset "LangComplex.IsOpenSet {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (U : Set C) : Prop"), [`Holomorphic`](S05_ComplexDifferentiability.md#decl-holomorphic "LangComplex.Holomorphic {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (f : C → C) (U : Set C) : Prop"), [`IsC1On`](#decl-isc1on "LangComplex.IsC1On {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop") · **Uses:** [`exists_repr`](S01_Definition.md#decl-exists-repr "LangComplex.exists_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : ∃ a b, z = ↑a + ↑b * i"), [`re_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.re_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : re (↑a + ↑b * i) = a"), [`im_repr`](S01_Definition.md#decl-eq-of-repr "LangComplex.im_repr {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (a b : ℝ) : im (↑a + ↑b * i) = b"), [`cabs_le_abs_re_add_abs_im`](S04_LimitsAndCompactSets.md#decl-cabs-le-abs-re-add-abs-im "LangComplex.cabs_le_abs_re_add_abs_im {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] (z : C) : cabs z ≤ |re z| + |im z|"), [`mem_disc`](S04_LimitsAndCompactSets.md#decl-closeddisc "LangComplex.mem_disc {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r"), [`hasDeriv_of_hasRealDiff`](#decl-hasderiv-of-hasrealdiff "LangComplex.hasDeriv_of_hasRealDiff {C : Type u_1} [CommRing C] [Algebra ℝ C] [LangComplex C] {f : C → C} {x y ux uy vx vy : ℝ} (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy) (cr₁ : ux = vy) (cr₂ : uy = -vx) : HasDeriv f (↑x + ↑y * i) (↑ux - ↑uy * i)"), [`hasRealDiff_of_continuous_partials`](#decl-hasrealdiff-of-continuous-partials "LangComplex.hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hx : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t)) (hy : ∀ (s t : ℝ), |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t)) (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt…")</sub>

</details>

<pre>
<b>end</b> LangComplex
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="mathlib-s-view"></a>

## Mathlib's view

Mathlib states Theorem 6.1 without coordinates: the real derivative of a complex
differentiable $`f`$ is the $`\mathbb R`$-linear map "multiply by $`f'(z)`$", written
`f' • (1 : ℂ →L[ℝ] ℂ)`. In the basis $`1, i`$, multiplying by $`a + bi`$ has matrix
```math
\begin{pmatrix} a & -b \\ b & a\end{pmatrix},
```
which is the Cauchy–Riemann form.

<pre>
<b>example</b> {<span title="f : ℂ → ℂ">f</span> : ℂ → ℂ} {<span title="f' : ℂ">f'</span> <span title="z : ℂ">z</span> : ℂ} (<span title="h : HasDerivAt f f' z">h</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L130" title="HasDerivAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F) (f' : F) (x : 𝕜) : Prop">HasDerivAt</a> <span title="f : ℂ → ℂ">f</span> <span title="f' : ℂ">f'</span> <span title="z : ℂ">z</span>) :
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L122" title="HasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (f' : E →L[𝕜] F) (x : E) : Prop">HasFDerivAt</a> <span title="f : ℂ → ℂ">f</span> (<span title="f' : ℂ">f'</span> • (1 : ℂ →L[ℝ] ℂ)) <span title="z : ℂ">z</span> :=
  <span title="h : HasDerivAt f f' z">h</span>.complexToReal_fderiv

<b>end</b> Nancago.Lang.ComplexAnalysis.Ch01

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Lang/ComplexAnalysis/Ch01/S06_CauchyRiemann.lean`](../../../../Nancago/Lang/ComplexAnalysis/Ch01/S06_CauchyRiemann.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
