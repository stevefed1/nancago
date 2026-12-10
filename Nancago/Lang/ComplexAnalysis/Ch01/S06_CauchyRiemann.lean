module

public import Nancago.Lang.ComplexAnalysis.Ch01.S05_ComplexDifferentiability

/-!
# Chapter I, §6. The Cauchy–Riemann Equations

*Lang, Complex Analysis, pp. 31–33.*

Write $f(x + iy) = u(x, y) + iv(x, y)$. What does complex differentiability of $f$ say
about the two real functions $u$ and $v$? Lang's answer: the vector field
$F(x, y) = \bigl(u(x, y), v(x, y)\bigr)$ is differentiable in the sense of real
variables, and its Jacobian matrix has the special form
$$J_F = \begin{pmatrix} a & -b \\ b & a\end{pmatrix}, \qquad f'(z) = a + bi.$$
Reading off the entries gives the **Cauchy–Riemann equations**
$\partial u/\partial x = \partial v/\partial y$ and
$\partial u/\partial y = -\partial v/\partial x$. Conversely, Lang says, "it is
immediately verified by reversing the above steps" that $u, v$ satisfying them give a
holomorphic $f$, provided they are continuously differentiable.

**What this section needs.** The first half (holomorphic ⇒ Cauchy–Riemann) is algebra and
limits, like §5. The converse is where real analysis comes in. "Reversing the steps"
gives it when $F$ is differentiable in the real sense (Theorem 6.2 below). To get there
from continuous *partial* derivatives (Exercise 1) needs the **mean value theorem**, which
we add to [the prerequisites](../Prerequisites.html) as a fourth fact about $\mathbb R$.
Still no $\cos$, $\sin$ or $e^x$.

**Real differentiability.** Lang writes the real derivative of $F$ as
$$F(x+h, y+k) - F(x, y) = (ah - bk,\ bh + ak) + \sigma_1(h,k)h + \sigma_2(h,k)k$$
with $\sigma_1, \sigma_2 \to 0$. We use the equivalent $\varepsilon$–$\delta$ form, one
component at a time: the error is at most $\varepsilon(\lvert h\rvert + \lvert k\rvert)$
for $h, k$ small enough.

| Lang | here |
|---|---|
| $u(x, y)$, $v(x, y)$ | `realPartXY f x y`, `imagPartXY f x y` (§3) |
| $u(x+h, y+k) - u(x,y) = ph + qk + {}$(small) | `HasRealDiff u x y p q` |
| $\partial u/\partial x = p$ at $(x, y)$ | `HasPartialX u x y p` |
| $\partial u/\partial y = q$ at $(x, y)$ | `HasPartialY u x y q` |
| $g'(t) = d$, $g$ a real function | `Reals.HasDerivR g t d` (prerequisites) |
-/

@[expose] public section

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Reals

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: real and imaginary parts of sums and products

§1 gives sums and products in coordinates,
$(a + bi) + (c + di) = (a + c) + (b + d)i$ and
$(a + bi)(c + di) = (ac - bd) + (ad + bc)i$ (`add_repr`, `mul_repr`). Lang reads
$\mathrm{Re}(z + w) = \mathrm{Re}\,z + \mathrm{Re}\,w$ and the like straight off these
formulas, and never states them; this is the first section whose proofs need them as
separate facts, so we prove them here. Lean needs them before their first use, so they
come first in the source file; on this page they are moved to the end. -/

theorem re_add (z w : C) : re (z + w) = re z + re w := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  obtain ⟨c, d, rfl⟩ := exists_repr w
  rw [add_repr, re_repr, re_repr, re_repr]

theorem im_add (z w : C) : im (z + w) = im z + im w := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  obtain ⟨c, d, rfl⟩ := exists_repr w
  rw [add_repr, im_repr, im_repr, im_repr]

/-- $\mathrm{Re}(cw) = \mathrm{Re}\,c\,\mathrm{Re}\,w - \mathrm{Im}\,c\,\mathrm{Im}\,w$. -/
theorem re_mul (c w : C) : re (c * w) = re c * re w - im c * im w := by
  obtain ⟨a, b, rfl⟩ := exists_repr c
  obtain ⟨h, k, rfl⟩ := exists_repr w
  rw [mul_repr, re_repr, re_repr, re_repr, im_repr, im_repr]

/-- $\mathrm{Im}(cw) = \mathrm{Re}\,c\,\mathrm{Im}\,w + \mathrm{Im}\,c\,\mathrm{Re}\,w$. -/
theorem im_mul (c w : C) : im (c * w) = re c * im w + im c * re w := by
  obtain ⟨a, b, rfl⟩ := exists_repr c
  obtain ⟨h, k, rfl⟩ := exists_repr w
  rw [mul_repr, im_repr, re_repr, re_repr, im_repr, im_repr]

/-- Moving from $z = x + iy$ by $w = h + ik$ lands at $(x + h) + i(y + k)$. -/
theorem add_shift (x y : ℝ) (w : C) :
    (x : C) + (y : C) * i + w = ((x + re w : ℝ) : C) + ((y + im w : ℝ) : C) * i := by
  conv_lhs => rw [re_add_im w]
  push_cast
  ring

/-! ## Real differentiability and partial derivatives -/

/-- $u$ is **differentiable** at $(x, y)$ in the sense of real variables, with partial
derivatives $p$ and $q$: given $\varepsilon > 0$, for all small enough $h, k$,
$$\lvert u(x+h, y+k) - u(x, y) - (ph + qk)\rvert \le \varepsilon(\lvert h\rvert +
\lvert k\rvert).$$ -/
def HasRealDiff (u : ℝ → ℝ → ℝ) (x y p q : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ →
    |u (x + h) (y + k) - u x y - (p * h + q * k)| ≤ ε * (|h| + |k|)

/-- $\partial u/\partial x = p$ at $(x, y)$: the derivative of $t \mapsto u(t, y)$ at
$x$. -/
def HasPartialX (u : ℝ → ℝ → ℝ) (x y p : ℝ) : Prop := HasDerivR (fun t => u t y) x p

/-- $\partial u/\partial y = q$ at $(x, y)$: the derivative of $t \mapsto u(x, t)$ at
$y$. -/
def HasPartialY (u : ℝ → ℝ → ℝ) (x y q : ℝ) : Prop := HasDerivR (fun t => u x t) y q

/-- A real derivative is unique: $h = \delta/2$ is a nonzero number below any $\delta$. -/
theorem hasDerivR_unique {g : ℝ → ℝ} {x d d' : ℝ} (h : HasDerivR g x d)
    (h' : HasDerivR g x d') : d = d' := by
  by_contra hne
  have hpos : 0 < |d - d'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hg⟩ := h _ (half_pos hpos)
  obtain ⟨δ', hδ', hg'⟩ := h' _ (half_pos hpos)
  set t := min δ δ' / 2
  have ht : 0 < t := half_pos (lt_min hδ hδ')
  have htδ : |t| < min δ δ' := by rw [abs_of_pos ht]; exact half_lt_self (lt_min hδ hδ')
  have h1 := hg t ht.ne' (htδ.trans_le (min_le_left _ _))
  have h2 := hg' t ht.ne' (htδ.trans_le (min_le_right _ _))
  have := abs_sub_le d ((g (x + t) - g x) / t) d'
  rw [abs_sub_comm d ((g (x + t) - g x) / t)] at this
  linarith only [this, h1, h2]

/-- **Real differentiability gives the partial derivatives**: take $k = 0$, then $h = 0$. -/
theorem HasRealDiff.partialX {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) :
    HasPartialX u x y p := by
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have hd := hδu h 0 hhδ (by rwa [abs_zero])
  rw [add_zero, mul_zero, add_zero, abs_zero, add_zero] at hd
  have hpos : 0 < |h| := abs_pos.mpr hh
  have key : (u (x + h) y - u x y) / h - p = (u (x + h) y - u x y - p * h) / h := by
    field_simp
  rw [key, abs_div]
  calc |u (x + h) y - u x y - p * h| / |h| ≤ ε / 2 * |h| / |h| := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem HasRealDiff.partialY {u : ℝ → ℝ → ℝ} {x y p q : ℝ} (hu : HasRealDiff u x y p q) :
    HasPartialY u x y q := by
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun k hk hkδ => ?_⟩
  have hd := hδu 0 k (by rwa [abs_zero]) hkδ
  rw [add_zero, mul_zero, zero_add, abs_zero, zero_add] at hd
  have hpos : 0 < |k| := abs_pos.mpr hk
  have key : (u x (y + k) - u x y) / k - q = (u x (y + k) - u x y - q * k) / k := by
    field_simp
  rw [key, abs_div]
  calc |u x (y + k) - u x y - q * k| / |k| ≤ ε / 2 * |k| / |k| := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-! ## Holomorphic ⇒ the Cauchy–Riemann equations (pp. 31–32)

Fix $z = x + iy$ and suppose $f'(z) = c = a + bi$. -/

/-- The error in the linear approximation: for $w \neq 0$,
$f(z + w) - f(z) - cw = \bigl(\text{Newton quotient} - c\bigr)w$. -/
theorem error_eq {f : C → C} {z c w : C} (hw : w ≠ 0) :
    f (z + w) - f z - c * w = (newtonQuot f z w - c) * w := by
  rw [newtonQuot_mul hw (f := f)]
  ring

/-- **Theorem 6.1.** If $f'(z) = a + bi$, then the vector field $F = (u, v)$ is
differentiable at $(x, y)$ in the sense of real variables, with Jacobian matrix
$$\begin{pmatrix} a & -b \\ b & a \end{pmatrix}.$$

*Proof (Lang).* For $w = h + ik$, by §5 (`hasDeriv_iff_exists_phi`),
$$f(z + w) - f(z) = (a + bi)(h + ik) + w\varphi(w) = (ah - bk) + i(bh + ak) + w\varphi(w).$$
Take real and imaginary parts. The error terms are at most
$\lvert w\varphi(w)\rvert \le (\lvert h\rvert + \lvert k\rvert)\lvert\varphi(w)\rvert$,
and $\varphi(w) \to 0$. -/
theorem hasRealDiff_of_hasDeriv {f : C → C} {x y : ℝ} {c : C}
    (hf : HasDeriv f ((x : C) + (y : C) * i) c) :
    HasRealDiff (realPartXY f) x y (re c) (-im c) ∧
      HasRealDiff (imagPartXY f) x y (im c) (re c) := by
  set z : C := (x : C) + (y : C) * i
  -- for small w, |f(z+w) - f(z) - cw| ≤ ε|w|
  have small : ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ →
      cabs (f (z + ((h : C) + (k : C) * i)) - f z - c * ((h : C) + (k : C) * i))
        ≤ ε * (|h| + |k|) := by
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
    refine ⟨δ / 2, half_pos hδ, fun h k hh hk => ?_⟩
    set w : C := (h : C) + (k : C) * i
    have hw : cabs w ≤ |h| + |k| := by
      have := cabs_le_abs_re_add_abs_im w
      rwa [re_repr, im_repr] at this
    by_cases w0 : w = 0
    · rw [w0, add_zero, sub_self, mul_zero, sub_zero, cabs_zero]
      positivity
    · rw [error_eq w0, cabs_mul]
      have hlt : cabs (newtonQuot f z w - c) < ε :=
        hfδ w w0 (by rw [sub_zero]; linarith only [hw, hh, hk])
      calc cabs (newtonQuot f z w - c) * cabs w ≤ ε * cabs w := by
            gcongr
            exact cabs_nonneg _
        _ ≤ ε * (|h| + |k|) := by gcongr
  -- real and imaginary parts of f(z + w) - f(z) - cw
  have parts : ∀ h k : ℝ,
      re (f (z + ((h : C) + (k : C) * i)) - f z - c * ((h : C) + (k : C) * i))
        = realPartXY f (x + h) (y + k) - realPartXY f x y - (re c * h + -im c * k) ∧
      im (f (z + ((h : C) + (k : C) * i)) - f z - c * ((h : C) + (k : C) * i))
        = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (im c * h + re c * k) := by
    intro h k
    have hz : z + ((h : C) + (k : C) * i) = ((x + h : ℝ) : C) + ((y + k : ℝ) : C) * i := by
      rw [add_shift, re_repr, im_repr]
    rw [re_sub, re_sub, im_sub, im_sub, re_mul, im_mul, re_repr, im_repr, hz]
    constructor
    · rw [realPartXY, realPartXY]; ring
    · rw [imagPartXY, imagPartXY]; ring
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := small ε hε
    refine ⟨δ, hδ, fun h k hh hk => ?_⟩
    rw [← (parts h k).1]
    exact (abs_re_le_cabs _).trans (hδf h k hh hk)
  · intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := small ε hε
    refine ⟨δ, hδ, fun h k hh hk => ?_⟩
    rw [← (parts h k).2]
    exact (abs_im_le_cabs _).trans (hδf h k hh hk)

/-- **The Cauchy–Riemann equations.** If $f$ is differentiable at $z = x + iy$ and $u, v$
have partial derivatives there, then
$$\frac{\partial u}{\partial x} = \frac{\partial v}{\partial y}, \qquad
\frac{\partial u}{\partial y} = -\frac{\partial v}{\partial x}, \qquad
f'(z) = \frac{\partial u}{\partial x} - i\frac{\partial u}{\partial y}.$$
(By Theorem 6.1 the partial derivatives do exist; since they are unique, any values
we are given are the entries $a, -b, b, a$ of the Jacobian.) -/
theorem cauchy_riemann {f : C → C} {x y : ℝ} {c : C}
    (hf : HasDeriv f ((x : C) + (y : C) * i) c) {ux uy vx vy : ℝ}
    (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy)
    (hvx : HasPartialX (imagPartXY f) x y vx) (hvy : HasPartialY (imagPartXY f) x y vy) :
    ux = vy ∧ uy = -vx ∧ c = (ux : C) - (uy : C) * i := by
  obtain ⟨hu, hv⟩ := hasRealDiff_of_hasDeriv hf
  have e1 : ux = re c := hasDerivR_unique hux hu.partialX
  have e2 : uy = -im c := hasDerivR_unique huy hu.partialY
  have e3 : vx = im c := hasDerivR_unique hvx hv.partialX
  have e4 : vy = re c := hasDerivR_unique hvy hv.partialY
  refine ⟨by rw [e1, e4], by rw [e2, e3], ?_⟩
  rw [e1, e2, re_add_im c]
  rw [re_repr, im_repr]
  push_cast
  ring

/-- **The Jacobian determinant** is $\Delta_F = a^2 + b^2 = \lvert f'(z)\rvert^2$ (p. 33).
So $\Delta_F \ge 0$, and $\Delta_F \neq 0$ exactly when $f'(z) \neq 0$. -/
theorem jacobian_det {f : C → C} {x y : ℝ} {c : C}
    (hf : HasDeriv f ((x : C) + (y : C) * i) c) {ux uy vx vy : ℝ}
    (hux : HasPartialX (realPartXY f) x y ux) (huy : HasPartialY (realPartXY f) x y uy)
    (hvx : HasPartialX (imagPartXY f) x y vx) (hvy : HasPartialY (imagPartXY f) x y vy) :
    ux * vy - uy * vx = cabs c ^ 2 := by
  obtain ⟨hu, hv⟩ := hasRealDiff_of_hasDeriv hf
  rw [hasDerivR_unique hux hu.partialX, hasDerivR_unique huy hu.partialY,
    hasDerivR_unique hvx hv.partialX, hasDerivR_unique hvy hv.partialY, cabs_sq]
  ring

/-! ## The converse (p. 32)

"Conversely, let $u(x, y)$ and $v(x, y)$ be two functions satisfying the Cauchy–Riemann
equations [...]. Then it is immediately verified by reversing the above steps that $f$ is
complex-differentiable." Reversing the steps needs the real differentiability of $F$,
which is where we start. -/

/-- **Theorem 6.2.** If $u$ and $v$ are differentiable at $(x, y)$ in the sense of real
variables and their partial derivatives satisfy the Cauchy–Riemann equations, then $f$ is
differentiable at $z = x + iy$, with
$f'(z) = \partial u/\partial x - i\,\partial u/\partial y$.

*Proof.* Lang's steps, reversed. Let $c = u_x - iu_y$, and $w = h + ik \neq 0$. By the
Cauchy–Riemann equations, $cw = (u_x h + u_y k) + i(v_x h + v_y k)$, so the real and
imaginary parts of $E = f(z + w) - f(z) - cw$ are the errors of $u$ and $v$. Each is at
most $\varepsilon(\lvert h\rvert + \lvert k\rvert) \le 2\varepsilon\lvert w\rvert$. So
$\lvert E\rvert \le 4\varepsilon\lvert w\rvert$, and the Newton quotient differs from $c$
by $\lvert E\rvert/\lvert w\rvert \le 4\varepsilon$. -/
theorem hasDeriv_of_hasRealDiff {f : C → C} {x y ux uy vx vy : ℝ}
    (hu : HasRealDiff (realPartXY f) x y ux uy) (hv : HasRealDiff (imagPartXY f) x y vx vy)
    (cr₁ : ux = vy) (cr₂ : uy = -vx) :
    HasDeriv f ((x : C) + (y : C) * i) ((ux : C) - (uy : C) * i) := by
  set z : C := (x : C) + (y : C) * i
  set c : C := (ux : C) - (uy : C) * i
  have hc : c = (ux : C) + ((-uy : ℝ) : C) * i := by push_cast; ring
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu (ε / 8) (by positivity)
  obtain ⟨δ', hδ', hδv⟩ := hv (ε / 8) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun w hw hwδ => ?_⟩
  rw [Set.mem_ofPred_eq] at hw
  rw [sub_zero] at hwδ
  set h := re w
  set k := im w
  have hh : |h| ≤ cabs w := abs_re_le_cabs w
  have hk : |k| ≤ cabs w := abs_im_le_cabs w
  have eu := hδu h k (by linarith only [hh, hwδ, min_le_left δ δ'])
    (by linarith only [hk, hwδ, min_le_left δ δ'])
  have ev := hδv h k (by linarith only [hh, hwδ, min_le_right δ δ'])
    (by linarith only [hk, hwδ, min_le_right δ δ'])
  -- the real and imaginary parts of E = f(z + w) - f(z) - cw
  have hz : z + w = ((x + h : ℝ) : C) + ((y + k : ℝ) : C) * i := add_shift x y w
  have reE : re (f (z + w) - f z - c * w)
      = realPartXY f (x + h) (y + k) - realPartXY f x y - (ux * h + uy * k) := by
    rw [re_sub, re_sub, re_mul, hc, re_repr, im_repr, hz, realPartXY, realPartXY]
    ring
  have imE : im (f (z + w) - f z - c * w)
      = imagPartXY f (x + h) (y + k) - imagPartXY f x y - (vx * h + vy * k) := by
    rw [im_sub, im_sub, im_mul, hc, re_repr, im_repr, hz, imagPartXY, imagPartXY, cr₁, cr₂]
    ring
  have hE : cabs (f (z + w) - f z - c * w) ≤ ε / 2 * cabs w := by
    calc cabs (f (z + w) - f z - c * w)
        ≤ |re (f (z + w) - f z - c * w)| + |im (f (z + w) - f z - c * w)| :=
          cabs_le_abs_re_add_abs_im _
      _ ≤ ε / 8 * (|h| + |k|) + ε / 8 * (|h| + |k|) := by rw [reE, imE]; exact add_le_add eu ev
      _ ≤ ε / 2 * cabs w := by nlinarith only [hh, hk, hε]
  have hwpos : 0 < cabs w := by
    rcases (cabs_nonneg w).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (eq_zero_of_cabs_eq_zero h'.symm) hw
  -- the Newton quotient minus c is E/w
  have hq : newtonQuot f z w - c = (f (z + w) - f z - c * w) * inv w := by
    rw [newtonQuot]
    linear_combination c * mul_inv hw
  rw [hq, cabs_mul, cabs_inv hw]
  calc cabs (f (z + w) - f z - c * w) * (cabs w)⁻¹ ≤ ε / 2 * cabs w * (cabs w)⁻¹ := by
        gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-! ## Exercise 1 (p. 33)

"Prove in detail that if $u, v$ satisfy the Cauchy–Riemann equations, then the function
$f(x + iy) = u(x, y) + iv(x, y)$ is holomorphic." Here $u, v$ are continuously
differentiable, as Lang assumes in the text.

*Hint.* By Theorem 6.2 it is enough to show that a function $u(x, y)$ with continuous
partial derivatives is differentiable in the sense of real variables. Go from $(x, y)$ to
$(x + h, y + k)$ in two steps, first horizontally, then vertically, and apply the mean
value theorem to each step.

<details>
<summary>Solution</summary>
-/

/-- $g(x, y)$ is **continuous** at $(x_0, y_0)$, for a function of two real variables. -/
def ContinuousAt₂ (g : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - x₀| < δ → |y - y₀| < δ → |g x y - g x₀ y₀| < ε

/-- **Continuous partial derivatives give real differentiability.** Suppose that near
$(x, y)$, $u$ has partial derivatives $u_x(s, t)$ and $u_y(s, t)$ and that these are
continuous at $(x, y)$. Then $u$ is differentiable at $(x, y)$.

*Proof.* By the mean value theorem, applied to $s \mapsto u(s, y+k)$ and to
$t \mapsto u(x, t)$,
$$u(x+h, y+k) - u(x, y) = \underbrace{u_x(s, y+k)\,h}_{\text{horizontal}}
+ \underbrace{u_y(x, t)\,k}_{\text{vertical}}$$
for some $s$ between $x$ and $x+h$ and $t$ between $y$ and $y+k$. By continuity,
$u_x(s, y+k)$ and $u_y(x, t)$ are within $\varepsilon$ of $u_x(x, y)$ and $u_y(x, y)$. -/
theorem hasRealDiff_of_continuous_partials {u ux uy : ℝ → ℝ → ℝ} {x y δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hx : ∀ s t, |s - x| < δ₀ → |t - y| < δ₀ → HasPartialX u s t (ux s t))
    (hy : ∀ s t, |s - x| < δ₀ → |t - y| < δ₀ → HasPartialY u s t (uy s t))
    (cx : ContinuousAt₂ ux x y) (cy : ContinuousAt₂ uy x y) :
    HasRealDiff u x y (ux x y) (uy x y) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcx⟩ := cx ε hε
  obtain ⟨δ₂, hδ₂, hcy⟩ := cy ε hε
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun h k hh hk => ?_⟩
  have hh₀ := hh.trans_le (min_le_left _ _)
  have hk₀ := hk.trans_le (min_le_left _ _)
  have hh₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hk₁ := hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hk₂ := hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- horizontal step: u(x+h, y+k) - u(x, y+k) = u_x(s, y+k) h
  obtain ⟨s, hs, horiz⟩ := mean_value (g := fun r => u r (y + k)) (g' := fun r => ux r (y + k))
    (a := x) (b := x + h) fun r hr => by
      have := Set.abs_sub_left_of_mem_uIcc hr
      rw [add_sub_cancel_left] at this
      exact hx r (y + k) (by linarith only [this, hh₀]) (by rwa [add_sub_cancel_left])
  -- vertical step: u(x, y+k) - u(x, y) = u_y(x, t) k
  obtain ⟨t, ht, vert⟩ := mean_value (g := fun r => u x r) (g' := fun r => uy x r)
    (a := y) (b := y + k) fun r hr => by
      have := Set.abs_sub_left_of_mem_uIcc hr
      rw [add_sub_cancel_left] at this
      exact hy x r (by rwa [sub_self, abs_zero]) (by linarith only [this, hk₀])
  simp only [add_sub_cancel_left] at horiz vert
  have hs' : |s - x| ≤ |h| := by
    have := Set.abs_sub_left_of_mem_uIcc hs
    rwa [add_sub_cancel_left] at this
  have ht' : |t - y| ≤ |k| := by
    have := Set.abs_sub_left_of_mem_uIcc ht
    rwa [add_sub_cancel_left] at this
  -- continuity of the partial derivatives at (x, y)
  have e1 : |ux s (y + k) - ux x y| < ε :=
    hcx s (y + k) (by linarith only [hs', hh₁]) (by rwa [add_sub_cancel_left])
  have e2 : |uy x t - uy x y| < ε := hcy x t (by rwa [sub_self, abs_zero]) (by linarith)
  calc |u (x + h) (y + k) - u x y - (ux x y * h + uy x y * k)|
      = |(ux s (y + k) - ux x y) * h + (uy x t - uy x y) * k| := by
        congr 1
        linear_combination horiz + vert
    _ ≤ |(ux s (y + k) - ux x y) * h| + |(uy x t - uy x y) * k| := abs_add_le _ _
    _ = |ux s (y + k) - ux x y| * |h| + |uy x t - uy x y| * |k| := by rw [abs_mul, abs_mul]
    _ ≤ ε * |h| + ε * |k| := by gcongr
    _ = ε * (|h| + |k|) := by ring

/-- $u$ is **continuously differentiable** on $U$: at every $x + iy \in U$ its partial
derivatives are $u_x(x, y)$ and $u_y(x, y)$, and these are continuous. -/
def IsC1On (u : ℝ → ℝ → ℝ) (U : Set C) (ux uy : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x : C) + (y : C) * i ∈ U →
    HasPartialX u x y (ux x y) ∧ HasPartialY u x y (uy x y) ∧
      ContinuousAt₂ ux x y ∧ ContinuousAt₂ uy x y

/-- **Exercise 1.** If $u$ and $v$ are continuously differentiable on the open set $U$
and satisfy the Cauchy–Riemann equations there, then $f = u + iv$ is holomorphic on $U$.

*Proof.* At $z = x + iy \in U$, a disc $D(z, r)$ lies in $U$, and so does the square
$\lvert s - x\rvert, \lvert t - y\rvert < r/2$. So the partial derivatives exist on that
square, and the previous theorem makes $u$ and $v$ differentiable at $(x, y)$.
Theorem 6.2 finishes. -/
theorem holomorphic_of_cauchy_riemann {f : C → C} {U : Set C} (hU : IsOpenSet U)
    {ux uy vx vy : ℝ → ℝ → ℝ}
    (hu : IsC1On (realPartXY f) U ux uy) (hv : IsC1On (imagPartXY f) U vx vy)
    (cr : ∀ x y : ℝ, (x : C) + (y : C) * i ∈ U → ux x y = vy x y ∧ uy x y = -vx x y) :
    Holomorphic f U := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := exists_repr z
  obtain ⟨r, hr, hdisc⟩ := hU _ hz
  -- the square of half-side r/2 around (x, y) lies in the disc, hence in U
  have square : ∀ s t : ℝ, |s - x| < r / 2 → |t - y| < r / 2 →
      (s : C) + (t : C) * i ∈ U := by
    intro s t hs ht
    apply hdisc
    have hd : (s : C) + (t : C) * i - ((x : C) + (y : C) * i)
        = ((s - x : ℝ) : C) + ((t - y : ℝ) : C) * i := by push_cast; ring
    rw [mem_disc, hd]
    have := cabs_le_abs_re_add_abs_im (((s - x : ℝ) : C) + ((t - y : ℝ) : C) * i)
    rw [re_repr, im_repr] at this
    linarith only [this, hs, ht]
  have hu' := hasRealDiff_of_continuous_partials (half_pos hr)
    (fun s t hs ht => (hu s t (square s t hs ht)).1)
    (fun s t hs ht => (hu s t (square s t hs ht)).2.1) (hu x y hz).2.2.1 (hu x y hz).2.2.2
  have hv' := hasRealDiff_of_continuous_partials (half_pos hr)
    (fun s t hs ht => (hv s t (square s t hs ht)).1)
    (fun s t hs ht => (hv s t (square s t hs ht)).2.1) (hv x y hz).2.2.1 (hv x y hz).2.2.2
  exact ⟨_, hasDeriv_of_hasRealDiff hu' hv' (cr x y hz).1 (cr x y hz).2⟩

/-!
</details>
-/

end LangComplex

/-! ## Mathlib's view

Mathlib states Theorem 6.1 without coordinates: the real derivative of a complex
differentiable $f$ is the $\mathbb R$-linear map "multiply by $f'(z)$", written
`f' • (1 : ℂ →L[ℝ] ℂ)`. In the basis $1, i$, multiplying by $a + bi$ has matrix
$$\begin{pmatrix} a & -b \\ b & a\end{pmatrix},$$
which is the Cauchy–Riemann form. -/

example {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt f (f' • (1 : ℂ →L[ℝ] ℂ)) z :=
  h.complexToReal_fderiv

end Nancago.Lang.ComplexAnalysis.Ch01

end
