module

public import Nancago.Lang.ComplexAnalysis.Ch01.S06_CauchyRiemann

/-!
# Chapter I, §7. Angles under Holomorphic Maps

*Lang, Complex Analysis, pp. 33–36.*

Lang's "simple geometric property of holomorphic maps": roughly, they preserve angles.
Two curves meeting at a point $z_0$ make an angle there, the angle between their tangent
vectors. A holomorphic $f$ carries them to two curves meeting at $f(z_0)$, and by the
chain rule their tangent vectors are multiplied by the same number $f'(z_0)$. If
$f'(z_0) \ne 0$, multiplying by it is a rotation and a dilation, which changes no angle
(Theorem 7.1).

**What this section needs.** Curves are functions of a *real* variable, so their
derivatives are the derivatives of real calculus, `Reals.HasDerivR` from
[the prerequisites](../Prerequisites.html), applied to the real and imaginary parts. The
proof of Theorem 7.1 is then algebra, as Lang gives it: the cosine and sine of an angle
are written with the scalar product $\langle z, w\rangle = \mathrm{Re}(z\bar w)$, and
these formulas do not change when $z$ and $w$ are both multiplied by $\alpha \ne 0$. Only
the check that the formulas *are* the cosine and sine of the angle, which Lang takes as
known, uses the functions $\cos$ and $\sin$ of `Calculus`.

| Lang | here |
|---|---|
| curve $\gamma\colon [a, b] \to U$ | `γ : ℝ → C` |
| $\gamma'(t) = v$ | `HasCurveDeriv γ t v` |
| $\langle z, w\rangle$ | `sprod z w` |
| $\cos\theta(z, w)$, $\sin\theta(z, w)$ | `cosAngle z w`, `sinAngle z w` |
| $f$ conformal at $z_0$ | `IsConformalAt f z₀` |

A curve in Lang is defined on a closed interval $[a, b]$. Our curves are defined on all of
$\mathbb R$: the theorem is about one point $t_0$ of each curve, and only the values near
$t_0$ matter. (At an endpoint Lang's derivative is one-sided; we do not treat that case.)
-/

@[expose] public section

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Reals

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: real and imaginary parts

Facts from §1 that this section uses without comment. Lean needs them before their first
use, so they come first in the source file; on this page they are moved to the end. -/

/-- $\mathrm{Re}\,\bar u = \mathrm{Re}\,u$. -/
theorem re_conj (u : C) : re (conj u) = re u := by
  rw [conj, sub_eq_add_neg, ← neg_mul, ← algebraMap.coe_neg, re_repr]

/-- $\mathrm{Im}\,\bar u = -\mathrm{Im}\,u$. -/
theorem im_conj (u : C) : im (conj u) = -im u := by
  rw [conj, sub_eq_add_neg, ← neg_mul, ← algebraMap.coe_neg, im_repr]

/-- $\bar r = r$ for real $r$. -/
theorem conj_ofReal (r : ℝ) : conj (r : C) = r := by
  rw [conj, re_ofReal, im_ofReal, algebraMap.coe_zero, zero_mul, sub_zero]

/-- $\mathrm{Re}(ru) = r\,\mathrm{Re}\,u$ for real $r$. -/
theorem re_ofReal_mul (r : ℝ) (u : C) : re ((r : C) * u) = r * re u := by
  rw [re_mul, re_ofReal, im_ofReal, zero_mul, sub_zero]

/-- $\mathrm{Im}(ru) = r\,\mathrm{Im}\,u$ for real $r$. -/
theorem im_ofReal_mul (r : ℝ) (u : C) : im ((r : C) * u) = r * im u := by
  rw [im_mul, re_ofReal, im_ofReal, zero_mul, add_zero]

/-- $\mathrm{Re}(-iu) = \mathrm{Im}\,u$: $-i(a + bi) = b - ai$. -/
theorem re_neg_i_mul (u : C) : re (-i * u) = im u := by
  obtain ⟨a, b, rfl⟩ := exists_repr u
  have h : -i * ((a : C) + (b : C) * i) = (b : C) + ((-a : ℝ) : C) * i := by
    push_cast
    linear_combination (-(b : C)) * i_mul_i (C := C)
  rw [h, re_repr, im_repr]

theorem re_one : re (1 : C) = 1 := by
  rw [← algebraMap.coe_one (R := ℝ) (A := C), re_ofReal]

theorem re_neg (u : C) : re (-u) = -re u := by
  rw [← zero_sub, re_sub, ← algebraMap.coe_zero (R := ℝ) (A := C), re_ofReal, zero_sub]

theorem two_ne_zero' : (2 : C) ≠ 0 := by
  intro h
  have := congrArg re h
  rw [← ofReal_ofNat (C := C) 2, re_ofReal, ← algebraMap.coe_zero (R := ℝ) (A := C),
    re_ofReal] at this
  norm_num at this

theorem one_ne_zero' : (1 : C) ≠ 0 := (zero_ne_one' (C := C)).symm

/-! ## Curves and their derivatives (p. 33)

Lang writes a curve as $\gamma(t) = x(t) + iy(t)$, and its derivative as
$\gamma'(t) = x'(t) + iy'(t)$: differentiate the real and imaginary parts. -/

/-- $\gamma'(t) = v$: the real part of $\gamma$ has derivative $\mathrm{Re}\,v$ at $t$, and
the imaginary part has derivative $\mathrm{Im}\,v$. -/
def HasCurveDeriv (γ : ℝ → C) (t : ℝ) (v : C) : Prop :=
  HasDerivR (fun s => re (γ s)) t (re v) ∧ HasDerivR (fun s => im (γ s)) t (im v)

/-- The derivative of a curve is unique, since the derivatives of its real and imaginary
parts are unique (§6). -/
theorem HasCurveDeriv.unique {γ : ℝ → C} {t : ℝ} {v w : C} (hv : HasCurveDeriv γ t v)
    (hw : HasCurveDeriv γ t w) : v = w := by
  have hre : re v = re w := hasDerivR_unique hv.1 hw.1
  have him : im v = im w := hasDerivR_unique hv.2 hw.2
  rw [re_add_im v, re_add_im w, hre, him]

/-! ### The derivative as a limit

To use the rules for limits of §5, we also want $\gamma'(t)$ as the limit of
$(\gamma(t + h) - \gamma(t))/h$. Here $h$ is real; our limits are over sets of complex
numbers, so we let $h$ run over the nonzero points of the real axis. -/

/-- The Newton quotient of a curve, $(\gamma(t + h) - \gamma(t))/h$, for $h$ on the real
axis. -/
noncomputable def curveQuot (γ : ℝ → C) (t : ℝ) (h : C) : C := (γ (t + re h) - γ t) * inv h

/-- The nonzero points of the real axis. -/
def realNonzero : Set C := {h | im h = 0 ∧ h ≠ 0}

/-- A point of the real axis is the real number $\mathrm{Re}\,h$. -/
theorem eq_ofReal_re {h : C} (him : im h = 0) : h = ((re h : ℝ) : C) := by
  conv_lhs => rw [re_add_im h]
  rw [him, algebraMap.coe_zero, zero_mul, add_zero]

/-- For real $s \ne 0$, $1/s$ is the real number $s^{-1}$. -/
theorem inv_ofReal {s : ℝ} (hs : s ≠ 0) : inv (s : C) = ((s⁻¹ : ℝ) : C) := by
  symm
  apply eq_inv
  rw [← algebraMap.coe_mul, mul_inv_cancel₀ hs, algebraMap.coe_one]

/-- The real part of the Newton quotient of $\gamma$ is the Newton quotient of the real
part. -/
theorem re_curveQuot (γ : ℝ → C) (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    re (curveQuot γ t s) = (re (γ (t + s)) - re (γ t)) / s := by
  rw [curveQuot, re_ofReal, inv_ofReal hs, re_mul, re_ofReal, im_ofReal, re_sub, mul_zero,
    sub_zero, div_eq_mul_inv]

/-- The imaginary part of the Newton quotient of $\gamma$ is the Newton quotient of the
imaginary part. -/
theorem im_curveQuot (γ : ℝ → C) (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    im (curveQuot γ t s) = (im (γ (t + s)) - im (γ t)) / s := by
  rw [curveQuot, re_ofReal, inv_ofReal hs, im_mul, re_ofReal, im_ofReal, im_sub, mul_zero,
    zero_add, div_eq_mul_inv]

/-- $\gamma'(t) = v$ exactly when the Newton quotients tend to $v$. One way, the real and
imaginary parts of the error are at most its absolute value; the other way, the absolute
value is at most the sum of the two (§4, p. 20). -/
theorem hasCurveDeriv_iff (γ : ℝ → C) (t : ℝ) (v : C) :
    HasCurveDeriv γ t v ↔ HasLimit (curveQuot γ t) realNonzero 0 v := by
  constructor
  · rintro ⟨hre, him⟩ ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := hre (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h₂⟩ := him (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h ⟨him0, hne⟩ hh => ?_⟩
    have hh' : h = ((re h : ℝ) : C) := eq_ofReal_re him0
    have hs : re h ≠ 0 := fun h0 => hne (by rw [hh', h0, algebraMap.coe_zero])
    have hsδ : |re h| < min δ₁ δ₂ := by
      rw [sub_zero, hh', cabs_ofReal] at hh
      exact hh
    rw [hh']
    calc cabs (curveQuot γ t (re h) - v)
        ≤ |re (curveQuot γ t (re h) - v)| + |im (curveQuot γ t (re h) - v)| :=
          cabs_le_abs_re_add_abs_im _
      _ = |(re (γ (t + re h)) - re (γ t)) / re h - re v|
          + |(im (γ (t + re h)) - im (γ t)) / re h - im v| := by
          rw [re_sub, im_sub, re_curveQuot γ t hs, im_curveQuot γ t hs]
      _ < ε / 2 + ε / 2 :=
          add_lt_add (h₁ _ hs (hsδ.trans_le (min_le_left _ _)))
            (h₂ _ hs (hsδ.trans_le (min_le_right _ _)))
      _ = ε := add_halves ε
  · intro hL
    have key : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
        cabs (curveQuot γ t s - v) < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hq⟩ := hL ε hε
      refine ⟨δ, hδ, fun s hs hsδ => hq s ⟨im_ofReal s, fun h0 => hs ?_⟩ ?_⟩
      · exact ofReal_inj.mp (h0.trans (algebraMap.coe_zero (R := ℝ)).symm)
      · rwa [sub_zero, cabs_ofReal]
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, hq⟩ := key ε hε
      refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
      change |(re (γ (t + s)) - re (γ t)) / s - re v| < ε
      calc |(re (γ (t + s)) - re (γ t)) / s - re v|
          = |re (curveQuot γ t s - v)| := by rw [re_sub, re_curveQuot γ t hs]
        _ ≤ cabs (curveQuot γ t s - v) := abs_re_le_cabs _
        _ < ε := hq s hs hsδ
    · intro ε hε
      obtain ⟨δ, hδ, hq⟩ := key ε hε
      refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
      change |(im (γ (t + s)) - im (γ t)) / s - im v| < ε
      calc |(im (γ (t + s)) - im (γ t)) / s - im v|
          = |im (curveQuot γ t s - v)| := by rw [im_sub, im_curveQuot γ t hs]
        _ ≤ cabs (curveQuot γ t s - v) := abs_im_le_cabs _
        _ < ε := hq s hs hsδ

/-! ## The chain rule for curves (p. 34)

"We let the reader verify the chain rule
$$\frac{d}{dt} f(\gamma(t)) = f'(\gamma(t))\gamma'(t).$$"
The proof is the one for the chain rule in §5. -/

/-- **The chain rule for a curve.** If $\gamma'(t) = v$ and $f'(\gamma(t)) = a$, then
$(f \circ \gamma)'(t) = av$.

*Proof.* By §5, $f(z + k) - f(z) = ak + k\varphi(k)$ with $\varphi(k) \to 0$, where
$z = \gamma(t)$. Take $k = \gamma(t + h) - \gamma(t)$, which is $h$ times the Newton
quotient $q(h)$ of $\gamma$. Dividing by $h$,
$$\frac{f(\gamma(t + h)) - f(\gamma(t))}{h} = \bigl(a + \varphi(q(h)h)\bigr)q(h).$$
As $h \to 0$, $q(h) \to v$ and $q(h)h \to v \cdot 0 = 0$, so $\varphi(q(h)h) \to 0$, and
the quotient tends to $(a + 0)v = av$. -/
theorem HasCurveDeriv.comp {f : C → C} {γ : ℝ → C} {t : ℝ} {a v : C}
    (hf : HasDeriv f (γ t) a) (hγ : HasCurveDeriv γ t v) :
    HasCurveDeriv (fun s => f (γ s)) t (a * v) := by
  obtain ⟨φ, hφ0, hφ, hφlim⟩ := (hasDeriv_iff_exists_phi f (γ t) a).mp hf
  rw [hasCurveDeriv_iff] at hγ ⊢
  -- $k(h) = q(h)h \to 0$
  have hk : HasLimit (fun h => curveQuot γ t h * h) realNonzero 0 0 := by
    have := HasLimit.mul hγ (HasLimit.id realNonzero 0)
    rwa [mul_zero] at this
  -- $\varphi(k(h)) \to \varphi(0) = 0$
  have hφc : ContinuousAt' φ Set.univ 0 := by
    change HasLimit φ Set.univ 0 (φ 0)
    rw [hφ0]
    exact hφlim
  have hφk : HasLimit (fun h => φ (curveQuot γ t h * h)) realNonzero 0 0 := by
    have := HasLimit.comp_continuousAt hk hφc (fun _ _ => Set.mem_univ _)
    rwa [hφ0] at this
  have hlim : HasLimit (fun h => (a + φ (curveQuot γ t h * h)) * curveQuot γ t h)
      realNonzero 0 ((a + 0) * v) :=
    HasLimit.mul (HasLimit.add (HasLimit.const _ _ a) hφk) hγ
  rw [add_zero] at hlim
  refine hlim.congr one_pos (fun h hS _ => ?_)
  -- the Newton quotient of $f \circ \gamma$ is $(a + \varphi(k))q$
  have hk_eq : curveQuot γ t h * h = γ (t + re h) - γ t := by
    rw [curveQuot, mul_assoc, inv_mul hS.2, mul_one]
  have step := hφ (curveQuot γ t h * h)
  rw [hk_eq, add_sub_cancel] at step
  rw [hk_eq]
  change _ = (f (γ (t + re h)) - f (γ t)) * inv h
  rw [step, curveQuot]
  ring

/-! ## Angles (pp. 34–35)

"Let $z = a + bi$ and $w = c + di$. Then $z\bar w = ac + bd + i(bc - ad)$." The real part
is the scalar product of the vectors $(a, b)$ and $(c, d)$. Lang defines the cosine and
sine of the angle $\theta(z, w)$ from $z$ to $w$ with it:
$$\cos\theta(z, w) = \frac{\langle z, w\rangle}{\lvert z\rvert\lvert w\rvert}, \qquad
\sin\theta(z, w) = \frac{\langle z, -iw\rangle}{\lvert z\rvert\lvert w\rvert},$$
the second "since $\sin\theta = \cos(\theta - \pi/2)$": turning $w$ back a quarter turn
turns the sine into a cosine. -/

/-- $z\bar w = (ac + bd) + (bc - ad)i$ for $z = a + bi$, $w = c + di$. -/
theorem mul_conj_repr (a b c d : ℝ) :
    ((a : C) + (b : C) * i) * conj ((c : C) + (d : C) * i)
      = ((a * c + b * d : ℝ) : C) + ((b * c - a * d : ℝ) : C) * i := by
  rw [conj_repr]
  push_cast
  linear_combination (-(b : C) * d) * i_mul_i (C := C)

/-- The **scalar product** $\langle z, w\rangle = \mathrm{Re}(z\bar w)$ (Lang's (1)). -/
noncomputable def sprod (z w : C) : ℝ := re (z * conj w)

/-- "$\langle z, w\rangle$ is the ordinary scalar product of the vectors $(a, b)$ and
$(c, d)$." -/
theorem sprod_repr (a b c d : ℝ) :
    sprod ((a : C) + (b : C) * i) ((c : C) + (d : C) * i) = a * c + b * d := by
  rw [sprod, mul_conj_repr, re_repr]

/-- $\cos\theta(z, w) = \langle z, w\rangle / \lvert z\rvert\lvert w\rvert$ (Lang's (2)). -/
noncomputable def cosAngle (z w : C) : ℝ := sprod z w / (cabs z * cabs w)

/-- $\sin\theta(z, w) = \langle z, -iw\rangle / \lvert z\rvert\lvert w\rvert$ (Lang's (3)). -/
noncomputable def sinAngle (z w : C) : ℝ := sprod z (-i * w) / (cabs z * cabs w)

/-- **Lang's (4)**: $\langle\alpha z, \alpha w\rangle = \mathrm{Re}(\alpha z\bar\alpha\bar w)
= \alpha\bar\alpha\,\mathrm{Re}(z\bar w) = \lvert\alpha\rvert^2\langle z, w\rangle$,
"because $\alpha\bar\alpha = \lvert\alpha\rvert^2$ is real". -/
theorem sprod_mul (α z w : C) : sprod (α * z) (α * w) = cabs α ^ 2 * sprod z w := by
  rw [sprod, sprod, conj_mul,
    show α * z * (conj α * conj w) = (α * conj α) * (z * conj w) by ring,
    ← cabs_sq_eq_mul_conj, re_ofReal_mul]

/-- **Lang's (5)**, cosine: $\cos\theta(\alpha z, \alpha w) = \cos\theta(z, w)$ for
$\alpha \ne 0$. The factor $\lvert\alpha\rvert^2$ of (4) cancels against
$\lvert\alpha z\rvert\lvert\alpha w\rvert = \lvert\alpha\rvert^2\lvert z\rvert\lvert w\rvert$. -/
theorem cosAngle_mul {α : C} (hα : α ≠ 0) (z w : C) :
    cosAngle (α * z) (α * w) = cosAngle z w := by
  have ha : cabs α ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => hα (eq_zero_of_cabs_eq_zero h))
  rw [cosAngle, cosAngle, sprod_mul, cabs_mul, cabs_mul,
    show cabs α * cabs z * (cabs α * cabs w) = cabs α ^ 2 * (cabs z * cabs w) by ring,
    mul_div_mul_left _ _ ha]

/-- **Lang's (5)**, sine: $\sin\theta(\alpha z, \alpha w) = \sin\theta(z, w)$ for
$\alpha \ne 0$, the same way, since $-i(\alpha w) = \alpha(-iw)$. -/
theorem sinAngle_mul {α : C} (hα : α ≠ 0) (z w : C) :
    sinAngle (α * z) (α * w) = sinAngle z w := by
  have ha : cabs α ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => hα (eq_zero_of_cabs_eq_zero h))
  rw [sinAngle, sinAngle, show -i * (α * w) = α * (-i * w) by ring, sprod_mul, cabs_mul,
    cabs_mul, show cabs α * cabs z * (cabs α * cabs w) = cabs α ^ 2 * (cabs z * cabs w) by ring,
    mul_div_mul_left _ _ ha]

/-! ### The formulas give the angle

Lang takes as known that these are the cosine and sine of the angle from $z$ to $w$. With
§2's polar form we can check it: write $z = re^{i\varphi}$ and $w = se^{i(\varphi+\theta)}$,
so that $\theta$ is the angle from $z$ to $w$. First, the formulas in terms of $\bar z w$. -/

/-- $\langle z, w\rangle = \mathrm{Re}(\bar z w)$, because $\bar z w$ is the conjugate of
$z\bar w$, with the same real part. -/
theorem sprod_eq_re (z w : C) : sprod z w = re (conj z * w) := by
  rw [sprod, ← re_conj, conj_mul, conj_conj, mul_comm]

/-- $\langle z, -iw\rangle = \mathrm{Im}(\bar z w)$, because
$\mathrm{Re}(-iu) = \mathrm{Im}\,u$. -/
theorem sprod_neg_i_mul_eq_im (z w : C) : sprod z (-i * w) = im (conj z * w) := by
  rw [sprod_eq_re, show conj z * (-i * w) = -i * (conj z * w) by ring, re_neg_i_mul]

/-- $\cos\theta(z, w) = \mathrm{Re}(\bar z w)/\lvert z\rvert\lvert w\rvert$. -/
theorem cosAngle_eq (z w : C) : cosAngle z w = re (conj z * w) / (cabs z * cabs w) := by
  rw [cosAngle, sprod_eq_re]

/-- $\sin\theta(z, w) = \mathrm{Im}(\bar z w)/\lvert z\rvert\lvert w\rvert$. -/
theorem sinAngle_eq (z w : C) : sinAngle z w = im (conj z * w) / (cabs z * cabs w) := by
  rw [sinAngle, sprod_neg_i_mul_eq_im]

section Polar

variable [Calculus]

open Calculus

/-- $\overline{e^{i\theta}} = e^{-i\theta}$: both are inverses of $e^{i\theta}$, the first
because $e^{i\theta}\overline{e^{i\theta}} = \lvert e^{i\theta}\rvert^2 = 1$, the second
by Theorem 2.1. -/
theorem conj_expi (θ : ℝ) : conj (expi θ : C) = expi (-θ) := by
  have h₁ : (expi θ : C) * conj (expi θ) = 1 := by
    rw [← cabs_sq_eq_mul_conj, cabs_expi, one_pow, algebraMap.coe_one]
  have h₂ : (expi θ : C) * expi (-θ) = 1 := by rw [expi_add, add_neg_cancel, expi_zero]
  rw [eq_inv h₁, eq_inv h₂]

/-- If $z = re^{i\varphi}$ and $w = se^{i(\varphi + \theta)}$ with $r, s > 0$, then the
formulas give $\cos\theta$ and $\sin\theta$: here
$\bar z w = rs\,e^{-i\varphi}e^{i(\varphi+\theta)} = rs\,e^{i\theta}$. -/
theorem angle_polar {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (φ θ : ℝ) :
    cosAngle ((r : C) * expi φ) ((s : C) * expi (φ + θ)) = cos θ ∧
      sinAngle ((r : C) * expi φ) ((s : C) * expi (φ + θ)) = sin θ := by
  have hzw : conj ((r : C) * expi φ) * ((s : C) * expi (φ + θ)) = ((r * s : ℝ) : C) * expi θ := by
    rw [conj_mul, conj_ofReal, conj_expi]
    calc (r : C) * expi (-φ) * ((s : C) * expi (φ + θ))
        = ((r * s : ℝ) : C) * (expi (-φ) * expi (φ + θ)) := by push_cast; ring
      _ = ((r * s : ℝ) : C) * expi θ := by rw [expi_add, neg_add_cancel_left]
  have hrs : r * s ≠ 0 := (mul_pos hr hs).ne'
  rw [cosAngle_eq, sinAngle_eq, hzw, cabs_polar hr.le, cabs_polar hs.le, re_ofReal_mul,
    im_ofReal_mul, re_expi, im_expi]
  exact ⟨mul_div_cancel_left₀ _ hrs, mul_div_cancel_left₀ _ hrs⟩

/-- So for any nonzero $z$ and $w$ there is an angle $\theta$ whose cosine and sine the
formulas give: by polar form, $z = \lvert z\rvert e^{i\theta_1}$ and
$w = \lvert w\rvert e^{i\theta_2}$, and $\theta = \theta_2 - \theta_1$. -/
theorem exists_angle {z w : C} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ θ : ℝ, cosAngle z w = cos θ ∧ sinAngle z w = sin θ := by
  obtain ⟨θ₁, h₁⟩ := polar_form z
  obtain ⟨θ₂, h₂⟩ := polar_form w
  have hr : 0 < cabs z :=
    lt_of_le_of_ne (cabs_nonneg z) (fun h => hz (eq_zero_of_cabs_eq_zero h.symm))
  have hs : 0 < cabs w :=
    lt_of_le_of_ne (cabs_nonneg w) (fun h => hw (eq_zero_of_cabs_eq_zero h.symm))
  have h := angle_polar (C := C) hr hs θ₁ (θ₂ - θ₁)
  rw [add_sub_cancel, ← h₁, ← h₂] at h
  exact ⟨θ₂ - θ₁, h⟩

end Polar

/-! ## Theorem 7.1 (p. 34)

"Consider two curves $\gamma$ and $\eta$ passing through the same point $z_0$. Say
$z_0 = \gamma(t_0) = \eta(t_1)$. Then the tangent vectors $\gamma'(t_0)$ and
$\eta'(t_1)$ determine an angle $\theta$ which is defined to be the angle between the
curves." Applying $f$, the curves $f \circ \gamma$ and $f \circ \eta$ pass through
$f(z_0)$, and by the chain rule their tangent vectors are $f'(z_0)\gamma'(t_0)$ and
$f'(z_0)\eta'(t_1)$. -/

/-- **Theorem 7.1.** If $f'(z_0) \neq 0$, then the angle between the curves $\gamma$,
$\eta$ at $z_0$ is the same as the angle between the curves $f \circ \gamma$,
$f \circ \eta$ at $f(z_0)$.

*Proof (Lang).* By the chain rule, the tangent vectors of the image curves are $\alpha v$
and $\alpha w$, where $\alpha = f'(z_0)$ and $v, w$ are the tangent vectors of $\gamma$
and $\eta$. By (5), $\alpha v, \alpha w$ make the same angle as $v, w$.

We state it for *any* tangent vectors $v', w'$ of the image curves; since the derivative of
a curve is unique, they are $\alpha v$ and $\alpha w$. -/
theorem angle_comp {f : C → C} {γ η : ℝ → C} {t₀ t₁ : ℝ} {z₀ α v w v' w' : C}
    (hγ₀ : γ t₀ = z₀) (hη₁ : η t₁ = z₀) (hf : HasDeriv f z₀ α) (hα : α ≠ 0)
    (hγ : HasCurveDeriv γ t₀ v) (hη : HasCurveDeriv η t₁ w)
    (hfγ : HasCurveDeriv (fun t => f (γ t)) t₀ v')
    (hfη : HasCurveDeriv (fun t => f (η t)) t₁ w') :
    cosAngle v' w' = cosAngle v w ∧ sinAngle v' w' = sinAngle v w := by
  have hv : v' = α * v := hfγ.unique (HasCurveDeriv.comp (hγ₀ ▸ hf) hγ)
  have hw : w' = α * w := hfη.unique (HasCurveDeriv.comp (hη₁ ▸ hf) hη)
  rw [hv, hw]
  exact ⟨cosAngle_mul hα v w, sinAngle_mul hα v w⟩

/-! ## Conformal maps (pp. 35–36)

"A map which preserves angles is called **conformal**." To make "preserves angles" precise:
every two curves through $z_0$ with nonzero tangent vectors are carried to curves with
nonzero tangent vectors making the same angle. -/

/-- $f$ is **conformal at** $z_0$. -/
def IsConformalAt (f : C → C) (z₀ : C) : Prop :=
  ∀ (γ η : ℝ → C) (t₀ t₁ : ℝ) (v w : C), γ t₀ = z₀ → η t₁ = z₀ →
    HasCurveDeriv γ t₀ v → HasCurveDeriv η t₁ w → v ≠ 0 → w ≠ 0 →
    ∃ v' w', HasCurveDeriv (fun t => f (γ t)) t₀ v' ∧ HasCurveDeriv (fun t => f (η t)) t₁ w' ∧
      v' ≠ 0 ∧ w' ≠ 0 ∧ cosAngle v' w' = cosAngle v w ∧ sinAngle v' w' = sinAngle v w

/-- **Nonzero derivative means conformal.** "Thus we can say that a holomorphic map with
non-zero derivative is conformal." -/
theorem isConformalAt_of_hasDeriv {f : C → C} {z₀ α : C} (hf : HasDeriv f z₀ α)
    (hα : α ≠ 0) : IsConformalAt f z₀ := by
  intro γ η t₀ t₁ v w hγ₀ hη₁ hγ hη hv hw
  exact ⟨α * v, α * w, HasCurveDeriv.comp (hγ₀ ▸ hf) hγ, HasCurveDeriv.comp (hη₁ ▸ hf) hη,
    mul_ne_zero' hα hv, mul_ne_zero' hα hw, cosAngle_mul hα v w, sinAngle_mul hα v w⟩

/-- **Conjugation reverses angles.** "The complex conjugate of a holomorphic map also preserves
angles, if we disregard
the orientation of an angle." Conjugating $z$ and $w$ keeps the cosine and changes the
sign of the sine: the angle $\theta$ becomes $-\theta$. -/
theorem cosAngle_conj (z w : C) : cosAngle (conj z) (conj w) = cosAngle z w ∧
    sinAngle (conj z) (conj w) = -sinAngle z w := by
  rw [cosAngle_eq, cosAngle_eq, sinAngle_eq, sinAngle_eq, ← conj_mul, re_conj, im_conj,
    cabs_conj, cabs_conj, neg_div]
  exact ⟨rfl, rfl⟩

/-- **Conformal but not injective.** "A holomorphic isomorphism is conformal. The converse is
false in general." Lang's
example: on $U = \mathbb C \setminus \{0\}$, $f(z) = z^2$ has the nonzero derivative $2z$
everywhere, so it is conformal at every point of $U$, but it has no inverse, since
$f(1) = f(-1)$. -/
theorem sq_conformal_not_injective :
    (∀ z : C, z ≠ 0 → IsConformalAt (fun w => w ^ 2) z) ∧
      ¬ ∃ g : C → C, ∀ z : C, z ≠ 0 → g (z ^ 2) = z := by
  constructor
  · intro z hz
    have h := hasDeriv_pow (C := C) 2 z
    rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact isConformalAt_of_hasDeriv h (mul_ne_zero' two_ne_zero' hz)
  · rintro ⟨g, hg⟩
    have h₁ := hg 1 one_ne_zero'
    have h₂ := hg (-1) (neg_ne_zero.mpr one_ne_zero')
    rw [one_pow] at h₁
    rw [neg_one_sq, h₁] at h₂
    have h := congrArg re h₂
    rw [re_one, re_neg, re_one] at h
    norm_num at h

/-! ## Mathlib's view

Mathlib's `ConformalAt f z` says the derivative of $f$ at $z$, as a real-linear map, is a
nonzero multiple of an isometry. Its version of the corollary:
`DifferentiableAt.conformalAt`. And Mathlib's scalar product on $\mathbb C$ is the real
inner product, `inner ℝ z w`, with `InnerProductGeometry.angle` the unoriented angle. -/

/-- A holomorphic map with nonzero derivative is conformal. -/
example (f : ℂ → ℂ) (z : ℂ) (h : DifferentiableAt ℂ f z) (hf : deriv f z ≠ 0) :
    ConformalAt f z :=
  h.conformalAt hf

/-- Lang's scalar product is Mathlib's real inner product. -/
example (z w : ℂ) : sprod z w = inner ℝ z w := by
  rw [real_inner_comm, Complex.inner, sprod, re_eq, conj_eq]

/-- Lang's $\cos\theta(z, w)$ is the cosine of Mathlib's angle. -/
example (z w : ℂ) : cosAngle z w = Real.cos (InnerProductGeometry.angle z w) := by
  rw [InnerProductGeometry.cos_angle, cosAngle, cabs_eq, cabs_eq, real_inner_comm,
    Complex.inner, sprod, re_eq, conj_eq]

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
