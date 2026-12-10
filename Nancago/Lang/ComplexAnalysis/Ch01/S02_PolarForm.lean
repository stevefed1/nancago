module

public import Nancago.Lang.ComplexAnalysis.Ch01.S01_Definition
public import Nancago.Lang.ComplexAnalysis.Prerequisites

/-!
# Chapter I, §2. Polar Form

*Lang, Complex Analysis, pp. 8–11.*

Lang now uses calculus for the first time: the functions $\cos$, $\sin$ and $e^x$, the
number $\pi$, and the fact that every point of the plane has polar coordinates. We take
these from the interface `Calculus` in [What Lang assumes from calculus](../Prerequisites.html).
So the results of this section hold in every model of Lang's complex numbers (§1) and for
every implementation of calculus, and their **Uses** links show exactly which calculus
facts each one needs.

The section's idea: write $e^{i\theta}$ for the point $\cos\theta + i\sin\theta$ on the
unit circle. Then every complex number is $re^{i\theta}$, and multiplying complex numbers
**multiplies their absolute values and adds their angles**.

| Lang | here |
|---|---|
| $e^{i\theta}$ ($\theta$ real) | `expi θ` |
| $e^{\alpha}$ ($\alpha$ complex) | `cexp α` |
| $e^{x}$ ($x$ real) | `exp x` (from `Calculus`) |
| $r = \lvert z\rvert$ | `cabs z` (from §1) |
-/

@[expose] public section

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Calculus

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus]

/-! ## The point $e^{i\theta}$ on the unit circle (p. 8)

Lang defines the *expression* $e^{i\theta}$. For now it is only notation: nothing yet
connects it to exponentials, and Theorem 2.1 will justify the name. -/

/-- $e^{i\theta} = \cos\theta + i\sin\theta$. -/
noncomputable def expi (θ : ℝ) : C := (cos θ : C) + (sin θ : C) * i

/-- $e^{i\theta}$ has real part $\cos\theta$ and imaginary part $\sin\theta$. -/
theorem re_expi (θ : ℝ) : re (expi θ : C) = cos θ := re_repr _ _

theorem im_expi (θ : ℝ) : im (expi θ : C) = sin θ := im_repr _ _

/-- $e^{i\theta}$ lies on the unit circle: $\lvert e^{i\theta}\rvert = 1$, because
$\cos^2\theta + \sin^2\theta = 1$. -/
theorem cabs_expi (θ : ℝ) : cabs (expi θ : C) = 1 := by
  rw [cabs, re_expi, im_expi, cos_sq_add_sin_sq, Real.sqrt_one]

/-! Lang's examples (p. 9): $e^{i\pi} = -1$, $e^{2\pi i} = 1$, $e^{i\pi/2} = i$. Each
is a value of $\cos$ and $\sin$ that `Calculus` provides or derives. -/

theorem expi_pi : (expi pi : C) = -1 := by
  rw [expi, cos_pi, sin_pi]
  push_cast
  ring

theorem expi_two_pi : (expi (2 * pi) : C) = 1 := by
  rw [expi, cos_two_pi, sin_two_pi]
  push_cast
  ring

theorem expi_pi_div_two : (expi (pi / 2) : C) = i := by
  rw [expi, cos_pi_div_two, sin_pi_div_two]
  push_cast
  ring

/-- $e^{i(\theta + 2\pi)} = e^{i\theta}$: by the addition formulas, since
$\cos 2\pi = 1$ and $\sin 2\pi = 0$. -/
theorem expi_add_two_pi (θ : ℝ) : (expi (θ + 2 * pi) : C) = expi θ := by
  rw [expi, expi, cos_add, sin_add, cos_two_pi, sin_two_pi]
  ring_nf

/-! ## Polar form (p. 9)

"If $(r, \theta)$ are the polar coordinates of the point $(x, y)$ in the plane, then
$x = r\cos\theta$ and $y = r\sin\theta$. Hence $x + iy = re^{i\theta}$." Here
$r = \sqrt{x^2 + y^2}$ is $\lvert z\rvert$, and the existence of $\theta$ is the `polar`
fact of `Calculus`. -/

/-- **Polar form.** Every complex number is $re^{i\theta}$, where $r = \lvert z\rvert$
and $\theta$ is some angle. -/
theorem polar_form (z : C) : ∃ θ : ℝ, z = (cabs z : C) * expi θ := by
  obtain ⟨x, y, rfl⟩ := exists_repr z
  obtain ⟨θ, hx, hy⟩ := polar x y
  refine ⟨θ, ?_⟩
  rw [cabs, re_repr, im_repr, expi]
  calc (x : C) + (y : C) * i
      = ((√(x ^ 2 + y ^ 2) * cos θ : ℝ) : C) + ((√(x ^ 2 + y ^ 2) * sin θ : ℝ) : C) * i := by
        rw [← hx, ← hy]
    _ = (√(x ^ 2 + y ^ 2) : C) * ((cos θ : C) + (sin θ : C) * i) := by
        push_cast
        ring

/-! Lang calls such a $\theta$ "the angle, or argument of $z$", written $\arg z$. It is
not unique: $\theta + 2\pi$ works too (`expi_add_two_pi`), and for $z = 0$ every
$\theta$ works. So we do not define a function `arg` yet. Lang returns to this when he
studies the logarithm. -/

/-! ## Theorem 2.1 (p. 9) -/

/-- **Theorem 2.1.** $e^{i\theta}e^{i\varphi} = e^{i(\theta + \varphi)}$.

*Proof (Lang).* By definition,
$$e^{i(\theta+\varphi)} = \cos(\theta+\varphi) + i\sin(\theta+\varphi).$$
By the addition formulas this is
$$\cos\theta\cos\varphi - \sin\theta\sin\varphi
  + i(\sin\theta\cos\varphi + \cos\theta\sin\varphi),$$
which is exactly what we get by multiplying out
$(\cos\theta + i\sin\theta)(\cos\varphi + i\sin\varphi)$. -/
theorem expi_add (θ φ : ℝ) : (expi θ : C) * expi φ = expi (θ + φ) := by
  rw [expi, expi, expi, cos_add, sin_add, mul_repr, add_comm (sin θ * cos φ)]

/-- $e^{i \cdot 0} = 1$. -/
theorem expi_zero : (expi 0 : C) = 1 := by
  rw [expi, cos_zero, sin_zero]
  push_cast
  ring

/-! ## The complex exponential (p. 10)

"Theorem 2.1 justifies our notation, by showing that the exponential of complex numbers
satisfies the same formal rule as the exponential of real numbers." Lang now defines
$e^\alpha$ for every complex $\alpha = a_1 + ia_2$. -/

/-- $e^{\alpha} = e^{a_1} e^{i a_2}$, where $\alpha = a_1 + i a_2$. -/
noncomputable def cexp (α : C) : C := (exp (re α) : C) * expi (im α)

/-- Lang's example: $e^{2 + 3i} = e^2 e^{3i}$. -/
example : cexp ((2 : C) + 3 * i) = (exp 2 : C) * expi 3 := by
  have h := re_repr (C := C) 2 3
  have h' := im_repr (C := C) 2 3
  push_cast at h h'
  rw [cexp, h, h']

/-- **Theorem 2.2.** $e^{\alpha + \beta} = e^{\alpha} e^{\beta}$.

*Proof (Lang).* Let $\alpha = a_1 + ia_2$ and $\beta = b_1 + ib_2$. Then
$e^{\alpha+\beta} = e^{a_1 + b_1} e^{i(a_2 + b_2)} = e^{a_1}e^{b_1}e^{ia_2}e^{ib_2}$,
using $e^{x+y} = e^x e^y$ for real numbers and Theorem 2.1. Rearranged, this is
$e^\alpha e^\beta$. -/
theorem cexp_add (α β : C) : cexp (α + β) = cexp α * cexp β := by
  obtain ⟨a₁, a₂, rfl⟩ := exists_repr α
  obtain ⟨b₁, b₂, rfl⟩ := exists_repr β
  rw [cexp, cexp, cexp, add_repr, re_repr, im_repr, re_repr, im_repr, re_repr, im_repr,
    exp_add, ← expi_add]
  push_cast
  ring

/-! ## Multiplying in polar form (p. 11)

"To find the product $z_1z_2$, we multiply the absolute values and add the angles." -/

/-- $r_1e^{i\theta_1} \cdot r_2e^{i\theta_2} = r_1r_2\,e^{i(\theta_1+\theta_2)}$. -/
theorem polar_mul (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : C) * expi θ₁) * ((r₂ : C) * expi θ₂) = ((r₁ * r₂ : ℝ) : C) * expi (θ₁ + θ₂) := by
  rw [← expi_add]
  push_cast
  ring

/-! Lang's two examples use powers, $(e^{i\theta})^n = e^{in\theta}$. This is
Theorem 2.1 applied $n$ times (de Moivre's formula). Lang uses it without comment. -/

/-- **De Moivre.** $(e^{i\theta})^n = e^{in\theta}$, by induction on $n$ using
Theorem 2.1. -/
theorem expi_pow (θ : ℝ) (n : ℕ) : (expi θ : C) ^ n = expi (n * θ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, expi_zero]
  | succ n ih =>
    rw [pow_succ, ih, expi_add]
    congr 1
    push_cast
    ring

/-- **Example 1.** A complex number whose square is $4e^{i\pi/2}$: $z = 2e^{i\pi/4}$. -/
example : ((2 : C) * expi (pi / 4)) ^ 2 = 4 * expi (pi / 2) := by
  rw [mul_pow, expi_pow]
  norm_num
  ring_nf

/-- **Example 2.** For a positive integer $n$, $w = e^{i\pi/2n}$ satisfies
$w^n = e^{i\pi/2}$. -/
example (n : ℕ) (hn : 0 < n) : (expi (pi / (2 * n)) : C) ^ n = expi (pi / 2) := by
  rw [expi_pow]
  congr 1
  field_simp

/-! **Warning (p. 11).** Lang does not define the logarithm yet. Since
$e^{2\pi i k} = 1$ for every integer $k$, "$z = \log w$" can only be defined up to adding
an integer multiple of $2\pi i$. He returns to it in Chapter II §3, Chapter II §5 and
Chapter III §6. -/

end LangComplex

/-! ## Mathlib's view

In Mathlib's `ℂ`, with Mathlib's calculus, Lang's $e^{i\theta}$ and $e^\alpha$ are
Mathlib's `Complex.exp`. Mathlib defines the exponential for all complex numbers at once,
by its power series, and *proves* $e^{x+iy} = e^x(\cos y + i \sin y)$. Lang's definition
is that formula. -/

namespace LangComplex

theorem expi_eq (θ : ℝ) : (expi θ : ℂ) = Complex.exp (Complex.ofReal θ * Complex.I) := by
  rw [Complex.exp_mul_I, expi, i_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rfl

theorem cexp_eq (z : ℂ) : cexp z = Complex.exp z := by
  rw [cexp, expi_eq, coe_eq, re_eq, im_eq]
  change Complex.ofReal (Real.exp z.re) * _ = _
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  exact congrArg Complex.exp (Complex.re_add_im z)

/-- So Theorem 2.2, proved from Lang's axioms and the calculus interface, gives Mathlib's
`Complex.exp_add`. -/
example (z w : ℂ) : Complex.exp (z + w) = Complex.exp z * Complex.exp w := by
  simpa only [cexp_eq] using cexp_add z w

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
