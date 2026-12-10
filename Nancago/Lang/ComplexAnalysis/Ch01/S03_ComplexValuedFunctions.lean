module

public import Nancago.Lang.ComplexAnalysis.Ch01.S02_PolarForm

/-!
# Chapter I, §3. Complex Valued Functions

*Lang, Complex Analysis, pp. 12–16.*

Lang introduces functions $f\colon S \to \mathbb C$, splits them into real and imaginary
parts, and then studies the most important example, the power function $z \mapsto z^n$:

* it maps the closed unit disc into itself;
* it maps the sector $0 \le \theta \le 2\pi/n$ *onto* the disc, "wrapping the sector
  around the disc";
* every $z = re^{i\theta}$ with $r > 0$ has exactly $n$ $n$-th roots, the vertices of a
  regular $n$-gon.

The last two need facts about angles that §2 did not: an angle can be chosen in
$[0, 2\pi)$, and $e^{ia} = e^{ib}$ exactly when $a - b$ is a multiple of $2\pi$. These
rest on two new entries in the [calculus interface](../Prerequisites.html), `pi_pos` and
`cos_eq_one`. They also use $n$-th roots of nonnegative real numbers, a fact about the real
numbers, which we take from Mathlib (`t ^ (n⁻¹ : ℝ)`, written $t^{1/n}$).

| Lang | here |
|---|---|
| $f\colon S \to \mathbb C$ | `f : S → C` (a set `S` can be used as a type) |
| $u$, $v$ (real and imaginary parts of $f$) | `realPart f`, `imagPart f` |
| $u(x, y)$, $v(x, y)$ | `realPartXY f x y`, `imagPartXY f x y` |
| $t^{1/n}$ ($t \ge 0$ real) | `t ^ (n⁻¹ : ℝ)` |
| closed unit disc $\bar D$ | `closedUnitDisc` |
-/

@[expose] public section

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Calculus

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C] [Calculus]

/-! ## Real and imaginary parts of a function (p. 13)

"We can write $f(z) = u(z) + iv(z)$, where $u(z)$ and $v(z)$ are real numbers." We allow
any domain `X`. Lang's $S \subseteq \mathbb C$ is the case `X = S`. -/

/-- The real part $u$ of a function $f$: $u(z) = \mathrm{Re}\, f(z)$. -/
noncomputable def realPart {X : Type*} (f : X → C) : X → ℝ := fun z => re (f z)

/-- The imaginary part $v$ of a function $f$: $v(z) = \mathrm{Im}\, f(z)$. -/
noncomputable def imagPart {X : Type*} (f : X → C) : X → ℝ := fun z => im (f z)

omit [Calculus] in
/-- $f(z) = u(z) + iv(z)$. -/
theorem realPart_add_imagPart {X : Type*} (f : X → C) (z : X) :
    f z = (realPart f z : C) + (imagPart f z : C) * i :=
  re_add_im (f z)

/-! "We shall usually write $z = x + iy$ … viewing $u, v$ as functions of the two real
variables $x$ and $y$." -/

/-- $u(x, y) = \mathrm{Re}\, f(x + iy)$. -/
noncomputable def realPartXY (f : C → C) (x y : ℝ) : ℝ := re (f ((x : C) + (y : C) * i))

/-- $v(x, y) = \mathrm{Im}\, f(x + iy)$. -/
noncomputable def imagPartXY (f : C → C) (x y : ℝ) : ℝ := im (f ((x : C) + (y : C) * i))

/-- Lang's example: $f(z) = x^3y + i\sin(x + y)$, where $z = x + iy$. -/
noncomputable def exampleFn (z : C) : C :=
  ((re z ^ 3 * im z : ℝ) : C) + (sin (re z + im z) : C) * i

/-- Its real part is $u(x, y) = x^3y$… -/
example (x y : ℝ) : realPartXY (exampleFn (C := C)) x y = x ^ 3 * y := by
  rw [realPartXY, exampleFn, re_repr, re_repr, im_repr]

/-- …and its imaginary part is $v(x, y) = \sin(x + y)$. -/
example (x y : ℝ) : imagPartXY (exampleFn (C := C)) x y = sin (x + y) := by
  rw [imagPartXY, exampleFn, im_repr, re_repr, im_repr]

/-! ## The power function (pp. 13–14)

"Let $f(z) = z^n$. Then in polar coordinates …
$$f(z) = r^ne^{in\theta} = r^n(\cos n\theta + i\sin n\theta)."$$ -/

/-- $(re^{i\theta})^n = r^ne^{in\theta}$, by de Moivre (§2). -/
theorem polar_pow (r θ : ℝ) (n : ℕ) :
    ((r : C) * expi θ) ^ n = ((r ^ n : ℝ) : C) * expi (n * θ) := by
  rw [mul_pow, expi_pow]
  push_cast
  ring

/-- "For this function, the real part is $r^n\cos n\theta$, and the imaginary part is
$r^n\sin n\theta$." -/
theorem re_polar_pow (r θ : ℝ) (n : ℕ) :
    re (((r : C) * expi θ) ^ n) = r ^ n * cos (n * θ) := by
  have h : ((r ^ n : ℝ) : C) * expi (n * θ)
      = ((r ^ n * cos (n * θ) : ℝ) : C) + ((r ^ n * sin (n * θ) : ℝ) : C) * i := by
    rw [expi]
    push_cast
    ring
  rw [polar_pow, h, re_repr]

theorem im_polar_pow (r θ : ℝ) (n : ℕ) :
    im (((r : C) * expi θ) ^ n) = r ^ n * sin (n * θ) := by
  have h : ((r ^ n : ℝ) : C) * expi (n * θ)
      = ((r ^ n * cos (n * θ) : ℝ) : C) + ((r ^ n * sin (n * θ) : ℝ) : C) * i := by
    rw [expi]
    push_cast
    ring
  rw [polar_pow, h, im_repr]

/-! Lang reads absolute values off the polar form without comment. We record the two
facts he uses: $\lvert re^{i\theta}\rvert = r$ when $r \ge 0$, and
$\lvert z^n\rvert = \lvert z\rvert^n$. -/

/-- $\lvert re^{i\theta}\rvert = r$ for $r \ge 0$: the real and imaginary parts are
$r\cos\theta$ and $r\sin\theta$, and $\cos^2\theta + \sin^2\theta = 1$. -/
theorem cabs_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : cabs ((r : C) * expi θ) = r := by
  have h : (r : C) * expi θ = ((r * cos θ : ℝ) : C) + ((r * sin θ : ℝ) : C) * i := by
    rw [expi]
    push_cast
    ring
  have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cos_sq_add_sin_sq θ
  rw [h, cabs, re_repr, im_repr, hsq, Real.sqrt_sq hr]

omit [Calculus] in
/-- $\lvert z^n\rvert = \lvert z\rvert^n$, by induction from Theorem 1.2,
$\lvert zw\rvert = \lvert z\rvert\lvert w\rvert$. -/
theorem cabs_pow (z : C) (n : ℕ) : cabs (z ^ n) = cabs z ^ n := by
  induction n with
  | zero =>
    have h : (1 : C) = ((1 : ℝ) : C) + ((0 : ℝ) : C) * i := by push_cast; ring
    rw [pow_zero, pow_zero, h, cabs, re_repr, im_repr]
    norm_num
  | succ n ih => rw [pow_succ, cabs_mul, ih, pow_succ]

/-- The closed disc of radius 1 centred at the origin: $\lvert z\rvert \le 1$. -/
def closedUnitDisc : Set C := {z | cabs z ≤ 1}

omit [Calculus] in
/-- "If $z$ is an element of $\bar D$, then $z^n$ is also an element of $\bar D$, and so
$z \mapsto z^n$ maps $\bar D$ into itself." -/
theorem pow_mem_closedUnitDisc {z : C} (hz : z ∈ closedUnitDisc) (n : ℕ) :
    z ^ n ∈ closedUnitDisc := by
  change cabs (z ^ n) ≤ 1
  rw [cabs_pow]
  exact pow_le_one₀ (cabs_nonneg z) hz

/-! ### Angles

To show that $z^n$ maps a sector *onto* the disc, we need to pick each point's angle in
$[0, 2\pi)$. Angles that differ by whole turns give the same point. -/

/-- $e^{i(\theta + 2\pi k)} = e^{i\theta}$ for every integer $k$. -/
theorem expi_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    (expi (θ + 2 * pi * k) : C) = expi θ := by
  obtain ⟨hc, hs⟩ := cos_sin_int_mul_two_pi k
  rw [expi, expi, cos_add, sin_add, hc, hs]
  ring_nf

/-- **Polar form with the angle in $[0, 2\pi)$.** -/
theorem polar_form_Ico (z : C) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * pi ∧ z = (cabs z : C) * expi θ := by
  obtain ⟨θ, hθ⟩ := polar_form z
  obtain ⟨k, h0, h1⟩ := exists_int_angle_mem_Ico θ
  exact ⟨θ + 2 * pi * k, h0, h1, by rw [expi_add_int_mul_two_pi, ← hθ]⟩

/-- The sector of points $re^{i\theta}$ with $0 \le r \le 1$ and
$0 \le \theta \le 2\pi/n$ (Lang's Figure 4). -/
def sector (n : ℕ) : Set C :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 2 * pi / n ∧ z = (r : C) * expi θ}

/-- **The power function wraps the sector around the disc** (p. 14): $z \mapsto z^n$ maps
the sector of angle $2\pi/n$ onto the closed unit disc.

*Into:* $(re^{i\theta})^n = r^ne^{in\theta}$ has absolute value $r^n \le 1$.
*Onto:* write $w = te^{i\varphi}$ with $0 \le t \le 1$ and $0 \le \varphi < 2\pi$. Then
$z = t^{1/n}e^{i\varphi/n}$ lies in the sector, and $z^n = w$. -/
theorem pow_image_sector {n : ℕ} (hn : 0 < n) :
    (fun z : C => z ^ n) '' sector n = closedUnitDisc := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext w
  constructor
  · rintro ⟨z, ⟨r, θ, hr0, hr1, -, -, rfl⟩, rfl⟩
    change cabs (((r : C) * expi θ) ^ n) ≤ 1
    rw [polar_pow, cabs_polar (pow_nonneg hr0 n)]
    exact pow_le_one₀ hr0 hr1
  · intro hw
    obtain ⟨φ, hφ0, hφ1, hwφ⟩ := polar_form_Ico w
    set t := cabs w
    have ht0 : 0 ≤ t := cabs_nonneg w
    refine ⟨(((t ^ ((n : ℝ)⁻¹) : ℝ)) : C) * expi (φ / n), ⟨t ^ ((n : ℝ)⁻¹), φ / n,
      Real.rpow_nonneg ht0 _, Real.rpow_le_one ht0 hw (by positivity), by positivity,
      ?_, rfl⟩, ?_⟩
    · gcongr
    · change ((((t ^ ((n : ℝ)⁻¹) : ℝ)) : C) * expi (φ / n)) ^ n = w
      rw [polar_pow, Real.rpow_inv_natCast_pow ht0 hn.ne', hwφ]
      congr 2
      field_simp

/-! ## The $n$-th roots of a complex number (pp. 15–16)

"We want to describe all complex numbers $w$ such that $w^n = z$." Lang's argument: write
$w = te^{i\varphi}$. Then $w^n = t^ne^{in\varphi}$, so $t^n = r$, which determines
$t = r^{1/n}$. Also $e^{in\varphi} = e^{i\theta}$, so $n\varphi = \theta + 2\pi k$ for
some integer $k$, and $\varphi = \theta/n + 2\pi k/n$. Only $k = 0, \dots, n-1$ give
different points.

The key step is when two points $e^{ia}$, $e^{ib}$ coincide. -/

/-- $e^{ia} = e^{ib}$ exactly when $a = b + 2\pi k$ for some integer $k$. If they are
equal, then $e^{i(a-b)} = e^{ia}e^{-ib} = e^{ib}e^{-ib} = 1$, so $\cos(a - b) = 1$, and
`cos_eq_one` finishes. -/
theorem expi_eq_expi_iff (a b : ℝ) :
    (expi a : C) = expi b ↔ ∃ k : ℤ, a = b + 2 * pi * k := by
  constructor
  · intro h
    have h1 : (expi (a - b) : C) = 1 := by
      rw [← expi_zero (C := C), ← sub_self b, sub_eq_add_neg, sub_eq_add_neg,
        ← expi_add, ← expi_add, h]
    have hc : cos (a - b) = 1 := by
      have h1' : (1 : C) = ((1 : ℝ) : C) + ((0 : ℝ) : C) * i := by push_cast; ring
      rw [← re_expi (C := C), h1, h1', re_repr]
    obtain ⟨k, hk⟩ := cos_eq_one (a - b) hc
    exact ⟨k, by linarith only [hk]⟩
  · rintro ⟨k, rfl⟩
    exact expi_add_int_mul_two_pi b k

omit [LangComplex C] [Calculus] in
/-- Cancelling a nonzero real factor: if $ra = rb$ with $r \ne 0$ then $a = b$. (Multiply
by $r^{-1}$.) -/
theorem ofReal_mul_left_cancel {r : ℝ} (hr : r ≠ 0) {a b : C}
    (h : (r : C) * a = (r : C) * b) : a = b := by
  have h1 : ((r⁻¹ : ℝ) : C) * (r : C) = 1 := by
    rw [← algebraMap.coe_mul, inv_mul_cancel₀ hr, algebraMap.coe_one]
  calc a = ((r⁻¹ : ℝ) : C) * (r : C) * a := by rw [h1, one_mul]
    _ = ((r⁻¹ : ℝ) : C) * (r : C) * b := by rw [mul_assoc, h, ← mul_assoc]
    _ = b := by rw [h1, one_mul]

/-- **The $n$-th roots** (pp. 15–16). Let $r > 0$ and $n \ge 1$. Then $w^n = re^{i\theta}$
exactly when $w = r^{1/n}e^{i(\theta/n + 2\pi k/n)}$ for some $k \in \{0, \dots, n-1\}$. -/
theorem pow_eq_polar_iff {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : C) :
    w ^ n = (r : C) * expi θ ↔
      ∃ k : ℕ, k < n ∧ w = ((r ^ ((n : ℝ)⁻¹) : ℝ) : C) * expi (θ / n + 2 * pi * k / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro hw
    -- write w = t e^{iφ}
    obtain ⟨φ, hφ⟩ := polar_form w
    set t := cabs w
    have ht0 : 0 ≤ t := cabs_nonneg w
    rw [hφ, polar_pow] at hw
    -- comparing absolute values: tⁿ = r, so t = r^{1/n}
    have htn : t ^ n = r := by
      have := congrArg cabs hw
      rwa [cabs_polar (pow_nonneg ht0 n), cabs_polar hr.le] at this
    have ht : t = r ^ ((n : ℝ)⁻¹) := by
      rw [← pow_left_inj₀ ht0 (Real.rpow_nonneg hr.le _) hn.ne',
        Real.rpow_inv_natCast_pow hr.le hn.ne', htn]
    -- comparing angles: e^{inφ} = e^{iθ}, so nφ = θ + 2πm
    rw [htn] at hw
    obtain ⟨m, hm⟩ := (expi_eq_expi_iff _ _).mp (ofReal_mul_left_cancel hr.ne' hw)
    -- only m mod n matters: m = n q + k with 0 ≤ k < n
    set k := m % n
    set q := m / n
    have hk0 : 0 ≤ k := Int.emod_nonneg m (by exact_mod_cast hn.ne')
    have hkn : k < n := Int.emod_lt_of_pos m (by exact_mod_cast hn)
    have hmqk : (m : ℝ) = n * q + k := by exact_mod_cast (Int.mul_ediv_add_emod m n).symm
    have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    refine ⟨k.toNat, by omega, ?_⟩
    rw [hφ, ht, hkcast]
    congr 1
    rw [← expi_add_int_mul_two_pi (θ / n + 2 * pi * k / n) q]
    congr 1
    field_simp
    linear_combination hm + 2 * pi * hmqk
  · rintro ⟨k, -, rfl⟩
    rw [polar_pow, Real.rpow_inv_natCast_pow hr.le hn.ne']
    congr 1
    have : (n : ℝ) * (θ / n + 2 * pi * k / n) = θ + 2 * pi * (k : ℤ) := by
      field_simp
      push_cast
      ring
    rw [this, expi_add_int_mul_two_pi]

/-- "The numbers $w_k$, $k = 0, 1, \dots, n-1$, are all distinct": if two of the angles
$\theta/n + 2\pi k/n$ differ by a whole number of turns, then $n$ divides $k - j$, so
$k = j$. -/
theorem nthRoot_injective {n : ℕ} (hn : 0 < n) (θ : ℝ) {j k : ℕ} (hj : j < n) (hk : k < n)
    (h : (expi (θ / n + 2 * pi * j / n) : C) = expi (θ / n + 2 * pi * k / n)) : j = k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨m, hm⟩ := (expi_eq_expi_iff _ _).mp h
  have hjk : (j : ℤ) = k + n * m := by
    have : (j : ℝ) = k + n * m := by
      field_simp at hm
      have hpi := pi_pos.ne'
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi)
      linear_combination hm
    exact_mod_cast this
  have : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [this, mul_zero, add_zero] at hjk
  exact_mod_cast hjk

/-! **Roots of unity** (p. 16). Each $\zeta^k = e^{2\pi ik/n}$ is an $n$-th root of
unity: $(\zeta^k)^n = e^{2\pi ik} = 1$. -/

/-- $\zeta = e^{2\pi i/n}$. -/
noncomputable def zeta (n : ℕ) : C := expi (2 * pi / n)

/-- $\zeta^k = e^{2\pi ik/n}$. -/
theorem zeta_pow (n k : ℕ) : (zeta n : C) ^ k = expi (2 * pi * k / n) := by
  rw [zeta, expi_pow]
  congr 1
  ring

/-- $(\zeta^k)^n = 1$. -/
theorem zeta_pow_pow {n : ℕ} (hn : 0 < n) (k : ℕ) : ((zeta n : C) ^ k) ^ n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [zeta_pow, expi_pow, ← expi_zero (C := C), ← zero_add (n * (2 * pi * k / n))]
  have : (n : ℝ) * (2 * pi * k / n) = 2 * pi * (k : ℤ) := by
    field_simp
    push_cast
    ring
  rw [this, expi_add_int_mul_two_pi]

/-- "The points $w_k$ are just the product of $e^{i\theta/n}$ with all the $n$-th roots of
unity": $w_k = e^{i\theta/n}\zeta^k$. -/
theorem nthRoot_eq_mul_zeta_pow (n k : ℕ) (θ : ℝ) :
    (expi (θ / n + 2 * pi * k / n) : C) = expi (θ / n) * zeta n ^ k := by
  rw [zeta_pow, expi_add]

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
