module

public import Mathlib

/-!
# What Lang assumes from calculus and real analysis

*Complex Analysis* is written for readers who know calculus. From I §2 onwards Lang uses
the real functions $\cos$, $\sin$ and $e^x$, the number $\pi$, and polar coordinates
without comment. We treat that knowledge like an external library. This file is its
**interface**: a list of exactly the facts the book uses, each one a field of the class
`Calculus`.

* The book's chapters prove their results for *any* implementation of this interface, so
  the facts listed here are the only things they can use about $\cos$, $\sin$, $\exp$ and
  $\pi$. Each one shows up in the **Uses** links of the results that depend on it.
* Today the implementation is Mathlib's (`mathlibCalculus`, at the end of this file).
  Later we may formalize a calculus book ourselves and supply a second implementation. The
  chapters will not need to change.

We keep the list short: when a fact follows from the others, we derive it rather than
assume it. The list grows as we read further into the book.

| Lang | here | what it is |
|---|---|---|
| $\cos\theta$, $\sin\theta$ | `cos θ`, `sin θ` | the real functions |
| $e^x$ ($x$ real) | `exp x` | the real exponential |
| $\pi$ | `pi` | half the period of $\cos$ and $\sin$ |
| $n! = n^ne^{-n}u_n$, $u_n^{1/n} \to 1$ | `stirling` | Stirling's formula, weak form (II §2) |
| $e^x = \sum x^k/k!$, and likewise $\cos x$, $\sin x$ | `exp_taylor`, … | Taylor series (II §3) |

Interfaces must be pinned down carefully. For instance, $\pi > 0$ does not follow from
the other facts: replacing $\sin$ by $-\sin$ and $\pi$ by $-\pi$ satisfies all of them.
So `pi_pos` is listed separately.

The second half of the file lists what Lang assumes about the **real numbers** themselves:
three forms of their completeness (from I §4) and the mean value theorem (from I §6).
-/

@[expose] public section

-- `Calculus` has no parameters, so results assume `[Calculus]` with no free variables.
-- That is the point (they hold for every implementation), so silence the linter that
-- suggests choosing one global instance instead.
set_option linter.concreteInstances false

namespace Nancago.Lang.ComplexAnalysis

/-- **The calculus Lang assumes**, as an interface. Each field is a fact from a first
course in calculus. -/
class Calculus where
  cos : ℝ → ℝ
  sin : ℝ → ℝ
  exp : ℝ → ℝ
  pi : ℝ
  -- the addition formulas
  cos_add : ∀ x y, cos (x + y) = cos x * cos y - sin x * sin y
  sin_add : ∀ x y, sin (x + y) = sin x * cos y + cos x * sin y
  -- the point (cos θ, sin θ) lies on the unit circle
  cos_sq_add_sin_sq : ∀ x, cos x ^ 2 + sin x ^ 2 = 1
  -- a quarter turn: cos (π/2) = 0, sin (π/2) = 1
  cos_pi_div_two : cos (pi / 2) = 0
  sin_pi_div_two : sin (pi / 2) = 1
  -- π is positive (§3; the axioms above also hold for cos, -sin and -π)
  pi_pos : 0 < pi
  -- cos x = 1 only at the multiples of 2π (§3: the n-th roots of a number)
  cos_eq_one : ∀ x, cos x = 1 → ∃ k : ℤ, x = 2 * pi * k
  -- e^(x + y) = e^x e^y
  exp_add : ∀ x y, exp (x + y) = exp x * exp y
  -- e^x > 0 (II §2: the radius of convergence of Σ (n!/nⁿ) zⁿ is e)
  exp_pos : ∀ x, 0 < exp x
  -- Stirling's formula, weak form (II §2, p. 56): n! = nⁿ e⁻ⁿ uₙ with uₙ^(1/n) → 1
  stirling : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |((Nat.factorial n : ℝ) / (n ^ n * exp (-n))) ^ ((n : ℝ)⁻¹) - 1| < ε
  -- the Taylor series of e^x, cos x, sin x converge to them (II §3: so e^z, cos z, sin z
  -- agree with the power series of II §2), with coefficients 1/k!, ±1/k! or 0
  exp_taylor : ∀ x : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ))⁻¹ * x ^ k - exp x| < ε
  cos_taylor : ∀ x : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |∑ k ∈ Finset.range n, (if Even k then (-1) ^ (k / 2) * ((Nat.factorial k : ℝ))⁻¹
      else 0) * x ^ k - cos x| < ε
  sin_taylor : ∀ x : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |∑ k ∈ Finset.range n, (if Even k then 0
      else (-1) ^ (k / 2) * ((Nat.factorial k : ℝ))⁻¹) * x ^ k - sin x| < ε
  -- polar coordinates: every point (x, y) is (r cos θ, r sin θ) for some angle θ,
  -- where r = √(x² + y²)
  polar : ∀ x y : ℝ, ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ

namespace Calculus

variable [Calculus]

/-! ## Consequences

Facts that follow from the interface, so need not be assumed. -/

/-- $\sin 0 = 0$ and $\cos 0 = 1$. From $\theta = 0 + 0$ the addition formulas give
$s = 2sc$ and $c = c^2 - s^2$, where $c = \cos 0$, $s = \sin 0$, and $c^2 + s^2 = 1$.
If $s \ne 0$ then $c = 1/2$, and then $c = c^2 - s^2 = 2c^2 - 1 = -1/2$, which is absurd.
So $s = 0$, hence $c^2 = 1$ and $c = c^2 - s^2 = 1$. -/
theorem sin_zero : sin 0 = 0 := by
  have hs := sin_add 0 0
  have hc := cos_add 0 0
  have h1 := cos_sq_add_sin_sq 0
  simp only [add_zero] at hs hc
  by_contra h
  have half : cos 0 = 1 / 2 := by
    have : sin 0 * (2 * cos 0 - 1) = 0 := by linear_combination -hs
    have := (mul_eq_zero.mp this).resolve_left h
    linarith only [this]
  nlinarith [hc, h1, half]

theorem cos_zero : cos 0 = 1 := by
  have hc := cos_add 0 0
  have h1 := cos_sq_add_sin_sq 0
  simp only [add_zero, sin_zero] at hc h1
  linear_combination hc + h1

/-- $\cos\pi = -1$ and $\sin\pi = 0$: two quarter turns. -/
theorem cos_pi : cos pi = -1 := by
  have h := cos_add (pi / 2) (pi / 2)
  rw [add_halves, cos_pi_div_two, sin_pi_div_two] at h
  linarith only [h]

theorem sin_pi : sin pi = 0 := by
  have h := sin_add (pi / 2) (pi / 2)
  rw [add_halves, cos_pi_div_two, sin_pi_div_two] at h
  linarith only [h]

/-- $\cos 2\pi = 1$ and $\sin 2\pi = 0$: two half turns. -/
theorem cos_two_pi : cos (2 * pi) = 1 := by
  have h := cos_add pi pi
  rw [cos_pi, sin_pi, ← two_mul] at h
  linarith only [h]

theorem sin_two_pi : sin (2 * pi) = 0 := by
  have h := sin_add pi pi
  rw [cos_pi, sin_pi, ← two_mul] at h
  linarith only [h]

/-- $\cos 2\pi k = 1$ and $\sin 2\pi k = 0$ for every integer $k$: by induction, adding
or removing one full turn at a time. Removing a turn uses $\cos(-2\pi) = 1$ and
$\sin(-2\pi) = 0$, which come from $\theta = 2\pi + (-2\pi) = 0$. -/
theorem cos_sin_int_mul_two_pi (k : ℤ) :
    cos (2 * pi * k) = 1 ∧ sin (2 * pi * k) = 0 := by
  have hc := cos_add (2 * pi) (-(2 * pi))
  have hs := sin_add (2 * pi) (-(2 * pi))
  rw [add_neg_cancel, cos_zero, cos_two_pi, sin_two_pi] at hc
  rw [add_neg_cancel, sin_zero, cos_two_pi, sin_two_pi] at hs
  induction k using Int.induction_on with
  | zero => simp only [Int.cast_zero, mul_zero, cos_zero, sin_zero, and_self]
  | succ k ih =>
    push_cast at ih ⊢
    obtain ⟨ihc, ihs⟩ := ih
    have e : 2 * pi * ((k : ℝ) + 1) = 2 * pi * k + 2 * pi := by ring
    rw [e, cos_add, sin_add, ihc, ihs, cos_two_pi, sin_two_pi]
    constructor <;> ring
  | pred k ih =>
    push_cast at ih ⊢
    obtain ⟨ihc, ihs⟩ := ih
    have e : 2 * pi * (-(k : ℝ) - 1) = 2 * pi * -(k : ℝ) + -(2 * pi) := by ring
    rw [e, cos_add, sin_add, ihc, ihs]
    constructor <;> linarith only [hc, hs]

/-- Every angle can be moved into $[0, 2\pi)$ by adding a whole number of turns:
take $k = -\lfloor \theta / 2\pi \rfloor$. -/
theorem exists_int_angle_mem_Ico (θ : ℝ) :
    ∃ k : ℤ, 0 ≤ θ + 2 * pi * k ∧ θ + 2 * pi * k < 2 * pi := by
  have h2pi : 0 < 2 * pi := by linarith only [pi_pos]
  have hx : 2 * pi * (θ / (2 * pi)) = θ := by
    have := pi_pos.ne'
    field_simp
  have h1 := Int.floor_le (θ / (2 * pi))
  have h2 := Int.lt_floor_add_one (θ / (2 * pi))
  refine ⟨-⌊θ / (2 * pi)⌋, ?_, ?_⟩
  · push_cast
    nlinarith only [h1, h2pi, hx]
  · push_cast
    nlinarith only [h2, h2pi, hx]

end Calculus

/-! ## Today's implementation: Mathlib

Mathlib defines $\cos$, $\sin$ and $\exp$ by power series and $\pi$ as twice the first
positive zero of $\cos$, and proves every fact above. The weak form of Stirling's formula
follows from Mathlib's Stirling formula, and the Taylor series from Mathlib's series for
$\exp$, $\cos$ and $\sin$. For polar coordinates we take
$\theta$ to be Mathlib's argument of the complex number $x + iy$. -/

/-- Bounds for $n!$, from Mathlib's Stirling formula:
$e\,n^n \le n!\,e^n \le e\,n\cdot n^n$ for $n \ge 1$. (These are what Lang's Riemann
sums give, p. 56.) -/
theorem factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.exp 1 * (n : ℝ) ^ n ≤ n.factorial * Real.exp 1 ^ n ∧
      (n.factorial : ℝ) * Real.exp 1 ^ n ≤ Real.exp 1 * n * n ^ n := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : (n / Real.exp 1 : ℝ) ^ n * Real.exp 1 ^ n = (n : ℝ) ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ he.ne')]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp
    · have hs := Stirling.le_factorial_stirling n
      have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hsq : Real.exp 1 ≤ √(2 * Real.pi * n) := by
        rw [Real.le_sqrt he.le (by positivity)]
        have := Real.exp_one_lt_d9
        have := Real.pi_gt_three
        nlinarith
      calc Real.exp 1 * (n : ℝ) ^ n = Real.exp 1 * (n / Real.exp 1) ^ n * Real.exp 1 ^ n := by
            rw [mul_assoc, hpow]
        _ ≤ √(2 * Real.pi * n) * (n / Real.exp 1) ^ n * Real.exp 1 ^ n := by gcongr
        _ ≤ n.factorial * Real.exp 1 ^ n := by gcongr
  · have hanti := Stirling.stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
    simp only [Function.comp, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega, zero_add,
      Stirling.stirlingSeq_one] at hanti
    unfold Stirling.stirlingSeq at hanti
    have hpos : 0 < √(2 * n : ℝ) * (n / Real.exp 1) ^ n := by positivity
    have hf : (n.factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * n : ℝ) * (n / Real.exp 1) ^ n) := by
      rw [← div_le_iff₀ hpos]; exact hanti
    have hsq : √(2 * n : ℝ) = √2 * √n := Real.sqrt_mul (by norm_num) _
    have hs2 : 0 < √(2 : ℝ) := by positivity
    have hsn : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc (n.factorial : ℝ) * Real.exp 1 ^ n
        ≤ Real.exp 1 / √2 * (√(2 * n : ℝ) * (n / Real.exp 1) ^ n) * Real.exp 1 ^ n := by
          gcongr
      _ = Real.exp 1 * √n * n ^ n := by
          rw [hsq, mul_assoc, mul_assoc, hpow]; field_simp
      _ ≤ Real.exp 1 * n * n ^ n := by gcongr

/-- Stirling's formula in Lang's weak form, for Mathlib's $\exp$: by the bounds above,
$e^{1/n} \le u_n^{1/n} \le e^{1/n} n^{1/n}$, and both sides tend to $1$. -/
theorem stirling_weak (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    |((n.factorial : ℝ) / (n ^ n * Real.exp (-n))) ^ ((n : ℝ)⁻¹) - 1| < ε := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set v : ℕ → ℝ := fun n => ((n.factorial : ℝ) / (n ^ n * Real.exp (-n))) ^ ((n : ℝ)⁻¹)
  have hlow : ∀ n : ℕ, 1 ≤ n → Real.exp 1 ^ ((n : ℝ)⁻¹) ≤ v n := fun n hn => by
    have hb := (factorial_bounds n hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    apply Real.rpow_le_rpow he.le _ (by positivity)
    rw [Real.exp_neg, ← Real.exp_one_pow, le_div_iff₀ (by positivity)]
    field_simp
    linarith
  have hup : ∀ n : ℕ, 1 ≤ n → v n ≤ Real.exp 1 ^ ((n : ℝ)⁻¹) * (n : ℝ) ^ ((n : ℝ)⁻¹) :=
    fun n hn => by
      have hb := (factorial_bounds n hn).2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.mul_rpow he.le hn0.le]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [Real.exp_neg, ← Real.exp_one_pow, div_le_iff₀ (by positivity)]
      field_simp
      linarith
  have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => Real.exp 1 ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    have := (Real.continuousAt_const_rpow he.ne').tendsto.comp hinv
    rw [Real.rpow_zero] at this
    exact this
  have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    have := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    simp only [one_div] at this
    exact this
  have hv : Filter.Tendsto v Filter.atTop (nhds 1) := by
    have h12 := h1.mul h2
    rw [mul_one] at h12
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h12 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hlow n hn
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hup n hn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn⟩

/-- The partial sums of a series with sum $a$ (in Mathlib's sense) tend to $a$. -/
theorem taylor_of_hasSum {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |∑ k ∈ Finset.range n, f k - a| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h.tendsto_sum_nat ε hε
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn⟩

/-- The exponential series, from Mathlib's definition of $\exp$. -/
theorem exp_hasSum (x : ℝ) :
    HasSum (fun k => ((Nat.factorial k : ℝ))⁻¹ * x ^ k) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  convert NormedSpace.expSeries_div_hasSum_exp x using 1
  funext k
  rw [div_eq_inv_mul]

/-- The cosine series with all powers $x^k$ (zero coefficients at odd $k$), from Mathlib's
series over even powers. -/
theorem cos_hasSum (x : ℝ) : HasSum (fun k => (if Even k then (-1) ^ (k / 2) *
    ((Nat.factorial k : ℝ))⁻¹ else 0) * x ^ k) (Real.cos x) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  rw [← hinj.hasSum_iff]
  · convert Real.hasSum_cos x using 1
    funext k
    simp only [Function.comp, even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left k two_pos]
    rw [div_eq_mul_inv]; ring
  · rintro n hn
    have : ¬ Even n := fun ⟨k, hk⟩ => hn ⟨k, by simp only; omega⟩
    simp only [this, ↓reduceIte, zero_mul]

/-- The sine series with all powers $x^k$ (zero coefficients at even $k$). -/
theorem sin_hasSum (x : ℝ) : HasSum (fun k => (if Even k then 0 else (-1) ^ (k / 2) *
    ((Nat.factorial k : ℝ))⁻¹) * x ^ k) (Real.sin x) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp at h; omega
  rw [← hinj.hasSum_iff]
  · convert Real.hasSum_sin x using 1
    funext k
    have hodd : ¬ Even (2 * k + 1) := by simp [parity_simps]
    simp only [Function.comp, hodd, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
    rw [div_eq_mul_inv]; ring
  · rintro n hn
    have : Even n := by
      rcases Nat.even_or_odd n with h | ⟨k, hk⟩
      · exact h
      · exact absurd ⟨k, by simp only; omega⟩ hn
    simp only [this, ↓reduceIte, zero_mul]

/-- Mathlib's real analysis implements the interface. -/
noncomputable instance mathlibCalculus : Calculus where
  cos := Real.cos
  sin := Real.sin
  exp := Real.exp
  pi := Real.pi
  cos_add := Real.cos_add
  sin_add := Real.sin_add
  cos_sq_add_sin_sq := Real.cos_sq_add_sin_sq
  cos_pi_div_two := Real.cos_pi_div_two
  sin_pi_div_two := Real.sin_pi_div_two
  pi_pos := Real.pi_pos
  cos_eq_one x h := by
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff x).mp h
    exact ⟨k, by rw [← hk]; ring⟩
  exp_add := Real.exp_add
  exp_pos := Real.exp_pos
  stirling := stirling_weak
  exp_taylor x := taylor_of_hasSum (exp_hasSum x)
  cos_taylor x := taylor_of_hasSum (cos_hasSum x)
  sin_taylor x := taylor_of_hasSum (sin_hasSum x)
  polar x y := by
    have hr : √(x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
      rw [Complex.norm_def, Complex.normSq_mk]
      ring_nf
    refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
    · rw [hr, Complex.norm_mul_cos_arg]
    · rw [hr, Complex.norm_mul_sin_arg]

/-! ## The real numbers: completeness

From I §4 on, Lang also uses facts about the real numbers that go beyond algebra and
inequalities. There are exactly three, and each is a form of the **completeness** of
$\mathbb R$, the property that distinguishes it from $\mathbb Q$:

1. a Cauchy sequence of reals converges (used for complex Cauchy sequences, I §4);
2. **Bolzano–Weierstrass**: a bounded sequence of reals has a convergent subsequence
   (used for Theorem 4.1, compact ⇔ closed and bounded);
3. **least upper bounds**: a nonempty set of reals that is bounded above has a least upper
   bound (used for Theorem 4.4, a continuous function on a compact set has a maximum).

Unlike calculus, we do not make $\mathbb R$ an interface. "A complete ordered field" is
categorical: like Lang's axioms for $\mathbb C$ (see the coda of I §1), it describes one
structure up to isomorphism. So we use Mathlib's `ℝ` directly. But we state the three
facts here in Lang's own $\varepsilon$–$N$ language, so that the book's proofs cite them by
name and the **Uses** links show where completeness enters.

Mathlib states these facts with *filters*, its general language for limits
(`Tendsto u atTop (𝓝 a)`). The proofs below translate; the chapters never see filters. -/

namespace Reals

/-- $x_n \to a$: given $\varepsilon > 0$ there is $N$ with $\lvert x_n - a\rvert < \varepsilon$
for all $n \ge N$. -/
def SeqTendsto (x : ℕ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - a| < ε

/-- $(x_n)$ is a Cauchy sequence: given $\varepsilon > 0$ there is $N$ with
$\lvert x_m - x_n\rvert < \varepsilon$ for all $m, n \ge N$. -/
def IsCauchy (x : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε

/-- **Completeness 1.** Real Cauchy sequences converge. -/
theorem cauchy_tendsto {x : ℕ → ℝ} (hx : IsCauchy x) : ∃ a, SeqTendsto x a := by
  have hc : CauchySeq x :=
    Metric.cauchySeq_iff.mpr (by simpa only [IsCauchy, Real.dist_eq] using hx)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, by simpa only [SeqTendsto, Real.dist_eq] using Metric.tendsto_atTop.mp ha⟩

/-- **Completeness 2 (Bolzano–Weierstrass).** A bounded sequence of reals has a
convergent subsequence $x_{\varphi(0)}, x_{\varphi(1)}, \dots$, where
$\varphi(0) < \varphi(1) < \cdots$. -/
theorem bolzano_weierstrass {x : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |x n| ≤ B) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqTendsto (x ∘ φ) a := by
  obtain ⟨a, -, φ, hφ, h⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-B) B)
    (fun n => Set.mem_Icc.mpr (abs_le.mp (hB n)))
  exact ⟨a, φ, hφ, by simpa only [SeqTendsto, Real.dist_eq] using Metric.tendsto_atTop.mp h⟩

/-- **Completeness 3 (least upper bounds).** A nonempty set of reals that is bounded above
has a least upper bound $b$: an upper bound such that elements of the set come within any
$\varepsilon$ of it. -/
theorem exists_lub {S : Set ℝ} (hne : S.Nonempty) (hB : ∃ B, ∀ x ∈ S, x ≤ B) :
    ∃ b, (∀ x ∈ S, x ≤ b) ∧ ∀ ε > 0, ∃ x ∈ S, b - ε < x := by
  obtain ⟨B, hB⟩ := hB
  have bdd : BddAbove S := ⟨B, hB⟩
  refine ⟨sSup S, fun x hx => le_csSup bdd hx, fun ε hε => ?_⟩
  exact exists_lt_of_lt_csSup hne (by linarith only [hε])

/-! ## The real numbers: the mean value theorem

In I §6, for the converse of the Cauchy–Riemann equations, Lang needs one theorem of
one-variable calculus: the **mean value theorem**. It too rests on completeness (its
proof goes through Rolle's theorem and the existence of maxima), but we take it as given,
like the three facts above.

We state it for Lang's derivative of a real function, the limit of the Newton quotient,
written in $\varepsilon$–$\delta$ form like everything else in the book. -/

/-- $g'(x) = d$ for a real function $g$: given $\varepsilon > 0$ there is $\delta > 0$
with $\left\lvert \frac{g(x+h) - g(x)}{h} - d\right\rvert < \varepsilon$ whenever
$0 < \lvert h\rvert < \delta$. -/
def HasDerivR (g : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h ≠ 0, |h| < δ → |(g (x + h) - g x) / h - d| < ε

/-- Our real derivative is Mathlib's `HasDerivAt`. -/
theorem hasDerivR_iff (g : ℝ → ℝ) (x d : ℝ) : HasDerivR g x d ↔ HasDerivAt g d x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  refine forall_congr' fun h => ?_
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Real.dist_eq, sub_zero, smul_eq_mul,
    div_eq_inv_mul]

/-- **The mean value theorem.** If $g$ has derivative $g'(t)$ at every $t$ between $a$
and $b$, then $g(b) - g(a) = g'(c)(b - a)$ for some $c$ between $a$ and $b$. (We allow
$b < a$; `Set.uIcc a b` is the closed interval between them in either order.) -/
theorem mean_value {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivR g t (g' t)) :
    ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t :=
    fun t ht => (hasDerivR_iff g t (g' t)).mp (hg t ht)
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn g (Set.Icc a b) := fun t ht =>
      (hd t (Set.Icc_subset_uIcc ht)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hab hcont
      (fun t ht => hd t (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht)))
    refine ⟨c, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc), ?_⟩
    rw [hc', div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · have hcont : ContinuousOn g (Set.Icc b a) := fun t ht =>
      (hd t (Set.Icc_subset_uIcc' ht)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hba hcont
      (fun t ht => hd t (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self ht)))
    refine ⟨c, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hc), ?_⟩
    rw [hc', div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hba.ne')]
    ring

end Reals

end Nancago.Lang.ComplexAnalysis

end
