module

public import Nancago.Lang.ComplexAnalysis.Ch02.S06_InverseAndOpenMapping

/-!
# Chapter II, §7. The Local Maximum Modulus Principle

*Lang, Complex Analysis, pp. 83–85.*

"This principle is an immediate application of the open mapping theorem": if
$\lvert f\rvert$ has a maximum at $z_0$, then $f$ is constant near $z_0$ (Theorem 7.1),
since otherwise the image of a neighborhood of $z_0$ would contain a disc around $f(z_0)$,
with points of larger modulus. The same holds for the real part (Corollary 7.2). As an
application, Lang proves that every nonconstant polynomial has a complex zero
(Theorem 7.3), the fundamental theorem of algebra.

Lang places the section here "to emphasize its direct dependence with the preceding
section", and postpones the global form, for connected open sets, to III §1.

| Lang | here |
|---|---|
| $f$ is locally constant at $z_0$ | `IsLocallyConstantAt f z₀` |
| a polynomial $a_0 + a_1z + \cdots + a_dz^d$ | `P : Polynomial C`, with values `P.eval z` |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex FPS

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: polynomials as power series

A polynomial is a power series with finitely many terms (§1), so it converges everywhere,
to its value, and it is analytic everywhere: at $z_0$ its expansion is the polynomial
rewritten in powers of $z - z_0$. -/

/-- A series whose terms vanish from $N$ on sums to its first $N$ terms. -/
theorem sumsTo_of_eq_zero {α : ℕ → C} {N : ℕ} (h : ∀ n, N ≤ n → α n = 0) :
    SumsTo α (∑ n ∈ range N, α n) := fun ε hε => ⟨N, fun M hM => by
  have : partialSum α M = ∑ n ∈ range N, α n := by
    unfold partialSum
    rw [← sum_range_add_sum_Ico _ hM, sum_eq_zero fun n hn => h n (mem_Ico.mp hn).1, add_zero]
  rw [this, sub_self, cabs_zero]; exact hε⟩

/-- The same for a series of real numbers. -/
theorem rsumsTo_of_eq_zero {c : ℕ → ℝ} {N : ℕ} (h : ∀ n, N ≤ n → c n = 0) :
    RSumsTo c (∑ n ∈ range N, c n) := fun ε hε => ⟨N, fun M hM => by
  have : partialSum c M = ∑ n ∈ range N, c n := by
    unfold partialSum
    rw [← sum_range_add_sum_Ico _ hM, sum_eq_zero fun n hn => h n (mem_Ico.mp hn).1, add_zero]
  rw [this, sub_self, abs_zero]; exact hε⟩

/-- A polynomial, as a power series, converges everywhere, to its value. -/
theorem absConvAt_ofPoly (Q : Polynomial C) (w : C) :
    AbsConvAt (ofPoly Q).coeff w ∧ (ofPoly Q).eval w = Q.eval w := by
  have hz : ∀ n, Q.natDegree + 1 ≤ n → (ofPoly Q).coeff n * w ^ n = 0 := fun n hn => by
    change Q.coeff n * w ^ n = 0
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  refine ⟨⟨_, rsumsTo_of_eq_zero fun n hn => by
    change cabs ((ofPoly Q).coeff n * w ^ n) = 0
    rw [hz n hn, cabs_zero]⟩, ?_⟩
  rw [eval_eq (sumsTo_of_eq_zero hz), Polynomial.eval_eq_sum_range]
  rfl

/-- A polynomial is analytic everywhere. At $z_0$, its expansion is the polynomial in
$z - z_0$ (Mathlib's `Polynomial.taylor`: $P(z) = Q(z - z_0)$ with $Q(w) = P(w + z_0)$). -/
theorem analyticAt_poly (P : Polynomial C) (z₀ : C) :
    AnalyticAt' (fun z => P.eval z) z₀ := by
  refine ⟨ofPoly (Polynomial.taylor z₀ P), 1, one_pos,
    fun w _ => (absConvAt_ofPoly _ w).1, fun z _ => ?_⟩
  rw [(absConvAt_ofPoly _ _).2, Polynomial.taylor_eval, sub_add_cancel]

/-! ## Appendix: closed discs, and the continuity of $\lvert g\rvert$

For Theorem 7.3, Lang uses that a closed disc is compact and that $1/\lvert f\rvert$ is
continuous on it, so that it has a maximum (I §4). -/

/-- A closed disc is closed: a point outside it has a disc around it that misses it. -/
theorem isClosedSet_closedDisc (c : C) (R : ℝ) : IsClosedSet (closedDisc c R) := by
  intro α hα
  by_contra h
  have hR : R < cabs (α - c) := lt_of_not_ge h
  obtain ⟨z, hz, hzα⟩ := (hα _ (sub_pos.mpr hR)).1
  have h1 : cabs (z - c) ≤ R := hz
  have h2 := mem_disc.mp hzα
  have h3 := dist_triangle α z c
  rw [cabs_sub_comm α z] at h3
  linarith only [h1, h2, h3]

/-- A closed disc $\lvert z\rvert \le R$ is compact: it is closed and bounded (I §4). -/
theorem isCompactSet_closedDisc {R : ℝ} (hR : 0 < R) : IsCompactSet (closedDisc (0 : C) R) :=
  (isCompactSet_iff _).mpr ⟨isClosedSet_closedDisc 0 R, R, hR, fun z hz => by
    have : cabs (z - 0) ≤ R := hz
    rwa [sub_zero] at this⟩

/-- If $g$ is continuous, so is $\lvert g\rvert$, viewed as a function with values in
$\mathbb C$ (the form in which I §4 finds maxima), since
$\bigl\lvert\lvert g(z)\rvert - \lvert g(z_0)\rvert\bigr\rvert \le
\lvert g(z) - g(z_0)\rvert$. -/
theorem continuousOn_cabs {g : C → C} {S : Set C} (hg : ∀ z, ContinuousAt' g Set.univ z) :
    ContinuousOn' (fun z => ((cabs (g z) : ℝ) : C)) S := by
  intro z₀ _ ε hε
  obtain ⟨δ, hδ, hgδ⟩ := hg z₀ ε hε
  refine ⟨δ, hδ, fun z _ hz => ?_⟩
  have he : ((cabs (g z) : ℝ) : C) - ((cabs (g z₀) : ℝ) : C) =
      ((cabs (g z) - cabs (g z₀) : ℝ) : C) := by push_cast; ring
  rw [he, cabs_ofReal, abs_sub_lt_iff]
  have h := hgδ z (Set.mem_univ z) hz
  have h1 := cabs_le_cabs_sub_add (g z) (g z₀)
  have h2 := cabs_le_cabs_sub_add (g z₀) (g z)
  rw [cabs_sub_comm (g z₀)] at h2
  constructor <;> linarith only [h, h1, h2]

/-! ## Appendix: the real exponential

Corollary 7.2 uses that $e^x$ is increasing, and that $e^w = 1$ only at multiples of
$2\pi i$. Our calculus interface lists $e^{x+y} = e^xe^y$, $e^x > 0$ and the exponential
series; the rest follows. -/

section Calculus

open Calculus

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

variable [Calculus]

/-- $e^t \ge 1 + t$ for $t \ge 0$: the partial sums $1 + t + t^2/2! + \cdots$ of the
exponential series are at least $1 + t$. -/
theorem one_add_le_exp {t : ℝ} (ht : 0 ≤ t) : 1 + t ≤ exp t := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := exp_taylor t (1 + t - exp t) (by linarith only [h])
  have hS : 1 + t ≤ ∑ k ∈ range (max N 2), ((k ! : ℝ))⁻¹ * t ^ k := by
    have h2 : ∑ k ∈ range 2, ((k ! : ℝ))⁻¹ * t ^ k = 1 + t := by
      simp [sum_range_succ]
    rw [← h2]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_right N 2))
      fun k _ _ => by positivity
  have := hN (max N 2) (le_max_left N 2)
  rw [abs_lt] at this
  linarith only [this, hS]

/-- $e^x$ is increasing: $e^y = e^xe^{y-x} \ge e^x$ for $y \ge x$. -/
theorem exp_le_exp_of_le {x y : ℝ} (h : x ≤ y) : exp x ≤ exp y := by
  have hy : exp y = exp x * exp (y - x) := by rw [← exp_add, add_sub_cancel]
  rw [hy]
  have := one_add_le_exp (sub_nonneg.mpr h)
  nlinarith only [this, exp_pos x, sub_nonneg.mpr h]

/-- $e^t = 1$ only for $t = 0$. -/
theorem eq_zero_of_exp_eq_one {t : ℝ} (h : exp t = 1) : t = 0 := by
  have hneg : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero']
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have := one_add_le_exp (by linarith only [ht] : 0 ≤ -t)
    rw [h, one_mul] at hneg
    linarith only [this, hneg, ht]
  · exact ht
  · have := one_add_le_exp ht.le
    linarith only [this, h, ht]

/-- $\lvert e^w\rvert = e^{\operatorname{Re} w}$, from $e^w = e^{\operatorname{Re} w}
e^{i\operatorname{Im} w}$ (I §2). -/
theorem cabs_cexp (w : C) : cabs (cexp w) = exp (re w) := cabs_polar (exp_pos _).le _

/-- $e^we^{-w} = 1$. -/
theorem cexp_mul_cexp_neg (w : C) : cexp w * cexp (-w) = 1 := by
  rw [← cexp_add, add_neg_cancel, cexp]
  have h0 : re (0 : C) = 0 := by have := re_sub (C := C) 0 0; rw [sub_zero] at this; linarith
  have h0' : im (0 : C) = 0 := by have := im_sub (C := C) 0 0; rw [sub_zero] at this; linarith
  rw [h0, h0', exp_zero', expi_zero, algebraMap.coe_one, one_mul]

/-- If $e^w = 1$ and $\lvert w\rvert < \pi$, then $w = 0$: $e^{\operatorname{Re} w} = 1$,
so $\operatorname{Re} w = 0$, and $e^{i\operatorname{Im} w} = 1$ with
$\lvert\operatorname{Im} w\rvert < \pi$, so $\operatorname{Im} w = 0$ (I §3). -/
theorem eq_zero_of_cexp_eq_one {w : C} (h : cexp w = 1) (hw : cabs w < pi) : w = 0 := by
  have hre : re w = 0 := eq_zero_of_exp_eq_one (by
    have := congrArg cabs h
    rwa [cabs_cexp, cabs_one] at this)
  have him : im w = 0 := by
    have h1 : (expi (im w) : C) = expi 0 := by
      rw [expi_zero, ← h, cexp, hre, exp_zero', algebraMap.coe_one, one_mul]
    obtain ⟨k, hk⟩ := (expi_eq_expi_iff _ _).mp h1
    have hb : |im w| < pi := (abs_im_le_cabs w).trans_lt hw
    rw [hk, zero_add] at hb
    have hpi := pi_pos
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk' | hk' | hk'
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk'
        rw [abs_lt] at hb; nlinarith only [hb, this, hpi]
      · exact hk'
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
        rw [abs_lt] at hb; nlinarith only [hb, this, hpi]
    rw [hk, hk0]; simp
  rw [re_add_im w, hre, him, algebraMap.coe_zero, zero_mul, add_zero]

/-- $e^z$ is analytic everywhere: it is the exponential series (§3, §4). -/
theorem analyticAt_cexp (w₀ : C) : AnalyticAt' (cexp : C → C) w₀ := by
  have h := analyticOn_expS (C := C) (cabs w₀ + 1) w₀ (mem_disc_zero.mpr (by linarith))
  exact h.congr one_pos fun z _ => (cexp_eq_expS z).symm

end Calculus

/-! ## Locally constant functions (p. 84)

"We say that a function $f$ is **locally constant** at a point $z_0$ if there exists an
open set $D$ (or a disc) containing $z_0$ such that $f$ is constant on $D$." An open set
containing $z_0$ contains a disc around it, so we take a disc. -/

/-- $f$ is **locally constant** at $z_0$ (p. 84). -/
def IsLocallyConstantAt (f : C → C) (z₀ : C) : Prop :=
  ∃ r > 0, ∀ z, cabs (z - z₀) < r → f z = f z₀

/-! ## Theorem 7.1 (p. 84) -/

/-- **Theorem 7.1** (p. 84). Let $f$ be analytic on an open set $U$, and let $z_0 \in U$ be a
maximum for $\lvert f\rvert$: $\lvert f(z_0)\rvert \ge \lvert f(z)\rvert$ for all
$z \in U$. Then $f$ is locally constant at $z_0$.

Lang: if not, the open mapping theorem says that the image of a neighborhood of $z_0$
contains a disc $D(a_0, s)$ around $a_0 = f(z_0)$. Lang applies Theorem 6.2; its proof
needs $f$ to be nonconstant near every point, but the step used here, that the image of a
disc around $z_0$ contains a disc around $f(z_0)$, needs it only at $z_0$ (§6). That disc
contains a point of modulus larger than $\lvert f(z_0)\rvert$: writing
$f(z_0) = \lvert f(z_0)\rvert e^{i\theta}$, take
$w = (\lvert f(z_0)\rvert + s/2)e^{i\theta}$. -/
theorem local_max_modulus {f : C → C} {U : Set C} (hU : IsOpenSet U) (hf : AnalyticOn' f U)
    {z₀ : C} (hz₀ : z₀ ∈ U) (hmax : ∀ z ∈ U, cabs (f z) ≤ cabs (f z₀)) :
    IsLocallyConstantAt f z₀ := by
  by_contra hcon
  have hnc : ∀ ε > 0, ∃ z, cabs (z - z₀) < ε ∧ f z ≠ f z₀ := by
    intro ε hε
    by_contra h
    push Not at h
    exact hcon ⟨ε, hε, h⟩
  obtain ⟨η, hη, hηU⟩ := hU z₀ hz₀
  obtain ⟨δ, hδ, hδf⟩ := exists_disc_subset_image (hf z₀ hz₀) hnc hη
  obtain ⟨θ, hθ⟩ := polar_form (f z₀)
  have h0 := cabs_nonneg (f z₀)
  have hpos : 0 ≤ cabs (f z₀) + δ / 2 := by linarith only [h0, hδ]
  set w : C := ((cabs (f z₀) + δ / 2 : ℝ) : C) * expi θ
  have hw : w - f z₀ = ((δ / 2 : ℝ) : C) * expi θ := by
    rw [hθ]; simp only [w]; push_cast; ring
  obtain ⟨z, hz, hfz⟩ := hδf (show w ∈ disc (f z₀) δ by
    rw [mem_disc, hw, cabs_polar (by linarith only [hδ])]; linarith only [hδ])
  have := hmax z (hηU hz)
  rw [hfz, cabs_polar hpos] at this
  linarith only [this, hδ]

/-! ## Corollary 7.2 (p. 84) -/

section Calculus

open Calculus

set_option linter.concreteInstances false

variable [Calculus]

/-- **Corollary 7.2** (p. 84). Let $f$ be analytic on an open set $U$, and let $z_0 \in U$
be a maximum for $\operatorname{Re} f$. Then $f$ is locally constant at $z_0$.

Lang's proof: $e^{f(z)}$ is analytic, and $\lvert e^{f(z)}\rvert = e^{u(z)}$ with
$u = \operatorname{Re} f$, so $z_0$ is a maximum for $\lvert e^f\rvert$, and Theorem 7.1
applies. That gives $e^f$ locally constant; to conclude that $f$ is, Lang leaves a step
unsaid. Near $z_0$, $\lvert f(z) - f(z_0)\rvert < \pi$ by continuity, and
$e^{f(z) - f(z_0)} = 1$, so $f(z) = f(z_0)$. -/
theorem local_max_re {f : C → C} {U : Set C} (hU : IsOpenSet U) (hf : AnalyticOn' f U)
    {z₀ : C} (hz₀ : z₀ ∈ U) (hmax : ∀ z ∈ U, re (f z) ≤ re (f z₀)) :
    IsLocallyConstantAt f z₀ := by
  -- `e^f` is analytic, and `|e^f| = e^{Re f}` has a maximum at `z₀`
  have hg : AnalyticOn' (fun z => cexp (f z)) U := fun z hz =>
    (hf z hz).comp (analyticAt_cexp (f z))
  obtain ⟨r₁, hr₁, hg₁⟩ := local_max_modulus hU hg hz₀ fun z hz => by
    rw [cabs_cexp, cabs_cexp]; exact exp_le_exp_of_le (hmax z hz)
  -- `f` is continuous at `z₀`: `|f(z) - f(z₀)| < π` nearby
  obtain ⟨r₂, hr₂, hf₂⟩ := (hf z₀ hz₀).continuousAt pi pi_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩
  have h1 : cexp (f z) = cexp (f z₀) := hg₁ z (hz.trans_le (min_le_left _ _))
  have h2 := hf₂ z (Set.mem_univ z) (hz.trans_le (min_le_right _ _))
  -- `e^{f(z) - f(z₀)} = 1`
  have h3 : cexp (f z - f z₀) = 1 := by
    have : cexp (f z - f z₀) = cexp (f z) * cexp (-f z₀) := by rw [sub_eq_add_neg, cexp_add]
    rw [this, h1, cexp_mul_cexp_neg]
  exact sub_eq_zero.mp (eq_zero_of_cexp_eq_one h3 h2)

end Calculus

/-! Lang adds that the theorem is often applied to $f$ analytic on $U$ and continuous on its
boundary: then the maximum of $\lvert f\rvert$ is on the boundary. That needs $U$
connected, and is Theorem 1.3 of Chapter III.

## Theorem 7.3: the fundamental theorem of algebra (p. 85)

"Let $f(z) = a_0 + a_1z + \cdots + a_dz^d$ be a polynomial, not constant, and say
$a_d \neq 0$. Then $f$ has some complex zero."

Lang's proof. Suppose not, so that $1/f$ is analytic everywhere. Since
$1/f(z) \to 0$ as $\lvert z\rvert \to \infty$, there is $R > \lvert\alpha\rvert$ with
$1/\lvert f(z)\rvert < 1/\lvert f(\alpha)\rvert$ for $\lvert z\rvert \ge R$ (we take
$\alpha = 0$). On the closed disc $S$ of radius $R$, $1/\lvert f\rvert$ has a maximum, at
some $z_0$, which cannot be on the boundary. By Theorem 7.1, $1/f$ is locally constant at
$z_0$, hence so is $f$; but its expansion at $z_0$ has $b_d \neq 0$. -/

/-- "Writing $f(z) = a_dz^d(a_0/a_dz^d + \cdots + 1)$, one sees that
$\lim_{\lvert z\rvert\to\infty} 1/f(z) = 0$": $\lvert f(z)\rvert$ exceeds any bound $M$
for $\lvert z\rvert$ large. With $A = \sum_{k<d}\lvert a_k\rvert$ and
$\lvert z\rvert \ge 1$,
$$\lvert f(z)\rvert \ge \lvert a_d\rvert\lvert z\rvert^d - A\lvert z\rvert^{d-1}
= \lvert z\rvert^{d-1}\bigl(\lvert a_d\rvert\lvert z\rvert - A\bigr),$$
which is at least $\lvert a_d\rvert\lvert z\rvert/2$ once
$\lvert a_d\rvert\lvert z\rvert \ge 2A$. -/
theorem le_cabs_eval_of_large (P : Polynomial C) (hP : 0 < P.natDegree) (M : ℝ) :
    ∃ R > 0, ∀ z, R ≤ cabs z → M ≤ cabs (P.eval z) := by
  set d := P.natDegree with hd
  have hlead : P.coeff d ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP)
  set ad := cabs (P.coeff d)
  have had : 0 < ad := lt_of_le_of_ne (cabs_nonneg _)
    fun h => hlead (eq_zero_of_cabs_eq_zero h.symm)
  set A := ∑ k ∈ range d, cabs (P.coeff k)
  have hA : 0 ≤ A := sum_nonneg fun k _ => cabs_nonneg _
  set M' := max M 0
  refine ⟨max 1 (max (2 * A / ad) (2 * M' / ad)), by positivity, fun z hz => ?_⟩
  have hz1 : 1 ≤ cabs z := (le_max_left _ _).trans hz
  have hzA : 2 * A ≤ ad * cabs z := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
    rw [div_le_iff₀ had] at this; linarith only [this]
  have hzM : 2 * M' ≤ ad * cabs z := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
    rw [div_le_iff₀ had] at this; linarith only [this]
  -- `f(z) = (∑_{k<d} aₖzᵏ) + a_d z^d`
  have hsplit : P.eval z = ∑ k ∈ range d, P.coeff k * z ^ k + P.coeff d * z ^ d := by
    rw [Polynomial.eval_eq_sum_range, sum_range_succ]
  set t := cabs z ^ (d - 1)
  have ht : 1 ≤ t := one_le_pow₀ hz1
  have hlow : cabs (∑ k ∈ range d, P.coeff k * z ^ k) ≤ A * t := by
    refine (triangle_sum _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [cabs_mul, cabs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by have := mem_range.mp hk; omega))
      (cabs_nonneg _)
  have htop : cabs (P.coeff d * z ^ d) = ad * cabs z * t := by
    rw [cabs_mul, cabs_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hP]
  have htri : cabs (P.coeff d * z ^ d) ≤ cabs (P.eval z) +
      cabs (∑ k ∈ range d, P.coeff k * z ^ k) := by
    have := triangle (P.eval z) (-∑ k ∈ range d, P.coeff k * z ^ k)
    rw [cabs_neg, hsplit, add_neg_cancel_comm] at this
    rwa [hsplit]
  have hM' : M ≤ M' := le_max_left _ _
  have h1 : ad * cabs z * t - A * t ≤ cabs (P.eval z) := by
    linarith only [htri, htop, hlow]
  have h2 : ad * cabs z / 2 * t ≤ ad * cabs z * t - A * t := by
    nlinarith only [hzA, ht]
  have h3 : ad * cabs z / 2 ≤ ad * cabs z / 2 * t :=
    le_mul_of_one_le_right (by have := cabs_nonneg z; positivity) ht
  linarith only [h1, h2, h3, hzM, hM']

/-- "$f$ itself is not locally constant, say from the expansion
$f(z) = b_0 + b_1(z - z_0) + \cdots + b_d(z - z_0)^d$ with $b_d \neq 0$": a constant
function has the expansion $b_0$, and the expansion is unique (§4). Here $b_d = a_d$. -/
theorem not_isLocallyConstantAt_poly (P : Polynomial C) (hP : 0 < P.natDegree) (z₀ : C) :
    ¬ IsLocallyConstantAt (fun z => P.eval z) z₀ := by
  rintro ⟨r, hr, hc⟩
  set c := P.eval z₀
  have hc1 : ∀ w, AbsConvAt (c • 1 : FPS C).coeff w ∧ (c • 1 : FPS C).eval w = c := fun w => by
    have h := absConvAt_smul (absConvAt_one w).1 c
    rw [(absConvAt_one w).2, mul_one] at h
    exact h
  have heq := AnalyticAt'.unique (f := fun z => P.eval z) (z₀ := z₀) one_pos hr
    (F := ofPoly (Polynomial.taylor z₀ P)) (G := c • 1)
    (fun w _ => (absConvAt_ofPoly _ w).1) (fun w _ => (hc1 w).1)
    (fun z _ => by rw [(absConvAt_ofPoly _ _).2, Polynomial.taylor_eval, sub_add_cancel])
    (fun z hz => by rw [(hc1 _).2]; exact hc z hz)
  have hd := congrArg (fun F : FPS C => F.coeff P.natDegree) heq
  change (Polynomial.taylor z₀ P).coeff P.natDegree = c * (1 : FPS C).coeff P.natDegree at hd
  rw [← Polynomial.natDegree_taylor P z₀, Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_taylor, Polynomial.natDegree_taylor, coeff_one] at hd
  simp only [hP.ne', ↓reduceIte, mul_zero] at hd
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP) hd

/-- **Theorem 7.3** (p. 85). A nonconstant polynomial has a complex zero. -/
theorem exists_root (P : Polynomial C) (hP : 0 < P.natDegree) : ∃ z₀, P.eval z₀ = 0 := by
  by_contra hno
  push Not at hno
  -- `1/f` is analytic everywhere
  set g : C → C := fun z => inv (P.eval z)
  have hg : ∀ z, AnalyticAt' g z := fun z =>
    ((analyticAt_const 1 z).div (analyticAt_poly P z) (hno z)).congr one_pos
      fun w _ => one_mul _
  -- `|f(z)| > |f(0)|` for `|z| ≥ R`
  have hf0 : 0 < cabs (P.eval 0) := lt_of_le_of_ne (cabs_nonneg _)
    fun h => hno 0 (eq_zero_of_cabs_eq_zero h.symm)
  obtain ⟨R, hR, hRf⟩ := le_cabs_eval_of_large P hP (cabs (P.eval 0) + 1)
  -- `1/|f|` has a maximum on the closed disc `|z| ≤ R`, at some `z₀`
  have h0S : (0 : C) ∈ closedDisc 0 R := by
    change cabs (0 - 0) ≤ R; rw [sub_self, cabs_zero]; exact hR.le
  obtain ⟨z₀, hz₀S, hmax⟩ := (isCompactSet_closedDisc hR).exists_max ⟨0, h0S⟩
    (f := fun z => cabs (g z)) (continuousOn_cabs fun z => (hg z).continuousAt)
  -- which is not on the boundary
  have hcg : ∀ z, cabs (g z) = (cabs (P.eval z))⁻¹ := fun z => cabs_inv (hno z)
  have hz₀U : z₀ ∈ disc 0 R := by
    rw [mem_disc_zero]
    by_contra h
    push Not at h
    have h1 := hRf z₀ h
    have h2 := hmax 0 h0S
    simp only [hcg] at h2
    have h3 : (cabs (P.eval z₀))⁻¹ < (cabs (P.eval 0))⁻¹ :=
      inv_strictAnti₀ hf0 (by linarith only [h1])
    linarith only [h2, h3]
  -- so `1/f`, hence `f`, is locally constant at `z₀`
  have hdisc : disc (0 : C) R ⊆ closedDisc 0 R := fun z hz => le_of_lt (mem_disc.mp hz)
  obtain ⟨r, hr, hgc⟩ := local_max_modulus (isOpenSet_disc 0 R) (fun z _ => hg z) hz₀U
    fun z hz => hmax z (hdisc hz)
  refine not_isLocallyConstantAt_poly P hP z₀ ⟨r, hr, fun z hz => ?_⟩
  have h := congrArg inv (hgc z hz)
  simp only [g] at h
  rwa [inv_inv' (hno z), inv_inv' (hno z₀)] at h

/-! ## Mathlib's view

Mathlib's maximum modulus principle is stated for functions complex differentiable near a
point (`Complex.norm_eventually_eq_of_isLocalMax`: a local maximum of $\lvert f\rvert$
makes $\lvert f\rvert$ locally constant), and for connected open sets
(`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`, Lang's III §1). The fundamental theorem
of algebra is `Complex.exists_root`, proved by Liouville's theorem. -/

example {f : ℂ → ℂ} {c : ℂ} (hf : ∀ᶠ z in nhds c, DifferentiableAt ℂ f z)
    (hc : IsLocalMax (norm ∘ f) c) : ∀ᶠ y in nhds c, ‖f y‖ = ‖f c‖ :=
  Complex.norm_eventually_eq_of_isLocalMax hf hc

example {f : Polynomial ℂ} (hf : 0 < f.degree) : ∃ z, f.IsRoot z :=
  Complex.exists_root hf

end Nancago.Lang.ComplexAnalysis.Ch02

end
