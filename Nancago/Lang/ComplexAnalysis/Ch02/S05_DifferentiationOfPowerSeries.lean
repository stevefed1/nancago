module

public import Nancago.Lang.ComplexAnalysis.Ch02.S04_AnalyticFunctions

/-!
# Chapter II, §5. Differentiation of Power Series

*Lang, Complex Analysis, pp. 72–75.*

A function given by a convergent power series is holomorphic, and its derivative is the
"obvious" series, differentiated term by term (Theorem 5.1). Differentiating again and
again, the coefficients are the Taylor coefficients $a_n = f^{(n)}(z_0)/n!$. Integrating
term by term instead gives a **primitive**, so an analytic function has a local primitive
at every point; for $1/z$, that primitive is a logarithm.

This section ties the two halves of the book so far together: the derivative is the one
of Chapter I ([I §5](../Ch01/S05_ComplexDifferentiability.html)), a relation
`HasDeriv f z a`, and the series are those of §2–§4.

| Lang | here |
|---|---|
| $f$ admits a power series expansion on $D(0, r)$ | `AdmitsExpansion f r` |
| the formal derived series $\sum na_nz^{n-1}$ | `F.derived` |
| the formally integrated series $\sum \frac{a_n}{n+1}z^{n+1}$ | `F.integrated` |
| $g$ is a primitive for $f$ on $U$ | `IsPrimitive g f U` |
| $f, f', f'', \ldots$ on $U$ | `IterDerivs f U g` (with $g_k = f^{(k)}$) |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex FPS

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: $n^{1/n} \to 1$, and shifting a series

Lang uses "$\lim n^{1/n} = 1$" from calculus. We prove it from the binomial theorem, as
for $c^{1/n} \to 1$ in §2. He also passes freely between $\sum na_nz^{n-1}$ and
$\sum na_nz^n$, which differ by the factor $z$ and a shift of the index. -/

/-- For $x \ge 0$: $(1 + x)^n \ge 1 + nx + \frac{n(n-1)}2x^2$, the first three terms of
the binomial expansion. By induction on $n$. -/
theorem quadratic_le_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + n * x + n * (n - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) * (n - 1) := by
      rcases n with _ | n
      · norm_num
      · push_cast
        nlinarith only
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith only [hx] : (0 : ℝ) ≤ 1 + x)
    have h3 : 0 ≤ (n : ℝ) * (n - 1) * x ^ 2 * x := by positivity
    rw [pow_succ (1 + x) n]
    push_cast
    nlinarith only [h1, h3, hx]

/-- $n^{1/n} \ge 1$ (for $n = 0$, $t^{1/0} = t^0 = 1$ by convention). -/
theorem one_le_root_self (n : ℕ) : 1 ≤ root n n := by
  rcases n with _ | n
  · simp only [root, Nat.cast_zero, inv_zero, Real.rpow_zero, le_refl]
  · rw [le_root_iff (Nat.cast_nonneg _) zero_le_one (Nat.succ_ne_zero n), one_pow]
    exact_mod_cast Nat.succ_pos n

/-- $\lim n^{1/n} = 1$. If $n^{1/n} > 1 + \varepsilon$, then
$n > (1 + \varepsilon)^n \ge \frac{n(n-1)}2\varepsilon^2$, so $n < 1 + 2/\varepsilon^2$.
(Below we bound $n^{1/n}$ by $1 + \varepsilon/2$.) -/
theorem seqTendsto_root_self : Reals.SeqTendsto (fun n => root n n) 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 : (N : ℝ) ≤ 0 := by exact_mod_cast hn
    have : (0 : ℝ) ≤ 8 / ε ^ 2 := by positivity
    linarith only [hN, h0, this]
  have hε2 : 8 ≤ (n - 1) * ε ^ 2 := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp (by linarith only [hN, hnN] :
      8 / ε ^ 2 < n - 1)
    linarith only [h]
  have hle : root n n ≤ 1 + ε / 2 := by
    rw [root_le_iff (Nat.cast_nonneg _) (by positivity) hn0]
    have hq := quadratic_le_pow (by positivity : 0 ≤ ε / 2) n
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hx : (0 : ℝ) ≤ n * (ε / 2) := by positivity
    have key : (n : ℝ) * 8 ≤ n * ((n - 1) * ε ^ 2) := mul_le_mul_of_nonneg_left hε2 hn'
    nlinarith only [hq, key, hx]
  have hge := one_le_root_self n
  exact abs_lt.mpr ⟨by linarith only [hge, hε], by linarith only [hle, hε]⟩

/-- **Multiplying by a sequence tending to $1$ does not change the lim sup:** if
$\limsup t_n = A$ and $s_n \to 1$, then $\limsup s_nt_n = A$, since
$\lvert s_nt_n - t_n\rvert = \lvert s_n - 1\rvert\,\lvert t_n\rvert \to 0$. -/
theorem IsLimsup.mul_of_tendsto_one {t s : ℕ → ℝ} {A : ℝ} (ht : IsLimsup t A)
    (hs : Reals.SeqTendsto s 1) : IsLimsup (fun n => s n * t n) A := by
  obtain ⟨B, hB⟩ := ht.1
  obtain ⟨S, hS⟩ := isBoundedSeq_of_seqTendsto hs
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- `sₙtₙ` is eventually within `ε` of `tₙ`
  have hnear : ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n * t n - t n| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hs (ε / (B + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : |s n - 1| * (B + 1) < ε := (lt_div_iff₀ (by linarith only [hB0])).mp (hN n hn)
    calc |s n * t n - t n| = |s n - 1| * |t n| := by rw [← abs_mul, sub_one_mul]
      _ ≤ |s n - 1| * (B + 1) := by
          gcongr
          linarith only [hB n]
      _ < ε := h1
  refine isLimsup_of ⟨S * B, fun n => ?_⟩ (fun ε hε => ?_) fun ε hε N => ?_
  · rw [abs_mul]
    exact mul_le_mul (hS n) (hB n) (abs_nonneg _) ((abs_nonneg _).trans (hS n))
  · obtain ⟨N₁, h₁⟩ := ht.eventually_lt (half_pos hε)
    obtain ⟨N₂, h₂⟩ := hnear _ (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have a := h₁ n (le_of_max_le_left hn)
    have b := (abs_lt.mp (h₂ n (le_of_max_le_right hn))).2
    linarith only [a, b]
  · obtain ⟨N₂, h₂⟩ := hnear _ (half_pos hε)
    obtain ⟨n, hn, h'⟩ := ht.frequently_gt (half_pos hε) (max N N₂)
    have b := (abs_lt.mp (h₂ n (le_of_max_le_right hn))).1
    exact ⟨n, le_of_max_le_left hn, by linarith only [h', b]⟩

/-- A sequence of reals $\ge 0$ that is not bounded is not bounded from above. -/
theorem unboundedAbove_of_not_bounded {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (h : ¬ IsBoundedSeq t) : UnboundedAbove t := by
  intro B
  by_contra hle
  push Not at hle
  exact h ⟨B, fun n => by rw [abs_of_nonneg (ht0 n)]; exact hle n⟩

/-- Dropping or adding a first term does not change convergence:
$\sum_n c_{n+1}$ converges if and only if $\sum_n c_n$ does. -/
theorem rconverges_succ_iff {c : ℕ → ℝ} : RConverges (fun n => c (n + 1)) ↔ RConverges c := by
  refine ⟨fun ⟨a, ha⟩ => ⟨c 0 + a, fun ε hε => ?_⟩, fun h => h.shift 1⟩
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hN m (by omega)
  change |∑ k ∈ range m, c (k + 1) - a| < ε at h
  change |∑ k ∈ range (m + 1), c k - (c 0 + a)| < ε
  rw [sum_range_succ']
  calc |∑ k ∈ range m, c (k + 1) + c 0 - (c 0 + a)| = |∑ k ∈ range m, c (k + 1) - a| := by
        ring_nf
    _ < ε := h

/-- Multiplying the terms by a constant $\lambda > 0$ does not change convergence. -/
theorem rconverges_const_mul_iff {c : ℕ → ℝ} {l : ℝ} (hl : 0 < l) :
    RConverges (fun n => l * c n) ↔ RConverges c := by
  refine ⟨fun ⟨a, ha⟩ => ⟨l⁻¹ * a, ?_⟩, fun ⟨a, ha⟩ => ⟨l * a, ha.const_mul hl.le⟩⟩
  have h := ha.const_mul (inv_nonneg.mpr hl.le)
  have he : (fun n => l⁻¹ * (l * c n)) = c :=
    funext fun n => by rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  rwa [he] at h

/-- A complex series whose first term is $0$ has the sum of its shifted series:
if $e_0 = 0$ and $\sum_n e_{n+1} = w$, then $\sum_n e_n = w$. -/
theorem sumsTo_of_succ {e : ℕ → C} {w : C} (h0 : e 0 = 0)
    (h : SumsTo (fun n => e (n + 1)) w) : SumsTo e w := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h' := hN m (by omega)
  change cabs (∑ k ∈ range m, e (k + 1) - w) < ε at h'
  change cabs (∑ k ∈ range (m + 1), e k - w) < ε
  rw [sum_range_succ', h0, add_zero]
  exact h'

/-! ## Appendix: derivatives of translates, and of functions equal near a point -/

/-- Only values near $z$ matter for the derivative: if $f = g$ on a disc around $z$, and
$f'(z) = a$, then $g'(z) = a$ (`HasLimit.congr`, I §5). -/
theorem hasDeriv_congr {f g : C → C} {z a : C} (hf : HasDeriv f z a) {ρ : ℝ} (hρ : 0 < ρ)
    (hfg : ∀ w, cabs (w - z) < ρ → f w = g w) : HasDeriv g z a :=
  HasLimit.congr hf hρ fun h _ hh => by
    rw [sub_zero] at hh
    have h1 : cabs (z + h - z) < ρ := by rwa [add_sub_cancel_left]
    have h2 : cabs (z - z) < ρ := by rwa [sub_self, cabs_zero]
    rw [newtonQuot, newtonQuot, hfg _ h1, hfg _ h2]

/-- The derivative of a translate: if $g'(z - z_0) = a$, then $w \mapsto g(w - z_0)$ has
derivative $a$ at $z$. The Newton quotients are the same, since
$(z + h) - z_0 = (z - z_0) + h$. -/
theorem hasDeriv_comp_sub {g : C → C} {z z₀ a : C} (hg : HasDeriv g (z - z₀) a) :
    HasDeriv (fun w => g (w - z₀)) z a := by
  have he : newtonQuot (fun w => g (w - z₀)) z = newtonQuot g (z - z₀) := funext fun h => by
    rw [newtonQuot, newtonQuot, add_sub_right_comm]
  unfold HasDeriv
  rw [he]
  exact hg

/-! ## The formal derived series (p. 72)

"Let $D(0, r)$ be a disc of radius $r > 0$. A function $f$ on the disc for which there
exists a power series $\sum a_nz^n$ having a radius of convergence $\ge r$ and such that
$f(z) = \sum a_nz^n$ for all $z$ in the disc is said to **admit a power series expansion
on this disc**." A radius of convergence $\ge r$ means that the series converges
absolutely on the disc (`AbsConvOn`, §3). -/

/-- $f$ **admits a power series expansion** on the disc $D(0, r)$ (p. 72). -/
def AdmitsExpansion (f : C → C) (r : ℝ) : Prop :=
  ∃ F : FPS C, F.AbsConvOn r ∧ ∀ z, cabs z < r → f z = F.eval z

/-- The **formal derived series** (p. 72)
$$\sum na_nz^{n-1} = a_1 + 2a_2z + 3a_3z^2 + \cdots,$$
whose $n$-th coefficient is $(n + 1)a_{n+1}$. -/
def FPS.derived {R : Type*} [CommRing R] (f : FPS R) : FPS R :=
  ⟨fun n => ((n + 1 : ℕ) : R) * f.coeff (n + 1)⟩

/-! ## Theorem 5.1 (i): the radius of convergence (p. 72)

Lang's proof compares lim sups: $\lvert na_n\rvert^{1/n} = n^{1/n}\lvert a_n\rvert^{1/n}$,
and $n^{1/n} \to 1$, so the two sequences have the same lim sup, and therefore
$\sum a_nz^n$ and $\sum na_nz^n$ have the same radius of convergence (Theorem 2.6). We
first make the last step precise, covering the cases $\limsup = 0$ and $= \infty$ as well.
-/

/-- A series with a finite radius of convergence $r$ does not converge absolutely
everywhere: not at $z = r + 1$. -/
theorem HasRadius.not_infinite {a : ℕ → C} {r : ℝ} (h : HasRadius a r) :
    ¬ HasInfiniteRadius a := fun hinf =>
  h.2.2 ((r + 1 : ℝ) : C)
    (by rw [cabs_ofReal_of_nonneg (by linarith only [h.1])]; linarith only) (hinf _)

/-- If $\sum a_nz^n$ converges absolutely on $D(0, r)$ and has radius of convergence $R$,
then $r \le R$: otherwise it would converge absolutely at a real point
$R < s < r$. -/
theorem HasRadius.le_of_absConv {a : ℕ → C} {R r : ℝ} (hR : HasRadius a R)
    (h : ∀ z, cabs z < r → AbsConvAt a z) : r ≤ R := by
  by_contra hlt
  push Not at hlt
  have hs : cabs (((R + r) / 2 : ℝ) : C) = (R + r) / 2 :=
    cabs_ofReal_of_nonneg (by linarith only [hR.1, hlt])
  exact hR.2.2 _ (by rw [hs]; linarith only [hlt]) (h _ (by rw [hs]; linarith only [hlt]))

/-- **Same lim sup, same radius** (p. 72, from Theorem 2.6). If whenever
$\limsup \lvert a_n\rvert^{1/n} = A$ also $\limsup \lvert b_n\rvert^{1/n} = A$, and
likewise when $\lvert a_n\rvert^{1/n}$ is unbounded, then $\sum b_nz^n$ has the radius of
convergence of $\sum a_nz^n$. The three cases of Theorem 2.6 ($A > 0$, $A = 0$,
$A = \infty$) give the same radius for both, and the radius is unique. -/
theorem radius_of_limsup_eq {a b : ℕ → C}
    (hlim : ∀ A, IsLimsup (fun n => root n (cabs (a n))) A →
      IsLimsup (fun n => root n (cabs (b n))) A)
    (hunb : UnboundedAbove (fun n => root n (cabs (a n))) →
      UnboundedAbove (fun n => root n (cabs (b n)))) :
    (∀ r, HasRadius a r → HasRadius b r) ∧ (HasInfiniteRadius a → HasInfiniteRadius b) := by
  have ht0 : ∀ n, 0 ≤ root n (cabs (a n)) := fun n => root_nonneg n (cabs_nonneg _)
  by_cases hbd : IsBoundedSeq (fun n => root n (cabs (a n)))
  · obtain ⟨A, hA⟩ := exists_isLimsup hbd
    have hA0 : 0 ≤ A := hA.isAccumPtR.ge_of_ge ht0
    rcases hA0.eq_or_lt with h0 | hpos
    · rw [← h0] at hA
      have ha := infiniteRadius_of_limsup_zero hA
      exact ⟨fun r hr => absurd ha hr.not_infinite,
        fun _ => infiniteRadius_of_limsup_zero (hlim 0 hA)⟩
    · have ha := radius_of_limsup hA hpos
      exact ⟨fun r hr => by rw [hr.unique ha]; exact radius_of_limsup (hlim A hA) hpos,
        fun hinf => absurd hinf ha.not_infinite⟩
  · have hunb' := unboundedAbove_of_not_bounded ht0 hbd
    have ha := radius_zero_of_unbounded hunb'
    exact ⟨fun r hr => by rw [hr.unique ha]; exact radius_zero_of_unbounded (hunb hunb'),
      fun hinf => absurd hinf ha.not_infinite⟩

/-- $\sum na_nz^{n-1}$ and $\sum na_nz^n$ converge absolutely for the same $z \ne 0$: the
terms of the second are those of the first times $z$, shifted by one. -/
theorem absConvAt_derived_iff {F : FPS C} {z : C} (hz : z ≠ 0) :
    AbsConvAt F.derived.coeff z ↔ AbsConvAt (fun n => (n : C) * F.coeff n) z := by
  have hz0 : 0 < cabs z := lt_of_le_of_ne (cabs_nonneg z) fun h =>
    hz (eq_zero_of_cabs_eq_zero h.symm)
  have hterm : ∀ n, cabs (((n + 1 : ℕ) : C) * F.coeff (n + 1) * z ^ (n + 1)) =
      cabs z * cabs (F.derived.coeff n * z ^ n) := fun n => by
    change _ = cabs z * cabs (((n + 1 : ℕ) : C) * F.coeff (n + 1) * z ^ n)
    rw [pow_succ, ← mul_assoc, cabs_mul _ z, mul_comm]
  unfold AbsConvAt AbsConv
  rw [← rconverges_succ_iff (c := fun n => cabs ((n : C) * F.coeff n * z ^ n)), funext hterm,
    rconverges_const_mul_iff hz0]

/-- **Theorem 5.1 (i)** (p. 72). If $f(z) = \sum a_nz^n$ has radius of convergence $r$,
the formal derived series $\sum na_nz^{n-1}$ has the same radius of convergence (and
likewise for radius infinity).

Lang's proof, given above: $\limsup \lvert na_n\rvert^{1/n} = \limsup \lvert a_n\rvert^{1/n}$,
so $\sum a_nz^n$ and $\sum na_nz^n$ have the same radius, and $\sum na_nz^{n-1}$ converges
absolutely for the same $z$ as $\sum na_nz^n$. -/
theorem radius_derived {F : FPS C} :
    (∀ r, HasRadius F.coeff r → HasRadius F.derived.coeff r) ∧
      (HasInfiniteRadius F.coeff → HasInfiniteRadius F.derived.coeff) := by
  -- `|naₙ|^{1/n} = n^{1/n} |aₙ|^{1/n}`
  have hroot : (fun n => root n (cabs ((n : C) * F.coeff n))) =
      fun n => root n n * root n (cabs (F.coeff n)) := funext fun n => by
    rw [cabs_mul, cabs_natCast', root_mul (Nat.cast_nonneg n) (cabs_nonneg _)]
  have hsame := radius_of_limsup_eq (a := F.coeff) (b := fun n => (n : C) * F.coeff n)
    (fun A hA => by rw [hroot]; exact hA.mul_of_tendsto_one seqTendsto_root_self)
    (fun hunb B => by
      obtain ⟨n, hn⟩ := hunb B
      refine ⟨n, hn.trans_le ?_⟩
      rw [hroot]
      exact le_mul_of_one_le_left (root_nonneg n (cabs_nonneg _)) (one_le_root_self n))
  -- `z = 0` is always fine; for `z ≠ 0`, `∑ naₙzⁿ⁻¹` and `∑ naₙzⁿ` go together
  have hne : ∀ {r : ℝ} {z : C}, 0 ≤ r → r < cabs z → z ≠ 0 := fun hr hz h0 => by
    rw [h0, cabs_zero] at hz
    linarith only [hr, hz]
  have hconv : ∀ z, AbsConvAt (fun n => (n : C) * F.coeff n) z → AbsConvAt F.derived.coeff z :=
    fun z hz => by
      by_cases h0 : z = 0
      · rw [h0]; exact absConvAt_zero _
      · exact (absConvAt_derived_iff h0).mpr hz
  refine ⟨fun r hr => ?_, fun hinf z => hconv z (hsame.2 hinf z)⟩
  have hb := hsame.1 r hr
  exact ⟨hr.1, fun z hz => hconv z (hb.2.1 z hz), fun z hz h =>
    hb.2.2 z hz ((absConvAt_derived_iff (hne hr.1 hz)).mp h)⟩

/-- The derived series converges absolutely on every disc where $f$ does: by
Theorem 5.1 (i), with Theorem 2.5 (a series has a radius of convergence $R$, and then the
disc lies within it). -/
theorem FPS.AbsConvOn.derived {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) :
    F.derived.AbsConvOn r := by
  by_cases hinf : HasInfiniteRadius F.coeff
  · exact fun z _ => radius_derived.2 hinf z
  · obtain ⟨R, hR⟩ := exists_radius F.coeff hinf
    exact fun z hz => (radius_derived.1 R hR).2.1 z (hz.trans_le (hR.le_of_absConv hF))

/-! ## Theorem 5.1 (ii): the derivative (pp. 72–73)

Lang expands $(z + h)^n$ by the binomial theorem:
$(z + h)^n = z^n + nz^{n-1}h + h^2P_n(z, h)$, where
$$P_n(z, h) = \sum_{k=2}^n \binom nk h^{k-2}z^{n-k}$$
is a polynomial with positive integer coefficients. We define $P_n$ over any commutative
ring, to use it both in $\mathbb C$ and in $\mathbb R$. -/

/-- Lang's polynomial $P_n(z, h)$ (p. 73), the part of $(z + h)^n$ divisible by $h^2$,
divided by $h^2$. -/
def binomRest {R : Type*} [CommRing R] (n : ℕ) (z h : R) : R :=
  ∑ k ∈ Ico 2 (n + 1), (n.choose k : R) * h ^ (k - 2) * z ^ (n - k)

/-- $(z + h)^n = z^n + nz^{n-1}h + h^2P_n(z, h)$: the binomial theorem, with the terms
$k = 0, 1$ written out. -/
theorem add_pow_eq_binomRest {R : Type*} [CommRing R] (n : ℕ) (z h : R) :
    (z + h) ^ n = z ^ n + n * z ^ (n - 1) * h + h ^ 2 * binomRest n z h := by
  rcases n with _ | m
  · simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, binomRest, zero_add,
      Ico_eq_empty_of_le (by norm_num : 1 ≤ 2), sum_empty, mul_zero]
  · rw [add_comm z h, add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), binomRest, mul_sum]
    have hrest : ∑ k ∈ Ico (0 + 1 + 1) (m + 1 + 1), h ^ k * z ^ (m + 1 - k) *
        ((m + 1).choose k : R) = ∑ k ∈ Ico 2 (m + 1 + 1),
          h ^ 2 * (((m + 1).choose k : R) * h ^ (k - 2) * z ^ (m + 1 - k)) :=
      sum_congr rfl fun k hk => by
        have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
        rw [show h ^ k = h ^ 2 * h ^ (k - 2) by rw [← pow_add, Nat.add_sub_cancel' hk2]]
        ring
    rw [hrest, Nat.choose_zero_right, zero_add, Nat.choose_one_right, pow_zero, pow_one,
      Nat.sub_zero, Nat.add_sub_cancel]
    push_cast
    ring

/-- The estimate (p. 73): for $\lvert h\rvert \le \delta$,
$\lvert P_n(z, h)\rvert \le P_n(\lvert z\rvert, \delta)$, term by term. -/
theorem cabs_binomRest_le (n : ℕ) (z : C) {h : C} {δ : ℝ} (hh : cabs h ≤ δ) :
    cabs (binomRest n z h) ≤ binomRest n (cabs z) δ := by
  refine (triangle_sum _ _).trans (sum_le_sum fun k _ => ?_)
  rw [cabs_mul, cabs_mul, cabs_natCast', cabs_pow, cabs_pow]
  have := cabs_nonneg h
  gcongr
  exact pow_nonneg (cabs_nonneg z) _

/-- $P_n(t, \delta) \ge 0$ for $t, \delta \ge 0$. -/
theorem binomRest_nonneg (n : ℕ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    0 ≤ binomRest n t δ :=
  sum_nonneg fun k _ => by positivity

/-- $\delta^2P_n(t, \delta) \le (t + \delta)^n$ for $t, \delta \ge 0$, since
$(t + \delta)^n = t^n + nt^{n-1}\delta + \delta^2P_n(t, \delta)$. This is why
$\sum \lvert a_n\rvert P_n(\lvert z\rvert, \delta)$ converges in Lang's proof below
(when $\lvert z\rvert + \delta < r$), which he leaves implicit. -/
theorem sq_mul_binomRest_le (n : ℕ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    δ ^ 2 * binomRest n t δ ≤ (t + δ) ^ n := by
  rw [add_pow_eq_binomRest n t δ]
  have : 0 ≤ t ^ n + n * t ^ (n - 1) * δ := by positivity
  linarith only [this]

/-- **Theorem 5.1 (ii)** (pp. 72–73). If $f(z) = \sum a_nz^n$ converges absolutely on
$D(0, r)$, then $f$ is differentiable at every $z$ in the disc, and its derivative is
$\sum na_nz^{n-1}$.

Lang's proof. Let $\lvert z\rvert < r$ and $\delta > 0$ with $\lvert z\rvert + \delta < r$,
and let $\lvert h\rvert < \delta$. Subtracting series,
$$f(z + h) - f(z) - \sum na_nz^{n-1}h = h^2\sum a_nP_n(z, h),$$
and dividing by $h$,
$$\frac{f(z + h) - f(z)}h - \sum na_nz^{n-1} = h\sum a_nP_n(z, h).$$
By the estimate above,
$$\Bigl\lvert h\sum a_nP_n(z, h)\Bigr\rvert \le
\lvert h\rvert\sum \lvert a_n\rvert P_n(\lvert z\rvert, \delta),$$
and the last sum is fixed, independent of $h$; so the right side tends to $0$ with $h$. -/
theorem hasDeriv_eval {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) {z : C} (hz : cabs z < r) :
    HasDeriv F.eval z (F.derived.eval z) := by
  have hz0 := cabs_nonneg z
  set δ := (r - cabs z) / 2 with hδ_def
  have hδ : 0 < δ := by linarith only [hz, hδ_def]
  have hzδ : cabs z + δ < r := by linarith only [hz, hδ_def]
  -- `∑ |aₙ| Pₙ(|z|, δ)` converges, with sum `M`: compare with `δ⁻² ∑ |aₙ| (|z| + δ)ⁿ`
  have hP0 : ∀ n, 0 ≤ cabs (F.coeff n) * binomRest n (cabs z) δ := fun n =>
    mul_nonneg (cabs_nonneg _) (binomRest_nonneg n hz0 hδ.le)
  obtain ⟨M, hM⟩ : RConverges (fun n => cabs (F.coeff n) * binomRest n (cabs z) δ) := by
    have hzδ0 : 0 ≤ cabs z + δ := by linarith only [hz0, hδ]
    have hconv := (absConvAt_iff _ _).mp
      (hF ((cabs z + δ : ℝ) : C) (by rw [cabs_ofReal_of_nonneg hzδ0]; exact hzδ))
    rw [cabs_ofReal_of_nonneg hzδ0] at hconv
    obtain ⟨Y, hY⟩ := hconv
    refine rconverges_of_le hP0 (fun n => by have := cabs_nonneg (F.coeff n); positivity)
      ⟨_, hY.const_mul (l := (δ ^ 2)⁻¹) (by positivity)⟩ (N := 0) fun n _ => ?_
    have h1 := sq_mul_binomRest_le n hz0 hδ.le
    have h2 : binomRest n (cabs z) δ ≤ (δ ^ 2)⁻¹ * (cabs z + δ) ^ n := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact h1
    calc cabs (F.coeff n) * binomRest n (cabs z) δ
        ≤ cabs (F.coeff n) * ((δ ^ 2)⁻¹ * (cabs z + δ) ^ n) :=
          mul_le_mul_of_nonneg_left h2 (cabs_nonneg _)
      _ = (δ ^ 2)⁻¹ * (cabs (F.coeff n) * (cabs z + δ) ^ n) := by ring
  have hM0 : 0 ≤ M := hM.nonneg hP0
  -- the derived series at `z`, written as `∑ naₙzⁿ⁻¹`
  have hD : SumsTo (fun n => (n : C) * F.coeff n * z ^ (n - 1)) (F.derived.eval z) := by
    refine sumsTo_of_succ (by rw [Nat.cast_zero, zero_mul, zero_mul]) ?_
    have h := sumsTo_eval (hF.derived z hz)
    exact h
  intro ε hε
  refine ⟨min δ (ε / (M + 1)), lt_min hδ (by positivity), fun h hh0 hh => ?_⟩
  have hh0 : h ≠ 0 := hh0
  rw [sub_zero] at hh
  have hhδ : cabs h < δ := hh.trans_le (min_le_left _ _)
  have hhε : cabs h < ε / (M + 1) := hh.trans_le (min_le_right _ _)
  have hhpos : 0 < cabs h := lt_of_le_of_ne (cabs_nonneg h) fun e =>
    hh0 (eq_zero_of_cabs_eq_zero e.symm)
  have hzh : cabs (z + h) < r := (triangle z h).trans_lt (by linarith only [hhδ, hzδ])
  -- `f(z + h) - f(z) - h ∑ naₙzⁿ⁻¹ = h² ∑ aₙPₙ(z, h)`
  set X := F.eval (z + h) - F.eval z - h * F.derived.eval z with hX_def
  have hX := ((sumsTo_eval (hF _ hzh)).sub (sumsTo_eval (hF z hz))).sub (hD.const_mul h)
  have hterm : (fun n => F.coeff n * (z + h) ^ n - F.coeff n * z ^ n -
      h * ((n : C) * F.coeff n * z ^ (n - 1))) =
      fun n => h ^ 2 * (F.coeff n * binomRest n z h) := funext fun n => by
    rw [add_pow_eq_binomRest]
    ring
  rw [hterm] at hX
  -- `|X| ≤ |h|² M`
  have hXle : cabs X ≤ cabs h ^ 2 * M := by
    refine cabs_le_of_sumsTo hX fun N => ?_
    calc partialSum (fun n => cabs (h ^ 2 * (F.coeff n * binomRest n z h))) N
        ≤ partialSum (fun n => cabs h ^ 2 * (cabs (F.coeff n) * binomRest n (cabs z) δ)) N :=
          sum_le_sum fun n _ => by
            rw [cabs_mul, cabs_pow, cabs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (cabs_binomRest_le n z hhδ.le) (cabs_nonneg _)) (by positivity)
      _ = cabs h ^ 2 * partialSum (fun n => cabs (F.coeff n) * binomRest n (cabs z) δ) N :=
          (mul_sum _ _ _).symm
      _ ≤ cabs h ^ 2 * M := mul_le_mul_of_nonneg_left (hM.partialSum_le hP0 N) (by positivity)
  -- the Newton quotient minus the derived series is `X / h`
  have hq : newtonQuot F.eval z h - F.derived.eval z = X * inv h := by
    rw [newtonQuot, hX_def]
    linear_combination (F.derived.eval z) * LangComplex.mul_inv hh0
  change cabs (newtonQuot F.eval z h - F.derived.eval z) < ε
  rw [hq, cabs_mul, cabs_inv hh0]
  have hhM : cabs h * (M + 1) < ε := (lt_div_iff₀ (by linarith only [hM0])).mp hhε
  calc cabs X * (cabs h)⁻¹ ≤ cabs h ^ 2 * M * (cabs h)⁻¹ :=
        mul_le_mul_of_nonneg_right hXle (inv_nonneg.mpr (cabs_nonneg h))
    _ = cabs h * M := by field_simp
    _ < ε := by nlinarith only [hhM, hhpos]

/-- **Theorem 5.1 (ii)**, as Lang states it: a power series is holomorphic on its disc of
convergence. -/
theorem holomorphic_eval {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) :
    Holomorphic F.eval (disc 0 r) := fun z hz =>
  ⟨_, hasDeriv_eval hF (by have := mem_disc.mp hz; rwa [sub_zero] at this)⟩

/-- **A function admitting a power series expansion is holomorphic** (p. 72): it agrees
with the series near each point of the disc. -/
theorem AdmitsExpansion.holomorphic {f : C → C} {r : ℝ} (hf : AdmitsExpansion f r) :
    Holomorphic f (disc 0 r) := by
  obtain ⟨F, hF, hfF⟩ := hf
  intro z hz
  have hzr : cabs z < r := by have := mem_disc.mp hz; rwa [sub_zero] at this
  refine ⟨_, hasDeriv_congr (hasDeriv_eval hF hzr) (ρ := r - cabs z) (by linarith only [hzr])
    fun w hw => (hfF w ?_).symm⟩
  linarith only [cabs_le_cabs_sub_add w z, hw]

/-! **Remark** (p. 73). "Conversely, we shall see after Cauchy's theorem that a function
which is differentiable admits power series expansion — a very remarkable fact,
characteristic of complex differentiability." (Chapter V.) -/

/-! ## Higher derivatives and the Taylor coefficients (pp. 73–74)

"From the theorem, we see that the $k$-th derivative of $f$ is given by the series
$f^{(k)}(z) = k!\,a_k + h_k(z)$, where $h_k$ is a power series without constant term."
Our derivative is a relation, so "the $k$-th derivative" is a sequence of functions, each
the derivative of the one before; by uniqueness of the derivative (I §5) it is determined
on the disc. -/

/-- $g_0 = f, g_1, g_2, \ldots$ are **successive derivatives** of $f$ on $U$:
$g_{k+1}(z)$ is the derivative of $g_k$ at every $z \in U$. So $g_k$ is $f^{(k)}$. -/
def IterDerivs (f : C → C) (U : Set C) (g : ℕ → C → C) : Prop :=
  g 0 = f ∧ ∀ k, ∀ z ∈ U, HasDeriv (g k) z (g (k + 1) z)

/-- The $k$-th derived series converges where $f$ does (Theorem 5.1 (i), $k$ times). -/
theorem FPS.AbsConvOn.iterate_derived {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) (k : ℕ) :
    (FPS.derived^[k] F).AbsConvOn r := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.derived

/-- The coefficients of the $k$-th derived series:
$n!\,b_n = (n + k)!\,a_{n+k}$. For $k = 1$, $b_n = (n + 1)a_{n+1}$. -/
theorem factorial_mul_coeff_iterate_derived {R : Type*} [CommRing R] (k : ℕ) (F : FPS R)
    (n : ℕ) : (n ! : R) * (FPS.derived^[k] F).coeff n = ((n + k)! : R) * F.coeff (n + k) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ← add_assoc]
    change ((n + k)! : R) * (((n + k + 1 : ℕ) : R) * F.coeff (n + k + 1)) = _
    rw [Nat.factorial_succ (n + k)]
    push_cast
    ring

/-- **Higher derivatives** (p. 73), at a point $z_0$: if
$f(z) = \sum a_n(z - z_0)^n$, the successive derivatives of $f$ on the disc are given by
the iterated derived series. By Theorem 5.1 (ii), translated to $z_0$. -/
theorem iterDerivs_eval {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) (z₀ : C) :
    IterDerivs (fun z => F.eval (z - z₀)) (disc z₀ r)
      (fun k z => (FPS.derived^[k] F).eval (z - z₀)) := by
  refine ⟨rfl, fun k z hz => ?_⟩
  have h := hasDeriv_comp_sub (hasDeriv_eval (hF.iterate_derived k) (mem_disc.mp hz))
  rw [← Function.iterate_succ_apply' FPS.derived k F] at h
  exact h

/-- Successive derivatives on the disc are given by the iterated derived series, whatever
they are outside it: by induction, $g_k$ agrees with the $k$-th series on the disc, and
then $g_{k+1}(z)$ and the next series are both derivatives of $g_k$ at $z$. -/
theorem IterDerivs.eq_eval {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r)
    (hf : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) {g : ℕ → C → C}
    (hg : IterDerivs f (disc z₀ r) g) (k : ℕ) :
    ∀ z, cabs (z - z₀) < r → g k z = (FPS.derived^[k] F).eval (z - z₀) := by
  induction k with
  | zero => intro z hz; rw [hg.1]; exact hf z hz
  | succ k ih =>
    intro z hz
    have h1 := hg.2 k z (mem_disc.mpr hz)
    have h2 := (iterDerivs_eval hF z₀).2 k z (mem_disc.mpr hz)
    refine HasDeriv.unique h1 (hasDeriv_congr h2 (ρ := r - cabs (z - z₀))
      (by linarith only [hz]) fun w hw => (ih w ?_).symm)
    have := cabs_le_cabs_sub_add (w - z₀) (z - z₀)
    rw [sub_sub_sub_cancel_right] at this
    linarith only [this, hw]

/-- **The Taylor coefficients** (p. 74). If $f(z) = \sum a_n(z - z_0)^n$ near $z_0$,
then $f^{(n)}(z_0) = n!\,a_n$, that is,
$$a_n = \frac{f^{(n)}(z_0)}{n!}.$$
The $n$-th derived series has constant term $n!\,a_n$, and its value at $0$ is that
constant term. -/
theorem IterDerivs.apply_center {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hf : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀))
    {g : ℕ → C → C} (hg : IterDerivs f (disc z₀ r) g) (n : ℕ) :
    g n z₀ = (n ! : C) * F.coeff n := by
  rw [hg.eq_eval hF hf n z₀ (by rwa [sub_self, cabs_zero]), sub_self, eval_zero]
  have h := factorial_mul_coeff_iterate_derived n F 0
  rwa [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at h

/-- The same formula, written as Lang does: $a_n = f^{(n)}(z_0)/n!$. -/
theorem IterDerivs.coeff_eq {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hf : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀))
    {g : ℕ → C → C} (hg : IterDerivs f (disc z₀ r) g) (n : ℕ) :
    F.coeff n = (((n ! : ℝ)⁻¹ : ℝ) : C) * g n z₀ := by
  rw [hg.apply_center hr hF hf n, ← mul_assoc, ← algebraMap.coe_natCast (R := ℝ) (A := C),
    ← algebraMap.coe_mul, inv_mul_cancel₀ (by positivity), algebraMap.coe_one, one_mul]

/-! ## Primitives (p. 74)

"It is utterly trivial that the formally integrated series $\sum \frac{a_n}{n+1}z^{n+1}$
has radius of convergence at least $r$, because its coefficients are smaller in absolute
value than the coefficients of $f$." (Up to the factor $z$, which does not matter.) "Since
the derivative of this integrated series is exactly the series for $f$, it follows from
Theorem 6.1" (Lang means 5.1) "that the integrated series has the same radius of
convergence as $f$." -/

/-- The **formally integrated series** (p. 74) $\sum \frac{a_n}{n+1}z^{n+1}$: its
constant term is $0$, and its $(n+1)$-th coefficient is $a_n/(n + 1)$. -/
noncomputable def FPS.integrated (f : FPS C) : FPS C :=
  ⟨fun n => match n with
    | 0 => 0
    | n + 1 => ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : C) * f.coeff n⟩

omit [LangComplex C] in
/-- The derived series of the integrated series is the series itself:
$(n + 1)\cdot\frac{a_n}{n+1} = a_n$. -/
theorem FPS.derived_integrated (F : FPS C) : F.integrated.derived = F := by
  obtain ⟨a⟩ := F
  change (⟨fun n => ((n + 1 : ℕ) : C) * (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : C) * a n)⟩ : FPS C) = ⟨a⟩
  congr 1
  funext n
  rw [← mul_assoc, ← algebraMap.coe_natCast (R := ℝ) (A := C), ← algebraMap.coe_mul,
    mul_inv_cancel₀ (by positivity), algebraMap.coe_one, one_mul]

/-- The integrated series converges absolutely where $f$ does:
$\bigl\lvert \frac{a_n}{n+1}z^{n+1}\bigr\rvert \le \lvert z\rvert\,\lvert a_nz^n\rvert$. -/
theorem FPS.AbsConvOn.integrated {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) :
    F.integrated.AbsConvOn r := by
  intro z hz
  obtain ⟨Y, hY⟩ := hF z hz
  unfold AbsConvAt AbsConv
  rw [← rconverges_succ_iff]
  refine rconverges_of_le (fun _ => cabs_nonneg _)
    (fun n => mul_nonneg (cabs_nonneg z) (cabs_nonneg _))
    ⟨_, hY.const_mul (cabs_nonneg z)⟩ (N := 0) fun n _ => ?_
  have hm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have hm1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  change cabs (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : C) * F.coeff n * z ^ (n + 1)) ≤
    cabs z * cabs (F.coeff n * z ^ n)
  rw [cabs_mul, cabs_mul, cabs_ofReal_of_nonneg hm, cabs_mul, pow_succ, cabs_mul]
  have h0 : 0 ≤ cabs (F.coeff n) * cabs (z ^ n) * cabs z := by
    have := cabs_nonneg (F.coeff n); have := cabs_nonneg (z ^ n); have := cabs_nonneg z
    positivity
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * cabs (F.coeff n) * (cabs (z ^ n) * cabs z)
      = ((n + 1 : ℕ) : ℝ)⁻¹ * (cabs (F.coeff n) * cabs (z ^ n) * cabs z) := by ring
    _ ≤ 1 * (cabs (F.coeff n) * cabs (z ^ n) * cabs z) := mul_le_mul_of_nonneg_right hm1 h0
    _ = cabs z * (cabs (F.coeff n) * cabs (z ^ n)) := by ring

/-- **The integrated series has the same radius of convergence** (p. 74). If it had
radius infinity, or a radius $R$, then so would its derived series, which is $f$
(Theorem 5.1 (i)); and the radius is unique. -/
theorem radius_integrated {F : FPS C} {r : ℝ} (hr : HasRadius F.coeff r) :
    HasRadius F.integrated.coeff r := by
  by_cases hinf : HasInfiniteRadius F.integrated.coeff
  · have h := radius_derived.2 hinf
    rw [derived_integrated] at h
    exact absurd h hr.not_infinite
  · obtain ⟨R, hR⟩ := exists_radius _ hinf
    have h := radius_derived.1 R hR
    rw [derived_integrated] at h
    rw [hr.unique h]
    exact hR

/-- $g$ is a **primitive** for $f$ on $U$ (p. 74): $g$ is holomorphic on $U$ and $g' = f$. -/
def IsPrimitive (g f : C → C) (U : Set C) : Prop := ∀ z ∈ U, HasDeriv g z (f z)

/-- **A power series has a primitive on its disc** (p. 74): the integrated series, by
Theorem 5.1 (ii). -/
theorem isPrimitive_integrated {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) :
    IsPrimitive F.integrated.eval F.eval (disc 0 r) := fun z hz => by
  have h := hasDeriv_eval hF.integrated (by have := mem_disc.mp hz; rwa [sub_zero] at this)
  rwa [derived_integrated] at h

/-- **An analytic function has a local primitive at every point** (p. 74): near $z_0$,
$f(z) = \sum a_n(z - z_0)^n$, and $\sum \frac{a_n}{n+1}(z - z_0)^{n+1}$ is a primitive. -/
theorem AnalyticAt'.exists_primitive {f : C → C} {z₀ : C} (hf : AnalyticAt' f z₀) :
    ∃ g : C → C, ∃ r > 0, IsPrimitive g f (disc z₀ r) := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  refine ⟨fun z => F.integrated.eval (z - z₀), r, hr, fun z hz => ?_⟩
  have h := hasDeriv_comp_sub (hasDeriv_eval hF.integrated (mem_disc.mp hz))
  rwa [derived_integrated, ← hfF z (mem_disc.mp hz)] at h

/-! ## Example: $1/z$ and the logarithm (p. 74)

"The function $1/z$ is analytic on the open set $U$ consisting of the plane from which the
origin has been deleted." Lang expands, for $z_0 \ne 0$,
$$\frac1z = \frac1{z_0 + (z - z_0)} = \frac1{z_0}\cdot\frac1{1 + (z - z_0)/z_0} =
\frac1{z_0}\Bigl(1 - \frac1{z_0}(z - z_0) + \cdots\Bigr),$$
converging on some disc $\lvert z - z_0\rvert < r$. This geometric series is the formal
inverse of $z_0 + T$, so it is what the quotient rule of §4 produces from the expansions
of $1$ and $z$ at $z_0$; we use that rule. -/

/-- A constant is analytic everywhere: its expansion is $c$ itself. -/
theorem analyticAt_const (c z₀ : C) : AnalyticAt' (fun _ => c) z₀ :=
  ⟨c • 1, 1, one_pos, fun z _ => (absConvAt_smul (absConvAt_one z).1 c).1, fun z _ => by
    rw [(absConvAt_smul (absConvAt_one _).1 c).2, (absConvAt_one _).2, mul_one]⟩

/-- $z$ is analytic everywhere: at $z_0$, its expansion is $z_0 + (z - z_0)$. -/
theorem analyticAt_id (z₀ : C) : AnalyticAt' (fun z => z) z₀ := by
  refine ⟨z₀ • 1 + T ^ 1, 1, one_pos,
    fun z _ => (absConvAt_add (absConvAt_smul (absConvAt_one z).1 z₀).1
      (absConvAt_T_pow 1 z).1).1, fun z _ => ?_⟩
  rw [(absConvAt_add (absConvAt_smul (absConvAt_one _).1 z₀).1 (absConvAt_T_pow 1 _).1).2,
    (absConvAt_smul (absConvAt_one _).1 z₀).2, (absConvAt_one _).2,
    (absConvAt_T_pow 1 _).2, mul_one, pow_one, add_sub_cancel]

/-- **Example: $1/z$ is analytic** on the plane minus the origin (p. 74): the quotient of
$1$ by $z$, which is $\ne 0$ there (§4). -/
theorem analyticOn_inv : AnalyticOn' (inv : C → C) {z | z ≠ 0} := fun z₀ hz₀ => by
  have h := (analyticAt_const 1 z₀).div (analyticAt_id z₀) hz₀
  have he : (fun z => (1 : C) * inv z) = inv := funext fun z => one_mul _
  rwa [he] at h

/-- **Example: a local logarithm** (p. 74). "Hence $1/z$ has a primitive on such a disc,
and this primitive may be called $\log z$." -/
theorem exists_log {z₀ : C} (hz₀ : z₀ ≠ 0) :
    ∃ g : C → C, ∃ r > 0, IsPrimitive g inv (disc z₀ r) :=
  (analyticOn_inv z₀ hz₀).exists_primitive

/-! ## Exercises (p. 75)

Lang's exercises ask for the radius of convergence of some series (the even part of
$e^z$, the Bessel functions $J$ and $J_k$, $\arctan$, $\log(1 + (z - 1))$) and for
differential equations they satisfy. They are not formalized here.

## Mathlib's view

Mathlib proves that an analytic function is differentiable
(`AnalyticAt.differentiableAt`), that its derivative is again analytic
(`AnalyticAt.deriv`), and the Taylor expansion on a disc where $f$ is complex
differentiable, with coefficients `iteratedDeriv n f c / n!`
(`Complex.taylorSeries_eq_on_ball'`). The last one is the converse in Lang's remark: it
rests on Cauchy's integral formula. -/

example {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : DifferentiableAt ℂ f z :=
  h.differentiableAt

example {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (deriv f) z :=
  h.deriv

example {c z : ℂ} {r : ℝ} (hz : z ∈ Metric.ball c r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    ∑' n : ℕ, ((n ! : ℂ))⁻¹ * iteratedDeriv n f c * (z - c) ^ n = f z :=
  Complex.taylorSeries_eq_on_ball' hz hf

end Nancago.Lang.ComplexAnalysis.Ch02

end
