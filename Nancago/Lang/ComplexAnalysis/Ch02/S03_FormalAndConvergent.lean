module

public import Nancago.Lang.ComplexAnalysis.Ch02.S02_ConvergentPowerSeries

/-!
# Chapter II, §3. Relations Between Formal and Convergent Series

*Lang, Complex Analysis, pp. 60–67.*

§1 computed with power series as formal objects; §2 asked where they converge. This
section connects the two. Sums, products, inverses and compositions of convergent series
converge, and their values are the sums, products, quotients and compositions of the values
(Theorems 3.1, 3.3, 3.4). A convergent series is determined by its values near $0$
(Theorem 3.2). So identities between formal series give identities between functions, and
conversely: Lang uses this to show that $e^z$ of Chapter I is the exponential series, that
$e^{z + w} = e^ze^w$, and that $\sin^2 z + \cos^2 z = 1$ for all complex $z$.

**What this section needs.** The completeness of $\mathbb R$ as in §2, and, to compare the
series with Chapter I's $e^z$, $\cos$ and $\sin$, the fact from calculus that the Taylor
series of $e^x$, $\cos x$ and $\sin x$ converge to them (added to
[the prerequisites](../Prerequisites.html)).

| Lang | here |
|---|---|
| $f(z)$, for a formal series $f$ | `f.eval z` |
| $f$ converges absolutely on $D(0, r)$ | `f.AbsConvOn r` |
| $\sum_{k \le n} x_ky_{n-k}$, the Cauchy product | `conv x y n` |
| $f \prec \varphi$, $f$ is dominated by $\varphi$ | `Dom f φ` |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex

/-! ## Appendix: real series and Cauchy products

Facts about series that Lang uses without comment. The main one is the computation in the
proof of Theorem 3.1: the partial sums of the Cauchy product
$c_n = \sum_{k \le n} x_ky_{n-k}$ lie between those of the product of two series, so for
terms $\ge 0$, $\sum c_n = (\sum x_n)(\sum y_n)$. -/

/-- The **Cauchy product** $c_n = \sum_{k=0}^n x_ky_{n-k}$: the coefficients of the product
of two power series (§1). -/
def conv {R : Type*} [CommRing R] (x y : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), x k * y (n - k)

/-- Summing $c_0, \dots, c_{N-1}$ means summing $x_ky_j$ over the triangle $k + j < N$. -/
theorem partialSum_conv {R : Type*} [CommRing R] (x y : ℕ → R) (N : ℕ) :
    partialSum (conv x y) N = ∑ k ∈ range N, ∑ j ∈ range (N - k), x k * y j :=
  sum_range_diag_flip N (fun k j => x k * y j)

/-- The square minus the triangle: $s_Nt_N - \sum_{n<N} c_n$ is the sum of $x_ky_j$ over
$k, j < N$ with $k + j \ge N$. -/
theorem mul_sub_partialSum_conv {R : Type*} [CommRing R] (x y : ℕ → R) (N : ℕ) :
    partialSum x N * partialSum y N - partialSum (conv x y) N =
      ∑ k ∈ range N, ∑ j ∈ Ico (N - k) N, x k * y j := by
  rw [partialSum_conv, partialSum, partialSum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_range_add_sum_Ico _ (Nat.sub_le N k), add_sub_cancel_left]

/-- For terms $\ge 0$, the triangle is at most the square. -/
theorem partialSum_conv_le {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) (N : ℕ) :
    partialSum (conv x y) N ≤ partialSum x N * partialSum y N := by
  have := mul_sub_partialSum_conv x y N
  have hnn : 0 ≤ ∑ k ∈ range N, ∑ j ∈ Ico (N - k) N, x k * y j :=
    sum_nonneg fun k _ => sum_nonneg fun j _ => mul_nonneg (hx k) (hy j)
  linarith only [this, hnn]

/-- For terms $\ge 0$, the square of side $N$ is at most the triangle of side $2N$. -/
theorem mul_partialSum_le_conv {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (N : ℕ) : partialSum x N * partialSum y N ≤ partialSum (conv x y) (2 * N) := by
  rw [partialSum_conv, partialSum, partialSum, sum_mul_sum]
  calc ∑ k ∈ range N, ∑ j ∈ range N, x k * y j
      ≤ ∑ k ∈ range N, ∑ j ∈ range (2 * N - k), x k * y j :=
        sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg
          (range_subset_range.mpr (by have := mem_range.mp hk; omega))
          fun j _ _ => mul_nonneg (hx k) (hy j)
    _ ≤ ∑ k ∈ range (2 * N), ∑ j ∈ range (2 * N - k), x k * y j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun k _ _ => sum_nonneg fun j _ => mul_nonneg (hx k) (hy j)

/-- A real series converging to $X$ with terms $\ge 0$ has $X \ge 0$. -/
theorem RSumsTo.nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {X : ℝ} (h : RSumsTo c X) : 0 ≤ X := by
  have := h.partialSum_le hc 0
  rwa [partialSum, range_zero, sum_empty] at this

/-- **The Cauchy product of series of reals $\ge 0$** (from the proof of Theorem 3.1):
if $\sum x_n = X$ and $\sum y_n = Y$, then $\sum c_n = XY$. Its partial sums increase and
are at most $s_Nt_N \le XY$, so they converge, to some $L \le XY$; and
$s_Nt_N \le \sum_{n < 2N} c_n \le L$, where $s_Nt_N$ comes as close to $XY$ as we like. -/
theorem rsumsTo_conv {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) {X Y : ℝ}
    (hX : RSumsTo x X) (hY : RSumsTo y Y) : RSumsTo (conv x y) (X * Y) := by
  have hc : ∀ n, 0 ≤ conv x y n := fun n => sum_nonneg fun k _ => mul_nonneg (hx k) (hy _)
  have hX0 := hX.nonneg hx
  have hY0 := hY.nonneg hy
  have hle : ∀ N, partialSum (conv x y) N ≤ X * Y := fun N =>
    (partialSum_conv_le hx hy N).trans (mul_le_mul (hX.partialSum_le hx N)
      (hY.partialSum_le hy N) (partialSum_nonneg hy N) hX0)
  obtain ⟨L, hL, hTL⟩ := seqTendsto_of_monotone (fun _ _ h => partialSum_mono hc h) hle
  suffices hLXY : L = X * Y by rw [← hLXY]; exact hL
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hL (L - X * Y) (by linarith only [hlt])
    linarith only [(abs_lt.mp (hN N le_rfl)).1, hle N]
  · by_contra hlt
    push Not at hlt
    set δ := (X * Y - L) / (X + Y + 1) with hδ_def
    have hδ : 0 < δ := div_pos (by linarith only [hlt]) (by linarith only [hX0, hY0])
    have hδXY : δ * (X + Y) < X * Y - L := by
      rw [hδ_def, div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hX0, hY0])]
      nlinarith only [hlt, hX0, hY0]
    obtain ⟨N₁, hN₁⟩ := hX δ hδ
    obtain ⟨N₂, hN₂⟩ := hY δ hδ
    set N := max N₁ N₂
    have h1 := abs_lt.mp (hN₁ N (le_max_left _ _))
    have h2 := abs_lt.mp (hN₂ N (le_max_right _ _))
    have hsy := partialSum_nonneg hy N
    have hsyY := hY.partialSum_le hy N
    have hsq := (mul_partialSum_le_conv hx hy N).trans (hTL (2 * N))
    nlinarith only [hsq, h1, h2, hsy, hsyY, hX0, hδ, hδXY]

/-- Real series add: $\sum (c_n + d_n) = \sum c_n + \sum d_n$. -/
theorem RSumsTo.add {c d : ℕ → ℝ} {a b : ℝ} (hc : RSumsTo c a) (hd : RSumsTo d b) :
    RSumsTo (fun n => c n + d n) (a + b) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hd (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : |∑ k ∈ range n, c k - a| < ε / 2 := hN₁ n (le_of_max_le_left hn)
  have h2 : |∑ k ∈ range n, d k - b| < ε / 2 := hN₂ n (le_of_max_le_right hn)
  rw [abs_lt] at h1 h2
  change |∑ k ∈ range n, (c k + d k) - (a + b)| < ε
  rw [sum_add_distrib, abs_lt]
  exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

/-- A real series times a constant $\lambda \ge 0$: $\sum \lambda c_n = \lambda\sum c_n$. -/
theorem RSumsTo.const_mul {c : ℕ → ℝ} {a : ℝ} (hc : RSumsTo c a) {l : ℝ} (hl : 0 ≤ l) :
    RSumsTo (fun n => l * c n) (l * a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (l + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  change |∑ k ∈ range n, l * c k - l * a| < ε
  rw [← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hl]
  have h : |∑ k ∈ range n, c k - a| < ε / (l + 1) := hN n hn
  rw [lt_div_iff₀ (by linarith only [hl])] at h
  nlinarith only [h, hl, abs_nonneg (∑ k ∈ range n, c k - a)]

/-- Dropping the first $m$ terms of a convergent real series leaves a convergent series:
$\sum_{k < N} c_{k+m} = s_{N+m} - s_m$. -/
theorem RConverges.shift {c : ℕ → ℝ} (h : RConverges c) (m : ℕ) :
    RConverges (fun n => c (n + m)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a - partialSum c m, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : ∑ k ∈ range n, c (k + m) = partialSum c (m + n) - partialSum c m := by
    rw [partialSum, partialSum, sum_range_add, add_sub_cancel_left]
    exact sum_congr rfl fun k _ => by rw [add_comm]
  change |∑ k ∈ range n, c (k + m) - (a - partialSum c m)| < ε
  have h' := hN (m + n) (by omega)
  rw [heq]
  calc |partialSum c (m + n) - partialSum c m - (a - partialSum c m)|
      = |partialSum c (m + n) - a| := by ring_nf
    _ < ε := h'

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- A constant sequence tends to its value. -/
theorem seqLim_const (c : C) : SeqLim (fun _ => c) c := fun ε hε =>
  ⟨0, fun n _ => by rw [sub_self, cabs_zero]; exact hε⟩

/-- Series subtract: $\sum (\alpha_n - \beta_n) = \sum \alpha_n - \sum \beta_n$. -/
theorem SumsTo.sub {α β : ℕ → C} {A B : C} (hA : SumsTo α A) (hB : SumsTo β B) :
    SumsTo (fun n => α n - β n) (A - B) := by
  have h := hA.add (β := fun n => -1 * β n) (B := -1 * B) (by
    unfold SumsTo
    have hs : partialSum (fun n => -1 * β n) = fun n => -1 * partialSum β n :=
      funext fun n => (mul_sum _ _ _).symm
    rw [hs]
    exact seqLim_mul (seqLim_const (-1)) hB)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- A series times a constant: $\sum a\alpha_n = a\sum\alpha_n$. -/
theorem SumsTo.const_mul {α : ℕ → C} {A : C} (hA : SumsTo α A) (a : C) :
    SumsTo (fun n => a * α n) (a * A) := by
  unfold SumsTo
  have hs : partialSum (fun n => a * α n) = fun n => a * partialSum α n :=
    funext fun n => (mul_sum _ _ _).symm
  rw [hs]
  exact seqLim_mul (seqLim_const a) hA

/-- **The Cauchy product of absolutely convergent series** (the proof of Theorem 3.1). If
$\sum\alpha_n = A$ and $\sum\beta_n = B$ converge absolutely, then so does the Cauchy
product $\gamma_n = \sum_{k \le n}\alpha_k\beta_{n-k}$, and $\sum\gamma_n = AB$.

Absolute convergence:
$\lvert\gamma_n\rvert \le \sum_{k\le n}\lvert\alpha_k\rvert\, \lvert\beta_{n-k}\rvert$, whose sum
converges by the real case. The value (Lang:
"$\lvert(fg)_N(z) - f_N(z)g_N(z)\rvert \le \sum_{n > N}\sum_k \cdots$"): the difference
between $s_Nt_N$ and $\sum_{n<N}\gamma_n$ is a sum over pairs $k, j < N$ with
$k + j \ge N$, so it is at most a tail $\sum_{N \le n < 2N}$ of the convergent series of
absolute values, which is small. -/
theorem sumsTo_conv {α β : ℕ → C} {A B : C} (hαA : SumsTo α A) (hβB : SumsTo β B)
    (hα : AbsConv α) (hβ : AbsConv β) :
    AbsConv (conv α β) ∧ SumsTo (conv α β) (A * B) := by
  obtain ⟨X, hX⟩ := hα
  obtain ⟨Y, hY⟩ := hβ
  have hx : ∀ n, 0 ≤ cabs (α n) := fun n => cabs_nonneg _
  have hy : ∀ n, 0 ≤ cabs (β n) := fun n => cabs_nonneg _
  have hconv := rsumsTo_conv hx hy hX hY
  have hc : ∀ n, 0 ≤ conv (fun n => cabs (α n)) (fun n => cabs (β n)) n := fun n =>
    sum_nonneg fun k _ => mul_nonneg (hx k) (hy _)
  refine ⟨absConv_of_le hc ⟨_, hconv⟩ (N := 0) fun n _ => ?_, fun ε hε => ?_⟩
  · refine (triangle_sum _ _).trans (sum_le_sum fun k _ => ?_)
    rw [cabs_mul]
  -- the square minus the triangle is at most a tail of the series of absolute values
  have hdiff : ∀ N, cabs (partialSum α N * partialSum β N - partialSum (conv α β) N) ≤
      ∑ k ∈ Ico N (2 * N), conv (fun n => cabs (α n)) (fun n => cabs (β n)) k := by
    intro N
    rw [mul_sub_partialSum_conv]
    have habs := mul_sub_partialSum_conv (fun n => cabs (α n)) (fun n => cabs (β n)) N
    have hsq := mul_partialSum_le_conv hx hy N
    have hsplit : partialSum (conv (fun n => cabs (α n)) (fun n => cabs (β n))) N +
        ∑ k ∈ Ico N (2 * N), conv (fun n => cabs (α n)) (fun n => cabs (β n)) k =
        partialSum (conv (fun n => cabs (α n)) (fun n => cabs (β n))) (2 * N) :=
      sum_range_add_sum_Ico _ (show N ≤ 2 * N by omega)
    calc cabs (∑ k ∈ range N, ∑ j ∈ Ico (N - k) N, α k * β j)
        ≤ ∑ k ∈ range N, ∑ j ∈ Ico (N - k) N, cabs (α k) * cabs (β j) :=
          (triangle_sum _ _).trans (sum_le_sum fun k _ =>
            (triangle_sum _ _).trans_eq (sum_congr rfl fun j _ => cabs_mul _ _))
      _ ≤ ∑ k ∈ Ico N (2 * N), conv (fun n => cabs (α n)) (fun n => cabs (β n)) k := by
          rw [← habs]
          linarith only [hsq, hsplit]
  obtain ⟨N₁, hN₁⟩ := RConverges.tail_lt ⟨_, hconv⟩ (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := seqLim_mul hαA hβB (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := (hdiff N).trans_lt (hN₁ N (le_of_max_le_left hN) (2 * N) (by omega))
  have h2 := hN₂ N (le_of_max_le_right hN)
  have hsplit : partialSum (conv α β) N - A * B =
      (partialSum α N * partialSum β N - A * B) * 1 -
        (partialSum α N * partialSum β N - partialSum (conv α β) N) := by ring
  calc cabs (partialSum (conv α β) N - A * B)
      ≤ cabs ((partialSum α N * partialSum β N - A * B) * 1) +
          cabs (-(partialSum α N * partialSum β N - partialSum (conv α β) N)) := by
        rw [hsplit, sub_eq_add_neg]; exact triangle _ _
    _ < ε := by
        rw [cabs_mul, cabs_one, mul_one, cabs_neg]
        linarith only [h1, h2]

/-! ## Sums and products (pp. 60–62)

"If $f$ converges absolutely for some complex number $z$, then we have the value $f(z)$." -/

namespace FPS

/-- The **value** $f(z) = \sum a_nz^n$ of a formal power series at $z$ (the sum of §2; a
junk value $0$ where the series diverges). -/
noncomputable def eval (f : FPS C) (z : C) : C := psFun f.coeff z

/-- $f$ **converges absolutely on the disc** $D(0, r)$. -/
def AbsConvOn (f : FPS C) (r : ℝ) : Prop := ∀ z, cabs z < r → AbsConvAt f.coeff z

/-- Where $f$ converges absolutely, $\sum a_nz^n = f(z)$. -/
theorem sumsTo_eval {f : FPS C} {z : C} (h : AbsConvAt f.coeff z) :
    SumsTo (fun n => f.coeff n * z ^ n) (f.eval z) := by
  obtain ⟨w, hw⟩ := AbsConv.converges h
  rw [eval, psFun, hw.seriesSum_eq]
  exact hw

/-- If $\sum a_nz^n = w$, then $f(z) = w$. -/
theorem eval_eq {f : FPS C} {z w : C} (h : SumsTo (fun n => f.coeff n * z ^ n) w) :
    f.eval z = w :=
  h.seriesSum_eq

/-- The terms of $fg$ at $z$ are the Cauchy product of the terms of $f$ and $g$:
$\sum_k a_kb_{n-k}z^n = \sum_k (a_kz^k)(b_{n-k}z^{n-k})$. -/
theorem coeff_mul_term {R : Type*} [CommRing R] (f g : FPS R) (z : R) (n : ℕ) :
    (f * g).coeff n * z ^ n =
      conv (fun n => f.coeff n * z ^ n) (fun n => g.coeff n * z ^ n) n := by
  rw [coeff_mul, sum_mul, conv]
  refine sum_congr rfl fun k hk => ?_
  have hz : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [hz]
  ring

/-- Products, at one point $z$: if $f$ and $g$ converge absolutely at $z$, so does $fg$,
and $(fg)(z) = f(z)g(z)$. -/
theorem absConvAt_mul {f g : FPS C} {z : C} (hf : AbsConvAt f.coeff z)
    (hg : AbsConvAt g.coeff z) :
    AbsConvAt (f * g).coeff z ∧ (f * g).eval z = f.eval z * g.eval z := by
  obtain ⟨h1, h2⟩ := sumsTo_conv (sumsTo_eval hf) (sumsTo_eval hg) hf hg
  have he : (fun n => (f * g).coeff n * z ^ n) =
      conv (fun n => f.coeff n * z ^ n) (fun n => g.coeff n * z ^ n) :=
    funext (coeff_mul_term f g z)
  refine ⟨?_, eval_eq ?_⟩
  · unfold AbsConvAt
    rw [he]
    exact h1
  · rw [he]
    exact h2

/-- Sums, at one point $z$. -/
theorem absConvAt_add {f g : FPS C} {z : C} (hf : AbsConvAt f.coeff z)
    (hg : AbsConvAt g.coeff z) :
    AbsConvAt (f + g).coeff z ∧ (f + g).eval z = f.eval z + g.eval z := by
  have he : (fun n => (f + g).coeff n * z ^ n) =
      fun n => f.coeff n * z ^ n + g.coeff n * z ^ n :=
    funext fun n => by rw [coeff_add, add_mul]
  obtain ⟨X, hX⟩ := id hf
  obtain ⟨Y, hY⟩ := id hg
  refine ⟨?_, eval_eq ?_⟩
  · unfold AbsConvAt
    rw [he]
    exact absConv_of_le (fun n => add_nonneg (cabs_nonneg _) (cabs_nonneg _))
      ⟨_, hX.add hY⟩ (N := 0) fun n _ => triangle _ _
  · rw [he]
    exact (sumsTo_eval hf).add (sumsTo_eval hg)

/-- Differences, at one point $z$. -/
theorem absConvAt_sub {f g : FPS C} {z : C} (hf : AbsConvAt f.coeff z)
    (hg : AbsConvAt g.coeff z) :
    AbsConvAt (f - g).coeff z ∧ (f - g).eval z = f.eval z - g.eval z := by
  have he : (fun n => (f - g).coeff n * z ^ n) =
      fun n => f.coeff n * z ^ n - g.coeff n * z ^ n :=
    funext fun n => by rw [coeff_sub, sub_mul]
  obtain ⟨X, hX⟩ := id hf
  obtain ⟨Y, hY⟩ := id hg
  refine ⟨?_, eval_eq ?_⟩
  · unfold AbsConvAt
    rw [he]
    refine absConv_of_le (fun n => add_nonneg (cabs_nonneg _) (cabs_nonneg _))
      ⟨_, hX.add hY⟩ (N := 0) fun n _ => ?_
    rw [sub_eq_add_neg]
    exact (triangle _ _).trans_eq (by rw [cabs_neg])
  · rw [he]
    exact (sumsTo_eval hf).sub (sumsTo_eval hg)

/-- Multiples, at one point $z$. -/
theorem absConvAt_smul {f : FPS C} {z : C} (hf : AbsConvAt f.coeff z) (a : C) :
    AbsConvAt (a • f).coeff z ∧ (a • f).eval z = a * f.eval z := by
  have he : (fun n => (a • f).coeff n * z ^ n) = fun n => a * (f.coeff n * z ^ n) :=
    funext fun n => by rw [coeff_smul, mul_assoc]
  obtain ⟨X, hX⟩ := id hf
  refine ⟨?_, eval_eq ?_⟩
  · unfold AbsConvAt
    rw [he]
    exact absConv_of_le (fun n => mul_nonneg (cabs_nonneg a) (cabs_nonneg _))
      ⟨_, hX.const_mul (cabs_nonneg a)⟩ (N := 0) fun n _ => (cabs_mul _ _).le
  · rw [he]
    exact (sumsTo_eval hf).const_mul a

/-- **Theorem 3.1**, sums (p. 60): if $f$ and $g$ converge absolutely on the disc
$D(0, r)$, so does $f + g$, and $(f + g)(z) = f(z) + g(z)$ there. The terms add, and
$\lvert a_nz^n + b_nz^n\rvert \le \lvert a_nz^n\rvert + \lvert b_nz^n\rvert$. -/
theorem AbsConvOn.add {f g : FPS C} {r : ℝ} (hf : f.AbsConvOn r) (hg : g.AbsConvOn r) :
    (f + g).AbsConvOn r ∧ ∀ z, cabs z < r → (f + g).eval z = f.eval z + g.eval z :=
  ⟨fun z hz => (absConvAt_add (hf z hz) (hg z hz)).1,
    fun z hz => (absConvAt_add (hf z hz) (hg z hz)).2⟩

/-- **Theorem 3.1**, multiples: $af$ converges absolutely on $D(0, r)$, and
$(af)(z) = af(z)$. -/
theorem AbsConvOn.smul {f : FPS C} {r : ℝ} (hf : f.AbsConvOn r) (a : C) :
    (a • f).AbsConvOn r ∧ ∀ z, cabs z < r → (a • f).eval z = a * f.eval z :=
  ⟨fun z hz => (absConvAt_smul (hf z hz) a).1, fun z hz => (absConvAt_smul (hf z hz) a).2⟩

/-- **Theorem 3.1**, products: $fg$ converges absolutely on $D(0, r)$, and
$(fg)(z) = f(z)g(z)$. "We give the proof for the product, which is the hardest."

At each $z$ in the disc, the terms $c_nz^n$ of $fg$ are the Cauchy product of the terms
$a_nz^n$ and $b_nz^n$, and the Cauchy product of absolutely convergent series converges
absolutely to the product of the sums (see `sumsTo_conv` for Lang's estimate of
$\lvert(fg)_N(z) - f_N(z)g_N(z)\rvert$ by a tail of
$\sum_n\sum_k \lvert a_k\rvert\,\lvert b_{n-k}\rvert\,\lvert z\rvert^n$). For the
absolute convergence, Lang bounds $\lvert c_n\rvert \le (n+1)C^2/s^n$ and takes a lim sup;
we instead bound the partial sums of that double series by the product of the sums. -/
theorem AbsConvOn.mul {f g : FPS C} {r : ℝ} (hf : f.AbsConvOn r) (hg : g.AbsConvOn r) :
    (f * g).AbsConvOn r ∧ ∀ z, cabs z < r → (f * g).eval z = f.eval z * g.eval z :=
  ⟨fun z hz => (absConvAt_mul (hf z hz) (hg z hz)).1,
    fun z hz => (absConvAt_mul (hf z hz) (hg z hz)).2⟩

/-! ## The uniqueness theorem (pp. 62–64)

"If two formal power series $f, g$ give rise to the same function on some neighborhood of
$0$, are they equal as formal power series? ... The answer is yes." -/

/-- $f(0) = a_0$: at $z = 0$ every term but the first is $0$. -/
theorem eval_zero (f : FPS C) : f.eval 0 = f.coeff 0 := by
  refine eval_eq fun ε hε => ⟨1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change cabs (∑ j ∈ range (k + 1), f.coeff j * 0 ^ j - f.coeff 0) < ε
  rw [sum_range_succ', pow_zero, mul_one]
  have h0 : ∑ j ∈ range k, f.coeff (j + 1) * (0 : C) ^ (j + 1) = 0 :=
    sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
  rw [h0, zero_add, sub_self, cabs_zero]
  exact hε

/-- $T^m$ converges absolutely everywhere, with value $z^m$: its only nonzero term is
$z^m$. -/
theorem absConvAt_T_pow (m : ℕ) (z : C) :
    AbsConvAt ((T : FPS C) ^ m).coeff z ∧ ((T : FPS C) ^ m).eval z = z ^ m := by
  have hterm : ∀ n, ((T : FPS C) ^ m).coeff n * z ^ n = if n = m then z ^ m else 0 :=
    fun n => by
      rw [T_pow, coeff_single]
      split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul]
  refine ⟨absConv_of_le (c := fun n => 0 * 0 ^ n) (fun n => by positivity)
    (rconverges_geom le_rfl one_pos le_rfl) (N := m + 1) fun n hn => ?_,
    eval_eq fun ε hε => ⟨m + 1, fun n hn => ?_⟩⟩
  · rw [hterm]
    simp only [show n ≠ m by omega, ↓reduceIte]
    rw [cabs_zero, zero_mul]
  · change cabs (∑ k ∈ range n, ((T : FPS C) ^ m).coeff k * z ^ k - z ^ m) < ε
    simp only [hterm]
    rw [sum_ite_eq']
    simp only [mem_range.mpr (show m < n by omega), ↓reduceIte]
    rw [sub_self, cabs_zero]
    exact hε

/-- A power series converging absolutely at the real number $s > 0$ is continuous on the
closed disc $\lvert z\rvert \le s$ (Theorems 2.4 and 2.3, as in §2). -/
theorem continuousOn_eval {f : FPS C} {s : ℝ} (hs : 0 < s) (hf : AbsConvAt f.coeff (s : C)) :
    ContinuousOn' f.eval (closedDisc 0 s) := by
  have hconv := (absConvAt_iff _ _).mp hf
  rw [cabs_ofReal_of_nonneg hs.le] at hconv
  obtain ⟨⟨F, hF⟩, -⟩ := powerSeries_unifConv hs hconv
  have hcont := hF.continuousOn (continuousOn_partialSumFn f.coeff _)
  have hfeq : ∀ z ∈ closedDisc 0 s, f.eval z = F z := fun z hz =>
    eval_eq (hF.seqLim hz)
  intro α hα
  have := hcont α hα
  unfold ContinuousAt' at this ⊢
  rw [← hfeq α hα] at this
  exact this.congr one_pos fun z hz _ => (hfeq z hz).symm

/-- A convergent power series converges absolutely at some real $s > 0$. -/
theorem exists_absConvAt_of_isConvergentPS {a : ℕ → C} (h : IsConvergentPS a) :
    ∃ s > 0, AbsConvAt a ((s : ℝ) : C) := by
  rcases h with h | ⟨r, hr, hrad⟩
  · exact ⟨1, one_pos, h _⟩
  · refine ⟨r / 2, by positivity, hrad.2.1 _ ?_⟩
    rw [cabs_ofReal_of_nonneg (by positivity)]
    linarith only [hr]

/-- **A nonzero convergent series has no zeros near $0$**, except perhaps at $0$ itself
(the heart of Theorem 3.2). Following Lang, write
$f = a_mT^m(1 + b_1T + b_2T^2 + \cdots) = T^mu$ with $u(0) = a_m \ne 0$ (§1). The series
$u$ converges where $f$ does, and is continuous at $0$, so $u(z) \ne 0$ for
$\lvert z\rvert$ small; and $f(z) = z^mu(z)$ by Theorem 3.1. -/
theorem eventually_eval_ne_zero {f : FPS C} (hf0 : f ≠ 0) {s : ℝ} (hs : 0 < s)
    (hf : AbsConvAt f.coeff (s : C)) :
    ∃ s' > 0, s' ≤ s ∧ ∀ z, z ≠ 0 → cabs z ≤ s' → f.eval z ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_hasOrder hf0
  obtain ⟨u, hu0, hfu⟩ := eq_T_pow_mul hm
  have hcoeff : ∀ n, u.coeff n = f.coeff (n + m) := fun n => by
    rw [hfu, T_pow, coeff_single_mul]
    simp only [show m ≤ n + m by omega, ↓reduceIte]
    rw [one_mul, Nat.add_sub_cancel]
  -- `u` converges absolutely at `s`: its terms are those of `f`, shifted and divided by `sᵐ`
  have hfs := (absConvAt_iff _ _).mp hf
  rw [cabs_ofReal_of_nonneg hs.le] at hfs
  have hus : AbsConvAt u.coeff (s : C) := by
    rw [absConvAt_iff, cabs_ofReal_of_nonneg hs.le]
    have h := (hfs.shift m)
    obtain ⟨a, ha⟩ := h
    have hsm : 0 ≤ (s ^ m)⁻¹ := by positivity
    have heq : (fun n => cabs (u.coeff n) * s ^ n) =
        fun n => (s ^ m)⁻¹ * (cabs (f.coeff (n + m)) * s ^ (n + m)) := funext fun n => by
      rw [hcoeff, pow_add]
      field_simp
    rw [heq]
    exact ⟨_, ha.const_mul hsm⟩
  have hcont := continuousOn_eval hs hus
  have h0mem : (0 : C) ∈ closedDisc 0 s := by
    change cabs (0 - 0) ≤ s
    rw [sub_self, cabs_zero]
    exact hs.le
  have hu0' : 0 < cabs (u.coeff 0) := by
    rcases (cabs_nonneg (u.coeff 0)).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_cabs_eq_zero h.symm) hu0
  obtain ⟨δ, hδ, hδu⟩ := hcont 0 h0mem _ hu0'
  refine ⟨min s (δ / 2), lt_min hs (half_pos hδ), min_le_left _ _, fun z hz hzs => ?_⟩
  have hzD : z ∈ closedDisc 0 s := by
    change cabs (z - 0) ≤ s
    rw [sub_zero]
    exact hzs.trans (min_le_left _ _)
  have hzδ : cabs (z - 0) < δ := by
    rw [sub_zero]
    linarith only [hzs.trans (min_le_right _ _), hδ]
  have huz : u.eval z ≠ 0 := by
    intro h
    have := hδu z hzD hzδ
    rw [h, eval_zero, zero_sub, cabs_neg] at this
    exact lt_irrefl _ this
  have huzc : AbsConvAt u.coeff z := hus.mono (by
    rw [cabs_ofReal_of_nonneg hs.le]
    have := hzD
    change cabs (z - 0) ≤ s at this
    rwa [sub_zero] at this)
  rw [hfu, (absConvAt_mul (absConvAt_T_pow m z).1 huzc).2, (absConvAt_T_pow m z).2]
  exact mul_ne_zero' (pow_ne_zero' m hz) huz

/-- **Theorem 3.2 (a)** (p. 62). Let $f$ be a non-constant power series with a non-zero
radius of convergence. Then there is $s > 0$ such that $f(z) \ne 0$ for
$0 < \lvert z\rvert \le s$. (Lang assumes also $f(0) = 0$, the interesting case; the proof does not
need it.) -/
theorem eval_ne_zero_of_nonconstant {f : FPS C} (hnc : ∃ n ≥ 1, f.coeff n ≠ 0)
    (hf : IsConvergentPS f.coeff) : ∃ s > 0, ∀ z, z ≠ 0 → cabs z ≤ s → f.eval z ≠ 0 := by
  have hf0 : f ≠ 0 := by
    obtain ⟨n, -, hn⟩ := hnc
    intro h
    rw [h, coeff_zero] at hn
    exact hn rfl
  obtain ⟨s, hs, hfs⟩ := exists_absConvAt_of_isConvergentPS hf
  obtain ⟨s', hs', -, h⟩ := eventually_eval_ne_zero hf0 hs hfs
  exact ⟨s', hs', h⟩

/-- **Theorem 3.2 (b)** (p. 62). Let $f$ and $g$ be convergent power series with
$f(x) = g(x)$ for all $x$ in an infinite set having $0$ as a point of accumulation. Then
$f = g$.

The series $h = f - g$ vanishes at points $x \ne 0$ arbitrarily close to $0$, so by
part (a) it is the zero series. -/
theorem eq_of_eval_eq {f g : FPS C} (hf : IsConvergentPS f.coeff) (hg : IsConvergentPS g.coeff)
    {S : Set C} (hS : IsAccumPtSet S 0) (hfg : ∀ x ∈ S, f.eval x = g.eval x) : f = g := by
  obtain ⟨s₁, hs₁, hf₁⟩ := exists_absConvAt_of_isConvergentPS hf
  obtain ⟨s₂, hs₂, hg₂⟩ := exists_absConvAt_of_isConvergentPS hg
  set s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have hcs : cabs ((s : ℝ) : C) = s := cabs_ofReal_of_nonneg hs.le
  have hfs : AbsConvAt f.coeff (s : C) := hf₁.mono (by
    rw [hcs, cabs_ofReal_of_nonneg hs₁.le]; exact min_le_left _ _)
  have hgs : AbsConvAt g.coeff (s : C) := hg₂.mono (by
    rw [hcs, cabs_ofReal_of_nonneg hs₂.le]; exact min_le_right _ _)
  by_contra hne
  have hh0 : f - g ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  obtain ⟨s', hs', hs's, hnz⟩ :=
    eventually_eval_ne_zero hh0 hs (absConvAt_sub hfs hgs).1
  obtain ⟨x, ⟨hxS, hxD⟩, hx0⟩ := ((hS s' hs').sdiff (Set.finite_singleton 0)).nonempty
  have hx : cabs x < s' := by
    have := mem_disc.mp hxD
    rwa [sub_zero] at this
  have hxs : cabs x ≤ cabs ((s : ℝ) : C) := by rw [hcs]; linarith only [hx, hs's]
  apply hnz x hx0 hx.le
  rw [(absConvAt_sub (hfs.mono hxs) (hgs.mono hxs)).2, hfg x hxS, sub_self]

/-- The real numbers near $0$ accumulate at $0$: the points $\delta/(n + 2)$, for
$\delta = \min(\varepsilon, \varepsilon')$, are infinitely many and lie in
$D(0, \varepsilon')$. -/
theorem isAccumPtSet_reals {ε : ℝ} (hε : 0 < ε) :
    IsAccumPtSet {z : C | ∃ x : ℝ, |x| < ε ∧ z = x} 0 := by
  intro ε' hε'
  set δ := min ε ε'
  have hδ : 0 < δ := lt_min hε hε'
  have hpt : ∀ n : ℕ, |δ / (n + 2)| < δ := fun n => by
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith only [hδ, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((δ / (n + 2) : ℝ) : C))
    (fun a b h => ?_) fun n => ⟨⟨δ / (n + 2), (hpt n).trans_le (min_le_left _ _), rfl⟩, ?_⟩
  · have h' := ofReal_inj.mp h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    have : (a : ℝ) = b := by nlinarith only [h', hδ]
    exact_mod_cast this
  · rw [mem_disc, sub_zero, cabs_ofReal]
    exact (hpt n).trans_le (min_le_right _ _)

/-- **Example: power series extensions are unique** (p. 62). Two convergent power series
that agree at all real $x$ in an interval $(-\varepsilon, \varepsilon)$ are equal. So
"there exists at most one convergent power series $f(T)$ such that $f(x) = e^x$" near
$0$, and likewise for the sine and cosine. -/
theorem eq_of_eval_eq_real {f g : FPS C} (hf : IsConvergentPS f.coeff)
    (hg : IsConvergentPS g.coeff) {ε : ℝ} (hε : 0 < ε)
    (hfg : ∀ x : ℝ, |x| < ε → f.eval x = g.eval x) : f = g :=
  eq_of_eval_eq hf hg (isAccumPtSet_reals hε) fun _ ⟨x, hx, hz⟩ => hz ▸ hfg x hx

/-! ### The exponential, sine and cosine series

The series of §2, as formal power series. They converge absolutely everywhere. -/

/-- The exponential series $\exp(T) = \sum T^n/n!$. -/
noncomputable def expS : FPS C := ⟨expCoeff⟩

/-- The sine series $S(T) = T - T^3/3! + \cdots$. -/
noncomputable def sinS : FPS C := ⟨sinCoeff⟩

/-- The cosine series $C(T) = 1 - T^2/2! + \cdots$. -/
noncomputable def cosS : FPS C := ⟨cosCoeff⟩

/-- A series converging absolutely on every disc $\lvert z\rvert \le r$ converges absolutely
at every $z$. -/
theorem absConvAt_of_forall_disc {a : ℕ → C}
    (h : ∀ r > 0, ∀ z ∈ closedDisc (0 : C) r, AbsConvAt a z) (z : C) : AbsConvAt a z := by
  have hr : 0 < cabs z + 1 := by have := cabs_nonneg z; linarith only [this]
  refine h _ hr z ?_
  change cabs (z - 0) ≤ cabs z + 1
  rw [sub_zero]
  linarith only

theorem absConvAt_expS (z : C) : AbsConvAt (expS : FPS C).coeff z :=
  absConvAt_of_forall_disc (fun _ hr => (exp_unifConv hr).2) z

theorem absConvAt_sinS (z : C) : AbsConvAt (sinS : FPS C).coeff z :=
  absConvAt_of_forall_disc (fun _ hr => (sin_cos_unifConv hr).1.2) z

theorem absConvAt_cosS (z : C) : AbsConvAt (cosS : FPS C).coeff z :=
  absConvAt_of_forall_disc (fun _ hr => (sin_cos_unifConv hr).2.2) z

/-- $i^{2k} = (-1)^k$. -/
theorem i_pow_even (k : ℕ) : (i : C) ^ (k + k) = (-1) ^ k := by
  rw [pow_add, ← mul_pow, i_mul_i]

/-- **Example: $\exp(iz) = C(z) + iS(z)$** (p. 63). "Summing over even $n$ and odd $n$":
term by term, $(iz)^n/n!$ is $(-1)^kz^{2k}/(2k)!$ for $n = 2k$, and
$i(-1)^kz^{2k+1}/(2k+1)!$ for $n = 2k + 1$. -/
theorem expS_mul_i (z : C) : expS.eval (i * z) = cosS.eval z + i * sinS.eval z := by
  have hterm : ∀ n, (expS : FPS C).coeff n * (i * z) ^ n =
      (cosS : FPS C).coeff n * z ^ n + i * ((sinS : FPS C).coeff n * z ^ n) := fun n => by
    change expCoeff n * (i * z) ^ n = cosCoeff n * z ^ n + i * (sinCoeff n * z ^ n)
    unfold expCoeff cosCoeff sinCoeff
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      simp only [even_two_mul, ↓reduceIte, hk]
      push_cast
      rw [mul_pow, two_mul, i_pow_even]
      ring
    · have hk : (2 * k + 1) / 2 = k := by omega
      have hodd : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
      simp only [hodd, ↓reduceIte, hk]
      push_cast
      rw [mul_pow, pow_succ, two_mul, i_pow_even]
      ring
  apply eval_eq
  rw [funext hterm]
  exact (sumsTo_eval (absConvAt_cosS z)).add ((sumsTo_eval (absConvAt_sinS z)).const_mul i)

/-- The series $\exp(cT) = \sum c^nT^n/n!$. -/
noncomputable def expT (c : C) : FPS C := ⟨fun n => expCoeff n * c ^ n⟩

omit [LangComplex C] in
/-- $\frac{1}{k!}\cdot\frac{1}{(n-k)!} = \frac{1}{n!}\binom{n}{k}$ for $k \le n$. -/
theorem expCoeff_mul_expCoeff {n k : ℕ} (hk : k ≤ n) :
    (expCoeff k : C) * expCoeff (n - k) = expCoeff n * (n.choose k : C) := by
  have hR : ((k ! : ℝ))⁻¹ * ((n - k)! : ℝ)⁻¹ = (n ! : ℝ)⁻¹ * (n.choose k : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hk
    have h' : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by exact_mod_cast h
    field_simp
    linarith only [h']
  have hC := congrArg (fun x : ℝ => (x : C)) hR
  push_cast at hC
  exact hC

omit [LangComplex C] in
/-- **$\exp(zT)\exp(wT) = \exp((z + w)T)$** as formal series (p. 63): the coefficient of
$T^n$ on the left is $\sum_k \frac{z^k}{k!}\frac{w^{n-k}}{(n-k)!} = \frac{(z + w)^n}{n!}$,
by the binomial theorem. Lang proves $\exp(g + h) = \exp(g)\exp(h)$ for any $g, h$ with
constant term $0$ the same way, and applies it to $g = zT$, $h = wT$. -/
theorem expT_mul (z w : C) : expT z * expT w = expT (z + w) := by
  ext n
  change ∑ k ∈ range (n + 1), expCoeff k * z ^ k * (expCoeff (n - k) * w ^ (n - k)) =
    expCoeff n * (z + w) ^ n
  rw [add_pow, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show expCoeff k * z ^ k * (expCoeff (n - k) * w ^ (n - k)) =
    (expCoeff k * expCoeff (n - k)) * (z ^ k * w ^ (n - k)) by ring,
    expCoeff_mul_expCoeff hkn]
  ring

/-- At $T = 1$, $\exp(cT)$ is $\exp(c)$. -/
theorem absConvAt_expT_one (c : C) :
    AbsConvAt (expT c).coeff 1 ∧ (expT c).eval 1 = expS.eval c := by
  have he : (fun n => (expT c).coeff n * 1 ^ n) = fun n => (expS : FPS C).coeff n * c ^ n :=
    funext fun n => by
      change expCoeff n * c ^ n * 1 ^ n = expCoeff n * c ^ n
      rw [one_pow, mul_one]
  refine ⟨?_, eval_eq ?_⟩
  · unfold AbsConvAt
    rw [he]
    exact absConvAt_expS c
  · rw [he]
    exact sumsTo_eval (absConvAt_expS c)

/-- **Example: $\exp(z + w) = \exp(z)\exp(w)$** (p. 63), "because we can apply the above
identity to $g(T) = zT$ and $h(T) = wT$, and then substitute $T = 1$" (Theorem 3.1). -/
theorem expS_add (z w : C) : expS.eval (z + w) = expS.eval z * expS.eval w := by
  rw [← (absConvAt_expT_one (z + w)).2, ← expT_mul, ← (absConvAt_expT_one z).2,
    ← (absConvAt_expT_one w).2]
  exact (absConvAt_mul (absConvAt_expT_one z).1 (absConvAt_expT_one w).1).2

/-- The exponential, sine and cosine series converge everywhere. -/
theorem isConvergentPS_expS : IsConvergentPS (expS : FPS C).coeff := Or.inl absConvAt_expS

/-! ### Comparison with Chapter I

For real $x$, the series take the values of calculus (their Taylor series converge to
them, a fact from [the prerequisites](../Prerequisites.html)). -/

section Calculus

open Calculus

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

variable [Calculus]

omit [Calculus] in
/-- A real series converging to $a$ (in $\varepsilon$–$N$ form) converges, in
$\mathbb C$, to $a$: the partial sums are real, and $\lvert x\rvert$ in $\mathbb C$ is
$\lvert x\rvert$ in $\mathbb R$. -/
theorem sumsTo_ofReal {c : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |∑ k ∈ range n, c k - a| < ε) :
    SumsTo (fun n => (c n : C)) (a : C) := by
  have hcast : ∀ n, partialSum (fun n => (c n : C)) n = ((∑ k ∈ range n, c k : ℝ) : C) := by
    intro n
    induction n with
    | zero =>
      change ∑ k ∈ range 0, (c k : C) = ((∑ k ∈ range 0, c k : ℝ) : C)
      rw [sum_range_zero, sum_range_zero, algebraMap.coe_zero]
    | succ n ih =>
      rw [partialSum_succ, ih, sum_range_succ]
      push_cast
      rfl
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [hcast, ← algebraMap.coe_sub, cabs_ofReal]
  exact hN n hn

/-- $\exp(x) = e^x$ for real $x$. -/
theorem expS_ofReal (x : ℝ) : expS.eval (x : C) = (exp x : C) := by
  apply eval_eq
  have h := sumsTo_ofReal (C := C) (exp_taylor x)
  refine (show (fun n => ((((n ! : ℝ))⁻¹ * x ^ n : ℝ) : C)) =
    fun n => (expS : FPS C).coeff n * (x : C) ^ n from funext fun n => ?_) ▸ h
  change _ = expCoeff n * _
  unfold expCoeff
  push_cast
  rfl

/-- $C(x) = \cos x$ for real $x$. -/
theorem cosS_ofReal (x : ℝ) : cosS.eval (x : C) = (cos x : C) := by
  apply eval_eq
  have h := sumsTo_ofReal (C := C) (cos_taylor x)
  refine (show (fun n => (((if Even n then (-1) ^ (n / 2) * ((n ! : ℝ))⁻¹ else 0) * x ^ n :
    ℝ) : C)) = fun n => (cosS : FPS C).coeff n * (x : C) ^ n from funext fun n => ?_) ▸ h
  change _ = cosCoeff n * _
  unfold cosCoeff
  split_ifs <;> push_cast <;> rfl

/-- $S(x) = \sin x$ for real $x$. -/
theorem sinS_ofReal (x : ℝ) : sinS.eval (x : C) = (sin x : C) := by
  apply eval_eq
  have h := sumsTo_ofReal (C := C) (sin_taylor x)
  refine (show (fun n => (((if Even n then 0 else (-1) ^ (n / 2) * ((n ! : ℝ))⁻¹) * x ^ n :
    ℝ) : C)) = fun n => (sinS : FPS C).coeff n * (x : C) ^ n from funext fun n => ?_) ▸ h
  change _ = sinCoeff n * _
  unfold sinCoeff
  split_ifs <;> push_cast <;> rfl

/-- **Example: $e^z = \exp(z)$** (p. 63). "Hence $e^{i\theta}$ for real $\theta$ coincides
with $\exp(i\theta)$ ... Thus we see that the exponential function $e^z$ defined in Chapter
I has the same values as the function defined by the usual power series." With
$z = x + iy$:
$e^z = e^xe^{iy} = \exp(x)\,(C(y) + iS(y)) = \exp(x)\exp(iy) = \exp(x + iy)$. -/
theorem cexp_eq_expS (z : C) : cexp z = expS.eval z := by
  rw [cexp, expi, ← expS_ofReal, ← cosS_ofReal, ← sinS_ofReal, mul_comm _ i, ← expS_mul_i,
    ← expS_add, mul_comm i]
  exact congrArg _ (re_add_im z).symm

/-- **Example: $\sin^2 z + \cos^2 z = 1$** (p. 63). "The power series $S(z)^2 + C(z)^2$ has
infinite radius of convergence, and has value $1$ for all real $z$. Theorem 3.2 implies
that there is at most one series having this property, and that is the series $1$." -/
theorem sinS_sq_add_cosS_sq (z : C) :
    sinS.eval z * sinS.eval z + cosS.eval z * cosS.eval z = 1 := by
  set F : FPS C := sinS * sinS + cosS * cosS
  have hconv : ∀ w, AbsConvAt F.coeff w ∧ F.eval w =
      sinS.eval w * sinS.eval w + cosS.eval w * cosS.eval w := fun w => by
    have hs := absConvAt_mul (absConvAt_sinS w) (absConvAt_sinS w)
    have hc := absConvAt_mul (absConvAt_cosS w) (absConvAt_cosS w)
    have h := absConvAt_add hs.1 hc.1
    exact ⟨h.1, by rw [h.2, hs.2, hc.2]⟩
  have hone : ∀ w, AbsConvAt (1 : FPS C).coeff w ∧ (1 : FPS C).eval w = 1 := fun w => by
    have h := absConvAt_T_pow (C := C) 0 w
    rw [pow_zero, pow_zero] at h
    exact h
  have hF : F = 1 := by
    refine eq_of_eval_eq_real (Or.inl fun w => (hconv w).1) (Or.inl fun w => (hone w).1)
      one_pos fun x _ => ?_
    rw [(hconv _).2, (hone _).2, sinS_ofReal, cosS_ofReal]
    have h := cos_sq_add_sin_sq x
    have hC := congrArg (fun t : ℝ => (t : C)) h
    push_cast at hC
    linear_combination hC
  rw [← (hconv z).2, hF, (hone z).2]

end Calculus

/-! The binomial example (p. 64), $B(T)^m = 1 + T$ for $B$ the binomial series with
$\alpha = 1/m$, rests on the calculus fact $B(x)^m = 1 + x$ for small real $x$, which our
prerequisites do not include yet; it is not formalized here.

## Quotients (pp. 64–65)

"It will be convenient to introduce a simple notation to estimate power series." -/

/-- $f$ is **dominated** by $\varphi$ (p. 64), written $f \prec \varphi$: $\varphi$ is a
power series with real coefficients $c_n$ and $\lvert a_n\rvert \le c_n$ for all $n$
(so $c_n \ge 0$). -/
def Dom (f : FPS C) (P : FPS ℝ) : Prop := ∀ n, cabs (f.coeff n) ≤ P.coeff n

/-- A real power series with coefficients $\ge 0$. -/
def Nonneg (P : FPS ℝ) : Prop := ∀ n, 0 ≤ P.coeff n

/-- **Dominance and sums** (p. 65): if $f \prec \varphi$ and $g \prec \psi$, then
$f + g \prec \varphi + \psi$. -/
theorem Dom.add {f g : FPS C} {P Q : FPS ℝ} (hf : Dom f P) (hg : Dom g Q) :
    Dom (f + g) (P + Q) := fun n =>
  (triangle _ _).trans (add_le_add (hf n) (hg n))

/-- **Dominance and products** (p. 65): if $f \prec \varphi$ and $g \prec \psi$, then
$fg \prec \varphi\psi$: $\lvert\sum a_kb_{n-k}\rvert \le \sum c_kd_{n-k}$. -/
theorem Dom.mul {f g : FPS C} {P Q : FPS ℝ} (hf : Dom f P) (hg : Dom g Q) :
    Dom (f * g) (P * Q) := fun n => by
  rw [coeff_mul, coeff_mul]
  refine (triangle_sum _ _).trans (sum_le_sum fun k _ => ?_)
  rw [cabs_mul]
  exact mul_le_mul (hf k) (hg _) (cabs_nonneg _) ((cabs_nonneg _).trans (hf k))

/-- $1 \prec 1$. -/
theorem dom_one : Dom (1 : FPS C) 1 := fun n => by
  rw [coeff_one, coeff_one]
  split_ifs
  · rw [cabs_one]
  · rw [cabs_zero]

/-- Powers: if $f \prec \varphi$ then $f^n \prec \varphi^n$. -/
theorem Dom.pow {f : FPS C} {P : FPS ℝ} (hf : Dom f P) (n : ℕ) : Dom (f ^ n) (P ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact dom_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

/-- $1 = \sum_{k \ge 1} 2^{-k}$, partially: $\sum_{k < m} 2^{-(k+1)} = 1 - 2^{-m}$. -/
theorem sum_half_pow (m : ℕ) : ∑ k ∈ range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ m := by
  induction m with
  | zero => rw [sum_range_zero, pow_zero, sub_self]
  | succ m ih => rw [sum_range_succ, ih]; ring

/-- If $\lvert a_n\rvert \le KB^n$ for all $n$, the series converges absolutely for
$\lvert z\rvert < 1/B$ (compare with the geometric series). -/
theorem absConvOn_of_le_geom {g : FPS C} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 < B)
    (h : ∀ n, cabs (g.coeff n) ≤ K * B ^ n) : g.AbsConvOn (1 / B) := by
  intro z hz
  have hz0 := cabs_nonneg z
  have hq : B * cabs z < 1 := by rwa [lt_div_iff₀ hB, mul_comm] at hz
  refine absConv_of_le (c := fun n => K * (B * cabs z) ^ n) (fun n => by positivity)
    (rconverges_geom (by positivity) hq hK) (N := 0) fun n _ => ?_
  rw [cabs_term, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg hz0 n)

/-- **Theorem 3.3** (p. 65). Suppose $f$ has a non-zero radius of convergence and a non-zero
constant term, and let $g$ be its formal inverse, $fg = 1$ (§1). Then $g$ also has a
non-zero radius of convergence.

Lang's proof, normalized so that the constant term is $1$: write $f = a_0(1 - h)$. By
Corollary 2.8, the coefficients of $h$ are bounded by $A^n$ for some $A$ ("we can take
$C = 1$ by picking $A$ large enough"), and then $g \prec \lvert b_0\rvert(1 + AT + \cdots)$
is dominated by a series with non-zero radius. We find the dominating series as Lang does,
coefficient by coefficient: comparing coefficients in $fg = 1$ gives
$b_{n+1} = -\sum_{k \le n} (a_{k+1}/a_0)\,b_{n-k}$, and by induction
$\lvert b_n\rvert \le \lvert b_0\rvert(2A)^n$, since
$\sum_{k\le n} A^{k+1}(2A)^{n-k} \le (2A)^{n+1}$. So $g$ converges on $D(0, 1/2A)$, the
disc of Lang's $1/(1 - 2AT)$. -/
theorem inverse_converges {f g : FPS C} (hfc : IsConvergentPS f.coeff) (hf0 : f.coeff 0 ≠ 0)
    (hfg : f * g = 1) : ∃ r > 0, g.AbsConvOn r := by
  obtain ⟨s, hs, hfs⟩ := exists_absConvAt_of_isConvergentPS hfc
  have hfs' := (absConvAt_iff _ _).mp hfs
  rw [cabs_ofReal_of_nonneg hs.le] at hfs'
  obtain ⟨L, hL⟩ := hfs'
  have hterm : ∀ k, cabs (f.coeff k) * s ^ k ≤ L :=
    hL.term_le fun k => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le k)
  set u := inv (f.coeff 0) with hu
  set M := max (cabs u * L) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set A := M / s with hA_def
  have hA : 0 < A := div_pos (by linarith only [hM1]) hs
  -- the normalized coefficients are at most `Aᵏ` for `k ≥ 1`
  have hak : ∀ k, cabs (u * f.coeff (k + 1)) ≤ A ^ (k + 1) := fun k => by
    have hsk : 0 < s ^ (k + 1) := pow_pos hs _
    have h1 : cabs (f.coeff (k + 1)) ≤ L / s ^ (k + 1) := by
      rw [le_div_iff₀ hsk]; exact hterm (k + 1)
    have h2 : cabs u * L ≤ M ^ (k + 1) :=
      (le_max_left _ _).trans (le_self_pow₀ hM1 (Nat.succ_ne_zero k))
    rw [cabs_mul, hA_def, div_pow, le_div_iff₀ hsk]
    calc cabs u * cabs (f.coeff (k + 1)) * s ^ (k + 1)
        ≤ cabs u * (L / s ^ (k + 1)) * s ^ (k + 1) := by
          gcongr
          exact cabs_nonneg u
      _ = cabs u * L := by field_simp
      _ ≤ M ^ (k + 1) := h2
  -- comparing coefficients in `fg = 1`
  have hrec : ∀ n, g.coeff (n + 1) =
      -∑ k ∈ range (n + 1), u * f.coeff (k + 1) * g.coeff (n - k) := fun n => by
    have h := congrArg (fun F : FPS C => F.coeff (n + 1)) hfg
    simp only [coeff_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte] at h
    rw [sum_range_succ', Nat.sub_zero] at h
    have hsum : ∑ k ∈ range (n + 1), f.coeff (k + 1) * g.coeff (n + 1 - (k + 1)) =
        ∑ k ∈ range (n + 1), f.coeff (k + 1) * g.coeff (n - k) :=
      sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right]
    rw [hsum] at h
    have hu0 : u * f.coeff 0 = 1 := inv_mul hf0
    calc g.coeff (n + 1) = u * f.coeff 0 * g.coeff (n + 1) := by rw [hu0, one_mul]
      _ = -∑ k ∈ range (n + 1), u * f.coeff (k + 1) * g.coeff (n - k) := by
        have hs : ∑ k ∈ range (n + 1), u * f.coeff (k + 1) * g.coeff (n - k) =
            u * ∑ k ∈ range (n + 1), f.coeff (k + 1) * g.coeff (n - k) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [hs]
        linear_combination u * h
  -- `|bₙ| ≤ |b₀| (2A)ⁿ`
  set G := cabs (g.coeff 0)
  have hG : 0 ≤ G := cabs_nonneg _
  have hbound : ∀ n, cabs (g.coeff n) ≤ G * (2 * A) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [pow_zero, mul_one]
      · rw [hrec, cabs_neg]
        calc cabs (∑ k ∈ range (n + 1), u * f.coeff (k + 1) * g.coeff (n - k))
            ≤ ∑ k ∈ range (n + 1), A ^ (k + 1) * (G * (2 * A) ^ (n - k)) :=
              (triangle_sum _ _).trans (sum_le_sum fun k hk => by
                rw [cabs_mul]
                exact mul_le_mul (hak k) (ih (n - k) (by omega)) (cabs_nonneg _)
                  (pow_nonneg hA.le _))
          _ = G * (2 * A) ^ (n + 1) * ∑ k ∈ range (n + 1), (1 / 2 : ℝ) ^ (k + 1) := by
              rw [mul_sum]
              refine sum_congr rfl fun k hk => ?_
              have hkn : n + 1 = (n - k) + (k + 1) := by
                have := mem_range.mp hk; omega
              rw [hkn, pow_add, mul_pow, one_div_pow]
              field_simp
              ring
          _ ≤ G * (2 * A) ^ (n + 1) := by
              rw [sum_half_pow]
              have : 0 ≤ G * (2 * A) ^ (n + 1) := by positivity
              nlinarith only [this, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  exact ⟨1 / (2 * A), by positivity, absConvOn_of_le_geom hG (by positivity) hbound⟩

/-! ## Composition of series (pp. 66–67)

To estimate a composition, Lang dominates it by a composition of series with coefficients
$\ge 0$, whose values are real numbers that only grow as terms are added. -/

/-- $P(s) = v$ for a real power series $P$: $\sum c_ms^m = v$. -/
def REval (P : FPS ℝ) (s v : ℝ) : Prop := RSumsTo (fun m => P.coeff m * s ^ m) v

theorem Nonneg.mul {P Q : FPS ℝ} (hP : Nonneg P) (hQ : Nonneg Q) : Nonneg (P * Q) := fun n => by
  rw [coeff_mul]
  exact sum_nonneg fun k _ => mul_nonneg (hP k) (hQ _)

theorem nonneg_one : Nonneg (1 : FPS ℝ) := fun n => by
  rw [coeff_one]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem Nonneg.pow {P : FPS ℝ} (hP : Nonneg P) (n : ℕ) : Nonneg (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact nonneg_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- $(PQ)(s) = P(s)Q(s)$ for series with coefficients $\ge 0$ and $s \ge 0$ (the Cauchy
product of series of reals $\ge 0$). -/
theorem REval.mul {P Q : FPS ℝ} (hP : Nonneg P) (hQ : Nonneg Q) {s a b : ℝ} (hs : 0 ≤ s)
    (ha : REval P s a) (hb : REval Q s b) : REval (P * Q) s (a * b) := by
  unfold REval
  rw [funext (coeff_mul_term P Q s)]
  exact rsumsTo_conv (fun n => mul_nonneg (hP n) (pow_nonneg hs n))
    (fun n => mul_nonneg (hQ n) (pow_nonneg hs n)) ha hb

theorem reval_one (s : ℝ) : REval 1 s 1 := by
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change |∑ j ∈ range (k + 1), (1 : FPS ℝ).coeff j * s ^ j - 1| < ε
  rw [sum_range_succ']
  simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_mul, sum_const_zero, pow_zero,
    mul_one, zero_add, sub_self, abs_zero]
  exact hε

/-- $P^n(s) = P(s)^n$. -/
theorem REval.pow {P : FPS ℝ} (hP : Nonneg P) {s v : ℝ} (hs : 0 ≤ s) (h : REval P s v)
    (n : ℕ) : REval (P ^ n) s (v ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact reval_one s
  | succ n ih => rw [pow_succ, pow_succ]; exact REval.mul (hP.pow n) hP hs ih h

/-- If $\sum\alpha_n = w$ and the partial sums of $\sum\lvert\alpha_n\rvert$ are at most
$B$, then $\lvert w\rvert \le B$. -/
theorem cabs_le_of_sumsTo {α : ℕ → C} {w : C} (h : SumsTo α w) {B : ℝ}
    (hB : ∀ N, partialSum (fun n => cabs (α n)) N ≤ B) : cabs w ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h (cabs w - B) (by linarith only [hlt])
  have h1 := hN N le_rfl
  have h2 : cabs (partialSum α N) ≤ partialSum (fun n => cabs (α n)) N := triangle_sum _ _
  have h3 := cabs_le_cabs_sub_add w (partialSum α N)
  rw [cabs_sub_comm] at h3
  linarith only [h1, h2, h3, hB N, hlt]

/-- $1$ converges everywhere, with value $1$. -/
theorem absConvAt_one (z : C) : AbsConvAt (1 : FPS C).coeff z ∧ (1 : FPS C).eval z = 1 := by
  have h := absConvAt_T_pow (C := C) 0 z
  rw [pow_zero, pow_zero] at h
  exact h

/-- $0$ converges everywhere, with value $0$. -/
theorem absConvAt_zero' (z : C) : AbsConvAt (0 : FPS C).coeff z ∧ (0 : FPS C).eval z = 0 := by
  have h0 : (0 : C) • (1 : FPS C) = 0 := by
    ext n
    rw [coeff_smul, zero_mul, coeff_zero]
  have h := absConvAt_smul (absConvAt_one z).1 0
  rw [h0, zero_mul] at h
  exact h

/-- Powers, at one point: $h^n$ converges absolutely where $h$ does, and
$h^n(z) = h(z)^n$ (Theorem 3.1). -/
theorem absConvAt_pow {h : FPS C} {z : C} (hh : AbsConvAt h.coeff z) (n : ℕ) :
    AbsConvAt (h ^ n).coeff z ∧ (h ^ n).eval z = h.eval z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact absConvAt_one z
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hm := absConvAt_mul ih.1 hh
    exact ⟨hm.1, by rw [hm.2, ih.2]⟩

/-- The polynomial $f_N(h) = \sum_{n<N} a_nh^n$ takes the value $\sum_{n<N} a_nh(z)^n$
(Theorem 3.1). -/
theorem absConvAt_sum_smul_pow {h : FPS C} {z : C} (hh : AbsConvAt h.coeff z) (a : ℕ → C)
    (N : ℕ) : AbsConvAt (∑ n ∈ range N, a n • h ^ n).coeff z ∧
      (∑ n ∈ range N, a n • h ^ n).eval z = ∑ n ∈ range N, a n * h.eval z ^ n := by
  induction N with
  | zero => rw [sum_range_zero, sum_range_zero]; exact absConvAt_zero' z
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hp := absConvAt_pow hh N
    have hsm := absConvAt_smul hp.1 (a N)
    have hadd := absConvAt_add ih.1 hsm.1
    exact ⟨hadd.1, by rw [hadd.2, ih.2, hsm.2, hp.2]⟩

/-- **Theorem 3.4** (p. 66). Let $f = \sum a_nz^n$ and $h = \sum_{n \ge 1} b_nz^n$ be
convergent power series, with $h$ of constant term $0$. Assume $f$ converges absolutely for
$\lvert z\rvert \le r$, with $r > 0$, and that $s > 0$ is such that
$\sum \lvert b_n\rvert s^n \le r$. Let $g = f(h)$ be the formal composition (§1). Then $g$
converges absolutely for $\lvert z\rvert \le s$, and there $g(z) = f(h(z))$.

Lang's proof. With $H = \sum\lvert b_k\rvert T^k$, $g \prec \sum\lvert a_n\rvert H^n$,
because the coefficient of $T^m$ in $g$ is that of $\sum_{n \le m} a_nh^n$, and
$h^n \prec H^n$. The dominating series converges at $s$, to at most
$\sum \lvert a_n\rvert r^n$, as $H(s) \le r$. Likewise, with
$f_N = a_0 + \cdots + a_{N-1}T^{N-1}$,
$$f(h(T)) - f_N(h(T)) \prec \sum_{n \ge N}\lvert a_n\rvert H(T)^n,$$
so $\lvert g(z) - f_N(h(z))\rvert \le \sum_{n\ge N}\lvert a_n\rvert r^n$, which is small for
large $N$. And $f_N(h(z)) \to f(h(z))$, since $\lvert h(z)\rvert \le H(s) \le r$. So
$g(z) = f(h(z))$. (Lang uses here that the $f_N$ converge uniformly to $f$; at a single
point, convergence suffices.) -/
theorem comp_converges {f h : FPS C} (h0 : h.coeff 0 = 0) {r : ℝ} (hr : 0 < r)
    (hf : AbsConvAt f.coeff (r : C)) {s v : ℝ} (hs : 0 < s)
    (hh : RSumsTo (fun n => cabs (h.coeff n) * s ^ n) v) (hvr : v ≤ r) (z : C)
    (hz : cabs z ≤ s) :
    AbsConvAt (f.comp h).coeff z ∧ (f.comp h).eval z = f.eval (h.eval z) := by
  set P : ℕ → FPS C := fun N => ∑ n ∈ range N, f.coeff n • h ^ n with hP_def
  set H : FPS ℝ := ⟨fun n => cabs (h.coeff n)⟩
  have hH : Nonneg H := fun n => cabs_nonneg (h.coeff n)
  have hdom : Dom h H := fun n => le_rfl
  have hv0 : 0 ≤ v := hh.nonneg fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le n)
  have hHn : ∀ n, REval (H ^ n) s (v ^ n) := fun n => REval.pow hH hs.le hh n
  have hfr := (absConvAt_iff _ _).mp hf
  rw [cabs_ofReal_of_nonneg hr.le] at hfr
  obtain ⟨R, hR⟩ := hfr
  have hRnn : ∀ n, 0 ≤ cabs (f.coeff n) * r ^ n := fun n =>
    mul_nonneg (cabs_nonneg _) (pow_nonneg hr.le n)
  -- the coefficients of `g - f_N(h)` are those of `∑_{N ≤ n < M} aₙ hⁿ`
  have hcoeff : ∀ N M m, N ≤ M → m < M →
      (f.comp h - P N).coeff m = ∑ n ∈ Ico N M, f.coeff n * (h ^ n).coeff m := by
    intro N M m hNM hm
    rw [coeff_sub, comp_modT_sum h0 f M m hm]
    simp only [hP_def, coeff_sum, coeff_smul]
    rw [← sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  -- the domination: partial sums of `|coefficients| sᵐ` of `g - f_N(h)` are at most the
  -- tail `∑_{n ≥ N} |aₙ| rⁿ`
  have hdbound : ∀ N M', ∑ m ∈ range M', cabs ((f.comp h - P N).coeff m) * s ^ m ≤
      R - partialSum (fun n => cabs (f.coeff n) * r ^ n) N := by
    intro N M'
    set M := max M' N
    calc ∑ m ∈ range M', cabs ((f.comp h - P N).coeff m) * s ^ m
        ≤ ∑ m ∈ range M', ∑ n ∈ Ico N M, cabs (f.coeff n) * ((H ^ n).coeff m * s ^ m) :=
          sum_le_sum fun m hm => by
            rw [hcoeff N M m (le_max_right _ _)
              (lt_of_lt_of_le (mem_range.mp hm) (le_max_left _ _))]
            refine (mul_le_mul_of_nonneg_right (triangle_sum _ _)
              (pow_nonneg hs.le m)).trans ?_
            rw [sum_mul]
            refine sum_le_sum fun n _ => ?_
            rw [cabs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hdom.pow n) m)
              (pow_nonneg hs.le m)) (cabs_nonneg _)
      _ = ∑ n ∈ Ico N M, cabs (f.coeff n) * ∑ m ∈ range M', (H ^ n).coeff m * s ^ m := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ n ∈ Ico N M, cabs (f.coeff n) * v ^ n :=
          sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ((hHn n).partialSum_le
            (fun m => mul_nonneg ((hH.pow n) m) (pow_nonneg hs.le m)) M') (cabs_nonneg _)
      _ ≤ ∑ n ∈ Ico N M, cabs (f.coeff n) * r ^ n :=
          sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvr n)
            (cabs_nonneg _)
      _ ≤ R - partialSum (fun n => cabs (f.coeff n) * r ^ n) N := by
          have hsplit : partialSum (fun n => cabs (f.coeff n) * r ^ n) N +
              ∑ n ∈ Ico N M, cabs (f.coeff n) * r ^ n =
              partialSum (fun n => cabs (f.coeff n) * r ^ n) M :=
            sum_range_add_sum_Ico _ (le_max_right _ _)
          linarith only [hsplit, hR.partialSum_le hRnn M]
  -- a series whose coefficients satisfy that bound, evaluated at `|z| ≤ s`
  have hpartial : ∀ (d : FPS C) (B : ℝ),
      (∀ M', ∑ m ∈ range M', cabs (d.coeff m) * s ^ m ≤ B) →
      ∀ M', partialSum (fun n => cabs (d.coeff n * z ^ n)) M' ≤ B := fun d B hB M' =>
    (sum_le_sum fun m _ => by
      rw [cabs_term]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cabs_nonneg z) hz m)
        (cabs_nonneg _)).trans (hB M')
  -- `h` converges absolutely at `z`, and `|h(z)| ≤ H(s) = v ≤ r`
  have hhs : ∀ M', ∑ m ∈ range M', cabs (h.coeff m) * s ^ m ≤ v := fun M' =>
    hh.partialSum_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le n)) M'
  have hhz : AbsConvAt h.coeff z :=
    rconverges_of_bdd (fun n => cabs_nonneg _) (hpartial h v hhs)
  have hhzv : cabs (h.eval z) ≤ v := cabs_le_of_sumsTo (sumsTo_eval hhz) (hpartial h v hhs)
  have hfhz : AbsConvAt f.coeff (h.eval z) :=
    hf.mono (by rw [cabs_ofReal_of_nonneg hr.le]; linarith only [hhzv, hvr])
  -- `g` converges absolutely at `z`: the case `N = 0`
  have hP0 : f.comp h - P 0 = f.comp h := by
    rw [hP_def]
    simp only [sum_range_zero, sub_zero]
  have hg0 : ∀ M', ∑ m ∈ range M', cabs ((f.comp h).coeff m) * s ^ m ≤ R := fun M' => by
    have := hdbound 0 M'
    rw [hP0] at this
    change _ ≤ R - ∑ n ∈ range 0, _ at this
    rwa [sum_range_zero, sub_zero] at this
  have hgz : AbsConvAt (f.comp h).coeff z :=
    rconverges_of_bdd (fun n => cabs_nonneg _) (hpartial _ R hg0)
  -- `f_N(h(z))` tends to `g(z)` and to `f(h(z))`
  have hPz := fun N => absConvAt_sum_smul_pow hhz f.coeff N
  have hlim1 : SeqLim (fun N => (P N).eval z) ((f.comp h).eval z) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hR ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hsub := absConvAt_sub hgz (hPz n).1
    rw [cabs_sub_comm, ← hsub.2]
    have htail : R - partialSum (fun n => cabs (f.coeff n) * r ^ n) n < ε := by
      have := (abs_lt.mp (hN n hn)).1
      linarith only [this]
    exact (cabs_le_of_sumsTo (sumsTo_eval hsub.1)
      (hpartial _ _ (hdbound n))).trans_lt htail
  have hlim2 : SeqLim (fun N => (P N).eval z) (f.eval (h.eval z)) := by
    have h2 := sumsTo_eval hfhz
    have heq : (fun N => (P N).eval z) =
        partialSum (fun n => f.coeff n * h.eval z ^ n) := funext fun N => (hPz N).2
    rw [heq]
    exact h2
  exact ⟨hgz, SeqLim.unique hlim1 hlim2⟩

/-! Lang's examples after Theorem 3.4, the $m$-th root $(1 + h(z))^{1/m}$ by the binomial
series and $\log z = f(z - 1)$ with $f(w) = \sum (-1)^{n-1}w^n/n$, and the section's
exercises, are not formalized yet.

## Mathlib's view

Mathlib proves the Cauchy product formula for absolutely convergent series of complex
numbers, `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm`, and the uniqueness theorem
for analytic functions as `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` (the
identity theorem, Chapter II §4 onwards in Lang). The identities of this section hold for
Mathlib's functions: -/

example (z w : ℂ) : Complex.exp (z + w) = Complex.exp z * Complex.exp w := Complex.exp_add z w

example (z : ℂ) : Complex.sin z ^ 2 + Complex.cos z ^ 2 = 1 := Complex.sin_sq_add_cos_sq z

end FPS

end Nancago.Lang.ComplexAnalysis.Ch02

end
