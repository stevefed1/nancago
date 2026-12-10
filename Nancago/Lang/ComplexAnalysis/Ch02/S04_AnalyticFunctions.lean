module

public import Nancago.Lang.ComplexAnalysis.Ch02.S03_FormalAndConvergent

/-!
# Chapter II, §4. Analytic Functions

*Lang, Complex Analysis, pp. 68–71.*

So far power series were expanded at the origin. A function is **analytic** at $z_0$ if
near $z_0$ it is given by an absolutely convergent power series in $z - z_0$. By §3, the
expansion is unique, and sums, products, quotients and composites of analytic functions
are analytic. Theorem 4.1: a power series is analytic on its whole disc of convergence,
not just at its centre. Its proof re-expands $\sum a_nz^n$ around another point $z_0$, and
needs one more fact about series, which Lang assumed in §2: an absolutely convergent double
series can be summed in either order.

| Lang | here |
|---|---|
| $f$ is analytic at $z_0$ | `AnalyticAt' f z₀` |
| $f$ is analytic on $U$ | `AnalyticOn' f U` |
| $f$ is analytic on an arbitrary set $S$ | `AnalyticOnSet f S` |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex FPS

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: interchanging the order of summation

In §2 (p. 49) Lang assumes, with the proof omitted, that "if a double series
$\sum_n\sum_k x_{nk}$ is absolutely convergent, then the order of summation can be
interchanged". Theorem 4.1 is where he uses it, for a double series with
$x_{nk} = 0$ when $k > n$. We prove that case, by "approximating partial sums (finite
sums), and estimating the tail ends", as he suggests. -/

/-- Finite sums of convergent sequences converge to the sum of the limits. -/
theorem seqLim_finset_sum {u : ℕ → ℕ → C} {L : ℕ → C} (K : ℕ)
    (h : ∀ k < K, SeqLim (fun N => u k N) (L k)) :
    SeqLim (fun N => ∑ k ∈ range K, u k N) (∑ k ∈ range K, L k) := by
  induction K with
  | zero =>
    simp only [sum_range_zero]
    exact seqLim_const 0
  | succ K ih =>
    simp only [sum_range_succ]
    exact SeqLim.add (ih fun k hk => h k (by omega)) (h K (by omega))

/-- Finite sums of convergent real sequences converge to the sum of the limits. -/
theorem seqTendsto_finset_sum {u : ℕ → ℕ → ℝ} {L : ℕ → ℝ} (K : ℕ)
    (h : ∀ k < K, Reals.SeqTendsto (fun N => u k N) (L k)) :
    Reals.SeqTendsto (fun N => ∑ k ∈ range K, u k N) (∑ k ∈ range K, L k) := by
  induction K with
  | zero =>
    intro ε hε
    exact ⟨0, fun n _ => by simp only [sum_range_zero, sub_self, abs_zero]; exact hε⟩
  | succ K ih =>
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := ih (fun k hk => h k (by omega)) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := h K (by omega) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := abs_lt.mp (hN₁ n (le_of_max_le_left hn))
    have h2 := abs_lt.mp (hN₂ n (le_of_max_le_right hn))
    simp only [sum_range_succ]
    rw [abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- A limit of real numbers $\le B$ is $\le B$. -/
theorem le_of_seqTendsto {u : ℕ → ℝ} {L B : ℝ} (h : Reals.SeqTendsto u L)
    (hB : ∀ N, u N ≤ B) : L ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h (L - B) (by linarith only [hlt])
  linarith only [(abs_lt.mp (hN N le_rfl)).1, hB N]

/-- A limit of complex numbers of absolute value $\le B$ (from some $K$ on) has absolute
value $\le B$. -/
theorem cabs_le_of_seqLim {u : ℕ → C} {w : C} (h : SeqLim u w) {B : ℝ} {K : ℕ}
    (hB : ∀ N ≥ K, cabs (u N) ≤ B) : cabs w ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h (cabs w - B) (by linarith only [hlt])
  have h1 := hN (max N K) (le_max_left _ _)
  have h2 := cabs_le_cabs_sub_add w (u (max N K))
  rw [cabs_sub_comm] at h2
  linarith only [h1, h2, hB (max N K) (le_max_right _ _)]

/-- **Interchanging the order of summation** (Lang's fact (ii), p. 49), for a double
series with $x_{nk} = 0$ when $k > n$. If $\sum_n \sum_{k \le n} \lvert x_{nk}\rvert$
converges, then each column $\sum_n x_{nk}$ converges absolutely, to $c_k$ say, the series
$\sum_k c_k$ converges absolutely, and it has the same sum $W$ as the rows
$\sum_n \sum_{k \le n} x_{nk}$.

Let $y_n = \sum_{k \le n}\lvert x_{nk}\rvert$, with $\sum y_n = Y$. Each
$\lvert x_{nk}\rvert \le y_n$, so the columns converge absolutely, and the first $K$ of
their sums of absolute values add up to at most $Y$. The first $K$ columns and the first $K$
rows differ by the terms $x_{nk}$ with $k < K \le n$, of total size at most the tail
$\sum_{n \ge K} y_n$, which tends to $0$. -/
theorem interchange {x : ℕ → ℕ → C} (hx : ∀ n k, n < k → x n k = 0) {Y : ℝ}
    (hY : RSumsTo (fun n => ∑ k ∈ range (n + 1), cabs (x n k)) Y) {W : C}
    (hW : SumsTo (fun n => ∑ k ∈ range (n + 1), x n k) W) :
    (∀ k, AbsConv (fun n => x n k)) ∧
      ∃ c : ℕ → C, (∀ k, SumsTo (fun n => x n k) (c k)) ∧ AbsConv c ∧ SumsTo c W := by
  set y : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), cabs (x n k) with hy_def
  have hy0 : ∀ n, 0 ≤ y n := fun n => sum_nonneg fun k _ => cabs_nonneg _
  -- a row's terms beyond the diagonal vanish
  have hrow : ∀ n K, n < K → ∑ k ∈ range K, x n k = ∑ k ∈ range (n + 1), x n k := by
    intro n K hnK
    rw [← sum_range_add_sum_Ico _ (show n + 1 ≤ K by omega)]
    rw [sum_eq_zero (s := Ico (n + 1) K) fun k hk => hx n k (by
      have := (mem_Ico.mp hk).1; omega), add_zero]
  have hrowabs : ∀ n K, ∑ k ∈ range K, cabs (x n k) ≤ y n := by
    intro n K
    calc ∑ k ∈ range K, cabs (x n k) ≤ ∑ k ∈ range (max K (n + 1)), cabs (x n k) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left _ _))
            fun k _ _ => cabs_nonneg _
      _ = y n := by
          rw [← sum_range_add_sum_Ico _ (le_max_right K (n + 1))]
          rw [sum_eq_zero (s := Ico (n + 1) (max K (n + 1))) fun k hk => by
            rw [hx n k (by have := (mem_Ico.mp hk).1; omega), cabs_zero], add_zero]
  have hxy : ∀ n k, cabs (x n k) ≤ y n := fun n k => by
    have := hrowabs n (k + 1)
    rw [sum_range_succ] at this
    have h0 : 0 ≤ ∑ j ∈ range k, cabs (x n j) := sum_nonneg fun j _ => cabs_nonneg _
    linarith only [this, h0]
  have hcol : ∀ k, AbsConv (fun n => x n k) := fun k =>
    absConv_of_le hy0 ⟨Y, hY⟩ (N := 0) fun n _ => hxy n k
  refine ⟨hcol, ?_⟩
  choose A hA using fun k => hcol k
  choose c hc using fun k => AbsConv.converges (hcol k)
  have hA0 : ∀ k n, 0 ≤ cabs (x n k) := fun k n => cabs_nonneg _
  -- the column sums of absolute values add up to at most `Y`
  have hAY : ∀ K, ∑ k ∈ range K, A k ≤ Y := by
    intro K
    refine le_of_seqTendsto (seqTendsto_finset_sum K fun k _ => hA k) fun N => ?_
    calc ∑ k ∈ range K, partialSum (fun n => cabs (x n k)) N
        = ∑ n ∈ range N, ∑ k ∈ range K, cabs (x n k) := sum_comm
      _ ≤ partialSum y N := sum_le_sum fun n _ => hrowabs n K
      _ ≤ Y := hY.partialSum_le hy0 N
  have hcA : ∀ k, cabs (c k) ≤ A k := fun k =>
    cabs_le_of_sumsTo (hc k) fun N => (hA k).partialSum_le (hA0 k) N
  refine ⟨c, hc, rconverges_of_bdd (fun k => cabs_nonneg _) (B := Y) fun K =>
    (sum_le_sum fun k _ => hcA k).trans (hAY K), ?_⟩
  -- the first `K` columns against the first `K` rows
  have hdiff : ∀ K, cabs (partialSum c K -
      partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K) ≤ Y - partialSum y K := by
    intro K
    have hlim : SeqLim (fun N => ∑ k ∈ range K, partialSum (fun n => x n k) N +
        -partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K)
        (partialSum c K + -partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K) :=
      SeqLim.add (seqLim_finset_sum K fun k _ => hc k) (seqLim_const _)
    rw [sub_eq_add_neg]
    refine cabs_le_of_seqLim hlim (K := K) fun N hN => ?_
    have hsplit : ∑ k ∈ range K, partialSum (fun n => x n k) N +
        -partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K =
        ∑ n ∈ Ico K N, ∑ k ∈ range K, x n k := by
      change ∑ k ∈ range K, ∑ n ∈ range N, x n k +
        -∑ n ∈ range K, ∑ k ∈ range (n + 1), x n k = _
      rw [sum_comm, ← sum_range_add_sum_Ico _ hN]
      rw [show ∑ n ∈ range K, ∑ k ∈ range K, x n k =
          ∑ n ∈ range K, ∑ k ∈ range (n + 1), x n k from
        sum_congr rfl fun n hn => hrow n K (mem_range.mp hn)]
      ring
    rw [hsplit]
    have hysplit : partialSum y K + ∑ n ∈ Ico K N, y n = partialSum y N :=
      sum_range_add_sum_Ico _ hN
    calc cabs (∑ n ∈ Ico K N, ∑ k ∈ range K, x n k)
        ≤ ∑ n ∈ Ico K N, ∑ k ∈ range K, cabs (x n k) :=
          (triangle_sum _ _).trans (sum_le_sum fun n _ => triangle_sum _ _)
      _ ≤ ∑ n ∈ Ico K N, y n := sum_le_sum fun n _ => hrowabs n K
      _ ≤ Y - partialSum y K := by linarith only [hysplit, hY.partialSum_le hy0 N]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hY (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hW (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun K hK => ?_⟩
  have h1 := hdiff K
  have h2 := hN₂ K (le_of_max_le_right hK)
  have h3 := (abs_lt.mp (hN₁ K (le_of_max_le_left hK))).1
  have hsplit : partialSum c K - W =
      (partialSum c K - partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K) +
        (partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K - W) := by ring
  rw [hsplit]
  refine (triangle _ _).trans_lt ?_
  change cabs _ + cabs (partialSum (fun n => ∑ k ∈ range (n + 1), x n k) K - W) < ε
  have h3' : Y - partialSum y K < ε / 2 := by linarith only [h3]
  linarith only [h1, h2, h3']


/-! ## Analytic functions (pp. 68–69) -/

/-- $f$ is **analytic at** $z_0$ (p. 68): there are a power series $\sum a_nT^n$ and
$r > 0$ such that the series converges absolutely for $\lvert z - z_0\rvert < r$, and for
such $z$, $f(z) = \sum a_n(z - z_0)^n$. -/
def AnalyticAt' (f : C → C) (z₀ : C) : Prop :=
  ∃ F : FPS C, ∃ r > 0, F.AbsConvOn r ∧ ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)

/-- $f$ is **analytic on** $U$ (p. 69) if it is analytic at every point of $U$ (Lang takes
$U$ open). -/
def AnalyticOn' (f : C → C) (U : Set C) : Prop := ∀ z₀ ∈ U, AnalyticAt' f z₀

/-- **Analytic on an arbitrary set** $S$ (p. 69): $f$ is the restriction to $S$ of a
function analytic on an open set containing $S$ (useful when $S$ is a closed disc). -/
def AnalyticOnSet (f : C → C) (S : Set C) : Prop :=
  ∃ U g, IsOpenSet U ∧ S ⊆ U ∧ AnalyticOn' g U ∧ ∀ z ∈ S, f z = g z

/-- A series converging absolutely on a disc $D(0, r)$, $r > 0$, is a convergent power
series: its radius of convergence is at least $r/2$ (Theorem 2.5). -/
theorem FPS.AbsConvOn.isConvergentPS {F : FPS C} {r : ℝ} (hr : 0 < r) (hF : F.AbsConvOn r) :
    IsConvergentPS F.coeff := by
  have hr2 : cabs (((r / 2 : ℝ)) : C) = r / 2 := cabs_ofReal_of_nonneg (by positivity)
  by_cases hinf : HasInfiniteRadius F.coeff
  · exact Or.inl hinf
  obtain ⟨ρ, hρ⟩ := exists_radius _ hinf
  refine Or.inr ⟨ρ, ?_, hρ⟩
  by_contra hle
  push Not at hle
  exact hρ.2.2 _ (by rw [hr2]; linarith only [hle, hr]) (hF _ (by rw [hr2]; linarith only [hr]))

/-- **The expansion is unique** (p. 69): by Theorem 3.2, two power series that give $f$
near $z_0$ are equal. (They agree at the real points $z_0 + x$ near $z_0$.) -/
theorem AnalyticAt'.unique {f : C → C} {z₀ : C} {F G : FPS C} {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hF : F.AbsConvOn r) (hG : G.AbsConvOn s)
    (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀))
    (hfG : ∀ z, cabs (z - z₀) < s → f z = G.eval (z - z₀)) : F = G := by
  refine eq_of_eval_eq_real (hF.isConvergentPS hr) (hG.isConvergentPS hs) (lt_min hr hs)
    fun x hx => ?_
  have hz : cabs (z₀ + (x : C) - z₀) = |x| := by rw [add_sub_cancel_left, cabs_ofReal]
  have h1 := hfF (z₀ + x) (by rw [hz]; exact hx.trans_le (min_le_left _ _))
  have h2 := hfG (z₀ + x) (by rw [hz]; exact hx.trans_le (min_le_right _ _))
  rw [add_sub_cancel_left] at h1 h2
  rw [← h1, ← h2]

/-- **Zeros** (p. 69): $f(z_0) = 0$ if and only if $a_0 = 0$, since $f(z_0)$ is the value of
the expansion at $z - z_0 = 0$. -/
theorem eq_zero_iff_coeff_zero {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) : f z₀ = 0 ↔ F.coeff 0 = 0 := by
  rw [hfF z₀ (by rw [sub_self, cabs_zero]; exact hr), sub_self, eval_zero]

/-! "The theorem concerning sums, products, quotients and composites of convergent power
series now immediately imply" the same for analytic functions. At a point $z_0$, take
expansions on discs of radii $r$ and $r'$, and work on the smaller disc. -/

/-- **Sums and products of analytic functions** (p. 69): if $f$ and $g$ are analytic at
$z_0$, so are $f + g$ and $fg$ (Theorem 3.1). -/
theorem AnalyticAt'.add_mul {f g : C → C} {z₀ : C} (hf : AnalyticAt' f z₀)
    (hg : AnalyticAt' g z₀) :
    AnalyticAt' (fun z => f z + g z) z₀ ∧ AnalyticAt' (fun z => f z * g z) z₀ := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  obtain ⟨G, s, hs, hG, hgG⟩ := hg
  have hF' : F.AbsConvOn (min r s) := fun z hz => hF z (hz.trans_le (min_le_left _ _))
  have hG' : G.AbsConvOn (min r s) := fun z hz => hG z (hz.trans_le (min_le_right _ _))
  refine ⟨⟨F + G, min r s, lt_min hr hs, (hF'.add hG').1, fun z hz => ?_⟩,
    ⟨F * G, min r s, lt_min hr hs, (hF'.mul hG').1, fun z hz => ?_⟩⟩
  · change f z + g z = _
    rw [(hF'.add hG').2 _ hz, hfF z (hz.trans_le (min_le_left _ _)),
      hgG z (hz.trans_le (min_le_right _ _))]
  · change f z * g z = _
    rw [(hF'.mul hG').2 _ hz, hfF z (hz.trans_le (min_le_left _ _)),
      hgG z (hz.trans_le (min_le_right _ _))]

/-- **Quotients of analytic functions** (p. 69): if $f$ and $g$ are analytic at $z_0$ and
$g(z_0) \ne 0$, then $f/g$ is analytic at $z_0$. The expansion $G$ of $g$ has constant
term $g(z_0) \ne 0$, so it has a formal inverse $H$ (§1), which converges (Theorem 3.3),
and $G(w)H(w) = (GH)(w) = 1$ (Theorem 3.1). -/
theorem AnalyticAt'.div {f g : C → C} {z₀ : C} (hf : AnalyticAt' f z₀)
    (hg : AnalyticAt' g z₀) (hgz : g z₀ ≠ 0) : AnalyticAt' (fun z => f z * inv (g z)) z₀ := by
  obtain ⟨G, s, hs, hG, hgG⟩ := hg
  have hG0 : G.coeff 0 ≠ 0 := fun h => hgz ((eq_zero_iff_coeff_zero hs hgG).mpr h)
  obtain ⟨H, hGH⟩ := exists_inverse hG0
  obtain ⟨t, ht, hH⟩ := inverse_converges (hG.isConvergentPS hs) hG0 hGH
  have hinv : AnalyticAt' (fun z => inv (g z)) z₀ := by
    refine ⟨H, min s t, lt_min hs ht, fun z hz => hH z (hz.trans_le (min_le_right _ _)),
      fun z hz => ?_⟩
    have h1 := hG _ (hz.trans_le (min_le_left _ _))
    have h2 := hH _ (hz.trans_le (min_le_right _ _))
    have hprod := (absConvAt_mul h1 h2).2
    rw [hGH, (absConvAt_one _).2] at hprod
    change inv (g z) = _
    rw [hgG z (hz.trans_le (min_le_left _ _))]
    exact (eq_inv hprod.symm).symm
  exact (hf.add_mul hinv).2

/-- A real series with terms $\ge 0$ whose partial sums are at most $B$ has sum
$\le B$. -/
theorem RSumsTo.le_of_partialSum_le {c : ℕ → ℝ} {v B : ℝ} (h : RSumsTo c v)
    (hB : ∀ N, partialSum c N ≤ B) : v ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h (v - B) (by linarith only [hlt])
  linarith only [(abs_lt.mp (hN N le_rfl)).1, hB N]

/-- A series $h$ with constant term $0$ is small near $0$: if
$\sum \lvert b_n\rvert s_0^n$ converges, then for every $\rho > 0$ there is $s \in (0, s_0]$
with $\sum \lvert b_n\rvert s^n \le \rho$. Take $s = ts_0$ with $t \le 1$ small: as
$b_0 = 0$, every term has a factor $s^n \le t s_0^n$. -/
theorem exists_small_radius {h : FPS C} (h0 : h.coeff 0 = 0) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hh : RConverges (fun n => cabs (h.coeff n) * s₀ ^ n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, s ≤ s₀ ∧ ∃ v ≤ ρ, RSumsTo (fun n => cabs (h.coeff n) * s ^ n) v := by
  obtain ⟨V, hV⟩ := hh
  have hc0 : ∀ n, 0 ≤ cabs (h.coeff n) * s₀ ^ n := fun n =>
    mul_nonneg (cabs_nonneg _) (pow_nonneg hs₀.le n)
  have hV0 := hV.nonneg hc0
  set t := min 1 (ρ / (V + 1)) with ht_def
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htV : t * V ≤ ρ := by
    have h1 : t ≤ ρ / (V + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith only [hV0])] at h1
    nlinarith only [h1, ht, hV0]
  have hterm : ∀ n, cabs (h.coeff n) * (t * s₀) ^ n ≤ t * (cabs (h.coeff n) * s₀ ^ n) := by
    intro n
    rcases n with _ | n
    · rw [h0, cabs_zero, zero_mul, zero_mul, mul_zero]
    · rw [mul_pow, pow_succ t]
      have htn : t ^ n ≤ 1 := pow_le_one₀ ht.le ht1
      have hX : 0 ≤ t * (cabs (h.coeff (n + 1)) * s₀ ^ (n + 1)) :=
        mul_nonneg ht.le (hc0 (n + 1))
      calc cabs (h.coeff (n + 1)) * (t ^ n * t * s₀ ^ (n + 1))
          = t * (cabs (h.coeff (n + 1)) * s₀ ^ (n + 1)) * t ^ n := by ring
        _ ≤ t * (cabs (h.coeff (n + 1)) * s₀ ^ (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left htn hX
        _ = t * (cabs (h.coeff (n + 1)) * s₀ ^ (n + 1)) := mul_one _
  have hbound : ∀ N, partialSum (fun n => cabs (h.coeff n) * (t * s₀) ^ n) N ≤ t * V :=
    fun N => by
      calc partialSum (fun n => cabs (h.coeff n) * (t * s₀) ^ n) N
          ≤ ∑ n ∈ range N, t * (cabs (h.coeff n) * s₀ ^ n) := sum_le_sum fun n _ => hterm n
        _ = t * partialSum (fun n => cabs (h.coeff n) * s₀ ^ n) N := (mul_sum _ _ _).symm
        _ ≤ t * V := mul_le_mul_of_nonneg_left (hV.partialSum_le hc0 N) ht.le
  obtain ⟨v, hv⟩ := rconverges_of_bdd (fun n => mul_nonneg (cabs_nonneg _)
    (pow_nonneg (by positivity) n)) hbound
  exact ⟨t * s₀, by positivity, by nlinarith only [ht1, hs₀], v,
    (hv.le_of_partialSum_le hbound).trans htV, hv⟩

/-- **Composites of analytic functions** (p. 69): if $g$ is analytic at $z_0$ and $f$ is
analytic at $w_0 = g(z_0)$, then $f \circ g$ is analytic at $z_0$.

Lang: write $g(z) = w_0 + \sum_{n \ge 1} b_n(z - z_0)^n$ and $f(w) = \sum a_n(w - w_0)^n$.
Then $g(z) - w_0$ is a power series $h(z - z_0)$ without constant term, "so that Theorem
3.4 applies: we can substitute to get the power series representation for $f(g(z))$". To
apply it we need $s > 0$ with $\sum \lvert b_n\rvert s^n$ inside the disc of $f$, which
the previous lemma provides. -/
theorem AnalyticAt'.comp {f g : C → C} {z₀ : C} (hg : AnalyticAt' g z₀)
    (hf : AnalyticAt' f (g z₀)) : AnalyticAt' (fun z => f (g z)) z₀ := by
  obtain ⟨G, rG, hrG, hG, hgG⟩ := hg
  obtain ⟨F, rF, hrF, hF, hfF⟩ := hf
  -- `G = g(z₀) + h` with `h` of constant term `0`
  set h : FPS C := ⟨fun n => if n = 0 then 0 else G.coeff n⟩ with hh_def
  have h0 : h.coeff 0 = 0 := rfl
  have hGz : G.coeff 0 = g z₀ := by
    rw [hgG z₀ (by rw [sub_self, cabs_zero]; exact hrG), sub_self, eval_zero]
  have hGsplit : G = single 0 (g z₀) + h := by
    ext n
    rw [coeff_add, coeff_single]
    change _ = _ + if n = 0 then 0 else G.coeff n
    split_ifs with hn
    · rw [hn, hGz, add_zero]
    · rw [zero_add]
  -- `h` converges absolutely at `s₀ = rG / 2`
  have hs₀ : 0 < rG / 2 := by positivity
  have hcs₀ : cabs (((rG / 2 : ℝ)) : C) = rG / 2 := cabs_ofReal_of_nonneg hs₀.le
  have hGs₀ := (absConvAt_iff _ _).mp (hG _ (by rw [hcs₀]; linarith only [hrG]))
  rw [hcs₀] at hGs₀
  have hhs₀ : RConverges (fun n => cabs (h.coeff n) * (rG / 2) ^ n) :=
    rconverges_of_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs₀.le n))
      (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs₀.le n)) hGs₀ (N := 0)
      fun n _ => by
        change cabs (if n = 0 then 0 else G.coeff n) * _ ≤ _
        split_ifs
        · rw [cabs_zero, zero_mul]
          exact mul_nonneg (cabs_nonneg _) (pow_nonneg hs₀.le n)
        · exact le_rfl
  -- choose `s` so that `∑ |bₙ| sⁿ ≤ ρ = rF / 2`
  have hρ : 0 < rF / 2 := by positivity
  obtain ⟨s, hs, hss₀, v, hvρ, hv⟩ := exists_small_radius h0 hs₀ hhs₀ hρ
  have hcρ : cabs (((rF / 2 : ℝ)) : C) = rF / 2 := cabs_ofReal_of_nonneg hρ.le
  have hFρ : AbsConvAt F.coeff ((rF / 2 : ℝ) : C) := hF _ (by rw [hcρ]; linarith only [hrF])
  refine ⟨F.comp h, s, hs, fun w hw =>
    (comp_converges h0 hρ hFρ hs hv hvρ w hw.le).1, fun z hz => ?_⟩
  have hzG : cabs (z - z₀) < rG := by linarith only [hz, hss₀, hrG]
  -- `g(z) = w₀ + h(z - z₀)`, and `|h(z - z₀)| ≤ v ≤ ρ`
  have hhz : AbsConvAt h.coeff (z - z₀) := by
    refine absConv_of_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le n)) ⟨v, hv⟩
      (N := 0) fun n _ => ?_
    rw [cabs_term]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cabs_nonneg _) hz.le n)
      (cabs_nonneg _)
  have hgz : g z = g z₀ + h.eval (z - z₀) := by
    have hsingle := absConvAt_smul (absConvAt_T_pow (C := C) 0 (z - z₀)).1 (g z₀)
    rw [← single_eq_smul_T_pow, (absConvAt_T_pow (C := C) 0 (z - z₀)).2, pow_zero,
      mul_one] at hsingle
    rw [hgG z hzG, hGsplit, (absConvAt_add hsingle.1 hhz).2, hsingle.2]
  have hhzv : cabs (h.eval (z - z₀)) ≤ v :=
    cabs_le_of_sumsTo (sumsTo_eval hhz) fun N => (sum_le_sum fun n _ => by
      rw [cabs_term]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cabs_nonneg _) hz.le n)
        (cabs_nonneg _)).trans
      (hv.partialSum_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le n)) N)
  change f (g z) = _
  rw [hfF (g z) (by rw [hgz, add_sub_cancel_left]; linarith only [hhzv, hvρ, hrF]), hgz,
    add_sub_cancel_left, (comp_converges h0 hρ hFρ hs hv hvρ (z - z₀) hz.le).2]

/-! ## Theorem 4.1 (pp. 69–70)

"The next theorem, although easy to prove, requires being stated. It gives us in practice
a way of finding a power series expansion for a function at a point." -/

omit [LangComplex C] in
/-- $\lvert m\rvert = m$ for a natural number $m$. -/
theorem cabs_natCast' [LangComplex C] (m : ℕ) : cabs (m : C) = m := by
  rw [← algebraMap.coe_natCast (R := ℝ), cabs_ofReal_of_nonneg (Nat.cast_nonneg m)]

/-- **Theorem 4.1** (p. 69). Let $f(z) = \sum a_nz^n$ be a power series converging
absolutely on the disc $D(0, r)$ (for instance, of radius of convergence $r$). Then $f$ is
analytic on $D(0, r)$.

Lang's proof. Let $\lvert z_0\rvert < r$, and $s$ with $\lvert z_0\rvert + s \le r$. Writing
$z = z_0 + (z - z_0)$ and expanding $z^n$ by the binomial theorem,
$$f(z) = \sum_{n=0}^\infty a_n\Bigl(\sum_{k=0}^n \binom{n}{k} z_0^{n-k}(z - z_0)^k\Bigr).$$
If $\lvert z - z_0\rvert < s$, then $\lvert z_0\rvert + \lvert z - z_0\rvert < r$, so
$\sum \lvert a_n\rvert(\lvert z_0\rvert + \lvert z - z_0\rvert)^n$ converges: the double
series converges absolutely, and we can interchange the order of summation, to get
$$f(z) = \sum_{k=0}^\infty \Bigl[\sum_{n=k}^\infty a_n\binom{n}{k} z_0^{n-k}\Bigr]
(z - z_0)^k,$$
which converges absolutely also. -/
theorem analyticOn_disc {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) :
    AnalyticOn' F.eval (disc 0 r) := by
  intro z₀ hz₀
  have hz₀r : cabs z₀ < r := by
    have := mem_disc.mp hz₀
    rwa [sub_zero] at this
  set s := r - cabs z₀ with hs_def
  have hs : 0 < s := by linarith only [hz₀r]
  -- the double series at `w = z - z₀`
  set x : C → ℕ → ℕ → C := fun w n k => F.coeff n * (n.choose k : C) * z₀ ^ (n - k) * w ^ k
  have hx0 : ∀ w n k, n < k → x w n k = 0 := fun w n k h => by
    simp only [x, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero, zero_mul]
  have hrow : ∀ w n, ∑ k ∈ range (n + 1), x w n k = F.coeff n * (w + z₀) ^ n := fun w n => by
    rw [add_pow, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [x]; ring
  have hrowabs : ∀ w n, ∑ k ∈ range (n + 1), cabs (x w n k) =
      cabs (F.coeff n) * (cabs w + cabs z₀) ^ n := fun w n => by
    rw [add_pow, mul_sum]
    exact sum_congr rfl fun k _ => by
      simp only [x, cabs_mul, cabs_pow, cabs_natCast']
      ring
  -- for `|w| < s`, the hypotheses of the interchange
  have hdouble : ∀ w, cabs w < s →
      (∀ k, AbsConv (fun n => x w n k)) ∧ ∃ c : ℕ → C,
        (∀ k, SumsTo (fun n => x w n k) (c k)) ∧ AbsConv c ∧ SumsTo c (F.eval (w + z₀)) := by
    intro w hw
    have ht : 0 ≤ cabs w + cabs z₀ := add_nonneg (cabs_nonneg _) (cabs_nonneg _)
    have hY := (absConvAt_iff _ _).mp
      (hF (((cabs w + cabs z₀ : ℝ)) : C) (by rw [cabs_ofReal_of_nonneg ht]; linarith only [hw]))
    rw [cabs_ofReal_of_nonneg ht] at hY
    obtain ⟨Y, hY⟩ := hY
    have hwz : cabs (w + z₀) < r := (triangle w z₀).trans_lt (by linarith only [hw])
    have hW := sumsTo_eval (hF _ hwz)
    refine interchange (hx0 w) (Y := Y) ?_ ?_
    · rw [funext (hrowabs w)]; exact hY
    · rw [funext (hrow w)]; exact hW
  -- the new coefficients `bₖ = ∑ₙ aₙ (n choose k) z₀ⁿ⁻ᵏ`, from the columns at `w = s / 2`
  set t := s / 2 with ht_def
  have ht : 0 < t := by positivity
  have hct : cabs ((t : ℝ) : C) = t := cabs_ofReal_of_nonneg ht.le
  have hbconv : ∀ k, AbsConv (fun n => F.coeff n * (n.choose k : C) * z₀ ^ (n - k)) := by
    intro k
    obtain ⟨A, hA⟩ := (hdouble (t : C) (by rw [hct, ht_def]; linarith only [hs])).1 k
    have htk : 0 ≤ (t ^ k)⁻¹ := by positivity
    refine absConv_of_le (fun n => mul_nonneg htk (cabs_nonneg _)) ⟨_, hA.const_mul htk⟩
      (N := 0) fun n _ => ?_
    have hxt : cabs (x (t : C) n k) =
        cabs (F.coeff n * (n.choose k : C) * z₀ ^ (n - k)) * t ^ k := by
      simp only [x]
      rw [cabs_mul _ ((t : C) ^ k), cabs_pow, hct]
    change _ ≤ (t ^ k)⁻¹ * cabs (x (t : C) n k)
    rw [hxt, mul_comm (cabs _), ← mul_assoc, inv_mul_cancel₀ (pow_pos ht k).ne', one_mul]
  have hb : ∀ k, SumsTo (fun n => F.coeff n * (n.choose k : C) * z₀ ^ (n - k))
      (seriesSum (fun n => F.coeff n * (n.choose k : C) * z₀ ^ (n - k))) := fun k => by
    obtain ⟨v, hv⟩ := AbsConv.converges (hbconv k)
    rw [hv.seriesSum_eq]
    exact hv
  set b : ℕ → C := fun k => seriesSum (fun n => F.coeff n * (n.choose k : C) * z₀ ^ (n - k))
  -- for `|w| < s`, the columns are `bₖ wᵏ`, and their sum is `f(z₀ + w)`
  have hB : ∀ w, cabs w < s → AbsConvAt (⟨b⟩ : FPS C).coeff w ∧
      (⟨b⟩ : FPS C).eval w = F.eval (w + z₀) := by
    intro w hw
    obtain ⟨-, c, hc, hcabs, hcW⟩ := hdouble w hw
    have hck : ∀ k, c k = b k * w ^ k := fun k => by
      refine SeqLim.unique (hc k) ?_
      have h := (hb k).const_mul (w ^ k)
      have he : (fun n => w ^ k * (F.coeff n * (n.choose k : C) * z₀ ^ (n - k))) =
          fun n => x w n k := funext fun n => by simp only [x]; ring
      rw [he] at h
      rw [mul_comm]
      exact h
    have hce : c = fun k => (⟨b⟩ : FPS C).coeff k * w ^ k := funext hck
    rw [hce] at hcabs hcW
    exact ⟨hcabs, eval_eq hcW⟩
  refine ⟨⟨b⟩, s, hs, fun w hw => (hB w hw).1, fun z hz => ?_⟩
  rw [(hB _ hz).2, sub_add_cancel]

/-- **Remark** (p. 71). "Making a translation": if $f(z) = \sum a_n(z - z_0)^n$ with the
series converging absolutely for $\lvert z - z_0\rvert < r$, then $f$ is analytic on the
disc $D(z_0, r)$. Apply Theorem 4.1 at $z_1 - z_0$. -/
theorem analyticOn_disc_translate {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ}
    (hF : F.AbsConvOn r) (hf : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) :
    AnalyticOn' f (disc z₀ r) := by
  intro z₁ hz₁
  have hz₁r : cabs (z₁ - z₀) < r := mem_disc.mp hz₁
  obtain ⟨B, s, hs, hB, hFB⟩ := analyticOn_disc hF (z₁ - z₀) (by
    rw [mem_disc, sub_zero]; exact hz₁r)
  refine ⟨B, min s (r - cabs (z₁ - z₀)), lt_min hs (by linarith only [hz₁r]),
    fun w hw => hB w (hw.trans_le (min_le_left _ _)), fun z hz => ?_⟩
  have hzr : cabs (z - z₀) < r := by
    have h1 := cabs_le_cabs_sub_add (z - z₀) (z₁ - z₀)
    rw [sub_sub_sub_cancel_right] at h1
    linarith only [h1, hz.trans_le (min_le_right _ _)]
  have hzs : cabs (z - z₀ - (z₁ - z₀)) < s := by
    rw [sub_sub_sub_cancel_right]
    exact hz.trans_le (min_le_left _ _)
  rw [hf z hzr, hFB (z - z₀) hzs, sub_sub_sub_cancel_right]

/-! The exponential, sine and cosine series converge absolutely on every disc, so by
Theorem 4.1 they are analytic on all of $\mathbb C$. -/

/-- **Example: $\exp$ is analytic everywhere.** -/
theorem analyticOn_expS (r : ℝ) : AnalyticOn' (expS : FPS C).eval (disc 0 r) :=
  analyticOn_disc fun z _ => absConvAt_expS z

/-! ## Example: $z^2/(z + 2)$ at $z_0 = 1$ (pp. 70–71)

"Let us find the terms of order $\le 3$ in the power series expansion of the function
$f(z) = z^2/(z + 2)$ at the point $z_0 = 1$." With $w = z - 1$: $z^2 = 1 + 2w + w^2$ and
$z + 2 = 3 + w$. By the rules above, the expansion of $f$ at $1$ is $(1 + 2T + T^2)\,g$,
where $g$ is the formal inverse of $3 + T$. Working mod $T^4$, as Lang does, we compute
its first four coefficients (listed from $T^0$). -/

omit [LangComplex C] in
/-- **Example: $z^2/(z + 2)$ at $1$** (p. 71):
$$\frac{z^2}{z + 2} = \frac13\Bigl[1 + \frac53(z - 1) + \frac49(z - 1)^2 -
\frac{4}{27}(z - 1)^3\Bigr] + \cdots.$$
First $1/(3 + T) \equiv \frac13(1 - \frac13T + \frac19T^2 - \frac1{27}T^3)$, which we check
by multiplying out (`ModT.inverse`, §1), then multiply by $1 + 2T + T^2$. -/
theorem expansion_sq_div {g : FPS C}
    (hg : FPS.ofReal (fun n => [3, 1].getD n 0) * g = 1) :
    FPS.ofReal (fun n => [1, 2, 1].getD n 0) * g ≡
      FPS.ofReal (fun n => [1 / 3, 5 / 9, 4 / 27, -4 / 81].getD n 0) [modT 4] := by
  have hinv : g ≡ FPS.ofReal (fun n => [1 / 3, -1 / 9, 1 / 27, -1 / 81].getD n 0) [modT 4] := by
    refine ModT.inverse hg fun n hn => ?_
    rw [FPS.ofReal_mul, coeff_one]
    simp only [FPS.ofReal]
    interval_cases n <;> norm_num [Finset.sum_range_succ]
  refine ((ModT.refl 4 _).mul hinv).trans fun n hn => ?_
  rw [FPS.ofReal_mul]
  simp only [FPS.ofReal]
  interval_cases n <;> norm_num [Finset.sum_range_succ]

/-! Lang's exercises for this section (more expansions of this kind) are not formalized
yet.

## Mathlib's view

Mathlib's `AnalyticAt 𝕜 f z₀` asks for a power series with positive radius of convergence
that sums to $f$ near $z_0$ (`HasFPowerSeriesAt`); Theorem 4.1 is
`HasFPowerSeriesOnBall.analyticAt_of_mem`, and the rules for sums, products and
composites are `AnalyticAt.add`, `AnalyticAt.mul`, `AnalyticAt.comp`. -/

example {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => f w * g w) z :=
  hf.mul hg

example {f g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f (g z)) :
    AnalyticAt ℂ (fun w => f (g w)) z :=
  hf.comp hg

end Nancago.Lang.ComplexAnalysis.Ch02

end
