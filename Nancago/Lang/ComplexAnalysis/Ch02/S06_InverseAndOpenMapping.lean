module

public import Nancago.Lang.ComplexAnalysis.Ch02.S05_DifferentiationOfPowerSeries

/-!
# Chapter II, §6. The Inverse and Open Mapping Theorems

*Lang, Complex Analysis, pp. 76–83.*

A power series $f(T) = a_1T + a_2T^2 + \cdots$ with $a_1 \neq 0$ has an inverse for
composition, $f(g(T)) = T$, found coefficient by coefficient; if $f$ converges, so does
$g$ (Theorem 6.1). So an analytic function with $f'(z_0) \neq 0$ is invertible near
$z_0$, with an analytic inverse. Where $f'(z_0) = 0$, $f$ is still, in a suitable
coordinate, a power $w \mapsto a_0 + w^m$ (Theorem 6.3), and so it maps open sets to open
sets unless it is constant nearby (Theorem 6.2, the open mapping theorem). An injective
analytic function is therefore an analytic isomorphism onto its image (Theorem 6.4).

| Lang | here |
|---|---|
| $f : U \to V$ is an analytic isomorphism, with inverse $g$ | `IsAnalyticIso f g U V` |
| $f$ is a local analytic isomorphism at $z_0$ | `IsLocalAnalyticIso f z₀` |
| the formal inverse $g$ of $f$, with $f(g(T)) = T$ | `compInv f` |
| $f$ is an open mapping on $U$ | `IsOpenMapping f U` |
| $\varphi$ in Theorem 6.3 | `ψ` (in Lean, `φ` is Euler's totient function) |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex FPS

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: substituting into a series, one coefficient at a time

Lang finds the formal inverse from the equations satisfied by its coefficients. We use
these facts about substitution (§1): substituting $T$ changes nothing, and in the
coefficient of $T^n$ in $f(g)$, the coefficient $b_n$ of $g$ appears only through the term
$a_1g$. -/

namespace FPS

section

variable {R : Type*} [CommRing R]

/-- $f(T) = f$. -/
theorem comp_T (f : FPS R) : f.comp T = f := by
  ext n
  simp only [comp, coeff_sum, coeff_smul, T_pow, coeff_single]
  rw [sum_eq_single n (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- $T(h) = h$, for $h$ without constant term. -/
theorem T_comp {h : FPS R} (h0 : h.coeff 0 = 0) : (T : FPS R).comp h = h := by
  ext n
  simp only [comp, coeff_sum, coeff_smul]
  rcases n with _ | n
  · simp [T, coeff_single, h0]
  · rw [sum_eq_single 1 (fun k _ hk => by simp [T, coeff_single, hk]) (by simp)]
    simp [T, coeff_single]

/-- The part of $g$ below $T^n$: $b_0 + b_1T + \cdots + b_{n-1}T^{n-1}$. -/
def cut (n : ℕ) (g : FPS R) : FPS R := ⟨fun j => if j < n then g.coeff j else 0⟩

/-- $g \equiv G \pmod{T^n}$ for the part $G$ of $g$ below $T^n$. -/
theorem cut_modT (n : ℕ) (g : FPS R) : g ≡ cut n g [modT n] := fun j hj => by
  simp [cut, hj]

omit [CommRing R] in
/-- Congruence mod $T^N$ implies congruence mod $T^M$ for $M \le N$. -/
theorem ModT.mono {N M : ℕ} {f g : FPS R} (h : f ≡ g [modT N]) (hMN : M ≤ N) :
    f ≡ g [modT M] := fun n hn => h n (hn.trans_le hMN)

/-- For $k \ge 2$, the coefficient of $T^n$ in $g^k$ does not involve $b_n$: if
$g \equiv G \pmod{T^n}$, both without constant term, then
$g^k \equiv G^k \pmod{T^{n+1}}$. Indeed $g^k - G^k = (g - G)\sum_{i<k} g^iG^{k-1-i}$ is
a product of a factor divisible by $T^n$ and one divisible by $T^{k-1}$. -/
theorem pow_modT_succ {g G : FPS R} (g0 : g.coeff 0 = 0) (G0 : G.coeff 0 = 0) {n : ℕ}
    (hgG : g ≡ G [modT n]) {k : ℕ} (hk : 2 ≤ k) : g ^ k ≡ G ^ k [modT n + 1] := by
  have hd : g - G ≡ 0 [modT n] := fun j hj => by
    rw [coeff_sub, hgG j hj, sub_self, coeff_zero]
  have hs : ∑ i ∈ range k, g ^ i * G ^ (k - 1 - i) ≡ 0 [modT k - 1] := by
    have := ModT.sum (range k) (t₂ := fun _ => (0 : FPS R)) fun i hi => by
      have h := (pow_modT_zero g0 i).zero_mul_zero (pow_modT_zero G0 (k - 1 - i))
      have hik : i + (k - 1 - i) = k - 1 := by have := mem_range.mp hi; omega
      rwa [hik] at h
    rwa [sum_const_zero] at this
  have hprod := (hs.zero_mul_zero hd).mono (show n + 1 ≤ k - 1 + n by omega)
  rw [geom_sum₂_mul] at hprod
  intro j hj
  have := hprod j hj
  rwa [coeff_sub, coeff_zero, sub_eq_zero] at this

/-- The coefficient of $T^n$, $n \ge 1$, in $f(g)$, for $g$ without constant term:
$$f(g)_n = a_1b_n + f(G)_n,$$
with $G = b_1T + \cdots + b_{n-1}T^{n-1}$ the part of $g$ below $T^n$. -/
theorem coeff_comp_eq {f g : FPS R} (g0 : g.coeff 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    (f.comp g).coeff n = f.coeff 1 * g.coeff n + (f.comp (cut n g)).coeff n := by
  have G0 : (cut n g).coeff 0 = 0 := by simp [cut, g0]
  simp only [comp, coeff_sum, coeff_smul]
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ n + 1 by omega),
    ← sum_range_add_sum_Ico (fun k => f.coeff k * ((cut n g) ^ k).coeff n)
      (show 2 ≤ n + 1 by omega)]
  have hI : ∀ k ∈ Ico 2 (n + 1), f.coeff k * (g ^ k).coeff n =
      f.coeff k * ((cut n g) ^ k).coeff n := fun k hk => by
    rw [pow_modT_succ g0 G0 (cut_modT n g) (mem_Ico.mp hk).1 n (Nat.lt_succ_self n)]
  rw [sum_congr rfl hI]
  simp [sum_range_succ, coeff_one, cut, show n ≠ 0 by omega]

/-- The coefficient of $T$ in $f(g)$ is $a_1b_1$. -/
theorem coeff_one_comp (f g : FPS R) : (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  simp [comp, sum_range_succ, coeff_add, coeff_smul, coeff_one]

end

end FPS

/-! ## Appendix: open sets, and analytic functions near a point

Facts from Chapter I and §4–§5 in the form used below. -/

theorem mem_disc_zero {z : C} {r : ℝ} : z ∈ disc 0 r ↔ cabs z < r := by
  rw [mem_disc, sub_zero]

/-- An open disc is open (I §4). -/
theorem isOpenSet_disc (c : C) (r : ℝ) : IsOpenSet (disc c r) := fun z hz =>
  ⟨r - cabs (z - c), by have := mem_disc.mp hz; linarith only [this], fun w hw => by
    have h1 := mem_disc.mp hw
    rw [mem_disc]
    linarith only [dist_triangle w z c, h1]⟩

/-- The intersection of two open sets is open. -/
theorem isOpenSet_inter {S S' : Set C} (hS : IsOpenSet S) (hS' : IsOpenSet S') :
    IsOpenSet {z | z ∈ S ∧ z ∈ S'} := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨ρ, hρ, hρS⟩ := hS z hz
  obtain ⟨ρ', hρ', hρS'⟩ := hS' z hz'
  refine ⟨min ρ ρ', lt_min hρ hρ', fun w hw => ⟨hρS ?_, hρS' ?_⟩⟩
  · exact mem_disc.mpr ((mem_disc.mp hw).trans_le (min_le_left _ _))
  · exact mem_disc.mpr ((mem_disc.mp hw).trans_le (min_le_right _ _))

/-- A translate $\{z : z - c \in S\}$ of an open set is open. -/
theorem isOpenSet_translate {S : Set C} (hS : IsOpenSet S) (c : C) :
    IsOpenSet {z | z - c ∈ S} := fun z hz => by
  obtain ⟨ρ, hρ, hρS⟩ := hS _ hz
  refine ⟨ρ, hρ, fun w hw => hρS ?_⟩
  rw [mem_disc, sub_sub_sub_cancel_right]
  exact mem_disc.mp hw

/-- The points of an open set $V$ at which $g$ takes values in an open set $S$ form an open
set, if $g$ is continuous at each point of $V$. -/
theorem isOpenSet_preimage {V S : Set C} {g : C → C} (hV : IsOpenSet V)
    (hg : ∀ w ∈ V, ContinuousAt' g Set.univ w) (hS : IsOpenSet S) :
    IsOpenSet {w | w ∈ V ∧ g w ∈ S} := by
  rintro w ⟨hw, hgw⟩
  obtain ⟨ρ, hρ, hρS⟩ := hS _ hgw
  obtain ⟨δ, hδ, hgδ⟩ := hg w hw ρ hρ
  obtain ⟨η, hη, hηV⟩ := hV w hw
  refine ⟨min δ η, lt_min hδ hη, fun z hz => ⟨hηV ?_, hρS ?_⟩⟩
  · exact mem_disc.mpr ((mem_disc.mp hz).trans_le (min_le_right _ _))
  · exact mem_disc.mpr (hgδ z (Set.mem_univ z) ((mem_disc.mp hz).trans_le (min_le_left _ _)))

/-- If $f(z) = \sum a_n(z - z_0)^n$ near $z_0$, then $f'(z_0) = a_1$ (Theorem 5.1). -/
theorem hasDeriv_coeff_one {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) :
    HasDeriv f z₀ (F.coeff 1) := by
  have h := hasDeriv_eval hF (z := z₀ - z₀) (by rw [sub_self, cabs_zero]; exact hr)
  rw [sub_self, eval_zero] at h
  have h' := hasDeriv_congr (hasDeriv_comp_sub (z := z₀) (by rw [sub_self]; exact h)) hr
    fun w hw => (hfF w hw).symm
  simpa [FPS.derived] using h'

/-- An analytic function is continuous (it is differentiable, §5). -/
theorem AnalyticAt'.continuousAt {f : C → C} {z₀ : C} (hf : AnalyticAt' f z₀) :
    ContinuousAt' f Set.univ z₀ := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  exact (hasDeriv_coeff_one hr hF hfF).continuousAt _

/-- Analyticity at a point depends only on the values near it. -/
theorem AnalyticAt'.congr {f g : C → C} {z₀ : C} (hf : AnalyticAt' f z₀) {η : ℝ} (hη : 0 < η)
    (hfg : ∀ z, cabs (z - z₀) < η → f z = g z) : AnalyticAt' g z₀ := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  refine ⟨F, min r η, lt_min hr hη, fun z hz => hF z (hz.trans_le (min_le_left _ _)),
    fun z hz => ?_⟩
  rw [← hfg z (hz.trans_le (min_le_right _ _)), hfF z (hz.trans_le (min_le_left _ _))]

/-- If $h$ is analytic at $w - d$, then $z \mapsto c + h(z - d)$ is analytic at $w$: add
$c$ to the constant term of the expansion. -/
theorem AnalyticAt'.translate {h : C → C} {w : C} (c d : C) (hh : AnalyticAt' h (w - d)) :
    AnalyticAt' (fun z => c + h (z - d)) w := by
  obtain ⟨H, ρ, hρ, hH, hhH⟩ := hh
  have hc : ∀ z, cabs z < ρ → AbsConvAt (c • 1 + H).coeff z ∧
      (c • 1 + H).eval z = c + H.eval z := fun z hz => by
    have h1 := absConvAt_smul (absConvAt_one z).1 c
    have h2 := absConvAt_add h1.1 (hH z hz)
    rw [h2.2, h1.2, (absConvAt_one z).2, mul_one]
    exact ⟨h2.1, rfl⟩
  refine ⟨c • 1 + H, ρ, hρ, fun z hz => (hc z hz).1, fun z hz => ?_⟩
  have hz' : cabs (z - d - (w - d)) < ρ := by rwa [sub_sub_sub_cancel_right]
  change c + h (z - d) = _
  rw [hhH _ hz', sub_sub_sub_cancel_right, (hc _ hz).2]

/-- $T$ has the value $z$ at $z$. -/
theorem eval_T (z : C) : (T : FPS C).eval z = z := by
  have h := (absConvAt_T_pow 1 z).2
  rwa [pow_one, pow_one] at h

/-- Removing the constant term: $f - a_0$ converges where $f$ does, with values
$f(w) - a_0$. -/
theorem absConvAt_sub_const {F : FPS C} {w : C} (hF : AbsConvAt F.coeff w) :
    AbsConvAt (F - F.coeff 0 • 1).coeff w ∧
      (F - F.coeff 0 • 1).eval w = F.eval w - F.coeff 0 := by
  have h1 := absConvAt_smul (absConvAt_one w).1 (F.coeff 0)
  have h2 := absConvAt_sub hF h1.1
  rw [h2.2, h1.2, (absConvAt_one w).2, mul_one]
  exact ⟨h2.1, rfl⟩

/-- A series whose coefficients $a_n$, $n \ge 1$, all vanish is the constant $a_0$. -/
theorem eval_eq_coeff_zero {F : FPS C} (hF : ∀ n, 1 ≤ n → F.coeff n = 0) (w : C) :
    F.eval w = F.coeff 0 := by
  have hc : F = F.coeff 0 • 1 := by
    ext n
    rw [coeff_smul, coeff_one]
    rcases n with _ | n
    · simp
    · rw [hF (n + 1) (Nat.le_add_left 1 n)]; simp
  conv_lhs => rw [hc]
  rw [(absConvAt_smul (absConvAt_one w).1 _).2, (absConvAt_one w).2, mul_one]

/-- A positive whole number is $\neq 0$ in $\mathbb C$. -/
theorem natCast_ne_zero' {n : ℕ} (hn : n ≠ 0) : (n : C) ≠ 0 := fun h => by
  have := congrArg cabs h
  rw [cabs_natCast', cabs_zero] at this
  exact hn (by exact_mod_cast this)

/-- For $m \ge 2$, $\zeta = e^{2\pi i/m} \neq 1$: the roots of unity $\zeta^0$ and $\zeta^1$
are distinct (I §3). -/
theorem zeta_ne_one {m : ℕ} (hm : 2 ≤ m) : (zeta m : C) ≠ 1 := by
  intro h
  have h01 := nthRoot_eq_mul_zeta_pow (C := C) m 0 0
  have h11 := nthRoot_eq_mul_zeta_pow (C := C) m 1 0
  rw [pow_zero] at h01
  rw [pow_one, h] at h11
  have := nthRoot_injective (C := C) (by omega) 0 (by omega) (by omega) (h01.trans h11.symm)
  omega

/-! ## Appendix: an estimate for Theorem 6.1 (b)

The bound on the coefficients of the inverse series rests on the inequality
$$\sum_{i + j = n} \frac{1}{i^2j^2} \le \frac{8}{n^2},$$
where terms with $i = 0$ or $j = 0$ count as $0$ (as they do in Lean, where $1/0 = 0$). The
reason: $\frac{1}{ij} = \frac1n\bigl(\frac1i + \frac1j\bigr)$, so
$\frac{1}{i^2j^2} \le \frac{2}{n^2}\bigl(\frac1{i^2} + \frac1{j^2}\bigr)$, and
$\sum 1/i^2 \le 2$. -/

/-- As in the proof of Theorem 3.3: if $f$ converges, then for any constant $u$ there is
$A > 0$ with $\lvert ua_k\rvert \le A^k$ for all $k \ge 1$ ("we can omit a constant $C$
in front of $A^n$ by picking $A$ sufficiently large", p. 78). -/
theorem exists_coeff_le_pow {f : FPS C} (hfc : IsConvergentPS f.coeff) (u : C) :
    ∃ A > 0, ∀ k, cabs (u * f.coeff (k + 1)) ≤ A ^ (k + 1) := by
  obtain ⟨s, hs, hfs⟩ := exists_absConvAt_of_isConvergentPS hfc
  have hfs' := (absConvAt_iff _ _).mp hfs
  rw [cabs_ofReal_of_nonneg hs.le] at hfs'
  obtain ⟨L, hL⟩ := hfs'
  have hterm : ∀ k, cabs (f.coeff k) * s ^ k ≤ L :=
    hL.term_le fun k => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le k)
  set M := max (cabs u * L) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨M / s, div_pos (by linarith only [hM1]) hs, fun k => ?_⟩
  have hsk : 0 < s ^ (k + 1) := pow_pos hs _
  have h1 : cabs (f.coeff (k + 1)) ≤ L / s ^ (k + 1) := by
    rw [le_div_iff₀ hsk]; exact hterm (k + 1)
  have h2 : cabs u * L ≤ M ^ (k + 1) :=
    (le_max_left _ _).trans (le_self_pow₀ hM1 (Nat.succ_ne_zero k))
  rw [cabs_mul, div_pow, le_div_iff₀ hsk]
  calc cabs u * cabs (f.coeff (k + 1)) * s ^ (k + 1)
      ≤ cabs u * (L / s ^ (k + 1)) * s ^ (k + 1) := by
        gcongr
        exact cabs_nonneg u
    _ = cabs u * L := by field_simp
    _ = _ := rfl
    _ ≤ M ^ (k + 1) := h2

/-- $\sum_{i \le n} 1/i^2 \le 2$ (Mathlib's `sum_Ioo_inv_sq_le`). -/
theorem sum_inv_sq_le (n : ℕ) : ∑ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  rw [range_eq_Ico, ← Finset.insert_left_Ioo (Nat.succ_pos n), sum_insert (by simp)]
  norm_num at h ⊢
  exact h

/-- $\sum_{i + j = n} 1/(i^2j^2) \le 8/n^2$. -/
theorem sum_inv_sq_mul_le (n : ℕ) :
    ∑ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤ 8 * ((n : ℝ) ^ 2)⁻¹ := by
  have hterm : ∀ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      2 * ((n : ℝ) ^ 2)⁻¹ * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro i hi
    have hin : i ≤ n := by have := mem_range.mp hi; omega
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        inv_zero, zero_mul, zero_add]
      positivity
    rcases Nat.eq_zero_or_pos (n - i) with hj | hj0
    · rw [hj]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        inv_zero, mul_zero, add_zero]
      positivity
    have hn : (n : ℝ) = i + ((n - i : ℕ) : ℝ) := by rw [Nat.cast_sub hin]; ring
    have ha : (0 : ℝ) < i := Nat.cast_pos.mpr hi0
    have hb : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr hj0
    rw [hn]
    set a : ℝ := (i : ℝ)
    set b : ℝ := ((n - i : ℕ) : ℝ)
    simp only [inv_eq_one_div]
    have h : 2 * (1 / (a + b) ^ 2) * (1 / a ^ 2 + 1 / b ^ 2) - 1 / a ^ 2 * (1 / b ^ 2) =
        (a - b) ^ 2 / ((a + b) ^ 2 * a ^ 2 * b ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (a - b) ^ 2 / ((a + b) ^ 2 * a ^ 2 * b ^ 2) := by positivity
    linarith only [h, this]
  have hrefl : ∑ i ∈ range (n + 1), (((n - i : ℕ) : ℝ) ^ 2)⁻¹ =
      ∑ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹ := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 3
    omega
  calc _ ≤ ∑ i ∈ range (n + 1),
        2 * ((n : ℝ) ^ 2)⁻¹ * (((i : ℝ) ^ 2)⁻¹ + (((n - i : ℕ) : ℝ) ^ 2)⁻¹) := sum_le_sum hterm
    _ = 2 * ((n : ℝ) ^ 2)⁻¹ * (2 * ∑ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹) := by
        rw [← mul_sum, sum_add_distrib, hrefl]
        ring
    _ ≤ 2 * ((n : ℝ) ^ 2)⁻¹ * (2 * 2) := by
        gcongr
        exact sum_inv_sq_le n
    _ = 8 * ((n : ℝ) ^ 2)⁻¹ := by ring

/-- The weights $\gamma K^n/n^2$ (zero at $n = 0$), as a real power series. -/
noncomputable def weight (γ K : ℝ) : FPS ℝ := ⟨fun n => γ * K ^ n * ((n : ℝ) ^ 2)⁻¹⟩

theorem weight_nonneg {γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K) : Nonneg (weight γ K) :=
  fun n => by unfold weight; positivity

/-- The powers of the weight series obey the same kind of bound: the $n$-th coefficient of
its $(k+1)$-th power is at most $\gamma^{k+1}8^kK^n/n^2$. By induction on $k$, with the
inequality above. -/
theorem weight_pow_le {γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K) (k n : ℕ) :
    ((weight γ K) ^ (k + 1)).coeff n ≤ γ ^ (k + 1) * 8 ^ k * K ^ n * ((n : ℝ) ^ 2)⁻¹ := by
  induction k generalizing n with
  | zero => rw [pow_one]; simp [weight]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    calc ∑ i ∈ range (n + 1), ((weight γ K) ^ (k + 1)).coeff i * (weight γ K).coeff (n - i)
        ≤ ∑ i ∈ range (n + 1), (γ ^ (k + 1) * 8 ^ k * K ^ i * ((i : ℝ) ^ 2)⁻¹) *
            (γ * K ^ (n - i) * (((n - i : ℕ) : ℝ) ^ 2)⁻¹) :=
          sum_le_sum fun i _ => mul_le_mul (ih i) le_rfl (weight_nonneg hγ hK _)
            (by positivity)
      _ = γ ^ (k + 2) * 8 ^ k * K ^ n *
            ∑ i ∈ range (n + 1), ((i : ℝ) ^ 2)⁻¹ * (((n - i : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          have hKn : K ^ n = K ^ i * K ^ (n - i) := by
            rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.mp hi; omega)]
          rw [hKn]
          ring
      _ ≤ γ ^ (k + 2) * 8 ^ k * K ^ n * (8 * ((n : ℝ) ^ 2)⁻¹) := by
          gcongr
          exact sum_inv_sq_mul_le n
      _ = _ := by ring

/-! ## Analytic isomorphisms (p. 76)

Let $f$ be analytic on an open set $U$, with image $V = f(U)$. Lang calls $f$ an **analytic
isomorphism** if $V$ is open and there is an analytic $g : V \to U$ with
$f \circ g = \mathrm{id}_V$ and $g \circ f = \mathrm{id}_U$. As for the holomorphic
isomorphisms of I §5, we record the maps between $U$ and $V$ and the two compositions; then
$V = f(U)$. The word "inverse" now means the inverse for composition, not the reciprocal
$1/f$ of §1. -/

/-- An **analytic isomorphism** $f : U \to V$ (p. 76), with inverse $g$. -/
def IsAnalyticIso (f g : C → C) (U V : Set C) : Prop :=
  IsOpenSet U ∧ IsOpenSet V ∧ AnalyticOn' f U ∧ AnalyticOn' g V ∧
    (∀ z ∈ U, f z ∈ V) ∧ (∀ w ∈ V, g w ∈ U) ∧ (∀ z ∈ U, g (f z) = z) ∧ (∀ w ∈ V, f (g w) = w)

/-- $f$ is a **local analytic isomorphism**, or is **locally invertible**, at $z_0$
(p. 76): it is an analytic isomorphism on some open set containing $z_0$. -/
def IsLocalAnalyticIso (f : C → C) (z₀ : C) : Prop :=
  ∃ U V : Set C, ∃ g : C → C, z₀ ∈ U ∧ IsAnalyticIso f g U V

/-! ## Theorem 6.1 (a): the formal inverse (pp. 76–77)

"Let $f(T) = a_1T + $ higher terms be a formal power series with $a_1 \neq 0$. Then there
exists a unique power series $g(T)$ such that $f(g(T)) = T$. This power series also
satisfies $g(f(T)) = T$."

Lang writes $f(T) = a_1T - \sum_{n\ge2} a_nT^n$ for the sake of the signs in his estimate;
we keep $f(T) = \sum a_nT^n$ with $a_0 = 0$. The equations for the coefficients of
$g = b_1T + b_2T^2 + \cdots$ come from $f(g(T)) = T$: comparing coefficients of $T^n$,
$$a_1b_n + P_n(a_2, \ldots, a_n, b_1, \ldots, b_{n-1}) = \begin{cases}1 & n = 1,\\ 0 &
n > 1,\end{cases}$$
where $P_n$ is a polynomial. "Since $b_n$ appears linearly with coefficient $a_1 \neq 0$",
we can solve for $b_1, b_2, \ldots$ in turn. The polynomial $P_n$ is the coefficient of
$T^n$ in $f(G)$, with $G = b_1T + \cdots + b_{n-1}T^{n-1}$ (the appendix), so the
recursion reads $b_n = a_1^{-1}\bigl([n = 1] - f(G)_n\bigr)$. -/

namespace FPS

/-- The coefficients $b_n$ of the **formal inverse** (p. 77), solved for in turn:
$b_0 = 0$, and $b_n = a_1^{-1}\bigl([n = 1] - f(G)_n\bigr)$ with $G$ the part of $g$ below
$T^n$. Lean accepts the recursion because $b_n$ is defined from the $b_j$ with $j < n$. -/
noncomputable def compInvCoeff (f : FPS C) : ℕ → C
  | 0 => 0
  | n + 1 => inv (f.coeff 1) * ((if n = 0 then 1 else 0) -
      (f.comp ⟨fun j => if j < n + 1 then compInvCoeff f j else 0⟩).coeff (n + 1))

/-- The **formal inverse** $g = \sum b_nT^n$ of $f$. -/
noncomputable def compInv (f : FPS C) : FPS C := ⟨compInvCoeff f⟩

theorem compInv_coeff_zero (f : FPS C) : (compInv f).coeff 0 = 0 := by
  simp [compInv, compInvCoeff]

/-- The recursion, in terms of the part of $g$ below $T^{n+1}$. -/
theorem compInv_coeff_succ (f : FPS C) (n : ℕ) :
    (compInv f).coeff (n + 1) = inv (f.coeff 1) *
      ((if n = 0 then 1 else 0) - (f.comp (cut (n + 1) (compInv f))).coeff (n + 1)) := by
  change compInvCoeff f (n + 1) = _
  rw [compInvCoeff]
  rfl

/-- **Theorem 6.1 (a)** (p. 76): if $a_0 = 0$ and $a_1 \neq 0$, then $f(g(T)) = T$. For
$n \ge 1$ the coefficient of $T^n$ in $f(g)$ is $a_1b_n + f(G)_n$, which the recursion
makes $[n = 1]$. -/
theorem comp_compInv {f : FPS C} (f0 : f.coeff 0 = 0) (f1 : f.coeff 1 ≠ 0) :
    f.comp (compInv f) = T := by
  ext n
  rcases n with _ | n
  · rw [comp_coeff_zero, f0]; simp [T, coeff_single]
  · rw [coeff_comp_eq (compInv_coeff_zero f) (Nat.le_add_left 1 n), compInv_coeff_succ,
      ← mul_assoc, LangComplex.mul_inv f1, one_mul, sub_add_cancel]
    simp [T, coeff_single]

/-- **Theorem 6.1 (a)**, uniqueness: if $f(g(T)) = T$ with $g$ without constant term,
then $g$ is the formal inverse. Its coefficients satisfy the same equations, which
determine them one at a time: by induction, $g$ and `compInv f` agree below $T^n$, and then
$a_1b_n$ is the same for both. -/
theorem eq_compInv {f g : FPS C} (f1 : f.coeff 1 ≠ 0) (g0 : g.coeff 0 = 0)
    (hfg : f.comp g = T) : g = compInv f := by
  have key : ∀ n, ∀ j < n, g.coeff j = (compInv f).coeff j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih j hj
      rcases j with _ | j
      · rw [g0, compInv_coeff_zero]
      have hcut : cut (j + 1) g = cut (j + 1) (compInv f) := by
        ext i; simp only [cut]; split_ifs with hi
        · exact ih i hi
        · rfl
      have h1 := coeff_comp_eq (f := f) g0 (Nat.le_add_left 1 j)
      have h2 := coeff_comp_eq (f := f) (compInv_coeff_zero f) (Nat.le_add_left 1 j)
      have f0 : f.coeff 0 = 0 := by rw [← comp_coeff_zero f g, hfg]; rfl
      rw [hcut, hfg] at h1
      rw [comp_compInv f0 f1] at h2
      have h3 : f.coeff 1 * g.coeff (j + 1) = f.coeff 1 * (compInv f).coeff (j + 1) := by
        linear_combination h2 - h1
      rw [← one_mul (g.coeff _), ← LangComplex.inv_mul f1, mul_assoc, h3, ← mul_assoc,
        LangComplex.inv_mul f1, one_mul]
  ext n
  exact key (n + 1) n (Nat.lt_succ_self n)

/-- **Theorem 6.1 (a)**, second part: $g(f(T)) = T$. Lang's argument: $g$ has
$b_1 = a_1^{-1} \neq 0$, so it has a formal inverse $h$ of its own, $g(h(T)) = T$. Then
$$f = f(g(h)) = (f \circ g)(h) = T(h) = h,$$
by the associativity of composition (§1), and so $g(f(T)) = g(h(T)) = T$. -/
theorem compInv_comp {f : FPS C} (f0 : f.coeff 0 = 0) (f1 : f.coeff 1 ≠ 0) :
    (compInv f).comp f = T := by
  have g0 := compInv_coeff_zero f
  have g1 : (compInv f).coeff 1 ≠ 0 := fun h => one_ne_zero' (C := C) (by
    have := congrArg (fun F : FPS C => F.coeff 1) (comp_compInv f0 f1)
    simp only [coeff_one_comp, h, mul_zero, T, coeff_single, ↓reduceIte] at this
    exact this.symm)
  have h0 := compInv_coeff_zero (compInv f)
  have hgh := comp_compInv g0 g1
  have hf : f = compInv (compInv f) := calc
    f = f.comp T := (comp_T f).symm
    _ = f.comp ((compInv f).comp (compInv (compInv f))) := by rw [hgh]
    _ = (f.comp (compInv f)).comp (compInv (compInv f)) := comp_assoc g0 h0 f
    _ = T.comp (compInv (compInv f)) := by rw [comp_compInv f0 f1]
    _ = compInv (compInv f) := T_comp h0
  rwa [← hf] at hgh

end FPS

/-! ## Theorem 6.1 (b): the inverse of a convergent series converges (pp. 77–79)

"If $f$ is a convergent power series, so is $g$."

Lang normalizes to $a_1 = 1$ and compares $f$ with a series $f^*(T) = T - \sum a_n^*T^n$
whose coefficients $a_n^*$ are real, $\ge 0$ and $\ge \lvert a_n\rvert$. The coefficients
$c_n$ of the inverse $\varphi$ of $f^*$ are given by the same polynomials $P_n$, which have
positive coefficients, so by induction $\lvert b_n\rvert \le c_n$: $g$ is dominated by
$\varphi$, in the sense of §3. Taking $a_n^* = A^n$, a geometric series, $\varphi$ satisfies
a quadratic equation,
$$(A^2 + A)\varphi(T)^2 - (1 + AT)\varphi(T) + T = 0,$$
so
$$\varphi(T) = \frac{1 + AT - \sqrt{(1 + AT)^2 - 4T(A^2 + A)}}{2(A^2 + A)},$$
and the square root is a binomial series composed with a convergent series, which
converges by Theorem 3.4.

We keep the domination but not the closed form, which needs the sum of the binomial
series, missing from our prerequisites (see §2). Instead we bound the dominating
coefficients directly, by induction: with
$$\lvert a_1^{-1}a_k\rvert \le A^k,$$
we show $\lvert b_n\rvert \le \gamma K^n/n^2$ for suitable $\gamma$ and $K$. The coefficient
of $T^n$ in $f(G)$ is $\sum_{2 \le k \le n} a_k(G^k)_n$, and by the appendix
$(G^k)_n \le \gamma^k8^{k-1}K^n/n^2$; so
$$\lvert b_n\rvert \le \frac{K^n}{n^2}\cdot\frac18\sum_{k \ge 2}(8A\gamma)^k,$$
which is at most $\gamma K^n/n^2$ once $\gamma = 1/(16A(A + 1))$. The weights $1/n^2$
are what make the induction close: a bound $K^n$ alone does not survive it, since
$\sum_{i + j = n} K^iK^j = (n - 1)K^n$. (Lang's $c_n$, the coefficients of a square root,
do decrease like $n^{-3/2}$ against their geometric rate.) -/

/-- **Theorem 6.1 (b)** (p. 76): the formal inverse of a convergent power series
converges. -/
theorem compInv_converges {f : FPS C} (hfc : IsConvergentPS f.coeff) (f0 : f.coeff 0 = 0)
    (f1 : f.coeff 1 ≠ 0) : ∃ ρ > 0, (compInv f).AbsConvOn ρ := by
  set u := inv (f.coeff 1) with hu
  set β := cabs u
  have hβ : 0 < β := lt_of_le_of_ne (cabs_nonneg u)
    fun h => inv_ne_zero f1 (eq_zero_of_cabs_eq_zero h.symm)
  obtain ⟨A, hA, hak⟩ := exists_coeff_le_pow hfc u
  set γ := 1 / (16 * A * (A + 1)) with hγ_def
  have hγ : 0 < γ := by positivity
  set K := β / γ with hK_def
  have hK : 0 < K := div_pos hβ hγ
  set W := weight γ K
  have hW := weight_nonneg hγ.le hK.le
  -- the ratio `q = 8Aγ` of the geometric series below
  set q := 8 * A * γ with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq : q = 1 / (2 * (A + 1)) := by rw [hq_def, hγ_def]; field_simp; ring
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]; linarith only [hA]
  have hqγ : q ^ 2 / (1 - q) / 8 ≤ γ := by
    have h1q : 1 - q = (2 * A + 1) / (2 * (A + 1)) := by rw [hq]; field_simp; ring
    have : q ^ 2 / (1 - q) / 8 = 1 / (16 * (A + 1) * (2 * A + 1)) := by
      rw [h1q, hq]; field_simp; ring
    rw [this, hγ_def]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hA])
  -- `|bₙ| ≤ γKⁿ/n²`, by strong induction
  have hdom : ∀ n, cabs ((compInv f).coeff n) ≤ W.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · rw [compInv_coeff_zero, cabs_zero]; exact hW 0
    set G := cut (n + 1) (compInv f) with hG_def
    have hGW : Dom G W := fun j => by
      simp only [hG_def, cut]
      split_ifs with hj
      · exact ih j hj
      · rw [cabs_zero]; exact hW j
    -- `f(G)ₙ₊₁ = ∑_{2 ≤ k ≤ n+1} aₖ (Gᵏ)ₙ₊₁`
    have hfG : (f.comp G).coeff (n + 1) =
        ∑ k ∈ Ico 2 (n + 2), f.coeff k * (G ^ k).coeff (n + 1) := by
      simp only [comp, coeff_sum, coeff_smul]
      rw [← sum_range_add_sum_Ico _ (show 2 ≤ n + 2 by omega)]
      simp [sum_range_succ, coeff_one, f0, hG_def, cut]
    rw [compInv_coeff_succ, ← hG_def, hfG]
    rcases n with _ | n
    · simp only [↓reduceIte, Ico_self, sum_empty, sub_zero, mul_one, W, weight]
      rw [zero_add, pow_one, Nat.cast_one, one_pow, inv_one, mul_one, hK_def,
        mul_div_cancel₀ _ hγ.ne']
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub,
        mul_neg, cabs_neg]
      rw [mul_sum]
      refine (triangle_sum _ _).trans ?_
      set N := n + 1 + 1
      calc ∑ k ∈ Ico 2 (N + 1), cabs (u * (f.coeff k * (G ^ k).coeff N))
          ≤ ∑ k ∈ Ico 2 (N + 1), (q ^ k / 8) * (K ^ N * ((N : ℝ) ^ 2)⁻¹) :=
            sum_le_sum fun k hk => by
              have hk2 := (mem_Ico.mp hk).1
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
              rw [← mul_assoc, cabs_mul]
              calc cabs (u * f.coeff (j + 1 + 1)) * cabs ((G ^ (j + 1 + 1)).coeff N)
                  ≤ A ^ (j + 1 + 1) * ((W ^ (j + 1 + 1)).coeff N) :=
                    mul_le_mul (hak (j + 1)) ((hGW.pow _) N) (cabs_nonneg _)
                      (pow_nonneg hA.le _)
                _ ≤ A ^ (j + 1 + 1) * (γ ^ (j + 1 + 1) * 8 ^ (j + 1) * K ^ N *
                      ((N : ℝ) ^ 2)⁻¹) :=
                    mul_le_mul_of_nonneg_left (weight_pow_le hγ.le hK.le (j + 1) N)
                      (pow_nonneg hA.le _)
                _ = _ := by rw [hq_def]; ring
        _ = (∑ k ∈ Ico 2 (N + 1), q ^ k) / 8 * (K ^ N * ((N : ℝ) ^ 2)⁻¹) := by
            rw [sum_div, sum_mul]
        _ ≤ q ^ 2 / (1 - q) / 8 * (K ^ N * ((N : ℝ) ^ 2)⁻¹) := by
            gcongr
            exact geom_sum_Ico_le_of_lt_one hq0 hq1
        _ ≤ γ * (K ^ N * ((N : ℝ) ^ 2)⁻¹) := by gcongr
        _ = W.coeff N := by simp only [W, weight]; ring
  -- so `|bₙ| ≤ γKⁿ`, and the series converges on `D(0, 1/K)`
  refine ⟨1 / K, by positivity, absConvOn_of_le_geom hγ.le hK fun n => (hdom n).trans ?_⟩
  simp only [W, weight]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_pow two_ne_zero, inv_zero, mul_zero, pow_zero, mul_one]
    exact hγ.le
  · have : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn))
    calc γ * K ^ n * ((n : ℝ) ^ 2)⁻¹ ≤ γ * K ^ n * 1 := by gcongr
      _ = γ * K ^ n := mul_one _

/-! ## Theorem 6.1 (c): local inverses (p. 79)

"Let $f$ be an analytic function on an open set $U$ containing $z_0$. Suppose that
$f'(z_0) \neq 0$. Then $f$ is a local analytic isomorphism at $z_0$."

Lang first takes $z_0 = 0$ and $f(0) = 0$. Let $g$ be the inverse series. By Theorem 3.4,
$f(g(w)) = w$ for small $w$, and $g(f(z)) = z$ for small $z$. Take a disc $V_0$ around $0$
on which $g$ converges, small enough that $g$ maps it into the disc where $f$ converges
(by continuity of $g$), and let $U_0$ be the set of $z$ that $f$ maps into $V_0$; then
$f$ and $g$ are inverse to each other between $U_0$ and $V_0$.

As written, "for $z \in U_0$ we have $g_0(f_0(z)) = z$ by Theorem 3.4" needs $z$ in the
smaller disc where Theorem 3.4 applies to $g \circ f$. So we take $U_0$ inside that disc,
and shrink $V_0$ so that $g$ maps it there too. -/

/-- Theorem 3.4, for an inverse pair: if $f(g(T)) = T$, with $f$ convergent on $D(0, r)$
and $g$ convergent near $0$ without constant term, then $f(g(w)) = w$ for all small $w$. -/
theorem exists_eval_comp_eq {f g : FPS C} {r ρ : ℝ} (hr : 0 < r) (hf : f.AbsConvOn r)
    (hρ : 0 < ρ) (hg : g.AbsConvOn ρ) (g0 : g.coeff 0 = 0) (hfg : f.comp g = T) :
    ∃ t > 0, t ≤ ρ / 2 ∧ ∀ w, cabs w ≤ t → f.eval (g.eval w) = w := by
  have hgc : RConverges (fun n => cabs (g.coeff n) * (ρ / 2) ^ n) := by
    have := (absConvAt_iff _ _).mp (hg ((ρ / 2 : ℝ) : C) (by
      rw [cabs_ofReal_of_nonneg (by positivity)]; linarith only [hρ]))
    rwa [cabs_ofReal_of_nonneg (by positivity)] at this
  obtain ⟨t, ht, htρ, v, hv, hsum⟩ :=
    exists_small_radius g0 (by positivity) hgc (ρ := r / 2) (by positivity)
  refine ⟨t, ht, htρ, fun w hw => ?_⟩
  have hfr : AbsConvAt f.coeff ((r / 2 : ℝ) : C) := hf _ (by
    rw [cabs_ofReal_of_nonneg (by positivity)]; linarith only [hr])
  have h := (comp_converges g0 (by positivity) hfr ht hsum hv w hw).2
  rwa [hfg, eval_T, eq_comm] at h

/-- **Theorem 6.1 (c)**, at the origin: if $f(0) = 0$ and $a_1 \neq 0$, then $f$ and its
inverse series $g$ are inverse analytic isomorphisms between open sets around $0$. Here
$V_0$ is a disc, and $U_0$ is the set of $z$ in a small disc with $f(z) \in V_0$. -/
theorem exists_analyticIso_zero {F : FPS C} {r : ℝ} (hr : 0 < r) (hF : F.AbsConvOn r)
    (F0 : F.coeff 0 = 0) (F1 : F.coeff 1 ≠ 0) :
    ∃ U V : Set C, 0 ∈ U ∧ U ⊆ disc 0 r ∧ IsAnalyticIso F.eval (compInv F).eval U V := by
  set G := compInv F
  have G0 : G.coeff 0 = 0 := compInv_coeff_zero F
  obtain ⟨ρ, hρ, hG⟩ := compInv_converges (hF.isConvergentPS hr) F0 F1
  -- `g(f(z)) = z` for `|z| ≤ s`, and `f(g(w)) = w` for `|w| ≤ t`
  obtain ⟨s, hs, hsr, hGF⟩ := exists_eval_comp_eq hρ hG hr hF F0 (compInv_comp F0 F1)
  obtain ⟨t, ht, htρ, hFG⟩ := exists_eval_comp_eq hr hF hρ hG G0 (comp_compInv F0 F1)
  -- `g` is continuous at `0`, with `g(0) = 0`: `|g(w)| < s` for `|w| < δ`
  have hGc : ContinuousAt' G.eval Set.univ 0 :=
    (hasDeriv_eval hG (by rw [cabs_zero]; exact hρ)).continuousAt _
  obtain ⟨δ, hδ, hGδ⟩ := hGc s hs
  rw [eval_zero, G0] at hGδ
  set t' := min t δ
  have ht' : 0 < t' := lt_min ht hδ
  refine ⟨{z | z ∈ disc 0 s ∧ F.eval z ∈ disc 0 t'}, disc 0 t', ⟨?_, ?_⟩, ?_,
    ?_, isOpenSet_disc 0 t', ?_, ?_, fun z hz => hz.2, ?_, ?_, ?_⟩
  · rw [mem_disc_zero, cabs_zero]; exact hs
  · rw [eval_zero, F0, mem_disc_zero, cabs_zero]; exact ht'
  · exact fun z hz => mem_disc_zero.mpr (by linarith only [mem_disc_zero.mp hz.1, hsr, hr])
  · exact isOpenSet_preimage (isOpenSet_disc 0 s) (fun z hz => (hasDeriv_eval hF (by
      linarith only [mem_disc_zero.mp hz, hsr, hr])).continuousAt _) (isOpenSet_disc 0 t')
  · exact fun z hz => analyticOn_disc hF z
      (mem_disc_zero.mpr (by linarith only [mem_disc_zero.mp hz.1, hsr, hr]))
  · exact fun w hw => analyticOn_disc hG w (mem_disc_zero.mpr (by
      linarith only [mem_disc_zero.mp hw, min_le_left t δ, htρ, hρ]))
  · intro w hw
    have hw' := mem_disc_zero.mp hw
    refine ⟨mem_disc_zero.mpr ?_, ?_⟩
    · have := hGδ w (Set.mem_univ w) (by rw [sub_zero]; linarith only [hw', min_le_right t δ])
      rwa [sub_zero] at this
    · rw [hFG w (by linarith only [hw', min_le_left t δ])]
      exact hw
  · exact fun z hz => hGF z (by linarith only [mem_disc_zero.mp hz.1])
  · exact fun w hw => hFG w (by linarith only [mem_disc_zero.mp hw, min_le_left t δ])

/-- **Theorem 6.1 (c)** (p. 76). "The general case is reduced to the above case by
translation": with $f(z) = a_0 + F(z - z_0)$, $F(0) = 0$, and $G$ the local inverse of $F$,
the local inverse of $f$ is $g(w) = z_0 + G(w - a_0)$. The hypothesis $f'(z_0) \neq 0$ is a
derivative $a \neq 0$ at $z_0$; it is the coefficient $a_1$ of the expansion. -/
theorem isLocalAnalyticIso_of_hasDeriv {f : C → C} {z₀ a : C} (hf : AnalyticAt' f z₀)
    (hd : HasDeriv f z₀ a) (ha : a ≠ 0) : IsLocalAnalyticIso f z₀ := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  have hF1 : F.coeff 1 = a := (hasDeriv_coeff_one hr hF hfF).unique hd
  set a₀ := F.coeff 0
  set F₁ := F - a₀ • 1 with hF₁_def
  have hF₁ : F₁.AbsConvOn r := fun w hw => (absConvAt_sub_const (hF w hw)).1
  have hfF₁ : ∀ z, cabs (z - z₀) < r → f z = a₀ + F₁.eval (z - z₀) := fun z hz => by
    rw [hfF z hz, (absConvAt_sub_const (hF _ hz)).2]
    ring
  have F₁0 : F₁.coeff 0 = 0 := by
    simp only [hF₁_def, coeff_sub, coeff_smul, coeff_one, ↓reduceIte, mul_one]
    exact sub_self _
  have F₁1 : F₁.coeff 1 ≠ 0 := by
    simp only [hF₁_def, coeff_sub, coeff_smul, coeff_one, one_ne_zero, ↓reduceIte, mul_zero,
      sub_zero, hF1]
    exact ha
  obtain ⟨U₀, V₀, h0, hU₀r, hU₀, hV₀, -, hGan, hUV, hVU, hGF, hFG⟩ :=
    exists_analyticIso_zero hr hF₁ F₁0 F₁1
  set G := compInv F₁
  have hUr : ∀ z, z - z₀ ∈ U₀ → cabs (z - z₀) < r := fun z hz => mem_disc_zero.mp (hU₀r hz)
  refine ⟨{z | z - z₀ ∈ U₀}, {w | w - a₀ ∈ V₀}, fun w => z₀ + G.eval (w - a₀), ?_,
    isOpenSet_translate hU₀ z₀, isOpenSet_translate hV₀ a₀, fun z hz => ?_,
    fun w hw => (hGan _ hw).translate z₀ a₀, fun z hz => ?_, fun w hw => ?_,
    fun z hz => ?_, fun w hw => ?_⟩
  · change z₀ - z₀ ∈ U₀
    rwa [sub_self]
  · exact analyticOn_disc_translate hF hfF z (mem_disc.mpr (hUr z hz))
  · change f z - a₀ ∈ V₀
    rw [hfF₁ z (hUr z hz), add_sub_cancel_left]
    exact hUV _ hz
  · change z₀ + G.eval (w - a₀) - z₀ ∈ U₀
    rw [add_sub_cancel_left]
    exact hVU _ hw
  · change z₀ + G.eval (f z - a₀) = z
    rw [hfF₁ z (hUr z hz), add_sub_cancel_left, hGF _ hz, add_sub_cancel]
  · have hU : z₀ + G.eval (w - a₀) - z₀ ∈ U₀ := by rw [add_sub_cancel_left]; exact hVU _ hw
    change f (z₀ + G.eval (w - a₀)) = w
    rw [hfF₁ _ (hUr _ hU), add_sub_cancel_left, hFG _ hw, add_sub_cancel]

/-! ## Four proofs of the inverse function theorem (pp. 79–80)

Lang lists four ways to prove the inverse function theorem:
1. estimating the formal inverse, as above;
2. copying the real proof for $C^1$ maps, through the contraction principle, which gives a
   local inverse with $g'(w) = 1/f'(z)$;
3. using the theorem for $C^\infty$ real maps of the plane: $f'(z_0) \neq 0$ says that the
   Jacobian of $(x, y) \mapsto (u, v)$ is invertible (I §6), and the real inverse
   satisfies the Cauchy–Riemann equations, so it is holomorphic, hence analytic by the
   theory after Cauchy's theorem;
4. complex function theory, in Theorem 1.7 of Chapter VI.

Mathlib takes the second way, in any complete normed field (see Mathlib's view below). -/

/-! ## The open mapping theorem (pp. 80–81)

"Let $U$ be an open set and let $f$ be a function on $U$. We say that $f$ is an **open
mapping** if for every open subset $U'$ of $U$ the image $f(U')$ is open." By Theorem 6.1,
a function with $a_1 \neq 0$ is locally open. Lang then considers an arbitrary analytic
function, not constant near $z_0$. Its expansion has a first nonzero coefficient after
$a_0$, say $a_m$ with $m \ge 1$:
$$f(z) - a_0 = a_m(z - z_0)^m\bigl(1 + h(z - z_0)\bigr),$$
with $h$ convergent and $h(0) = 0$. Choosing $a$ with $a^m = a_m$ and an $m$-th root
$1 + h_1$ of $1 + h$, Lang writes $f(z) - a_0 = f_1(z - z_0)^m$, with
$$f_1(w) = aw\bigl(1 + h_1(w)\bigr)$$
of coefficient $a \neq 0$, which is locally invertible by Theorem 6.1. -/

/-- $f$ is an **open mapping** on $U$ (p. 80). -/
def IsOpenMapping (f : C → C) (U : Set C) : Prop :=
  ∀ U' ⊆ U, IsOpenSet U' → IsOpenSet (f '' U')

/-- An analytic isomorphism maps open subsets of $U$ to open sets: $f(S)$ is the set of
$w \in V$ with $g(w) \in S$, and $g$ is continuous. -/
theorem IsAnalyticIso.isOpenSet_image {ψ g : C → C} {U V : Set C} (h : IsAnalyticIso ψ g U V)
    {S : Set C} (hS : IsOpenSet S) (hSU : S ⊆ U) : IsOpenSet (ψ '' S) := by
  obtain ⟨-, hV, -, hg, hUV, -, hgψ, hψg⟩ := h
  have he : ψ '' S = {w | w ∈ V ∧ g w ∈ S} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hUV z (hSU hz), by rwa [hgψ z (hSU hz)]⟩
    · rintro ⟨hw, hgw⟩
      exact ⟨g w, hgw, hψg w hw⟩
  rw [he]
  exact isOpenSet_preimage hV (fun w hw => (hg w hw).continuousAt) hS

/-- "Let $a$ be a complex number such that $a^m = a_m$": every complex number has an
$m$-th root (I §3). -/
theorem exists_pow_eq {m : ℕ} (hm : 0 < m) (c : C) : ∃ a : C, a ^ m = c := by
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, zero_pow hm.ne']⟩
  have hr : 0 < cabs c := lt_of_le_of_ne (cabs_nonneg c)
    fun h => hc (eq_zero_of_cabs_eq_zero h.symm)
  obtain ⟨θ, hθ⟩ := polar_form c
  obtain ⟨w, hw⟩ : ∃ w : C, w ^ m = (cabs c : C) * expi θ :=
    ⟨_, (pow_eq_polar_iff hm hr θ _).mpr ⟨0, hm, rfl⟩⟩
  exact ⟨w, hw.trans hθ.symm⟩

omit [Algebra ℝ C] [LangComplex C] in
/-- Factoring out $(z - z_0)^m$ (p. 80): if $a_n = 0$ for $1 \le n < m$, then
$f - a_0 = T^m(a_m + a_{m+1}T + \cdots)$. -/
theorem sub_const_eq_T_pow_mul {F : FPS C} {m : ℕ} (hm : 1 ≤ m)
    (hlow : ∀ n, 1 ≤ n → n < m → F.coeff n = 0) :
    F - F.coeff 0 • 1 = T ^ m * ⟨fun n => F.coeff (n + m)⟩ := by
  ext n
  rw [T_pow, coeff_single_mul, coeff_sub, coeff_smul, coeff_one]
  split_ifs with h0 hmn hmn
  · omega
  · rw [h0, mul_one, sub_self]
  · rw [mul_zero, sub_zero, one_mul]
    change F.coeff n = F.coeff (n - m + m)
    rw [Nat.sub_add_cancel hmn]
  · rw [mul_zero, sub_zero]
    exact hlow n (by omega) (by omega)

/-- The series $a_m + a_{m+1}T + \cdots$ obtained by dividing by $T^m$ converges where $f$
does: compare with $\sum \lvert a_n\rvert s^n$ for some $s$ between $\lvert w\rvert$ and
$r$. -/
theorem FPS.AbsConvOn.shift {F : FPS C} {r : ℝ} (hF : F.AbsConvOn r) (m : ℕ) :
    (⟨fun n => F.coeff (n + m)⟩ : FPS C).AbsConvOn r := by
  intro w hw
  have hw0 := cabs_nonneg w
  set s := (cabs w + r) / 2 with hs_def
  have hs : 0 < s := by linarith only [hw, hw0, hs_def]
  have hFs := (absConvAt_iff _ _).mp (hF (s : C) (by
    rw [cabs_ofReal_of_nonneg hs.le]; linarith only [hw, hs_def]))
  rw [cabs_ofReal_of_nonneg hs.le] at hFs
  have h1 : RConverges fun n => s ^ m * (cabs (F.coeff (n + m)) * s ^ n) := by
    have := hFs.shift m
    simp only [pow_add] at this
    convert this using 2 with n
    ring
  refine absConv_of_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hs.le n))
    ((rconverges_const_mul_iff (pow_pos hs m)).mp h1) (N := 0) fun n _ => ?_
  rw [cabs_term]
  gcongr
  · exact cabs_nonneg _
  · linarith only [hw, hs_def]

/-! Lang finds the $m$-th root $(1 + h)^{1/m} = 1 + h_1$ from the binomial series, whose
sum our prerequisites lack (§2). Theorem 6.1 gives it instead. The series
$P(T) = (1 + T)^m - 1 = mT + \cdots$ has $a_1 = m \neq 0$, so it has a convergent inverse
$R$, with $(1 + R(T))^m - 1 = T$. Substituting $h$: $1 + h_1 = 1 + R(h)$ satisfies
$(1 + h_1)^m = 1 + h$, and converges near $0$ by Theorem 3.4. -/

/-- The series $(1 + T)^m - 1$. -/
noncomputable def powSubOne (m : ℕ) : FPS C := (1 + T) ^ m - 1

omit [Algebra ℝ C] [LangComplex C] in
/-- $(1 + T)^m - 1$ is the polynomial $(X + 1)^m - 1$. -/
theorem powSubOne_eq (m : ℕ) :
    (powSubOne m : FPS C) = ofPoly ((Polynomial.X + 1) ^ m - 1) := by
  have hX : ofPoly (Polynomial.X : Polynomial C) = T := by
    ext n
    simp only [ofPoly, Polynomial.coeff_X, T, coeff_single, eq_comm]
  change _ = ofPolyHom ((Polynomial.X + 1) ^ m - 1)
  rw [map_sub, map_pow, map_add, map_one]
  change _ = (ofPoly Polynomial.X + 1) ^ m - 1
  rw [hX, powSubOne, add_comm]

omit [Algebra ℝ C] [LangComplex C] in
/-- Substituting $h$ into $(1 + T)^m - 1$ gives $(1 + h)^m - 1$: substituting into a
polynomial is the polynomial's value (§1). -/
theorem powSubOne_comp (m : ℕ) {h : FPS C} (h0 : h.coeff 0 = 0) :
    (powSubOne m).comp h = (1 + h) ^ m - 1 := by
  rw [powSubOne_eq, ofPoly_comp _ h0, evalPoly]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_X, Polynomial.eval₂_one]
  rw [add_comm]

omit [Algebra ℝ C] [LangComplex C] in
/-- Its coefficients are the binomial coefficients $\binom mn$, $n \ge 1$. -/
theorem powSubOne_coeff (m n : ℕ) :
    (powSubOne m : FPS C).coeff n = if n = 0 then 0 else (m.choose n : C) := by
  rw [powSubOne_eq]
  simp only [ofPoly, Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one]
  split_ifs with h
  · simp [h]
  · rw [sub_zero]

/-- $(1 + T)^m - 1$ converges everywhere. -/
theorem powSubOne_absConvAt (m : ℕ) (z : C) : AbsConvAt (powSubOne m : FPS C).coeff z := by
  have h1 := absConvAt_add (absConvAt_one z).1 (absConvAt_T_pow 1 z).1
  rw [pow_one] at h1
  exact (absConvAt_sub (absConvAt_pow h1.1 m).1 (absConvAt_one z).1).1

/-- At a point where $f$ is not constant nearby, some coefficient $a_n$, $n \ge 1$, of its
expansion is $\neq 0$; take the first, $a_m$. -/
theorem exists_first_coeff {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀))
    (hnc : ∀ ε > 0, ∃ z, cabs (z - z₀) < ε ∧ f z ≠ f z₀) :
    ∃ m, 1 ≤ m ∧ F.coeff m ≠ 0 ∧ ∀ n, 1 ≤ n → n < m → F.coeff n = 0 := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ F.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hne⟩ := hnc r hr
    apply hne
    rw [hfF z hz, hfF z₀ (by rw [sub_self, cabs_zero]; exact hr), eval_eq_coeff_zero hcon,
      eval_eq_coeff_zero hcon]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun n h1 hn => ?_⟩
  by_contra h
  exact Nat.find_min hex hn ⟨h1, h⟩

/-- **The construction** (pp. 80–81): if $f(z) = a_0 + \sum_{n \ge m} a_n(z - z_0)^n$ near
$z_0$, with $m \ge 1$ and $a_m \neq 0$, then $f(z) = a_0 + \psi(z - z_0)^m$ near $z_0$,
with $\psi$ a local analytic isomorphism at $0$ and $\psi(0) = 0$.

Formally: with $Q = a_m + a_{m+1}T + \cdots$, $u = a_m^{-1}$, $h = uQ - 1$, $R$ the inverse
of $(1 + T)^m - 1$, $h_1 = R(h)$ and $\Psi = aT(1 + h_1)$,
$$\Psi^m = a^mT^m(1 + h_1)^m = a_mT^m(1 + h) = T^mQ = f - a_0,$$
an identity of formal series. Since $\Psi$ converges near $0$, the values satisfy the same
identity (Theorem 3.1), and $\Psi$ has $a_1 = a \neq 0$. -/
theorem exists_local_iso_pow {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) {m : ℕ}
    (hm : 1 ≤ m) (hlow : ∀ n, 1 ≤ n → n < m → F.coeff n = 0) (ham : F.coeff m ≠ 0) :
    ∃ ψ : C → C, IsLocalAnalyticIso ψ 0 ∧ ψ 0 = 0 ∧
      ∃ ε > 0, ∀ z, cabs (z - z₀) < ε → f z = F.coeff 0 + ψ (z - z₀) ^ m := by
  -- `f(z) - a₀ = (z - z₀)ᵐ Q(z - z₀)` with `Q(0) = aₘ`
  set Q : FPS C := ⟨fun n => F.coeff (n + m)⟩ with hQ_def
  have hQ : Q.AbsConvOn r := hF.shift m
  have hFQ := sub_const_eq_T_pow_mul hm hlow
  -- `a` with `aᵐ = aₘ`
  obtain ⟨a, ha⟩ := exists_pow_eq hm (F.coeff m)
  have ha0 : a ≠ 0 := fun h => ham (by rw [← ha, h, zero_pow (by omega)])
  -- `Q = aₘ(1 + h)` with `h(0) = 0`
  set u := inv (F.coeff m)
  set h : FPS C := constHom u * Q - 1 with hh_def
  have h0 : h.coeff 0 = 0 := by
    change (single 0 u * Q).coeff 0 - (1 : FPS C).coeff 0 = 0
    rw [coeff_single_mul, coeff_one]
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    change u * F.coeff (0 + m) - 1 = 0
    rw [zero_add, LangComplex.inv_mul ham, sub_self]
  have hh : h.AbsConvOn r := fun w hw => by
    have h1 := absConvAt_smul (hQ w hw) u
    rw [smul_eq_single_mul] at h1
    exact (absConvAt_sub h1.1 (absConvAt_one w).1).1
  -- the `m`-th root `1 + h₁` of `1 + h`, from the inverse `R` of `(1 + T)ᵐ - 1`
  have hm0 : (m : C) ≠ 0 := by
    intro h
    have := congrArg cabs h
    rw [cabs_natCast', cabs_zero] at this
    exact absurd this (by exact_mod_cast (show m ≠ 0 by omega))
  have P0 : (powSubOne m : FPS C).coeff 0 = 0 := by rw [powSubOne_coeff]; rfl
  have P1 : (powSubOne m : FPS C).coeff 1 ≠ 0 := by
    rw [powSubOne_coeff]; simpa using hm0
  set R := compInv (powSubOne m : FPS C)
  have R0 : R.coeff 0 = 0 := compInv_coeff_zero _
  obtain ⟨ρ, hρ, hR⟩ := compInv_converges
    ((show (powSubOne m : FPS C).AbsConvOn 1 from fun z _ => powSubOne_absConvAt m z)
      |>.isConvergentPS one_pos) P0 P1
  set h₁ := R.comp h
  have h₁0 : h₁.coeff 0 = 0 := by rw [comp_coeff_zero, R0]
  have hroot : (1 + h₁) ^ m = 1 + h := by
    have : (powSubOne m).comp h₁ = h := by
      rw [comp_assoc R0 h0, comp_compInv P0 P1, T_comp h0]
    rw [powSubOne_comp m h₁0] at this
    rw [← this, add_sub_cancel]
  -- `φ = a T (1 + h₁)`, so that `φᵐ = aₘ Tᵐ (1 + h) = Tᵐ Q = f - a₀`
  set Φ : FPS C := constHom a * (T * (1 + h₁)) with hΦ_def
  have hΦm : Φ ^ m = F - F.coeff 0 • 1 := by
    rw [hFQ, hΦ_def, mul_pow, mul_pow, hroot, ← map_pow, ha, hh_def]
    have : constHom (F.coeff m) * constHom u = (1 : FPS C) := by
      rw [← map_mul, LangComplex.mul_inv ham, map_one]
    linear_combination T ^ m * Q * this
  -- `h₁` converges near `0` (Theorem 3.4)
  have hhc : RConverges (fun n => cabs (h.coeff n) * (r / 2) ^ n) := by
    have := (absConvAt_iff _ _).mp (hh ((r / 2 : ℝ) : C) (by
      rw [cabs_ofReal_of_nonneg (by positivity)]; linarith only [hr]))
    rwa [cabs_ofReal_of_nonneg (by positivity)] at this
  obtain ⟨s, hs, hsr, v, hv, hsum⟩ :=
    exists_small_radius h0 (by positivity) hhc (ρ := ρ / 2) (by positivity)
  have hRρ : AbsConvAt R.coeff ((ρ / 2 : ℝ) : C) := hR _ (by
    rw [cabs_ofReal_of_nonneg (by positivity)]; linarith only [hρ])
  have hh₁ : h₁.AbsConvOn s := fun w hw =>
    (comp_converges h0 (by positivity) hRρ hs hsum hv w hw.le).1
  have hΦc : Φ.AbsConvOn s := fun w hw => by
    have h1 := absConvAt_add (absConvAt_one w).1 (hh₁ w hw)
    have h2 := absConvAt_mul (absConvAt_T_pow 1 w).1 h1.1
    rw [pow_one] at h2
    have h3 := absConvAt_smul h2.1 a
    rw [smul_eq_single_mul] at h3
    exact h3.1
  -- `φ` is a local analytic isomorphism at `0`
  have hΦ0 : Φ.coeff 0 = 0 := by
    change (single 0 a * (single 1 1 * (1 + h₁))).coeff 0 = 0
    rw [coeff_single_mul, coeff_single_mul]
    simp
  have hΦ1 : Φ.coeff 1 = a := by
    change (single 0 a * (single 1 1 * (1 + h₁))).coeff 1 = a
    rw [coeff_single_mul, coeff_single_mul]
    simp [coeff_add, coeff_one, h₁0]
  have hΦexp : ∀ z, cabs (z - 0) < s → Φ.eval z = Φ.eval (z - 0) := fun z _ => by
    rw [sub_zero]
  refine ⟨Φ.eval, isLocalAnalyticIso_of_hasDeriv ⟨Φ, s, hs, hΦc, hΦexp⟩
    (hasDeriv_coeff_one hs hΦc hΦexp) (by rwa [hΦ1]), by rw [eval_zero, hΦ0],
    min s r, lt_min hs hr, fun z hz => ?_⟩
  have hzs : cabs (z - z₀) < s := hz.trans_le (min_le_left _ _)
  have hzr : cabs (z - z₀) < r := hz.trans_le (min_le_right _ _)
  rw [← (absConvAt_pow (hΦc _ hzs) m).2, hΦm, (absConvAt_sub_const (hF _ hzr)).2, hfF z hzr]
  ring

/-- "Let $U$ be an open disc centered at the origin on which $f_1$ converges. Then $f_1(U)$
contains an open disc $V$. The image of $V$ under the map $w \mapsto w^m$ is a disc. Hence
$f(U)$ contains an open disc centered at the origin." Here the disc around $z_0$ is any
disc, so that it fits inside a given open set: the image of a disc of radius $\eta$ contains
a disc of radius $\delta^m$ around $f(z_0)$, where $\psi$ takes every value of modulus
$< \delta$. -/
theorem exists_disc_subset_image {f : C → C} {z₀ : C} (hf : AnalyticAt' f z₀)
    (hnc : ∀ ε > 0, ∃ z, cabs (z - z₀) < ε ∧ f z ≠ f z₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, disc (f z₀) δ ⊆ f '' disc z₀ η := by
  obtain ⟨F, r, hr, hF, hfF⟩ := hf
  obtain ⟨m, hm, ham, hlow⟩ := exists_first_coeff hr hfF hnc
  obtain ⟨ψ, ⟨U₁, V₁, g, h0U₁, hiso⟩, hψ0, ε, hε, hfψ⟩ :=
    exists_local_iso_pow hr hF hfF hm hlow ham
  have hfz₀ : f z₀ = F.coeff 0 := by
    rw [hfψ z₀ (by rw [sub_self, cabs_zero]; exact hε), sub_self, hψ0, zero_pow (by omega),
      add_zero]
  set ε' := min ε η
  set S := {z | z ∈ U₁ ∧ z ∈ disc 0 ε'}
  have hSo : IsOpenSet (ψ '' S) :=
    hiso.isOpenSet_image (isOpenSet_inter hiso.1 (isOpenSet_disc 0 ε')) fun z hz => hz.1
  obtain ⟨δ, hδ, hδS⟩ := hSo 0 ⟨0, ⟨h0U₁, mem_disc_zero.mpr (by
    rw [cabs_zero]; exact lt_min hε hη)⟩, hψ0⟩
  refine ⟨δ ^ m, pow_pos hδ m, fun w hw => ?_⟩
  -- `w - f(z₀) = ζᵐ` with `|ζ| < δ`, and `ζ = ψ(z')` with `z' ∈ S`
  obtain ⟨ζ, hζ⟩ := exists_pow_eq hm (w - f z₀)
  have hζδ : cabs ζ < δ := by
    have h := mem_disc.mp hw
    rw [← hζ, cabs_pow] at h
    exact lt_of_pow_lt_pow_left₀ m hδ.le h
  obtain ⟨z', ⟨-, hz'⟩, hψz'⟩ := hδS (mem_disc_zero.mpr hζδ)
  have hz'ε := mem_disc_zero.mp hz'
  refine ⟨z₀ + z', mem_disc.mpr ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hz'ε.trans_le (min_le_right _ _)
  · rw [hfψ _ (by rw [add_sub_cancel_left]; exact hz'ε.trans_le (min_le_left _ _)),
      add_sub_cancel_left, hψz', hζ, ← hfz₀, add_sub_cancel]

/-- **Theorem 6.2** (p. 81). Let $f$ be analytic on $U$, and not constant on any
neighborhood of any point of $U$. Then $f$ is an open mapping. (Lang takes $U$ open, which
the proof does not need: only the open subsets $U'$ matter.) -/
theorem isOpenMapping {f : C → C} {U : Set C} (hf : AnalyticOn' f U)
    (hnc : ∀ z₀ ∈ U, ∀ ε > 0, ∃ z, cabs (z - z₀) < ε ∧ f z ≠ f z₀) : IsOpenMapping f U := by
  rintro U' hU'U hU' w ⟨z₀, hz₀, rfl⟩
  obtain ⟨η, hη, hηU'⟩ := hU' z₀ hz₀
  obtain ⟨δ, hδ, hδf⟩ := exists_disc_subset_image (hf z₀ (hU'U hz₀)) (hnc z₀ (hU'U hz₀)) hη
  exact ⟨δ, hδ, hδf.trans (Set.image_mono hηU')⟩

/-! ## Theorem 6.3: local coordinates (pp. 81–82)

"The construction in fact yielded the following statement which it is worthwhile
extracting as a theorem." Lang interprets it through a **change of coordinates**: an
analytic isomorphism $\psi : U \to V$ lets us use $w = \psi(z)$ as a new coordinate. In the
coordinate $w = \psi(z - z_0)$, the function becomes $f = a_0 + w^m$, "much simpler than in
terms of the coordinate $z$". -/

/-- **Theorem 6.3** (p. 81). Let $f$ be analytic at $z_0$,
$f(z) = a_0 + \sum_{n \ge m} a_n(z - z_0)^n$, with $m \ge 1$ and $a_m \neq 0$. Then there
is a local analytic isomorphism $\psi$ at $0$ such that $f(z) = a_0 + \psi(z - z_0)^m$
near $z_0$. -/
theorem local_form {f : C → C} {z₀ : C} {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) {m : ℕ}
    (hm : 1 ≤ m) (hlow : ∀ n, 1 ≤ n → n < m → F.coeff n = 0) (ham : F.coeff m ≠ 0) :
    ∃ ψ : C → C, IsLocalAnalyticIso ψ 0 ∧ ψ 0 = 0 ∧
      ∃ ε > 0, ∀ z, cabs (z - z₀) < ε → f z = F.coeff 0 + ψ (z - z₀) ^ m :=
  exists_local_iso_pow hr hF hfF hm hlow ham

/-! ## Theorem 6.4: injective analytic functions (p. 82)

"We also get a criterion for a function to have an analytic inverse on a whole open set."
If $m > 1$ in Theorem 6.3, then $f$ is not injective near $z_0$, "because the $m$-th power
function in a neighborhood of the origin is not injective (it wraps the disc $m$ times
around)". So $m = 1$, and Theorem 6.1 gives an analytic inverse near each point. -/

/-- An injective function is not constant near any point of an open set. -/
theorem InjOn.not_const {f : C → C} {U : Set C} (hU : IsOpenSet U) (hinj : Set.InjOn f U) :
    ∀ z₀ ∈ U, ∀ ε > 0, ∃ z, cabs (z - z₀) < ε ∧ f z ≠ f z₀ := by
  intro z₀ hz₀ ε hε
  obtain ⟨ρ, hρ, hρU⟩ := hU z₀ hz₀
  set t := min ε ρ / 2
  have ht : 0 < t := by positivity
  have hzt : cabs (z₀ + (t : C) - z₀) = t := by
    rw [add_sub_cancel_left, cabs_ofReal_of_nonneg ht.le]
  have htε : t < min ε ρ := half_lt_self (lt_min hε hρ)
  refine ⟨z₀ + t, by rw [hzt]; exact htε.trans_le (min_le_left _ _), fun h => ?_⟩
  have := hinj (hρU (mem_disc.mpr (by rw [hzt]; exact htε.trans_le (min_le_right _ _)))) hz₀ h
  rw [this, sub_self, cabs_zero] at hzt
  exact ht.ne hzt

/-- An injective analytic function has $f'(z_0) = a_1 \neq 0$. Otherwise the first nonzero
$a_m$ has $m \ge 2$, and $f(z) = a_0 + \psi(z - z_0)^m$ takes the same value at the points
where $\psi = w$ and where $\psi = \zeta w$, with $\zeta = e^{2\pi i/m}$ and $w > 0$ small:
both are values of $\psi$, and $(\zeta w)^m = w^m$. -/
theorem coeff_one_ne_zero_of_injOn {f : C → C} {U : Set C} (hU : IsOpenSet U)
    (hinj : Set.InjOn f U) {z₀ : C} (hz₀ : z₀ ∈ U) {F : FPS C} {r : ℝ} (hr : 0 < r)
    (hF : F.AbsConvOn r) (hfF : ∀ z, cabs (z - z₀) < r → f z = F.eval (z - z₀)) :
    F.coeff 1 ≠ 0 := by
  intro hF1
  obtain ⟨m, hm, ham, hlow⟩ := exists_first_coeff hr hfF (InjOn.not_const hU hinj z₀ hz₀)
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    rw [hm1] at ham
    exact ham hF1
  obtain ⟨ψ, ⟨U₁, V₁, g, h0U₁, hiso⟩, hψ0, ε, hε, hfψ⟩ :=
    exists_local_iso_pow hr hF hfF hm hlow ham
  obtain ⟨η, hη, hηU⟩ := hU z₀ hz₀
  set ε' := min ε η
  set S := {z | z ∈ U₁ ∧ z ∈ disc 0 ε'}
  have hSo : IsOpenSet (ψ '' S) :=
    hiso.isOpenSet_image (isOpenSet_inter hiso.1 (isOpenSet_disc 0 ε')) fun z hz => hz.1
  obtain ⟨δ, hδ, hδS⟩ := hSo 0 ⟨0, ⟨h0U₁, mem_disc_zero.mpr (by
    rw [cabs_zero]; exact lt_min hε hη)⟩, hψ0⟩
  -- `w = δ/2` and `ζw` are both values of `ψ` on `S`
  set w : C := ((δ / 2 : ℝ) : C)
  have hw : cabs w = δ / 2 := cabs_ofReal_of_nonneg (by positivity)
  set ζ : C := zeta m
  have hζ : cabs ζ = 1 := cabs_expi _
  obtain ⟨z₁, ⟨-, hz₁⟩, hψz₁⟩ := hδS (show w ∈ disc 0 δ from
    mem_disc_zero.mpr (by rw [hw]; linarith only [hδ]))
  obtain ⟨z₂, ⟨-, hz₂⟩, hψz₂⟩ := hδS (show ζ * w ∈ disc 0 δ from
    mem_disc_zero.mpr (by rw [cabs_mul, hζ, one_mul, hw]; linarith only [hδ]))
  have hz₁' := mem_disc_zero.mp hz₁
  have hz₂' := mem_disc_zero.mp hz₂
  have hmem : ∀ z', cabs z' < ε' → z₀ + z' ∈ U := fun z' hz' =>
    hηU (mem_disc.mpr (by rw [add_sub_cancel_left]; exact hz'.trans_le (min_le_right _ _)))
  have hval : ∀ z', cabs z' < ε' → f (z₀ + z') = F.coeff 0 + ψ z' ^ m := fun z' hz' => by
    rw [hfψ _ (by rw [add_sub_cancel_left]; exact hz'.trans_le (min_le_left _ _)),
      add_sub_cancel_left]
  -- `(ζw)ᵐ = wᵐ`, so `f(z₀ + z₁) = f(z₀ + z₂)`
  have hζw : (ζ * w) ^ m = w ^ m := by
    have hζm := zeta_pow_pow (C := C) (by omega : 0 < m) 1
    rw [pow_one] at hζm
    rw [mul_pow, hζm, one_mul]
  have heq : f (z₀ + z₁) = f (z₀ + z₂) := by
    rw [hval z₁ hz₁', hval z₂ hz₂', hψz₁, hψz₂, hζw]
  have h12 := add_left_cancel (hinj (hmem z₁ hz₁') (hmem z₂ hz₂') heq)
  rw [h12, hψz₂] at hψz₁
  -- so `ζw = w`, and `ζ = 1`
  have : (((δ / 2 : ℝ)) : C) * ζ = ((δ / 2 : ℝ) : C) * 1 := by
    rw [mul_one, mul_comm]; exact hψz₁
  exact zeta_ne_one hm2 (ofReal_mul_left_cancel (by positivity) this)

/-- **Theorem 6.4** (p. 82). Let $f$ be analytic and injective on an open set $U$. Then
$f : U \to f(U)$ is an analytic isomorphism, and $f'(z) \neq 0$ for all $z \in U$.

The inverse $g$ is defined pointwise, by choice (`Function.invFunOn`). Near $f(z_0)$ it
agrees with the local inverse of Theorem 6.1 (c), so it is analytic there; and $f(U)$ is
open by Theorem 6.2. -/
theorem isAnalyticIso_of_injOn {f : C → C} {U : Set C} (hU : IsOpenSet U)
    (hf : AnalyticOn' f U) (hinj : Set.InjOn f U) :
    ∃ g, IsAnalyticIso f g U (f '' U) ∧ ∀ z ∈ U, ∀ a, HasDeriv f z a → a ≠ 0 := by
  classical
  have hnc := InjOn.not_const hU hinj
  -- `f'(z₀) = a₁ ≠ 0` at every point
  have hderiv : ∀ z ∈ U, ∀ a, HasDeriv f z a → a ≠ 0 := fun z₀ hz₀ a ha => by
    obtain ⟨F, r, hr, hF, hfF⟩ := hf z₀ hz₀
    rw [ha.unique (hasDeriv_coeff_one hr hF hfF)]
    exact coeff_one_ne_zero_of_injOn hU hinj hz₀ hr hF hfF
  set g := Function.invFunOn f U
  have hgU : ∀ w ∈ f '' U, g w ∈ U := fun w hw => Function.invFunOn_mem hw
  have hfg : ∀ w ∈ f '' U, f (g w) = w := fun w hw => Function.invFunOn_eq hw
  have hgf : ∀ z ∈ U, g (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  refine ⟨g, ⟨hU, isOpenMapping hf hnc U le_rfl hU, hf, ?_, fun z hz => ⟨z, hz, rfl⟩, hgU,
    hgf, hfg⟩, hderiv⟩
  -- near `f(z₀)`, `g` is the local inverse of Theorem 6.1 (c), which is analytic
  rintro w ⟨z₀, hz₀, rfl⟩
  obtain ⟨F, r, hr, hF, hfF⟩ := hf z₀ hz₀
  obtain ⟨U₁, V₁, g₁, hz₀U₁, hiso⟩ := isLocalAnalyticIso_of_hasDeriv (hf z₀ hz₀)
    (hasDeriv_coeff_one hr hF hfF) (coeff_one_ne_zero_of_injOn hU hinj hz₀ hr hF hfF)
  have hSo : IsOpenSet (f '' {z | z ∈ U₁ ∧ z ∈ U}) :=
    hiso.isOpenSet_image (isOpenSet_inter hiso.1 hU) fun z hz => hz.1
  obtain ⟨η, hη, hηS⟩ := hSo (f z₀) ⟨z₀, ⟨hz₀U₁, hz₀⟩, rfl⟩
  refine (hiso.2.2.2.1 (f z₀) (hiso.2.2.2.2.1 z₀ hz₀U₁)).congr hη fun w hw => ?_
  obtain ⟨z, ⟨hzU₁, hzU⟩, rfl⟩ := hηS (mem_disc.mpr hw)
  rw [hiso.2.2.2.2.2.2.1 z hzU₁, hgf z hzU]

/-! ## Examples (pp. 82–83)

Lang decides local invertibility from $a_1 = f'(z_0)$. That $a_1 \neq 0$ suffices is
Theorem 6.1. That $a_1 = 0$ rules it out, which Examples 2–4 use, he leaves unsaid: if
$g$ is an analytic inverse near $z_0$, the chain rule gives $g'(f(z_0))f'(z_0) = 1$. -/

/-- A local analytic isomorphism has a nonzero derivative: $g(f(z)) = z$ near $z_0$, so
$g'(f(z_0))\,f'(z_0) = 1$ by the chain rule (I §5). -/
theorem IsLocalAnalyticIso.hasDeriv_ne_zero {f : C → C} {z₀ a : C}
    (h : IsLocalAnalyticIso f z₀) (hd : HasDeriv f z₀ a) : a ≠ 0 := by
  obtain ⟨U, V, g, hz₀, hU, -, -, hg, hUV, -, hgf, -⟩ := h
  obtain ⟨G, ρ, hρ, hG, hgG⟩ := hg (f z₀) (hUV z₀ hz₀)
  have hcomp := hd.comp (hasDeriv_coeff_one hρ hG hgG)
  obtain ⟨η, hη, hηU⟩ := hU z₀ hz₀
  have hid : HasDeriv (fun w => g (f w)) z₀ 1 :=
    hasDeriv_congr (hasDeriv_id z₀) hη fun w hw => (hgf w (hηU (mem_disc.mpr hw))).symm
  have h1 := hcomp.unique hid
  intro ha
  rw [ha, mul_zero] at h1
  exact one_ne_zero' h1.symm

/-- **Example 1** (p. 82). If $f(z) = 3 - 5z + $ higher terms, then $f(0) = 3$ and
$f'(0) = a_1 = -5 \neq 0$, so $f$ is a local analytic isomorphism at $0$. -/
theorem example1 {F : FPS C} {r : ℝ} (hr : 0 < r) (hF : F.AbsConvOn r) (h0 : F.coeff 0 = 3)
    (h1 : F.coeff 1 = -5) :
    F.eval 0 = 3 ∧ HasDeriv F.eval 0 (-5) ∧ IsLocalAnalyticIso F.eval 0 := by
  have hexp : ∀ z, cabs (z - 0) < r → F.eval z = F.eval (z - 0) := fun z _ => by
    rw [sub_zero]
  have hd : HasDeriv F.eval 0 (-5) := h1 ▸ hasDeriv_coeff_one hr hF hexp
  have h5 : (-5 : C) ≠ 0 := by
    have := natCast_ne_zero' (C := C) (n := 5) (by norm_num)
    rw [Nat.cast_ofNat] at this
    exact neg_ne_zero.mpr this
  exact ⟨by rw [eval_zero, h0], hd, isLocalAnalyticIso_of_hasDeriv ⟨F, r, hr, hF, hexp⟩ hd h5⟩

/-- **Example 2** (p. 82). $f(z) = 2 - 2z + z^2$ is not locally invertible at $1$: its
expansion at $1$ is $f(z) = 1 + (z - 1)^2$, so $a_1 = f'(1) = 0$. -/
theorem example2 :
    (∀ z : C, 2 - 2 * z + z ^ 2 = 1 + (z - 1) ^ 2) ∧
      HasDeriv (fun z : C => 2 - 2 * z + z ^ 2) 1 0 ∧
      ¬ IsLocalAnalyticIso (fun z : C => 2 - 2 * z + z ^ 2) 1 := by
  have he : (fun z : C => 2 - 2 * z + z ^ 2) = fun z => 1 + (z - 1) ^ 2 :=
    funext fun z => by ring
  have hd : HasDeriv (fun z : C => 2 - 2 * z + z ^ 2) 1 0 := by
    rw [he]
    have h := (hasDeriv_const (1 : C) 1).add
      (hasDeriv_comp_sub (g := fun w : C => w ^ 2) (z₀ := 1) (by
        rw [sub_self]; exact hasDeriv_pow 2 0))
    simpa using h
  exact ⟨fun z => by ring, hd, fun h => h.hasDeriv_ne_zero hd rfl⟩

/-- **Example 3** (p. 82). $\cos z = 1 - z^2/2 + \cdots$ is not locally invertible at $0$:
$a_1 = 0$. -/
theorem example3 : ¬ IsLocalAnalyticIso (cosS : FPS C).eval 0 := by
  have hexp : ∀ z, cabs (z - 0) < 1 → (cosS : FPS C).eval z = cosS.eval (z - 0) :=
    fun z _ => by rw [sub_zero]
  have hd := hasDeriv_coeff_one one_pos (fun z _ => absConvAt_cosS z) hexp
  have h1 : (cosS : FPS C).coeff 1 = 0 := by simp [cosS, cosCoeff]
  rw [h1] at hd
  exact fun h => h.hasDeriv_ne_zero hd rfl

/-- **Example 4** (p. 83). $f(z) = z^3$ has $f'(0) = 0$, so it is not locally invertible at
$0$. -/
theorem example4_zero : ¬ IsLocalAnalyticIso (fun z : C => z ^ 3) 0 := by
  have hd := hasDeriv_pow (C := C) 3 0
  rw [zero_pow (by norm_num), mul_zero] at hd
  exact fun h => h.hasDeriv_ne_zero hd rfl

/-- **Example 4**, continued: at $z_0 \neq 0$, $f'(z_0) = 3z_0^2 \neq 0$, so $z^3$ is
locally invertible at $z_0$. -/
theorem example4_ne_zero {z₀ : C} (hz₀ : z₀ ≠ 0) : IsLocalAnalyticIso (fun z : C => z ^ 3) z₀ := by
  have han : AnalyticAt' (fun z : C => z ^ 3) z₀ := by
    have h2 := ((analyticAt_id z₀).add_mul (analyticAt_id z₀)).2
    have h3 := (h2.add_mul (analyticAt_id z₀)).2
    refine h3.congr one_pos fun z _ => ?_
    ring
  exact isLocalAnalyticIso_of_hasDeriv han (hasDeriv_pow 3 z₀)
    (mul_ne_zero' (natCast_ne_zero' (by norm_num)) (pow_ne_zero' _ hz₀))

/-- **Example 4**, last part: $z^3$ is not invertible on the plane minus the origin.
"(Why?)" It is not injective there: $1$ and $\zeta = e^{2\pi i/3}$ have the same cube. -/
theorem example4_not_iso (g : C → C) (V : Set C) :
    ¬ IsAnalyticIso (fun z : C => z ^ 3) g {z | z ≠ 0} V := by
  rintro ⟨-, -, -, -, -, -, hgf, -⟩
  set ζ : C := zeta 3
  have hζ0 : ζ ≠ 0 := fun h => by
    have : cabs ζ = 1 := cabs_expi _
    rw [h, cabs_zero] at this
    exact zero_ne_one this
  have hζ3 : ζ ^ 3 = 1 := by
    have := zeta_pow_pow (C := C) (by norm_num : 0 < 3) 1
    rwa [pow_one] at this
  have h1 : g 1 = 1 := by simpa using hgf 1 one_ne_zero'
  have h2 : g (ζ ^ 3) = ζ := hgf ζ hζ0
  rw [hζ3, h1] at h2
  exact zeta_ne_one (by norm_num) h2.symm

/-! ## Exercises (p. 83)

Exercises 1–5 ask whether $e^z$, $\sin(z^2)$, $(z - 1)/(z - 2)$, $(\sin z)^2$ and $\cos z$
are local analytic isomorphisms at given points; the examples above show the method.
Exercises 6 and 7 solve linear and ordinary differential equations by formal power series
and prove convergence; Lang works them out in his Appendix, §3. They are not formalized
here.

## Mathlib's view

Mathlib proves the inverse function theorem the second way, with the contraction
principle, for strictly differentiable maps of a complete normed field: such an $f$ maps
neighborhoods of $a$ onto neighborhoods of $f(a)$ (`HasStrictDerivAt.map_nhds_eq`), and has
a local inverse (`HasStrictDerivAt.localInverse`). It also has the formal route: the right
inverse of a formal multilinear series (`FormalMultilinearSeries.rightInv`), whose radius
of convergence is positive when that of the series is
(`FormalMultilinearSeries.radius_rightInv_pos_of_radius_pos`), the analogue of Theorem 6.1
(b). The open mapping theorem is `AnalyticAt.eventually_constant_or_nhds_le_map_nhds`: an
analytic function is constant near $z_0$, or maps neighborhoods of $z_0$ onto
neighborhoods of $f(z_0)$. -/

example {f : ℂ → ℂ} {f' a : ℂ} (hf : HasStrictDerivAt f f' a) (hf' : f' ≠ 0) :
    Filter.map f (nhds a) = nhds (f a) :=
  hf.map_nhds_eq hf'

example {p : FormalMultilinearSeries ℂ ℂ ℂ} {i : ℂ ≃L[ℂ] ℂ} {x : ℂ} (h : 0 < p.radius) :
    0 < (p.rightInv i x).radius :=
  FormalMultilinearSeries.radius_rightInv_pos_of_radius_pos h

example {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    (∀ᶠ z in nhds z₀, f z = f z₀) ∨ nhds (f z₀) ≤ Filter.map f (nhds z₀) :=
  hf.eventually_constant_or_nhds_le_map_nhds

end Nancago.Lang.ComplexAnalysis.Ch02

end
